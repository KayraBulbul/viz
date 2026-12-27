local M = {}

local MAX_DEPTH = 64

local CONFIDENCE_RANK = { exact = 3, heuristic = 2, external = 1 }

local function sanitize_line(s)
  if type(s) ~= "string" then
    return ""
  end
  -- Plain searches are compiled by LuaJIT, patterns are not, and this runs twice per row.
  return (s:find("\n", 1, true) or s:find("\r", 1, true)) and (s:gsub("[\r\n]+", " ")) or s
end

local function edge_priority(edge)
  return (edge.source == "lsp" and 10 or 0) + (CONFIDENCE_RANK[edge.confidence] or 0)
end

--- Whether `edge` is a better representative of a deduplicated call than `current`:
--- higher priority first, then the earliest call site.
local function better_edge(edge, current)
  local new_prio, cur_prio = edge_priority(edge), edge_priority(current)
  if new_prio ~= cur_prio then
    return new_prio > cur_prio
  end
  if edge.line ~= current.line then
    return edge.line < current.line
  end
  return edge.col < current.col
end

local function make_path_key(parent_path, node_id)
  return parent_path and parent_path .. "\0" .. node_id or node_id
end

--- Auto-expand the only root so a single entry point starts open.
local function expand_sole_root(state)
  local roots = M.get_root_ids(state)
  if #roots == 1 then
    state.expanded[roots[1]] = true -- a root's path key is its node id
  end
end

function M.new(index, opts)
  opts = opts or {}

  local root_node_ids, seen = {}, {}
  for _, id in ipairs(type(opts.root_node_ids) == "table" and opts.root_node_ids or {}) do
    if index.nodes_by_id[id] and not seen[id] then
      seen[id] = true
      root_node_ids[#root_node_ids + 1] = id
    end
  end

  local state = {
    index = index,
    mode = opts.mode == "incoming" and "incoming" or "outgoing",
    show_external = opts.show_external == true,
    filter = sanitize_line(opts.filter),
    root_node_ids = #root_node_ids > 0 and root_node_ids or nil,
    expanded = {},
    -- lsp[mode][node_id] = { edges = ..., pending = bool }
    lsp = { outgoing = {}, incoming = {} },
  }
  expand_sole_root(state)
  return state
end

local function lsp_entry(state, mode, node_id, create)
  local by_node = state.lsp[mode]
  if create and not by_node[node_id] then
    by_node[node_id] = {}
  end
  return by_node[node_id]
end

--- Register LSP-enriched edges for `(mode, node_id)` and end its pending request. Only a
--- non-empty list overrides the Tree-sitter edges; an empty or nil reply (no client yet, server
--- still indexing, timeout) records nothing, so the node is asked again next time.
function M.set_lsp_edges(state, mode, node_id, edges)
  local entry = lsp_entry(state, mode, node_id, true)
  entry.pending = nil
  if type(edges) == "table" and #edges > 0 then
    entry.edges = edges
  end
end

function M.mark_lsp_pending(state, mode, node_id)
  lsp_entry(state, mode, node_id, true).pending = true
end

function M.is_lsp_pending(state, mode, node_id)
  local entry = lsp_entry(state, mode, node_id)
  return entry ~= nil and entry.pending == true
end

function M.has_lsp_edges(state, mode, node_id)
  local entry = lsp_entry(state, mode, node_id)
  return entry ~= nil and entry.edges ~= nil
end

local function lowercase(s)
  if s:find("[\128-\255]") then
    return vim.fn.tolower(s)
  end
  return s:lower()
end

--- Function that tells whether a node matches `filter`, ignoring case.
local function filter_matcher(filter)
  local needle = lowercase(filter)
  local ascii = not needle:find("[\128-\255]")
  local function contains(s)
    if s == nil then
      return false
    end
    -- `string.lower` is several times faster, and finds ASCII text unless `s` has one of the two
    -- other characters with an ASCII lowercase: "İ" and the Kelvin sign.
    local simple = ascii and not (s:find("\196\176", 1, true) or s:find("\226\132\170", 1, true))
    return (simple and s:lower() or lowercase(s)):find(needle, 1, true) ~= nil
  end
  return function(node)
    return contains(node.name) or contains(node.qualified_name) or contains(node.file)
  end
end

local function raw_edges(state, node_id)
  local entry = lsp_entry(state, state.mode, node_id)
  return entry and entry.edges or state.index[state.mode][node_id] or {}
end

--- Target id and node of `edge` in the active mode, or nothing when it is hidden.
local function visible_target(state, edge)
  local target_id = state.mode == "incoming" and edge.caller_id or edge.callee_id
  local node = state.index.nodes_by_id[target_id]
  if node and (state.show_external or not node.external) then
    return target_id, node
  end
end

--- Drawing asks this for every row, so it reads the unsorted lists: only expanded nodes get theirs sorted.
local function has_children(state, node_id)
  local entry = lsp_entry(state, state.mode, node_id)
  for _, edge in ipairs(entry and entry.edges or state.index.unsorted[state.mode][node_id] or {}) do
    if visible_target(state, edge) then
      return true
    end
  end
  return false
end

--- Deduplicated child entries for `node_id` in the active `state.mode`.
function M.get_children(state, node_id)
  local by_target = {}
  local ordered = {}

  for _, edge in ipairs(raw_edges(state, node_id)) do
    local target_id, node = visible_target(state, edge)
    if target_id then
      local entry = by_target[target_id]
      if not entry then
        entry = { target_id = target_id, node = node, edge = edge, count = 1 }
        by_target[target_id] = entry
        ordered[#ordered + 1] = entry
      else
        entry.count = entry.count + 1
        if better_edge(edge, entry.edge) then
          entry.edge = edge
        end
      end
    end
  end

  return ordered
end

local function collect_base_roots(state)
  local index = state.index
  if state.root_node_ids then
    return state.root_node_ids
  end

  local entry_points = vim.tbl_filter(function(id)
    return state.show_external or not index.nodes_by_id[id].external
  end, index.entry_points)
  if #entry_points > 0 then
    return entry_points
  end

  return vim.tbl_map(function(node)
    return node.id
  end, index.all_project_nodes)
end

--- In cursor mode, search the subgraph reachable from the cursor root(s) via BFS (the visited set bounds it).
local function collect_reachable_matches(state, matches)
  local nodes_by_id = state.index.nodes_by_id
  local matched = {}
  local queue = vim.list_slice(state.root_node_ids)
  local visited = {}
  for _, id in ipairs(queue) do
    visited[id] = true
  end

  local head = 1
  while head <= #queue do
    local curr_id = queue[head]
    head = head + 1
    local node = nodes_by_id[curr_id]
    if state.show_external or not node.external then
      if matches(node) then
        matched[#matched + 1] = curr_id
      end
      for _, edge in ipairs(raw_edges(state, curr_id)) do
        local target_id = visible_target(state, edge)
        if target_id and not visited[target_id] then
          visited[target_id] = true
          queue[#queue + 1] = target_id
        end
      end
    end
  end
  return matched
end

local function collect_filtered_roots(state, matches)
  if state.root_node_ids then
    return collect_reachable_matches(state, matches)
  end

  local index = state.index
  local matched = {}
  local seen = {}
  local function add(node)
    seen[node.id] = true
    matched[#matched + 1] = node.id
  end

  -- Project mode: entry points first, then all remaining project nodes, then externals if enabled.
  for _, id in ipairs(index.entry_points) do
    local node = index.nodes_by_id[id]
    if (state.show_external or not node.external) and matches(node) then
      add(node)
    end
  end
  for _, node in ipairs(index.all_project_nodes) do
    if not seen[node.id] and matches(node) then
      add(node)
    end
  end
  -- Nodes the language server added are in no list, so find them (and externals) by id.
  local rest = {}
  for id, node in pairs(index.nodes_by_id) do
    local lsp_added = id:find("^lsp::") or node.name == "<module>"
    local wanted = node.external and state.show_external or not node.external and lsp_added
    if wanted and not seen[id] and matches(node) then
      rest[#rest + 1] = node
    end
  end
  table.sort(rest, function(a, b)
    if a.qualified_name ~= b.qualified_name then
      return a.qualified_name < b.qualified_name
    end
    return a.id < b.id
  end)
  for _, node in ipairs(rest) do
    add(node)
  end
  return matched
end

function M.get_root_ids(state)
  if state.filter == "" then
    return collect_base_roots(state)
  end
  return collect_filtered_roots(state, filter_matcher(state.filter))
end

--- Display pieces of `row` in order (indent, glyph, name, count, cycle tag, edge tag, location),
--- followed by the highlight group of the glyph, name, edge tag and location.
local function pieces(row)
  local node, edge = row.node, row.edge
  local glyph, glyph_hl = "• ", "VizLocation"
  if row.is_cycle then
    glyph, glyph_hl = "↺ ", "VizCycle"
  elseif row.expanded then
    glyph, glyph_hl = "▾ ", "VizGlyph"
  elseif row.expandable then
    glyph, glyph_hl = "▸ ", "VizGlyph"
  end
  local tag, tag_hl = "", nil
  if edge and edge.source == "lsp" then
    tag, tag_hl = " [LSP]", "VizLspTag"
  elseif edge and edge.confidence == "heuristic" then
    tag, tag_hl = " ~", "VizHeuristic"
  end
  local loc, loc_hl = "", "VizLocation"
  if node.external then
    loc, loc_hl = " [ext]", "VizExternal"
  elseif node.file and node.file ~= "" then
    loc = sanitize_line("  " .. (node.line > 0 and node.file .. ":" .. node.line or node.file))
  end
  return string.rep("  ", row.depth),
    glyph,
    sanitize_line(node.qualified_name ~= "" and node.qualified_name or node.name),
    row.call_count > 1 and " ×" .. row.call_count or "",
    row.is_cycle and " [cycle]" or "",
    tag,
    loc,
    glyph_hl,
    node.external and "VizExternal" or "VizNodeName",
    tag_hl,
    loc_hl
end

--- Highlights of `row` as `{ group, start_col, end_col }` byte ranges of `row.text`.
function M.highlights(row)
  local indent, glyph, name, count, cycle, tag, loc, glyph_hl, name_hl, tag_hl, loc_hl = pieces(row)
  local hls, col = {}, #indent
  local function add(text, hl)
    if hl and text ~= "" then
      hls[#hls + 1] = { hl, col, col + #text }
    end
    col = col + #text
  end
  add(glyph, glyph_hl)
  add(name, name_hl)
  add(count, "VizCount")
  add(cycle, "VizCycle")
  add(tag, tag_hl)
  add(loc, loc_hl)
  return hls
end

--- (Re)derive what `row` shows from the current state: whether it can and does expand, and its text.
local function set_row_state(state, row)
  row.expandable = not row.is_cycle and row.depth < MAX_DEPTH and has_children(state, row.node_id)
  row.expanded = row.expandable and state.expanded[row.path_key] == true
  local indent, glyph, name, count, cycle, tag, loc = pieces(row)
  row.text = indent .. glyph .. name .. count .. cycle .. tag .. loc
end

--- Append the rows of the visible descendants of expanded `parent` to `out`.
local function add_children(state, out, parent, ancestors)
  local parent_id = parent.node_id
  ancestors[parent_id] = true
  for _, child in ipairs(M.get_children(state, parent_id)) do
    local row = {
      node_id = child.target_id,
      node = child.node,
      edge = child.edge,
      call_count = child.count,
      path_key = make_path_key(parent.path_key, child.target_id),
      parent = parent,
      depth = parent.depth + 1,
      is_cycle = ancestors[child.target_id] == true,
    }
    set_row_state(state, row)
    out[#out + 1] = row
    if row.expanded then
      add_children(state, out, row, ancestors)
    end
  end
  ancestors[parent_id] = nil
end

--- Render visible rows and display lines for `state`.
function M.render(state)
  local rows, lines, ancestors = {}, {}, {}
  for _, root_id in ipairs(M.get_root_ids(state)) do
    local row = {
      node_id = root_id,
      node = state.index.nodes_by_id[root_id],
      call_count = 1,
      path_key = root_id,
      depth = 0,
      is_cycle = false,
    }
    set_row_state(state, row)
    rows[#rows + 1] = row
    if row.expanded then
      add_children(state, rows, row, ancestors)
    end
  end
  for i, row in ipairs(rows) do
    row.line_nr = i
    lines[i] = row.text
  end
  return rows, lines
end

--- Rebuild `rows[i]` and its descendants in place after it was expanded, collapsed or got new
--- children. Returns how many rows below it were replaced and how many replaced them.
function M.update_row(state, rows, i)
  local row = rows[i]
  local after = i + 1
  while rows[after] and rows[after].depth > row.depth do
    after = after + 1
  end

  set_row_state(state, row)
  local fresh = {}
  if row.expanded then
    local ancestors, up = {}, row.parent
    while up do
      ancestors[up.node_id] = true
      up = up.parent
    end
    add_children(state, fresh, row, ancestors)
  end

  local old_n, new_n, total = after - i - 1, #fresh, #rows
  local delta = new_n - old_n
  if delta > 0 then
    for k = total, after, -1 do
      rows[k + delta] = rows[k]
      rows[k + delta].line_nr = k + delta
    end
  elseif delta < 0 then
    for k = after, total do
      rows[k + delta] = rows[k]
      rows[k + delta].line_nr = k + delta
    end
    for k = total + delta + 1, total do
      rows[k] = nil
    end
  end
  for k = 1, new_n do
    rows[i + k] = fresh[k]
    fresh[k].line_nr = i + k
  end
  return old_n, new_n
end

function M.toggle(state, row)
  if not row or row.is_cycle then
    return false
  end
  if state.expanded[row.path_key] then
    state.expanded[row.path_key] = nil
    return true
  end
  return M.expand(state, row)
end

function M.expand(state, row)
  if not row or row.is_cycle or not row.expandable or state.expanded[row.path_key] then
    return false
  end
  state.expanded[row.path_key] = true
  return true
end

function M.collapse_or_parent(state, row)
  if not row then
    return "noop", 1
  end
  -- Always clear the flag: it may be stale if children became hidden (e.g. externals toggled off).
  local was_expanded = state.expanded[row.path_key]
  state.expanded[row.path_key] = nil
  if row.expanded and was_expanded then
    return "collapsed", row.line_nr
  end
  if row.parent then
    return "parent", row.parent.line_nr
  end
  return "noop", row.line_nr
end

function M.set_mode(state, mode)
  if (mode ~= "outgoing" and mode ~= "incoming") or state.mode == mode then
    return false
  end
  state.mode = mode
  state.expanded = {}
  expand_sole_root(state)
  return true
end

function M.toggle_external(state)
  state.show_external = not state.show_external
  return state.show_external
end

function M.set_filter(state, query)
  local clean = sanitize_line(query)
  if state.filter == clean then
    return false
  end
  state.filter = clean
  return true
end

local function position_of(nodes, id)
  for pos, node in ipairs(nodes) do
    if node.id == id then
      return pos
    end
  end
end

--- Nodes of `list` closest to `line`; ties go to the smaller id.
local function nearest(list, line)
  local best, best_dist
  for _, cand in ipairs(list) do
    local dist = math.abs(cand.line - line)
    if not best or dist < best_dist or (dist == best_dist and cand.id < best.id) then
      best, best_dist = cand, dist
    end
  end
  return best
end

--- Nodes in `node`'s file of `index` that share its qualified name and kind.
local function same_signature_group(index, node)
  return vim.tbl_filter(function(n)
    return n.qualified_name == node.qualified_name and n.kind == node.kind
  end, index.nodes_by_file[node.file] or {})
end

--- Non-empty-signature nodes of `list` grouped by signature.
local function group_by_signature(list)
  local groups = {}
  for _, n in ipairs(list) do
    if n.signature ~= "" then
      groups[n.signature] = groups[n.signature] or {}
      table.insert(groups[n.signature], n)
    end
  end
  return groups
end

--- Nodes of `list` whose signature did not pair up 1:1 with `other_by_sig`.
local function unpaired(list, by_sig, other_by_sig)
  return vim.tbl_filter(function(n)
    local group, other = by_sig[n.signature], other_by_sig[n.signature]
    return not (group and other and #group == #other)
  end, list)
end

--- Map a project node to its counterpart in `new_index` by pairing same-name overloads:
--- by signature and ordinal position first, then by line proximity. Returns an id or nil.
local function remap_project_node(old_index, new_index, old_node)
  local old_id = old_node.id
  local old_same = same_signature_group(old_index, old_node)
  local new_same = same_signature_group(new_index, old_node)
  local old_by_sig = group_by_signature(old_same)
  local new_by_sig = group_by_signature(new_same)
  local og, ng = old_by_sig[old_node.signature], new_by_sig[old_node.signature]
  local old_pos = og and position_of(og, old_id)

  -- 1. Pair by ordinal position within the node's signature. When the new group is larger, pick
  -- the contiguous window of length `#og` with the smallest total line distance so identical
  -- signatures map 1-to-1 without collapsing onto the same target.
  if old_pos and ng and #og <= #ng then
    local best_offset, best_total = 0, math.huge
    for offset = 0, #ng - #og do
      local total = 0
      for k = 1, #og do
        total = total + math.abs(ng[offset + k].line - og[k].line)
      end
      if total < best_total then
        best_offset, best_total = offset, total
      end
    end
    return ng[best_offset + old_pos].id
  end

  -- 2. Pair what is left once signatures that already matched 1:1 are excluded, so untouched
  -- siblings are never stolen.
  local old_rem = unpaired(old_same, old_by_sig, new_by_sig)
  local new_rem = unpaired(new_same, new_by_sig, old_by_sig)
  local rem_pos = #old_rem == #new_rem and position_of(old_rem, old_id)
  if rem_pos then
    return new_rem[rem_pos].id
  end

  -- 3. Fall back to line proximity.
  if ng then
    return nearest(ng, old_node.line).id
  end
  if position_of(new_rem, old_id) then
    return old_id
  end
  local best = nearest(new_rem, old_node.line)
  return best and best.id
end

local function remap_node_id(old_index, new_index, old_id, cache)
  local cached = cache[old_id]
  if cached ~= nil then
    return cached or nil
  end

  local old_node = old_index.nodes_by_id[old_id]
  local new_id
  if old_node and not old_node.external and old_node.file and old_node.file ~= "" then
    new_id = remap_project_node(old_index, new_index, old_node)
  elseif new_index.nodes_by_id[old_id] then
    new_id = old_id
  end
  cache[old_id] = new_id or false
  return new_id
end

local function remap_path_key(old_index, new_index, path_key, cache)
  local mapped = {}
  for seg in path_key:gmatch("[^%z]+") do
    -- LSP-synthesised nodes are not in a fresh index until the server is asked again, and must not
    -- be mapped onto a different node that the scan already knew (a same-named function nearby).
    local next_id = remap_node_id(old_index, new_index, seg, cache)
    if seg:find("^lsp::") and (not next_id or old_index.nodes_by_id[next_id]) then
      next_id = seg
    end
    if not next_id then
      return nil
    end
    mapped[#mapped + 1] = next_id
  end
  return #mapped > 0 and table.concat(mapped, "\0") or nil
end

function M.update_index(state, new_index, prev_path_key)
  local old_index = state.index
  local remap_cache = {}

  state.index = new_index
  state.lsp = { outgoing = {}, incoming = {} }

  local lost_cursor_root = false
  if state.root_node_ids then
    local kept = {}
    local seen = {}
    for _, id in ipairs(state.root_node_ids) do
      local next_id = remap_node_id(old_index, new_index, id, remap_cache)
      if next_id and not seen[next_id] then
        seen[next_id] = true
        kept[#kept + 1] = next_id
      end
    end
    lost_cursor_root = #kept == 0
    state.root_node_ids = not lost_cursor_root and kept or nil
  end

  local valid_expanded = {}
  for path_key in pairs(state.expanded) do
    local mapped_key = remap_path_key(old_index, new_index, path_key, remap_cache)
    if mapped_key then
      valid_expanded[mapped_key] = true
    end
  end
  state.expanded = valid_expanded

  if lost_cursor_root then
    expand_sole_root(state)
  end

  return {
    lost_cursor_root = lost_cursor_root,
    cursor_path = prev_path_key and remap_path_key(old_index, new_index, prev_path_key, remap_cache) or nil,
  }
end

return M
