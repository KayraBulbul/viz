local M = {}

local MAX_DEPTH = 64
local MAX_FILTER_VISIT = 4000

local CONFIDENCE_RANK = {
  exact = 3,
  heuristic = 2,
  external = 1,
}

local function sanitize_line(s)
  if type(s) ~= "string" then
    return ""
  end
  return (s:gsub("[\r\n]+", " "))
end

local function edge_priority(edge)
  local src_bonus = edge.source == "lsp" and 10 or 0
  local conf = CONFIDENCE_RANK[edge.confidence] or 0
  return src_bonus + conf
end

local function make_path_key(parent_path, node_id)
  if not parent_path or parent_path == "" then
    return node_id
  end
  return parent_path .. "\0" .. node_id
end

function M.new(index, opts)
  opts = opts or {}
  local mode = opts.mode == "incoming" and "incoming" or "outgoing"
  local show_external = opts.show_external == true
  local filter = type(opts.filter) == "string" and sanitize_line(opts.filter) or ""

  local root_node_ids = nil
  if type(opts.root_node_ids) == "table" and #opts.root_node_ids > 0 then
    local valid = {}
    local seen = {}
    for _, id in ipairs(opts.root_node_ids) do
      if type(id) == "string" and index.nodes_by_id[id] and not seen[id] then
        seen[id] = true
        valid[#valid + 1] = id
      end
    end
    if #valid > 0 then
      root_node_ids = valid
    end
  end

  local state = {
    index = index,
    mode = mode,
    show_external = show_external,
    filter = filter,
    root_node_ids = root_node_ids,
    expanded = {},
    lsp_edges = {
      outgoing = {},
      incoming = {},
    },
    lsp_queried = {
      outgoing = {},
      incoming = {},
    },
    lsp_in_flight = {
      outgoing = {},
      incoming = {},
    },
  }

  local initial_roots = M.get_root_ids(state)
  if #initial_roots == 1 then
    state.expanded[make_path_key(nil, initial_roots[1])] = true
  end

  return state
end

--- Register LSP-enriched edges for `(mode, node_id)`.
--- Only overrides Tree-sitter edges when LSP returns a non-empty edge list; an empty
--- or nil reply keeps Tree-sitter edges as fallback.
function M.set_lsp_edges(state, mode, node_id, edges)
  if mode ~= "outgoing" and mode ~= "incoming" then
    return
  end
  state.lsp_in_flight[mode][node_id] = nil
  state.lsp_queried[mode][node_id] = true
  if type(edges) == "table" and #edges > 0 then
    state.lsp_edges[mode][node_id] = edges
  end
end

function M.mark_lsp_pending(state, mode, node_id)
  if mode == "outgoing" or mode == "incoming" then
    state.lsp_in_flight[mode][node_id] = true
  end
end

function M.clear_lsp_pending(state, mode, node_id)
  if mode == "outgoing" or mode == "incoming" then
    state.lsp_in_flight[mode][node_id] = nil
  end
end

function M.is_lsp_pending(state, mode, node_id)
  return state.lsp_in_flight[mode] and state.lsp_in_flight[mode][node_id] == true
end

function M.has_lsp_queried(state, mode, node_id)
  return state.lsp_queried[mode] and state.lsp_queried[mode][node_id] == true
end

local function lowercase(s)
  if type(s) ~= "string" or s == "" then
    return ""
  end
  if s:match("[\128-\255]") then
    return vim.fn.tolower(s)
  end
  return s:lower()
end

local function node_matches_filter(node, needle_lower)
  if needle_lower == "" then
    return true
  end
  if node.name and lowercase(node.name):find(needle_lower, 1, true) then
    return true
  end
  if node.qualified_name and lowercase(node.qualified_name):find(needle_lower, 1, true) then
    return true
  end
  if node.file and lowercase(node.file):find(needle_lower, 1, true) then
    return true
  end
  return false
end

--- Deduplicated child entries for `node_id` in the active `state.mode`.
function M.get_children(state, node_id)
  local mode = state.mode
  local index = state.index
  local dir_map = index[mode]
  local raw_edges = (state.lsp_edges[mode] and state.lsp_edges[mode][node_id])
    or (dir_map and dir_map[node_id])
    or {}

  local by_target = {}
  local ordered = {}

  for _, edge in ipairs(raw_edges) do
    local target_id = mode == "incoming" and edge.caller_id or edge.callee_id
    local node = index.nodes_by_id[target_id]
    if node and (state.show_external or not node.external) then
      local existing = by_target[target_id]
      if not existing then
        local entry = {
          target_id = target_id,
          node = node,
          edge = edge,
          count = 1,
        }
        by_target[target_id] = entry
        ordered[#ordered + 1] = entry
      else
        existing.count = existing.count + 1
        local cur_prio = edge_priority(existing.edge)
        local new_prio = edge_priority(edge)
        if
          new_prio > cur_prio
          or (
            new_prio == cur_prio
            and (
              (edge.line or 0) < (existing.edge.line or 0)
              or ((edge.line or 0) == (existing.edge.line or 0) and (edge.col or 0) < (existing.edge.col or 0))
            )
          )
        then
          existing.edge = edge
        end
      end
    end
  end

  return ordered
end

local function collect_base_roots(state)
  local index = state.index
  if state.root_node_ids and #state.root_node_ids > 0 then
    local out = {}
    for _, id in ipairs(state.root_node_ids) do
      if index.nodes_by_id[id] then
        out[#out + 1] = id
      end
    end
    if #out > 0 then
      return out
    end
  end

  if index.entry_points and #index.entry_points > 0 then
    local out = {}
    for _, id in ipairs(index.entry_points) do
      local n = index.nodes_by_id[id]
      if n and (state.show_external or not n.external) then
        out[#out + 1] = id
      end
    end
    if #out > 0 then
      return out
    end
  end

  local fallback = {}
  for _, n in ipairs(index.all_project_nodes or {}) do
    fallback[#fallback + 1] = n.id
  end
  return fallback
end

local function collect_filtered_roots(state, needle_lower)
  local index = state.index
  local matched = {}
  local seen = {}

  if state.root_node_ids and #state.root_node_ids > 0 then
    -- In cursor mode, search reachable subgraph from the cursor root(s) via bounded BFS.
    local queue = {}
    local visited = {}
    for _, id in ipairs(state.root_node_ids) do
      if index.nodes_by_id[id] and not visited[id] then
        visited[id] = true
        queue[#queue + 1] = id
      end
    end
    local head = 1
    while head <= #queue and head <= MAX_FILTER_VISIT do
      local curr_id = queue[head]
      head = head + 1
      local node = index.nodes_by_id[curr_id]
      if node and (state.show_external or not node.external) then
        if not seen[curr_id] and node_matches_filter(node, needle_lower) then
          seen[curr_id] = true
          matched[#matched + 1] = curr_id
        end
        for _, child in ipairs(M.get_children(state, curr_id)) do
          if not visited[child.target_id] and #queue < MAX_FILTER_VISIT then
            visited[child.target_id] = true
            queue[#queue + 1] = child.target_id
          end
        end
      end
    end
    return matched
  end

  -- Project mode: check entry points first, then all remaining project nodes, then externals if enabled.
  for _, id in ipairs(index.entry_points or {}) do
    local node = index.nodes_by_id[id]
    if node and not seen[id] and (state.show_external or not node.external) and node_matches_filter(node, needle_lower) then
      seen[id] = true
      matched[#matched + 1] = id
    end
  end
  for _, node in ipairs(index.all_project_nodes or {}) do
    if not seen[node.id] and node_matches_filter(node, needle_lower) then
      seen[node.id] = true
      matched[#matched + 1] = node.id
    end
  end
  if state.show_external then
    local ext_nodes = {}
    for _, node in pairs(index.nodes_by_id) do
      if node.external and not seen[node.id] and node_matches_filter(node, needle_lower) then
        ext_nodes[#ext_nodes + 1] = node
      end
    end
    table.sort(ext_nodes, function(a, b)
      if a.qualified_name ~= b.qualified_name then
        return a.qualified_name < b.qualified_name
      end
      return a.id < b.id
    end)
    for _, node in ipairs(ext_nodes) do
      seen[node.id] = true
      matched[#matched + 1] = node.id
    end
  end
  return matched
end

function M.get_root_ids(state)
  local needle = lowercase(state.filter or "")
  if needle == "" then
    return collect_base_roots(state)
  end
  return collect_filtered_roots(state, needle)
end

local function format_row(node, edge, call_count, depth, expandable, expanded, is_cycle)
  local parts = {}
  local highlights = {}
  local col = 0

  local function push(text, hl)
    text = sanitize_line(text)
    if text == "" then
      return
    end
    local start_col = col
    parts[#parts + 1] = text
    col = col + #text
    if hl then
      highlights[#highlights + 1] = { hl, start_col, col }
    end
  end

  if depth > 0 then
    push(string.rep("  ", depth), nil)
  end

  if is_cycle then
    push("↺ ", "VizCycle")
  elseif expanded then
    push("▾ ", "VizGlyph")
  elseif expandable then
    push("▸ ", "VizGlyph")
  else
    push("• ", "VizLocation")
  end

  local label = (node.qualified_name and node.qualified_name ~= "") and node.qualified_name or node.name
  local name_hl = node.external and "VizExternal" or "VizNodeName"
  push(label, name_hl)

  if call_count and call_count > 1 then
    push(" ×" .. tostring(call_count), "VizCount")
  end

  if is_cycle then
    push(" [cycle]", "VizCycle")
  end

  if edge and edge.source == "lsp" then
    push(" [LSP]", "VizLspTag")
  elseif edge and edge.confidence == "heuristic" then
    push(" ~", "VizHeuristic")
  end

  if node.external then
    push(" [ext]", "VizExternal")
  elseif node.file and node.file ~= "" then
    local loc = node.line and node.line > 0 and (node.file .. ":" .. tostring(node.line)) or node.file
    push("  " .. loc, "VizLocation")
  end

  return table.concat(parts), highlights
end

--- Render visible rows and display lines for `state`.
function M.render(state)
  local rows = {}
  local lines = {}
  local roots = M.get_root_ids(state)

  local function visit(node_id, edge, call_count, depth, parent_path, parent_line_nr, ancestors)
    local node = state.index.nodes_by_id[node_id]
    if not node then
      return
    end

    local path_key = make_path_key(parent_path, node_id)
    local is_cycle = ancestors[node_id] == true
    local children = (not is_cycle and depth < MAX_DEPTH) and M.get_children(state, node_id) or {}
    local expandable = (not is_cycle) and (#children > 0)
    local expanded = expandable and (state.expanded[path_key] == true)

    local text, highlights = format_row(node, edge, call_count, depth, expandable, expanded, is_cycle)
    local line_nr = #rows + 1
    local row = {
      line_nr = line_nr,
      node_id = node_id,
      node = node,
      edge = edge,
      call_count = call_count or 1,
      path_key = path_key,
      parent_path = parent_path,
      parent_line_nr = parent_line_nr,
      depth = depth,
      expandable = expandable,
      expanded = expanded,
      is_cycle = is_cycle,
      text = text,
      highlights = highlights,
    }
    rows[line_nr] = row
    lines[line_nr] = text

    if expanded then
      ancestors[node_id] = true
      for _, child in ipairs(children) do
        visit(child.target_id, child.edge, child.count, depth + 1, path_key, line_nr, ancestors)
      end
      ancestors[node_id] = nil
    end
  end

  for _, root_id in ipairs(roots) do
    visit(root_id, nil, 1, 0, nil, nil, {})
  end

  return rows, lines
end

function M.toggle(state, row)
  if not row or row.is_cycle then
    return false
  end
  if state.expanded[row.path_key] then
    state.expanded[row.path_key] = nil
    return true
  end
  if row.expandable then
    state.expanded[row.path_key] = true
    return true
  end
  return false
end

function M.expand(state, row)
  if not row or row.is_cycle or not row.expandable then
    return false
  end
  if state.expanded[row.path_key] then
    return false
  end
  state.expanded[row.path_key] = true
  return true
end

function M.collapse_or_parent(state, row)
  if not row then
    return "noop", 1
  end
  if row.expanded and state.expanded[row.path_key] then
    state.expanded[row.path_key] = nil
    return "collapsed", row.line_nr
  end
  -- Clear stale expanded flag if children became hidden (e.g. externals toggled off).
  if state.expanded[row.path_key] then
    state.expanded[row.path_key] = nil
  end
  if row.parent_line_nr then
    return "parent", row.parent_line_nr
  end
  return "noop", row.line_nr
end

function M.set_mode(state, mode)
  if mode ~= "outgoing" and mode ~= "incoming" then
    return false
  end
  if state.mode == mode then
    return false
  end
  state.mode = mode
  state.expanded = {}
  local roots = M.get_root_ids(state)
  if #roots == 1 then
    state.expanded[make_path_key(nil, roots[1])] = true
  end
  return true
end

function M.toggle_external(state)
  state.show_external = not state.show_external
  return state.show_external
end

function M.set_filter(state, query)
  local clean = type(query) == "string" and sanitize_line(query) or ""
  if state.filter == clean then
    return false
  end
  state.filter = clean
  return true
end

local function collect_same_signature_group(index, file, qualified_name, kind)
  local list = index and index.nodes_by_file and index.nodes_by_file[file]
  if not list then
    return {}
  end
  local out = {}
  for _, n in ipairs(list) do
    if n.qualified_name == qualified_name and n.kind == kind then
      out[#out + 1] = n
    end
  end
  return out
end

local function remap_node_id(old_index, new_index, old_id, cache)
  if cache[old_id] ~= nil then
    return cache[old_id] or nil
  end
  local old_node = old_index and old_index.nodes_by_id and old_index.nodes_by_id[old_id]
  if not old_node then
    if new_index.nodes_by_id[old_id] then
      cache[old_id] = old_id
      return old_id
    end
    cache[old_id] = false
    return nil
  end

  if not old_node.external and old_node.file and old_node.file ~= "" then
    local old_same = collect_same_signature_group(old_index, old_node.file, old_node.qualified_name, old_node.kind)
    local new_same = collect_same_signature_group(new_index, old_node.file, old_node.qualified_name, old_node.kind)

    local old_by_sig = {}
    for _, n in ipairs(old_same) do
      local sig = n.signature or ""
      if sig ~= "" then
        local g = old_by_sig[sig]
        if not g then
          g = {}
          old_by_sig[sig] = g
        end
        g[#g + 1] = n
      end
    end

    local new_by_sig = {}
    for _, n in ipairs(new_same) do
      local sig = n.signature or ""
      if sig ~= "" then
        local g = new_by_sig[sig]
        if not g then
          g = {}
          new_by_sig[sig] = g
        end
        g[#g + 1] = n
      end
    end

    -- 1. If the old node's signature appears equally often in old and new groups, pair strictly
    -- by ordinal position within that signature (handles swapped/added/removed sibling overloads).
    local old_sig = old_node.signature or ""
    if old_sig ~= "" then
      local og = old_by_sig[old_sig]
      local ng = new_by_sig[old_sig]
      if og and ng and #og > 0 and #og == #ng then
        for pos, n in ipairs(og) do
          if n.id == old_id then
            cache[old_id] = ng[pos].id
            return ng[pos].id
          end
        end
      end
    end

    -- 2. Exclude signatures that already paired 1:1 so untouched siblings are never stolen.
    local paired_sigs = {}
    for sig, og in pairs(old_by_sig) do
      local ng = new_by_sig[sig]
      if ng and #og == #ng then
        paired_sigs[sig] = true
      end
    end

    local old_rem = {}
    for _, n in ipairs(old_same) do
      if not paired_sigs[n.signature or ""] then
        old_rem[#old_rem + 1] = n
      end
    end
    local new_rem = {}
    local new_rem_by_id = {}
    for _, n in ipairs(new_same) do
      if not paired_sigs[n.signature or ""] then
        new_rem[#new_rem + 1] = n
        new_rem_by_id[n.id] = n
      end
    end

    if
      old_sig ~= ""
      and new_by_sig[old_sig]
      and #new_by_sig[old_sig] > 0
      and #(old_by_sig[old_sig] or {}) <= #new_by_sig[old_sig]
    then
      local og = old_by_sig[old_sig] or {}
      local ng = new_by_sig[old_sig]
      local old_pos = nil
      for pos, n in ipairs(og) do
        if n.id == old_id then
          old_pos = pos
          break
        end
      end
      if old_pos then
        -- Pick the contiguous window in `ng` of length `#og` with smallest total line distance
        -- so multiple identical-signature nodes map 1-to-1 without collapsing onto the same target.
        local best_offset = 0
        local best_total = math.huge
        for offset = 0, (#ng - #og) do
          local total = 0
          for k = 1, #og do
            total = total + math.abs((ng[offset + k].line or 0) - (og[k].line or 0))
          end
          if total < best_total then
            best_total = total
            best_offset = offset
          end
        end
        local chosen = ng[best_offset + old_pos]
        if chosen then
          cache[old_id] = chosen.id
          return chosen.id
        end
      end
    end

    if #old_rem > 0 and #old_rem == #new_rem then
      for pos, n in ipairs(old_rem) do
        if n.id == old_id then
          cache[old_id] = new_rem[pos].id
          return new_rem[pos].id
        end
      end
    end

    if old_sig ~= "" and new_by_sig[old_sig] and #new_by_sig[old_sig] > 0 then
      local sig_best = nil
      local sig_dist = math.huge
      for _, cand in ipairs(new_by_sig[old_sig]) do
        local dist = math.abs((cand.line or 0) - (old_node.line or 0))
        if dist < sig_dist or (dist == sig_dist and sig_best and cand.id < sig_best.id) then
          sig_best = cand
          sig_dist = dist
        end
      end
      if sig_best then
        cache[old_id] = sig_best.id
        return sig_best.id
      end
    end

    if new_rem_by_id[old_id] then
      cache[old_id] = old_id
      return old_id
    end

    local best = nil
    local best_dist = math.huge
    for _, cand in ipairs(new_rem) do
      local dist = math.abs((cand.line or 0) - (old_node.line or 0))
      if dist < best_dist or (dist == best_dist and best and cand.id < best.id) then
        best = cand
        best_dist = dist
      end
    end
    if best then
      cache[old_id] = best.id
      return best.id
    end
    cache[old_id] = false
    return nil
  end

  if new_index.nodes_by_id[old_id] then
    cache[old_id] = old_id
    return old_id
  end
  cache[old_id] = false
  return nil
end

local function remap_path_key(old_index, new_index, path_key, cache)
  if type(path_key) ~= "string" or path_key == "" then
    return nil
  end
  local mapped = {}
  for seg in path_key:gmatch("[^%z]+") do
    local next_id = remap_node_id(old_index, new_index, seg, cache)
    if not next_id then
      return nil
    end
    mapped[#mapped + 1] = next_id
  end
  if #mapped == 0 then
    return nil
  end
  return table.concat(mapped, "\0")
end

function M.update_index(state, new_index, prev_path_key)
  local old_index = state.index
  local remap_cache = {}
  local had_cursor_roots = state.root_node_ids ~= nil and #state.root_node_ids > 0

  state.index = new_index
  state.lsp_edges = { outgoing = {}, incoming = {} }
  state.lsp_queried = { outgoing = {}, incoming = {} }
  state.lsp_in_flight = { outgoing = {}, incoming = {} }

  local lost_cursor_root = false
  if had_cursor_roots then
    local kept = {}
    local seen = {}
    for _, id in ipairs(state.root_node_ids) do
      local next_id = remap_node_id(old_index, new_index, id, remap_cache)
      if next_id and not seen[next_id] then
        seen[next_id] = true
        kept[#kept + 1] = next_id
      end
    end
    if #kept > 0 then
      state.root_node_ids = kept
    else
      state.root_node_ids = nil
      lost_cursor_root = true
    end
  end

  local valid_expanded = {}
  for path_key, is_exp in pairs(state.expanded) do
    if is_exp then
      local mapped_key = remap_path_key(old_index, new_index, path_key, remap_cache)
      if mapped_key then
        valid_expanded[mapped_key] = true
      end
    end
  end
  state.expanded = valid_expanded

  if lost_cursor_root then
    local roots = M.get_root_ids(state)
    if #roots == 1 then
      state.expanded[make_path_key(nil, roots[1])] = true
    end
  end

  local remapped_cursor_path = prev_path_key and remap_path_key(old_index, new_index, prev_path_key, remap_cache) or nil
  return {
    lost_cursor_root = lost_cursor_root,
    cursor_path = remapped_cursor_path,
  }
end

return M
