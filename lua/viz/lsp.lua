local cli = require("viz.cli")
local config = require("viz.config")

local M = {}

local uv = vim.uv or vim.loop

local MAX_SOURCE_BYTES = 2 * 1024 * 1024

--- Return the loaded buffer whose name is exactly `abs_path`, or nil.
local function find_loaded_buffer(abs_path)
  for _, bufnr in ipairs(vim.api.nvim_list_bufs()) do
    if vim.api.nvim_buf_is_loaded(bufnr) and vim.api.nvim_buf_get_name(bufnr) == abs_path then
      return bufnr
    end
  end
end

-- Neovim 0.10 client methods are closures that already bind the client (and take `{ bufnr = }`);
-- 0.11+ take the client first and a plain bufnr.
local BOUND_METHODS = vim.fn.has("nvim-0.11") == 0

local function client_call(client, name, ...)
  if BOUND_METHODS then
    return client[name](...)
  end
  return client[name](client, ...)
end

local function client_is_alive(client)
  local ok, stopped = pcall(client_call, client, "is_stopped")
  return not (ok and stopped == true)
end

local function client_supports(client, method, bufnr)
  local ok, supported = pcall(client_call, client, "supports_method", method, BOUND_METHODS and { bufnr = bufnr } or bufnr)
  return ok and supported == true
end

local function path_in_dir(abs_path, dir)
  local norm_dir = cli.realpath_or_norm(dir)
  if not norm_dir then
    return false
  end
  return abs_path == norm_dir or vim.startswith(abs_path, norm_dir == "/" and "/" or norm_dir .. "/")
end

local function client_covers_path(client, abs_path)
  for _, folder in ipairs(client.workspace_folders or {}) do
    if path_in_dir(abs_path, vim.uri_to_fname(folder.uri)) then
      return true
    end
  end
  return path_in_dir(abs_path, (client.config or {}).root_dir) or path_in_dir(abs_path, client.root_dir)
end

local function client_matches_filetype(client, ft)
  local filetypes = (client.config or {}).filetypes
  return ft == "" or type(filetypes) ~= "table" or #filetypes == 0 or vim.tbl_contains(filetypes, ft)
end

--- Pick an attached (or workspace-matching) alive LSP client supporting call hierarchy.
function M.find_client(abs_path, mode)
  local call_method = mode == "incoming" and "callHierarchy/incomingCalls" or "callHierarchy/outgoingCalls"
  local bufnr = find_loaded_buffer(abs_path)

  local function supports_calls(client)
    return client_supports(client, "textDocument/prepareCallHierarchy", bufnr) and client_supports(client, call_method, bufnr)
  end

  if bufnr then
    for _, client in ipairs(vim.lsp.get_clients({ bufnr = bufnr })) do
      if client_is_alive(client) and supports_calls(client) then
        return client, bufnr
      end
    end
  end

  local ft = bufnr and vim.bo[bufnr].filetype or vim.filetype.match({ filename = abs_path }) or ""
  for _, client in ipairs(vim.lsp.get_clients()) do
    if
      client_is_alive(client)
      and client_covers_path(client, abs_path)
      and client_matches_filetype(client, ft)
      and supports_calls(client)
    then
      return client, bufnr
    end
  end
end

--- Read 1-based lines `start_line..end_line` from the loaded buffer, else from disk.
--- Returns nil when nothing could be read.
local function read_source_lines(abs_path, bufnr, start_line, end_line)
  if bufnr and bufnr ~= -1 and vim.api.nvim_buf_is_loaded(bufnr) then
    local lines = vim.api.nvim_buf_get_lines(bufnr, start_line - 1, end_line, false)
    if #lines > 0 then
      return lines
    end
  end
  local fd = uv.fs_open(abs_path, "r", 438)
  if not fd then
    return nil
  end
  local st = uv.fs_fstat(fd)
  local data = st and st.size <= MAX_SOURCE_BYTES and uv.fs_read(fd, st.size, 0)
  uv.fs_close(fd)
  if not data then
    return nil
  end
  local out = {}
  local idx = 0
  for line in (data .. "\n"):gmatch("(.-)\r?\n") do
    idx = idx + 1
    if idx >= start_line then
      out[#out + 1] = line
    end
    if idx >= end_line then
      break
    end
  end
  return #out > 0 and out or nil
end

--- Convert between a byte offset in `line` and an LSP character offset in `encoding` (UTF-16
--- by default; "utf-8" is bytes, "utf-32" code points, astral characters count twice in UTF-16).
--- Both offsets are 0-based; `to_bytes` converts `n` from LSP units to bytes, else from bytes.
local function convert_col(line, encoding, n, to_bytes)
  if encoding == "utf-8" then
    return n
  end
  local bytes, units = 0, 0
  for ch in line:gmatch("[^\128-\191][\128-\191]*") do
    if (to_bytes and units or bytes) >= n then
      break
    end
    bytes = bytes + #ch
    units = units + (#ch == 4 and encoding ~= "utf-32" and 2 or 1)
  end
  return to_bytes and bytes or units
end

local IDENT_BYTE = "[%w_$\128-\255]"

--- Find `name` as a whole word in `line`, scanning from byte index `start_idx` and then
--- (if nothing matched) from the start. Returns the 0-based byte column of the best-scoring
--- match (the first one on ties, so the declaration wins over later calls) and its score, or nil.
local function find_best_name_in_line(line, name, start_idx)
  local function scan(from)
    local best_col, best_score = nil, -math.huge
    local pos = from
    while true do
      local s, e = line:find(name, pos, true)
      if not s then
        break
      end
      if not line:sub(s - 1, s - 1):find(IDENT_BYTE) and not line:sub(e + 1, e + 1):find(IDENT_BYTE) then
        local score = 0
        local after = line:find("[^ \t]", e + 1)
        if after then
          if line:sub(after, after + 1) == "::" or line:find("^%b<>%s*::", after) then
            -- Qualifier segment (`Widget::Widget`, `ns::fn`, `Stack<T>::Stack`), not the declared name.
            score = -100
          elseif line:find("^[(<=:?]", after) or line:find("^%b[]%s*%(", after) then
            score = 100
          end
        end
        if score > best_score then
          best_col, best_score = s - 1, score
        end
      end
      pos = s + 1
    end
    return best_col, best_score
  end

  local col, score = scan(start_idx)
  if not col and start_idx > 1 then
    col, score = scan(1)
  end
  return col, score
end

--- Compute the 0-based LSP character offset for `node.name` on `node.line` (or a nearby
--- continuation header line for K&R C, C++ templates, Python decorators, or Rust attributes).
--- Scores word-boundary matches to prefer the declared symbol name over qualifiers (`Widget::Widget()`),
--- return types (`struct node *node()`), receivers (`func (run T) run()`), or keywords (`get get()`).
--- Returns `nil` when `node.name` is no longer present in the declaration header (e.g. unsaved line shifts).
function M.compute_lsp_position(abs_path, bufnr, node, offset_encoding)
  local name = node.name
  if name == "" or name == "<module>" then
    return nil
  end

  local line_1 = math.max(1, node.line)
  local lines = read_source_lines(abs_path, bufnr, line_1, math.min(math.max(line_1, node.end_line), line_1 + 4))
  if not lines then
    return nil
  end

  local chosen_line, chosen_text, chosen_col
  local chosen_score = -math.huge
  for i, text in ipairs(lines) do
    local start_idx = i == 1 and math.min(math.max(1, node.col), #text + 1) or 1
    local col, score = find_best_name_in_line(text, name, start_idx)
    if col and (i == 1 or score >= 100) then
      if score > chosen_score then
        chosen_line, chosen_text, chosen_col, chosen_score = line_1 + i - 1, text, col, score
      end
      if score >= 100 then
        break
      end
    end
    -- Stop scanning continuation header lines once a function body opens.
    if text:find("{", 1, true) then
      break
    end
  end
  if not chosen_col then
    return nil
  end

  return { line = chosen_line - 1, character = convert_col(chosen_text, offset_encoding, chosen_col) }
end

--- Strip a trailing parameter list (`Widget::Widget(int)` -> `Widget::Widget`), generic parameters
--- (`Box<T>.Put<U>` -> `Box.Put`) and C# indexer parameters (`this[int]` -> `this[]`), preserving
--- C++ `operator()` and `operator<`.
local function normalize_lsp_symbol_name(raw_name)
  local s = vim.trim(raw_name or ""):gsub("%f[%w_]this%b[]", "this[]")
  if not s:find("operator<", 1, true) then
    s = s:gsub("(" .. IDENT_BYTE .. ")%b<>", "%1")
  end
  local cut = not s:find("operator()", 1, true) and s:find("(", 1, true)
  return cut and cut > 1 and vim.trim(s:sub(1, cut - 1)) or s
end

local function symbol_leaf(name)
  return name:match(".*::([^:]+)$") or name:match(".*%.([^%.]+)$") or name
end

local function item_matches_node_name(item_name, node)
  local norm_item = normalize_lsp_symbol_name(item_name)
  if norm_item == "" then
    return false
  end
  -- Leaves compare by their last word: C# servers name `static Foo` `Foo` and `operator int` `explicit operator int`.
  local item_leaf = symbol_leaf(norm_item):match("%S*$")
  local node_name = normalize_lsp_symbol_name(node.name)
  local node_qname = normalize_lsp_symbol_name(node.qualified_name)
  local node_leaf = symbol_leaf(node_qname ~= "" and node_qname or node_name):match("%S*$")

  return norm_item == node_name
    or norm_item == node_qname
    or item_leaf == node_name
    or (node_leaf ~= "" and item_leaf == node_leaf)
end

local function pick_best_prepare_item(items, node)
  local node_start = math.max(1, node.line)
  local node_end = math.max(node_start, node.end_line)
  local best
  local best_score = -math.huge

  for _, item in ipairs(items) do
    if item.kind ~= 1 and item.kind ~= 2 and item_matches_node_name(item.name, node) then
      local item_line = (item.selectionRange or item.range).start.line + 1
      -- Reject prepared items outside `node`'s line span (e.g. Python @property getter
      -- resolving to its sibling @value.setter).
      if item_line >= node_start and item_line <= node_end then
        local score = 100 - math.abs(item_line - node_start)
        if score > best_score then
          best, best_score = item, score
        end
      end
    end
  end

  return best
end

local function external_qualifier(item, fname)
  -- `detail` may be JSON null (vim.NIL), which is truthy.
  if type(item.detail) == "string" and item.detail:match("^[%w_:%.]+$") then
    return item.detail
  end
  local stem = vim.fn.fnamemodify(fname, ":t:r")
  if stem == "mod" or stem == "index" or stem == "__init__" or stem == "lib" then
    local parent = vim.fn.fnamemodify(fname, ":h:t")
    if parent ~= "" then
      stem = parent
    end
  end
  return stem ~= "" and stem or nil
end

local function direct_owner_name(qualified_name)
  local prefix = qualified_name:match("^(.*)::[^:]+$") or qualified_name:match("^(.*)%.[^%.]+$")
  return prefix and prefix ~= "" and symbol_leaf(prefix) or nil
end

local function indent_width(line)
  local ws = line:match("^[ \t]*")
  return #ws + 3 * select(2, ws:gsub("\t", ""))
end

--- Estimate the closing 1-based line of a Python `class` body starting at `class_line`
--- when a server (such as Pyright) returns `range == selectionRange` for class items.
local function estimate_python_class_end(abs_path, bufnr, class_line)
  local lines = read_source_lines(abs_path, bufnr, class_line, class_line + 400)
  if not lines then
    return class_line
  end
  local base_indent = indent_width(lines[1])
  local in_header = not lines[1]:find(":", 1, true)
  local last_body_line = class_line
  for i = 2, #lines do
    local l = lines[i]
    local trimmed = vim.trim(l)
    -- Skip blank and comment lines.
    if trimmed:find("^[^#]") then
      if in_header then
        in_header = not trimmed:find(":", 1, true)
      elseif indent_width(l) <= base_indent then
        break
      end
      last_body_line = class_line + i - 1
    end
  end
  return last_body_line
end

--- Return the node already registered under `node.id`, or register `node` and return it.
--- `all_project_nodes` (the fallback root list) is left alone so LSP never adds roots.
local function get_or_add_node(index, node)
  local existing = index.nodes_by_id[node.id]
  if existing then
    return existing
  end
  node.is_entry_point = false
  index.nodes_by_id[node.id] = node
  return node
end

--- Tightest Tree-sitter node in `file_nodes` named `name` whose span contains `line`,
--- breaking ties by distance to (`line`, `col`).
local function find_enclosing_node(file_nodes, name, line, col)
  local best, best_span, best_line_dist, best_col_dist
  for _, cand in ipairs(file_nodes) do
    if cand.name ~= "<module>" and line >= cand.line and line <= cand.end_line and item_matches_node_name(name, cand) then
      local span = cand.end_line - cand.line
      local line_dist = math.abs(cand.line - line)
      local col_dist = math.abs(cand.col - col)
      if
        not best
        or span < best_span
        or (span == best_span and (line_dist < best_line_dist or (line_dist == best_line_dist and col_dist < best_col_dist)))
      then
        best, best_span, best_line_dist, best_col_dist = cand, span, line_dist, col_dist
      end
    end
  end
  return best
end

--- Constructor of the class `class_name` declared on lines `from_line..to_line`, nearest
--- to `item_line`. Requires the constructor's direct owner to match so nested classes are ignored.
local function find_constructor(file_nodes, class_name, from_line, to_line, item_line)
  local best
  local best_dist = math.huge
  for _, cand in ipairs(file_nodes) do
    if
      cand.kind == "method"
      and cand.line >= from_line
      and cand.line <= to_line
      and direct_owner_name(cand.qualified_name) == class_name
      and (cand.name == "constructor" or cand.name == "__init__" or cand.name == class_name)
    then
      local dist = math.abs(cand.line - item_line)
      if dist < best_dist then
        best, best_dist = cand, dist
      end
    end
  end
  return best
end

local function match_or_create_node(index, item, mode, to_col)
  local fname = vim.uri_to_fname(item.uri)
  local rel_path = cli.to_relative_path(index.root, fname)
  local target_abs = rel_path and index.root .. "/" .. rel_path
  if rel_path then
    -- Skip LSP targets in buffers with unsaved edits whose line numbers no longer match
    -- the on-disk Tree-sitter index.
    local target_buf = find_loaded_buffer(target_abs) or find_loaded_buffer(fname)
    if target_buf and vim.bo[target_buf].modified then
      return nil
    end
  end

  local sel = item.selectionRange or item.range
  local full_rng = item.range or sel
  local item_line = sel.start.line + 1
  local item_col = rel_path and to_col(target_abs, sel.start)
  local item_end = full_rng["end"].line + 1
  local raw_name = (item.name and item.name ~= "") and item.name or "anonymous"
  local norm_name = normalize_lsp_symbol_name(raw_name)
  local display_name = norm_name ~= "" and norm_name or raw_name
  local leaf_name = symbol_leaf(display_name)

  if rel_path then
    local file_nodes = index.nodes_by_file[rel_path] or {}

    -- Map LSP File (1), Module (2), tsserver's filename-labelled top-level item (`a.ts` at 1:1) or C#
    -- top-level statements to the file's `<module>` node instead of accidentally matching a function
    -- declared on line 1.
    if
      item.kind == 1
      or item.kind == 2
      or (item_line == 1 and item_col == 1 and raw_name == vim.fs.basename(rel_path))
      or raw_name:find("<top-level-statements-entry-point>", 1, true)
    then
      for _, cand in ipairs(file_nodes) do
        if cand.name == "<module>" then
          return cand
        end
      end
      return get_or_add_node(index, {
        id = rel_path .. "::<module>:1",
        name = "<module>",
        qualified_name = rel_path .. "::<module>",
        kind = "function",
        file = rel_path,
        line = 1,
        end_line = math.max(1, item_end),
        col = 1,
        signature = "<module " .. rel_path .. ">",
        external = false,
      })
    end

    local best = find_enclosing_node(file_nodes, raw_name, item_line, item_col)
    if best then
      return best
    end

    -- Map outgoing LSP Class (5) / Struct (23) call-hierarchy items (e.g. `new Svc()`, `Temp()`)
    -- to that class's own constructor so constructor calls don't appear twice. Never run for
    -- incoming calls (class-level decorators/static initializers are not inside the constructor).
    if mode == "outgoing" and (item.kind == 5 or item.kind == 23) then
      local full_start = full_rng.start.line + 1
      local body_end = item_end
      -- Only widen when the server sent `range == selectionRange` (Pyright's class item shape),
      -- and cap strictly at the end of that class's indentation block so we never jump to a
      -- later same-named class in the file.
      if body_end <= full_start and vim.deep_equal(item.range, item.selectionRange) then
        body_end = estimate_python_class_end(target_abs, find_loaded_buffer(target_abs), item_line)
      end
      local ctor = find_constructor(file_nodes, leaf_name, full_start, body_end, item_line)
      if ctor then
        return ctor
      end
    end

    -- C# servers also list the fields and auto-properties that a method reads or that call it to initialize
    -- themselves; only a method (6), constructor (9), function (12) or operator (25) counts here.
    if vim.endswith(rel_path, ".cs") and not vim.list_contains({ 6, 9, 12, 25 }, item.kind) then
      return nil
    end

    -- Synthesize a lightweight project node for LSP-discovered definitions missed by Tree-sitter.
    return get_or_add_node(index, {
      id = string.format("lsp::%s::%s:%d", rel_path, display_name, item_line),
      name = leaf_name,
      qualified_name = display_name,
      kind = (item.kind == 6 or item.kind == 9) and "method" or "function",
      file = rel_path,
      line = item_line,
      end_line = math.max(item_line, item_end),
      col = item_col,
      signature = display_name,
      external = false,
    })
  end

  -- Target lies outside `index.root` (stdlib / dependency): distinguish by URI and line so
  -- e.g. `String::new` and `Vec::new` never collapse into a single bare `new`.
  local qual = external_qualifier(item, fname)
  local qname = (qual and not display_name:find("::", 1, true) and not display_name:find(".", 1, true))
      and (qual .. "::" .. display_name)
    or display_name
  return get_or_add_node(index, {
    id = string.format("lsp_ext::%s::%s:%d", item.uri, display_name, item_line),
    name = leaf_name,
    qualified_name = qname,
    kind = "external",
    line = 0,
    end_line = 0,
    col = 0,
    signature = qname,
    external = true,
  })
end

--- Sort merged edges by (caller file, line, col, caller id) for incoming and
--- (line, col, callee qualified name, callee id) for outgoing.
local function sort_merged_edges(edges, mode, nodes_by_id)
  local keys = {}
  for _, e in ipairs(edges) do
    if mode == "incoming" then
      local caller = nodes_by_id[e.caller_id]
      keys[e] = { caller and caller.file or "", e.line, e.col, e.caller_id }
    else
      local callee = nodes_by_id[e.callee_id]
      keys[e] = { e.line, e.col, callee and callee.qualified_name or e.callee_id, e.callee_id }
    end
  end
  table.sort(edges, function(a, b)
    local ka, kb = keys[a], keys[b]
    for i = 1, 4 do
      if ka[i] ~= kb[i] then
        return ka[i] < kb[i]
      end
    end
    return false
  end)
end

--- Whether `line` belongs to `node` itself and not to a smaller node inside it.
local function owns_line(file_nodes, node, line)
  local function holds(n)
    return line >= n.line and line <= n.end_line
  end
  return holds(node)
    and not vim.iter(file_nodes):any(function(n)
      return holds(n) and n.end_line - n.line < node.end_line - node.line
    end)
end

--- Merge exact LSP edges over Tree-sitter edges for `(node, mode)`.
--- An LSP edge replaces a Tree-sitter edge to the same target, or a heuristic/external one at the
--- same call site (an LSP call range ends where the callee text, its arguments or its initializer end), so `log(dyn.process())` resolving `log` keeps `process`.
function M.merge_edges(index, source_node, mode, raw_calls, offset_encoding)
  if not raw_calls or #raw_calls == 0 then
    return nil
  end

  -- LSP positions are in `offset_encoding` units; graph columns are 1-based byte columns.
  local file_lines = {}
  local function line_text(abs_path, line)
    file_lines[abs_path] = file_lines[abs_path] or read_source_lines(abs_path, find_loaded_buffer(abs_path), 1, 1e9) or {}
    return file_lines[abs_path][line] or ""
  end
  local function to_col(abs_path, pos)
    local text = offset_encoding ~= "utf-8" and line_text(abs_path, pos.line + 1) or ""
    return (text:find("[\128-\255]") and convert_col(text, offset_encoding, pos.character, true) or pos.character) + 1
  end

  local lsp_edges = {}
  local seen_lsp_edge = {}
  local lsp_targets = {}
  local covered_calls = {}
  local item_key = mode == "incoming" and "from" or "to"

  -- A malformed item (missing uri/range, wrong types) throws before it adds any edge and is skipped.
  local function add_call(call)
    local target_node = match_or_create_node(index, call[item_key], mode, to_col)
    if target_node then
      local caller, callee = source_node, target_node
      if mode == "incoming" then
        caller, callee = target_node, source_node
      end
      local call_file = caller.file or ""

      local function add_edge(line, col)
        local key = table.concat({ caller.id, callee.id, call_file, line, col }, "\0")
        if not seen_lsp_edge[key] then
          seen_lsp_edge[key] = true
          lsp_edges[#lsp_edges + 1] = {
            caller_id = caller.id,
            callee_id = callee.id,
            file = call_file,
            line = line,
            col = col,
            confidence = "exact",
            source = "lsp",
          }
        end
      end

      local ranges = type(call.fromRanges) == "table" and call.fromRanges or {}
      -- clangd answers for every function of the same name (e.g. two `main`s); the
      -- calls of the others arrive without a call site. Drop those, keep the rest.
      if mode == "outgoing" and #ranges == 0 then
        return
      end
      if #ranges > 0 and mode == "outgoing" and vim.endswith(call_file, ".cs") then
        -- C# servers list the calls of a local function under its method, and Roslyn also the other way round.
        ranges = vim.tbl_filter(function(rng)
          return owns_line(index.nodes_by_file[call_file] or {}, caller, rng.start.line + 1)
        end, ranges)
        if #ranges == 0 then
          return
        end
      end
      local sites = {}
      for _, rng in ipairs(ranges) do
        local abs_file = index.root .. "/" .. call_file
        sites[#sites + 1] = {
          rng.start.line + 1,
          to_col(abs_file, rng.start),
          rng["end"].line + 1,
          to_col(abs_file, rng["end"]),
        }
      end
      if #sites == 0 then
        sites[1] = { (mode == "incoming" and target_node or source_node).line, 1 }
      end

      lsp_targets[target_node.id] = true
      for _, site in ipairs(sites) do
        add_edge(site[1], site[2])
        if site[3] then
          covered_calls[call_file] = covered_calls[call_file] or {}
          table.insert(covered_calls[call_file], site)
        end
      end
    end
  end
  for _, call in ipairs(raw_calls) do
    pcall(add_call, call)
  end

  if #lsp_edges == 0 then
    return nil
  end

  -- Tree-sitter edges that the LSP edges don't supersede are appended to them.
  for _, ts_edge in ipairs(index[mode][source_node.id] or {}) do
    local target_id = mode == "incoming" and ts_edge.caller_id or ts_edge.callee_id
    local target_node = index.nodes_by_id[target_id]
    -- Covered when an LSP range ends where the callee text (path segments, generics) at the edge ends,
    -- or its arguments or initializer: Roslyn sends the whole call `a.F(x)` or `new A { B = x }`.
    local replaced = lsp_targets[target_id]
    local guess = ts_edge.confidence == "heuristic" or (target_node and target_node.external)
    for _, site in ipairs(not replaced and guess and covered_calls[ts_edge.file] or {}) do
      if site[1] <= ts_edge.line and ts_edge.line <= site[3] then
        local path = index.root .. "/" .. ts_edge.file
        local last = line_text(path, site[3]):sub(1, site[4] - 1)
        local lines = vim.list_slice(file_lines[path], ts_edge.line, site[3] - 1)
        local text = table.concat(vim.list_extend(lines, { last }), "\n")
        local e = ts_edge.col
        repeat
          replaced = replaced or e == #text + 1 and e > ts_edge.col
          e = text:match("^[%w_$~#\128-\255]+()", e) or text:match("^::()", e) or text:match("^%b<>()", e) or text:match("^%s*%b()()", e) or text:match("^%s*%b{}()", e)
        until not e
      end
    end
    if not replaced then
      lsp_edges[#lsp_edges + 1] = ts_edge
    end
  end

  sort_merged_edges(lsp_edges, mode, index.nodes_by_id)
  return lsp_edges
end

--- Resolve the client, buffer and LSP position for `node`, or return nil when LSP
--- enrichment does not apply (no client, unsaved edits, name no longer on its line).
local function locate_node(index, node, mode)
  if
    node.external
    or node.name == "<module>"
    or not node.file
    or node.file == ""
    or (mode ~= "outgoing" and mode ~= "incoming")
  then
    return nil
  end
  local abs_path = index.root .. "/" .. node.file
  local client, bufnr = M.find_client(abs_path, mode)
  -- A modified buffer's line numbers no longer match the on-disk Tree-sitter index.
  if not client or (bufnr and vim.bo[bufnr].modified) then
    return nil
  end
  local pos = M.compute_lsp_position(abs_path, bufnr, node, client.offset_encoding)
  if pos then
    return client, bufnr, pos, abs_path
  end
end

--- Asynchronously query an attached LSP client for `node`'s outgoing or incoming call hierarchy.
--- Always invokes `callback(edges_or_nil)` at most once on the main Neovim loop.
--- Returns a cancellable handle `{ cancel = function() ... end }` or `nil` if no LSP client is available.
function M.enrich_node(index, node, mode, callback)
  local client, bufnr, pos, abs_path = locate_node(index, node, mode)
  if not pos then
    vim.schedule(function()
      callback(nil)
    end)
    return nil
  end

  local finished = false
  local active_req_id = nil
  local timer = uv.new_timer()

  local function close(cancel_active)
    finished = true
    timer:stop()
    timer:close()
    if cancel_active and active_req_id then
      pcall(client_call, client, "cancel_request", active_req_id)
    end
    active_req_id = nil
  end

  local function finish(result)
    if not finished then
      close()
      vim.schedule(function()
        callback(result)
      end)
    end
  end

  timer:start(config.get().lsp_timeout_ms or 800, 0, function()
    local req_id = active_req_id
    if req_id then
      vim.schedule(function()
        pcall(client_call, client, "cancel_request", req_id)
      end)
    end
    finish(nil)
  end)

  -- Send one request; `on_result` runs unless the enrichment already finished. Returns false
  -- (after finishing with nil) when the request could not be sent.
  local function send(method, params, on_result)
    local done = false
    local ok, sent, req_id = pcall(client_call, client, "request", method, params, function(err, result)
      done = true
      active_req_id = nil
      if not finished then
        on_result(err, result)
      end
    end, bufnr)
    if not ok or not sent then
      finish(nil)
      return false
    end
    if not finished and not done then
      active_req_id = req_id
    end
    return true
  end

  local sent = send("textDocument/prepareCallHierarchy", {
    textDocument = { uri = vim.uri_from_fname(abs_path) },
    position = pos,
  }, function(err, items)
    local chosen = not err and items and #items > 0 and pick_best_prepare_item(items, node)
    if not chosen then
      return finish(nil)
    end
    local call_method = mode == "incoming" and "callHierarchy/incomingCalls" or "callHierarchy/outgoingCalls"
    send(call_method, { item = chosen }, function(call_err, raw_calls)
      if call_err then
        return finish(nil)
      end
      local ok, merged = pcall(M.merge_edges, index, node, mode, raw_calls, client.offset_encoding)
      finish(ok and merged or nil)
    end)
  end)
  if not sent then
    return nil
  end

  return {
    cancel = function()
      if not finished then
        close(true)
      end
    end,
  }
end

return M
