local cli = require("viz.cli")
local config = require("viz.config")

local M = {}

local uv = vim.uv or vim.loop

local function find_loaded_buffer_exact(abs_path)
  for _, bufnr in ipairs(vim.api.nvim_list_bufs()) do
    if vim.api.nvim_buf_is_loaded(bufnr) and vim.api.nvim_buf_get_name(bufnr) == abs_path then
      return bufnr
    end
  end
  return -1
end

local function client_is_alive(client)
  if type(client) ~= "table" then
    return false
  end
  if type(client.is_stopped) == "function" then
    local ok, stopped = pcall(client.is_stopped, client)
    if ok and stopped == true then
      return false
    end
  end
  return true
end

local function client_supports(client, method, bufnr)
  if type(client) ~= "table" or type(client.supports_method) ~= "function" then
    return false
  end
  local ok, supported = pcall(client.supports_method, client, method, bufnr)
  return ok and supported == true
end

local function path_in_dir(abs_path, dir)
  if type(dir) ~= "string" or dir == "" then
    return false
  end
  local norm_dir = cli.realpath_or_norm(dir) or dir
  if norm_dir == "/" then
    return abs_path:sub(1, 1) == "/"
  end
  return abs_path == norm_dir or abs_path:sub(1, #norm_dir + 1) == (norm_dir .. "/")
end

local function client_covers_path(client, abs_path)
  if type(client.workspace_folders) == "table" then
    for _, folder in ipairs(client.workspace_folders) do
      if type(folder) == "table" then
        local dir = nil
        -- Prefer canonical `uri` over `name`, since `name` is often a display label.
        if type(folder.uri) == "string" and folder.uri ~= "" then
          local ok, fname = pcall(vim.uri_to_fname, folder.uri)
          if ok and type(fname) == "string" and fname ~= "" then
            dir = fname
          end
        end
        if not dir and type(folder.name) == "string" and folder.name ~= "" then
          dir = folder.name
        end
        if path_in_dir(abs_path, dir) then
          return true
        end
      end
    end
  end
  if type(client.config) == "table" and path_in_dir(abs_path, client.config.root_dir) then
    return true
  end
  if path_in_dir(abs_path, client.root_dir) then
    return true
  end
  return false
end

local function client_matches_filetype(client, ft)
  if type(ft) ~= "string" or ft == "" then
    return true
  end
  local filetypes = type(client.config) == "table" and client.config.filetypes or nil
  if type(filetypes) ~= "table" or #filetypes == 0 then
    return true
  end
  for _, allowed in ipairs(filetypes) do
    if allowed == ft then
      return true
    end
  end
  return false
end

--- Pick an attached (or workspace-matching) alive LSP client supporting call hierarchy.
function M.find_client(abs_path, mode)
  local call_method = mode == "incoming" and "callHierarchy/incomingCalls" or "callHierarchy/outgoingCalls"
  local bufnr = find_loaded_buffer_exact(abs_path)

  if bufnr ~= -1 then
    local attached = vim.lsp.get_clients({ bufnr = bufnr })
    for _, client in ipairs(attached) do
      if
        client_is_alive(client)
        and client_supports(client, "textDocument/prepareCallHierarchy", bufnr)
        and client_supports(client, call_method, bufnr)
      then
        return client, bufnr
      end
    end
  end

  local ft = (bufnr ~= -1 and vim.bo[bufnr].filetype) or vim.filetype.match({ filename = abs_path }) or ""
  local all_clients = vim.lsp.get_clients()
  for _, client in ipairs(all_clients) do
    local target_buf = bufnr ~= -1 and bufnr or nil
    if
      client_is_alive(client)
      and client_covers_path(client, abs_path)
      and client_matches_filetype(client, ft)
      and client_supports(client, "textDocument/prepareCallHierarchy", target_buf)
      and client_supports(client, call_method, target_buf)
    then
      return client, target_buf
    end
  end

  return nil, nil
end

local function read_source_lines(abs_path, bufnr, start_line, end_line)
  if type(bufnr) == "number" and bufnr ~= -1 and vim.api.nvim_buf_is_loaded(bufnr) then
    local lines = vim.api.nvim_buf_get_lines(bufnr, start_line - 1, end_line, false)
    if lines and #lines > 0 then
      return lines
    end
  end
  local fd = uv.fs_open(abs_path, "r", 438)
  if not fd then
    return nil
  end
  local st = uv.fs_fstat(fd)
  if not st or st.size > 2 * 1024 * 1024 then
    pcall(uv.fs_close, fd)
    return nil
  end
  local data = uv.fs_read(fd, st.size, 0)
  pcall(uv.fs_close, fd)
  if not data then
    return nil
  end
  local out = {}
  local idx = 1
  for line in (data .. "\n"):gmatch("(.-)\r?\n") do
    if idx >= start_line and idx <= end_line then
      out[#out + 1] = line
    end
    if idx >= end_line then
      break
    end
    idx = idx + 1
  end
  return #out > 0 and out or nil
end

local function is_ident_byte(b)
  if not b then
    return false
  end
  return (b >= 48 and b <= 57)
    or (b >= 65 and b <= 90)
    or (b >= 97 and b <= 122)
    or b == 95
    or b == 36
    or b >= 128
end

local function next_non_ws_index(s, idx)
  while idx <= #s do
    local b = s:byte(idx)
    if b ~= 32 and b ~= 9 then
      return idx
    end
    idx = idx + 1
  end
  return nil
end

local function find_best_name_in_line(line_text, name, start_idx)
  local best_byte_col = nil
  local best_score = -math.huge

  local function scan(from)
    local pos = from
    while pos <= #line_text do
      local s, e = line_text:find(name, pos, true)
      if not s then
        break
      end
      local prev_ok = s == 1 or not is_ident_byte(line_text:byte(s - 1))
      local next_ok = e == #line_text or not is_ident_byte(line_text:byte(e + 1))
      if prev_ok and next_ok then
        local score = 0
        local after_idx = next_non_ws_index(line_text, e + 1)
        if after_idx then
          local two = line_text:sub(after_idx, after_idx + 1)
          local one = line_text:sub(after_idx, after_idx)
          if two == "::" then
            -- Qualifier segment (`Widget::Widget`, `ns::fn`), not the declared name.
            score = score - 100
          elseif one == "(" or one == "<" or one == "=" or one == ":" then
            score = score + 100
          end
        end
        if s >= 3 and line_text:sub(s - 2, s - 1) == "::" then
          score = score + 25
        elseif s >= 2 and line_text:sub(s - 1, s - 1) == "." then
          score = score + 20
        end
        if score > best_score then
          best_score = score
          best_byte_col = s - 1
        end
      end
      pos = s + 1
    end
  end

  scan(start_idx)
  if best_byte_col == nil and start_idx > 1 then
    scan(1)
  end
  return best_byte_col, best_score
end

--- Compute the 0-based LSP character offset for `node.name` on `node.line` (or a nearby
--- continuation header line for K&R C, C++ templates, Python decorators, or Rust attributes).
--- Scores word-boundary matches to prefer the declared symbol name over qualifiers (`Widget::Widget()`),
--- return types (`struct node *node()`), receivers (`func (run T) run()`), or keywords (`get get()`).
--- Returns `nil` when `node.name` is no longer present in the declaration header (e.g. unsaved line shifts).
function M.compute_lsp_position(abs_path, bufnr, node, offset_encoding)
  local name = node.name
  if type(name) ~= "string" or name == "" or name == "<module>" then
    return nil
  end

  local line_1 = math.max(1, node.line or 1)
  local max_line = math.min(math.max(line_1, node.end_line or line_1), line_1 + 4)
  local lines = read_source_lines(abs_path, bufnr, line_1, max_line)
  if not lines then
    return nil
  end

  local chosen_line = nil
  local chosen_text = nil
  local chosen_col = nil
  local chosen_score = -math.huge

  for offset = 0, #lines - 1 do
    local ltext = lines[offset + 1]
    local start_idx = offset == 0 and math.min(math.max(1, node.col or 1), #ltext + 1) or 1
    local col, score = find_best_name_in_line(ltext, name, start_idx)
    if col ~= nil and (offset == 0 or score >= 100) then
      if score > chosen_score then
        chosen_line = line_1 + offset
        chosen_text = ltext
        chosen_col = col
        chosen_score = score
      end
      if score >= 100 then
        break
      end
    end
    -- Stop scanning continuation header lines once a function body opens.
    if ltext:find("{", 1, true) then
      break
    end
  end

  if chosen_col == nil then
    return nil
  end

  local byte_col = math.min(chosen_col, #chosen_text)
  local enc = offset_encoding or "utf-16"
  local ok_utf, char_idx = pcall(vim.str_utfindex, chosen_text, enc, byte_col)
  if ok_utf and type(char_idx) == "number" then
    return { line = chosen_line - 1, character = char_idx }
  end
  return { line = chosen_line - 1, character = byte_col }
end

local function normalize_lsp_symbol_name(raw_name)
  if type(raw_name) ~= "string" then
    return ""
  end
  local s = vim.trim(raw_name)
  -- Strip trailing parameter list (`Widget::Widget(int)` -> `Widget::Widget`),
  -- preserving C++ `operator()`.
  if not s:find("operator%(%)", 1, false) then
    local paren = s:find("(", 1, true)
    if paren and paren > 1 then
      s = vim.trim(s:sub(1, paren - 1))
    end
  end
  -- Strip trailing generic parameters (`foo<T>` -> `foo`), preserving `operator<`.
  if not s:find("operator<", 1, true) then
    local angle = s:find("<", 1, true)
    if angle and angle > 1 then
      s = vim.trim(s:sub(1, angle - 1))
    end
  end
  return s
end

local function symbol_leaf(name)
  if type(name) ~= "string" or name == "" then
    return ""
  end
  local leaf = name:match(".*::([^:]+)$") or name:match(".*%.([^%.]+)$") or name
  return leaf
end

local function item_matches_node_name(item_name, node)
  local norm_item = normalize_lsp_symbol_name(item_name)
  if norm_item == "" then
    return false
  end
  local item_leaf = symbol_leaf(norm_item)
  local node_name = normalize_lsp_symbol_name(node.name or "")
  local node_qname = normalize_lsp_symbol_name(node.qualified_name or "")
  local node_leaf = symbol_leaf(node_qname ~= "" and node_qname or node_name)

  return norm_item == node_name
    or norm_item == node_qname
    or item_leaf == node_name
    or (node_leaf ~= "" and item_leaf == node_leaf)
end

local function pick_best_prepare_item(items, node)
  if type(items) ~= "table" or #items == 0 then
    return nil
  end

  local node_start = math.max(1, node.line or 1)
  local node_end = math.max(node_start, node.end_line or node_start)
  local best = nil
  local best_score = -math.huge

  for _, item in ipairs(items) do
    if type(item) == "table" and item.kind ~= 1 and item.kind ~= 2 then
      if item_matches_node_name(item.name, node) then
        local rng = type(item.selectionRange) == "table" and item.selectionRange
          or (type(item.range) == "table" and item.range)
          or nil
        if rng and type(rng.start) == "table" and type(rng.start.line) == "number" then
          local item_line = rng.start.line + 1
          -- Reject prepared items outside `node`'s line span (e.g. Python @property getter
          -- resolving to its sibling @value.setter).
          if item_line >= node_start and item_line <= node_end then
            local score = 100 - math.abs(item_line - node_start)
            if score > best_score then
              best = item
              best_score = score
            end
          end
        end
      end
    end
  end

  return best
end

local function lsp_symbol_kind_name(kind)
  -- LSP SymbolKind: 6=Method, 9=Constructor, 12=Function
  if kind == 6 or kind == 9 then
    return "method"
  end
  return "function"
end

local function external_qualifier(item, fname)
  if type(item.detail) == "string" and item.detail ~= "" and item.detail:match("^[%w_:%.]+$") then
    return item.detail
  end
  if type(fname) == "string" and fname ~= "" then
    local stem = vim.fn.fnamemodify(fname, ":t:r")
    if stem == "mod" or stem == "index" or stem == "__init__" or stem == "lib" then
      local parent = vim.fn.fnamemodify(fname, ":h:t")
      if parent ~= "" then
        stem = parent
      end
    end
    if stem ~= "" then
      return stem
    end
  end
  return nil
end

local function direct_owner_name(qualified_name)
  if type(qualified_name) ~= "string" or qualified_name == "" then
    return nil
  end
  local prefix = qualified_name:match("^(.*)::[^:]+$") or qualified_name:match("^(.*)%.[^%.]+$")
  if not prefix or prefix == "" then
    return nil
  end
  return symbol_leaf(prefix)
end

local function ranges_equal(a, b)
  if type(a) ~= "table" or type(b) ~= "table" then
    return false
  end
  if type(a.start) ~= "table" or type(b.start) ~= "table" or type(a["end"]) ~= "table" or type(b["end"]) ~= "table" then
    return false
  end
  return a.start.line == b.start.line
    and a.start.character == b.start.character
    and a["end"].line == b["end"].line
    and a["end"].character == b["end"].character
end

local function indent_width(line)
  local ws = line:match("^[ \t]*") or ""
  local width = 0
  for i = 1, #ws do
    width = width + (ws:byte(i) == 9 and 4 or 1)
  end
  return width
end

--- Estimate the closing 1-based line of a Python `class` body starting at `class_line`
--- when a server (such as Pyright) returns `range == selectionRange` for class items.
local function estimate_python_class_end(abs_path, bufnr, class_line)
  local max_scan = class_line + 400
  local lines = read_source_lines(abs_path, bufnr, class_line, max_scan)
  if not lines or #lines == 0 then
    return class_line
  end
  local base_indent = indent_width(lines[1])
  local saw_header_colon = lines[1]:find(":", 1, true) ~= nil
  local last_body_line = class_line
  for i = 2, #lines do
    local l = lines[i]
    local trimmed = vim.trim(l)
    if trimmed ~= "" and trimmed:sub(1, 1) ~= "#" then
      if not saw_header_colon then
        if trimmed:find(":", 1, true) then
          saw_header_colon = true
        end
        last_body_line = class_line + i - 1
      else
        if indent_width(l) <= base_indent then
          break
        end
        last_body_line = class_line + i - 1
      end
    end
  end
  return last_body_line
end

local function match_or_create_node(index, item, mode)
  if type(item) ~= "table" or type(item.uri) ~= "string" then
    return nil
  end
  local ok_fname, fname = pcall(vim.uri_to_fname, item.uri)
  if not ok_fname or type(fname) ~= "string" or fname == "" then
    return nil
  end

  local rel_path = cli.to_relative_path(index.root, fname)
  if rel_path then
    local target_abs = index.root .. "/" .. rel_path
    local target_buf = find_loaded_buffer_exact(target_abs)
    if target_buf == -1 and target_abs ~= fname then
      target_buf = find_loaded_buffer_exact(fname)
    end
    -- Skip LSP targets in buffers with unsaved edits whose line numbers no longer match
    -- the on-disk Tree-sitter index.
    if target_buf ~= -1 and vim.bo[target_buf].modified then
      return nil
    end
  end

  local sel = type(item.selectionRange) == "table" and item.selectionRange
    or (type(item.range) == "table" and item.range)
    or {}
  local full_rng = type(item.range) == "table" and item.range or sel
  local item_line = (type(sel.start) == "table" and type(sel.start.line) == "number" and (sel.start.line + 1)) or 1
  local item_col = (type(sel.start) == "table" and type(sel.start.character) == "number" and (sel.start.character + 1))
    or 1
  local item_end = (
    type(full_rng["end"]) == "table"
    and type(full_rng["end"].line) == "number"
    and (full_rng["end"].line + 1)
  ) or item_line
  local raw_name = (type(item.name) == "string" and item.name ~= "") and item.name or "anonymous"
  local norm_name = normalize_lsp_symbol_name(raw_name)
  local leaf_name = symbol_leaf(norm_name ~= "" and norm_name or raw_name)

  if rel_path then
    local file_nodes = index.nodes_by_file[rel_path]

    -- Map LSP File (1), Module (2), or tsserver's filename-labelled top-level item (`a.ts` at 1:1)
    -- to the file's `<module>` node instead of accidentally matching a function declared on line 1.
    local is_module_item = item.kind == 1
      or item.kind == 2
      or (item_line == 1 and item_col == 1 and raw_name == vim.fn.fnamemodify(rel_path, ":t"))
    if is_module_item then
      if file_nodes then
        for _, cand in ipairs(file_nodes) do
          if cand.name == "<module>" then
            return cand
          end
        end
      end
      local mod_id = rel_path .. "::<module>:1"
      if index.nodes_by_id[mod_id] then
        return index.nodes_by_id[mod_id]
      end
      local mod_node = {
        id = mod_id,
        name = "<module>",
        qualified_name = rel_path .. "::<module>",
        kind = "function",
        file = rel_path,
        line = 1,
        end_line = math.max(1, item_end),
        col = 1,
        signature = "<module " .. rel_path .. ">",
        is_entry_point = false,
        external = false,
      }
      index.nodes_by_id[mod_id] = mod_node
      index.all_project_nodes[#index.all_project_nodes + 1] = mod_node
      return mod_node
    end

    if file_nodes then
      local best = nil
      local best_span = math.huge
      local best_line_dist = math.huge
      local best_col_dist = math.huge
      for _, cand in ipairs(file_nodes) do
        if cand.name ~= "<module>" and item_matches_node_name(raw_name, cand) then
          local cand_end = math.max(cand.end_line or cand.line, cand.line)
          local in_span = item_line >= cand.line and item_line <= cand_end
          if in_span then
            local span = cand_end - cand.line
            local line_dist = math.abs((cand.line or 0) - item_line)
            local col_dist = math.abs((cand.col or 0) - item_col)
            if
              best == nil
              or span < best_span
              or (span == best_span and line_dist < best_line_dist)
              or (span == best_span and line_dist == best_line_dist and col_dist < best_col_dist)
            then
              best = cand
              best_span = span
              best_line_dist = line_dist
              best_col_dist = col_dist
            end
          end
        end
      end
      if best then
        return best
      end

      -- Map outgoing LSP Class (5) / Struct (23) call-hierarchy items (e.g. `new Svc()`, `Temp()`)
      -- to that class's own constructor so constructor calls don't appear twice. Never run for
      -- incoming calls (class-level decorators/static initializers are not inside the constructor),
      -- and require the constructor's direct owner to match `leaf_name` so nested classes are ignored.
      if mode == "outgoing" and (item.kind == 5 or item.kind == 23) then
        local full_start = (
          type(full_rng.start) == "table"
          and type(full_rng.start.line) == "number"
          and (full_rng.start.line + 1)
        ) or item_line
        local body_end = item_end
        -- Only widen when the server sent `range == selectionRange` (Pyright's class item shape),
        -- and cap strictly at the end of that class's indentation block so we never jump to a
        -- later same-named class in the file.
        if body_end <= full_start and ranges_equal(item.range, item.selectionRange) then
          local target_abs = index.root .. "/" .. rel_path
          local target_buf = find_loaded_buffer_exact(target_abs)
          body_end = estimate_python_class_end(target_abs, target_buf, item_line)
        end
        local ctor_best = nil
        local ctor_dist = math.huge
        for _, cand in ipairs(file_nodes) do
          if
            cand.kind == "method"
            and cand.line >= full_start
            and cand.line <= body_end
            and direct_owner_name(cand.qualified_name) == leaf_name
            and (
              cand.name == "constructor"
              or cand.name == "__init__"
              or cand.name == leaf_name
            )
          then
            local dist = math.abs(cand.line - item_line)
            if dist < ctor_dist then
              ctor_best = cand
              ctor_dist = dist
            end
          end
        end
        if ctor_best then
          return ctor_best
        end
      end
    end

    -- Synthesize a lightweight project node for LSP-discovered definitions missed by Tree-sitter.
    local display_name = norm_name ~= "" and norm_name or raw_name
    local synth_id = string.format("lsp::%s::%s:%d", rel_path, display_name, item_line)
    if index.nodes_by_id[synth_id] then
      return index.nodes_by_id[synth_id]
    end
    local node = {
      id = synth_id,
      name = leaf_name ~= "" and leaf_name or display_name,
      qualified_name = display_name,
      kind = lsp_symbol_kind_name(item.kind),
      file = rel_path,
      line = item_line,
      end_line = math.max(item_line, item_end),
      col = item_col,
      signature = display_name,
      is_entry_point = false,
      external = false,
    }
    index.nodes_by_id[synth_id] = node
    index.all_project_nodes[#index.all_project_nodes + 1] = node
    return node
  end

  -- Target lies outside `index.root` (stdlib / dependency): distinguish by URI and line so
  -- e.g. `String::new` and `Vec::new` never collapse into a single bare `new`.
  local display_name = norm_name ~= "" and norm_name or raw_name
  local qual = external_qualifier(item, fname)
  local qname = (qual and not display_name:find("::", 1, true) and not display_name:find(".", 1, true))
      and (qual .. "::" .. display_name)
    or display_name
  local synth_ext_id = string.format("lsp_ext::%s::%s:%d", item.uri, display_name, item_line)
  if index.nodes_by_id[synth_ext_id] then
    return index.nodes_by_id[synth_ext_id]
  end
  local ext_node = {
    id = synth_ext_id,
    name = leaf_name ~= "" and leaf_name or display_name,
    qualified_name = qname,
    kind = "external",
    file = nil,
    line = 0,
    end_line = 0,
    col = 0,
    signature = qname,
    is_entry_point = false,
    external = true,
  }
  index.nodes_by_id[synth_ext_id] = ext_node
  return ext_node
end

local function sort_merged_edges(edges, mode, nodes_by_id)
  if mode == "incoming" then
    table.sort(edges, function(a, b)
      local na = nodes_by_id[a.caller_id]
      local nb = nodes_by_id[b.caller_id]
      local fa = (na and na.file) or ""
      local fb = (nb and nb.file) or ""
      if fa ~= fb then
        return fa < fb
      end
      if a.line ~= b.line then
        return (a.line or 0) < (b.line or 0)
      end
      if a.col ~= b.col then
        return (a.col or 0) < (b.col or 0)
      end
      return a.caller_id < b.caller_id
    end)
  else
    table.sort(edges, function(a, b)
      if a.line ~= b.line then
        return (a.line or 0) < (b.line or 0)
      end
      if a.col ~= b.col then
        return (a.col or 0) < (b.col or 0)
      end
      local na = nodes_by_id[a.callee_id]
      local nb = nodes_by_id[b.callee_id]
      local qa = (na and na.qualified_name) or a.callee_id
      local qb = (nb and nb.qualified_name) or b.callee_id
      if qa ~= qb then
        return qa < qb
      end
      return a.callee_id < b.callee_id
    end)
  end
end

--- Merge exact LSP edges over Tree-sitter edges for `(node, mode)`.
--- Replaces heuristic/duplicate/external Tree-sitter edges only for matching targets or
--- matching call-site columns (so `log(dyn.process())` resolving `log` never drops `process`).
function M.merge_edges(index, source_node, mode, raw_calls)
  if type(raw_calls) ~= "table" or #raw_calls == 0 then
    return nil
  end

  local lsp_edges = {}
  local seen_lsp_edge = {}
  local lsp_targets = {}
  local covered_calls = {}

  for _, call in ipairs(raw_calls) do
    if type(call) == "table" then
      local item
      if mode == "incoming" then
        item = call.from
      else
        item = call.to
      end
      local target_node = match_or_create_node(index, item, mode)
      if target_node then
        local caller_id = mode == "incoming" and target_node.id or source_node.id
        local callee_id = mode == "incoming" and source_node.id or target_node.id
        local call_file = mode == "incoming" and (target_node.file or "") or (source_node.file or "")
        local ranges = type(call.fromRanges) == "table" and call.fromRanges or {}

        local added_any = false
        for _, rng in ipairs(ranges) do
          if
            type(rng) == "table"
            and type(rng.start) == "table"
            and type(rng.start.line) == "number"
            and type(rng.start.character) == "number"
          then
            local line = rng.start.line + 1
            local col = rng.start.character + 1
            local edge_key = caller_id .. "\0" .. callee_id .. "\0" .. call_file .. ":" .. tostring(line) .. ":" .. tostring(col)
            if not seen_lsp_edge[edge_key] then
              seen_lsp_edge[edge_key] = true
              lsp_edges[#lsp_edges + 1] = {
                caller_id = caller_id,
                callee_id = callee_id,
                file = call_file,
                line = line,
                col = col,
                confidence = "exact",
                source = "lsp",
              }
            end
            lsp_targets[target_node.id] = true
            local site_key = call_file .. ":" .. tostring(line)
            local list = covered_calls[site_key]
            if not list then
              list = {}
              covered_calls[site_key] = list
            end
            list[#list + 1] = { col = col, name = target_node.name }
            added_any = true
          end
        end

        if not added_any then
          local line = mode == "incoming" and (target_node.line or 0) or (source_node.line or 0)
          local edge_key = caller_id .. "\0" .. callee_id .. "\0" .. call_file .. ":" .. tostring(line) .. ":1"
          if not seen_lsp_edge[edge_key] then
            seen_lsp_edge[edge_key] = true
            lsp_edges[#lsp_edges + 1] = {
              caller_id = caller_id,
              callee_id = callee_id,
              file = call_file,
              line = line,
              col = 1,
              confidence = "exact",
              source = "lsp",
            }
          end
          lsp_targets[target_node.id] = true
        end
      end
    end
  end

  if #lsp_edges == 0 then
    return nil
  end

  local merged = {}
  for _, e in ipairs(lsp_edges) do
    merged[#merged + 1] = e
  end

  local dir_map = index[mode]
  local ts_edges = (dir_map and dir_map[source_node.id]) or {}
  for _, ts_edge in ipairs(ts_edges) do
    local target_id = mode == "incoming" and ts_edge.caller_id or ts_edge.callee_id
    local site_key = (ts_edge.file or "") .. ":" .. tostring(ts_edge.line or 0)
    local target_node = index.nodes_by_id[target_id]
    local skip = false
    if lsp_targets[target_id] then
      skip = true
    elseif covered_calls[site_key] then
      if ts_edge.confidence == "heuristic" or (target_node and target_node.external) then
        local ts_col = ts_edge.col or 0
        local ts_name = target_node and target_node.name or ""
        for _, cov in ipairs(covered_calls[site_key]) do
          if (ts_col > 0 and math.abs(ts_col - cov.col) <= 2) or (ts_name ~= "" and ts_name == cov.name) then
            skip = true
            break
          end
        end
      end
    end
    if not skip then
      merged[#merged + 1] = ts_edge
    end
  end

  sort_merged_edges(merged, mode, index.nodes_by_id)
  return merged
end

--- Asynchronously query an attached LSP client for `node`'s outgoing or incoming call hierarchy.
--- Always invokes `callback(edges_or_nil)` at most once on the main Neovim loop.
--- Returns a cancellable handle `{ cancel = function() ... end }` or `nil` if no LSP client is available.
function M.enrich_node(index, node, mode, callback)
  if
    type(index) ~= "table"
    or type(node) ~= "table"
    or node.external
    or node.name == "<module>"
    or type(node.file) ~= "string"
    or node.file == ""
    or (mode ~= "outgoing" and mode ~= "incoming")
  then
    vim.schedule(function()
      callback(nil)
    end)
    return nil
  end

  local abs_path = index.root .. "/" .. node.file
  local client, bufnr = M.find_client(abs_path, mode)
  if not client then
    vim.schedule(function()
      callback(nil)
    end)
    return nil
  end

  -- Skip LSP enrichment when the loaded buffer has unsaved edits, because the buffer's
  -- line numbers no longer match the on-disk Tree-sitter index.
  if type(bufnr) == "number" and bufnr ~= -1 and vim.api.nvim_buf_is_loaded(bufnr) and vim.bo[bufnr].modified then
    vim.schedule(function()
      callback(nil)
    end)
    return nil
  end

  local pos = M.compute_lsp_position(abs_path, bufnr, node, client.offset_encoding)
  if not pos then
    vim.schedule(function()
      callback(nil)
    end)
    return nil
  end

  local cfg = config.get()
  local timeout_ms = cfg.lsp_timeout_ms or 800
  local finished = false
  local step2_started = false
  local active_req_id = nil
  local timer = uv.new_timer()

  local function cleanup_timer()
    if timer then
      pcall(function()
        timer:stop()
        timer:close()
      end)
      timer = nil
    end
  end

  local function finish(result, meta)
    if finished then
      return
    end
    finished = true
    active_req_id = nil
    cleanup_timer()
    vim.schedule(function()
      callback(result, meta)
    end)
  end

  local handle = {
    cancel = function()
      if finished then
        return
      end
      finished = true
      local req_to_cancel = active_req_id
      active_req_id = nil
      cleanup_timer()
      if req_to_cancel and type(client.cancel_request) == "function" then
        pcall(client.cancel_request, client, req_to_cancel)
      end
    end,
  }

  if timer then
    timer:start(timeout_ms, 0, function()
      local req_to_cancel = active_req_id
      if req_to_cancel and type(client.cancel_request) == "function" then
        vim.schedule(function()
          pcall(client.cancel_request, client, req_to_cancel)
        end)
      end
      finish(nil, { timed_out = true })
    end)
  end

  local prepare_params = {
    textDocument = { uri = vim.uri_from_fname(abs_path) },
    position = pos,
  }

  local ok_req1, sent1, req_id1 = pcall(
    client.request,
    client,
    "textDocument/prepareCallHierarchy",
    prepare_params,
    function(err, items)
      if finished then
        return
      end
      active_req_id = nil
      if err or type(items) ~= "table" or #items == 0 then
        finish(nil)
        return
      end

      local chosen = pick_best_prepare_item(items, node)
      if not chosen then
        finish(nil)
        return
      end

      step2_started = true
      local call_method = mode == "incoming" and "callHierarchy/incomingCalls" or "callHierarchy/outgoingCalls"
      local step2_done = false
      local ok_req2, sent2, req_id2 = pcall(
        client.request,
        client,
        call_method,
        { item = chosen },
        function(call_err, raw_calls)
          step2_done = true
          if finished then
            return
          end
          active_req_id = nil
          if call_err or type(raw_calls) ~= "table" or #raw_calls == 0 then
            finish(nil)
            return
          end
          local ok_merge, merged = pcall(M.merge_edges, index, node, mode, raw_calls)
          if not ok_merge then
            finish(nil)
            return
          end
          finish(merged)
        end,
        bufnr
      )
      if not ok_req2 or not sent2 then
        finish(nil)
        return
      end
      if not finished and not step2_done then
        active_req_id = req_id2
      end
    end,
    bufnr
  )

  if not ok_req1 or not sent1 then
    finish(nil)
    return nil
  end
  if not finished and not step2_started then
    active_req_id = req_id1
  end
  return handle
end

return M
