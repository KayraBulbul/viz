local config = require("viz.config")

local M = {}

local uv = vim.uv or vim.loop

function M.realpath_or_norm(path)
  if type(path) ~= "string" or path == "" then
    return nil
  end
  local opts = { expand_env = false }
  -- Expand `~` ourselves: fnamemodify would also expand `$VAR` and `~` after the first character.
  local abs = vim.fs.normalize(vim.fn.fnamemodify(config.expand_leading_tilde(path), ":p"), opts)
  return vim.fs.normalize(uv.fs_realpath(abs) or abs, opts)
end

local function is_dir(path)
  local st = uv.fs_stat(path)
  return st ~= nil and st.type == "directory"
end

--- Directory to start the root search from: the buffer's file directory (or the nearest
--- existing ancestor, so new files in not-yet-created subdirectories work), or nil.
local function buffer_dir(bufnr)
  if type(bufnr) ~= "number" or not vim.api.nvim_buf_is_valid(bufnr) or vim.bo[bufnr].buftype ~= "" then
    return nil
  end
  local name = vim.api.nvim_buf_get_name(bufnr)
  if name == "" or name:match("^[%w+.-]+://") then
    return nil
  end
  local norm = M.realpath_or_norm(name)
  if is_dir(norm) then
    return norm
  end
  for parent in vim.fs.parents(norm) do
    if is_dir(parent) then
      return M.realpath_or_norm(parent)
    end
  end
end

--- Detect the project root for `bufnr` (or current buffer / cwd).
--- Prefers a `.git` repository root over nested sub-project markers (e.g. Cargo workspace
--- members or monorepo packages), while refusing to jump out to `$HOME/.git` when a closer
--- project marker was already found.
function M.find_root(bufnr, markers)
  local start_dir = buffer_dir(vim.F.if_nil(bufnr, vim.api.nvim_get_current_buf())) or M.realpath_or_norm(vim.fn.getcwd())
  markers = config.clean_markers(markers or config.get().root_markers)
  local has_git_marker = vim.list_contains(markers, ".git")
  local home = M.realpath_or_norm(uv.os_homedir())

  local function has_marker(dir, marker)
    return uv.fs_stat(vim.fs.joinpath(dir, marker)) ~= nil
  end

  local nearest_project = nil
  local dir = start_dir
  while dir do
    if has_git_marker and has_marker(dir, ".git") then
      return (dir == home and nearest_project) or dir
    end

    if nearest_project == nil then
      for _, marker in ipairs(markers) do
        if marker ~= ".git" and has_marker(dir, marker) then
          nearest_project = dir
          break
        end
      end
    end

    if not has_git_marker and nearest_project ~= nil then
      return nearest_project
    end

    local parent = vim.fs.dirname(dir)
    dir = parent ~= dir and parent or nil
  end

  return nearest_project or start_dir
end

--- Convert `path` to a POSIX path relative to `root`, or return `nil` if outside `root`.
function M.to_relative_path(root, path)
  local abs_root = M.realpath_or_norm(root)
  local abs_path = M.realpath_or_norm(path)
  if not abs_root or not abs_path then
    return nil
  end
  local prefix = abs_root == "/" and "/" or abs_root .. "/"
  if #abs_path > #prefix and abs_path:sub(1, #prefix) == prefix then
    return abs_path:sub(#prefix + 1)
  end
  return nil
end

local function as_table(value)
  return type(value) == "table" and value or {}
end

local function append(map, key, item)
  local list = map[key]
  if list then
    list[#list + 1] = item
  else
    map[key] = { item }
  end
end

--- Build fast adjacency and file-line lookup indexes from a decoded `viz` JSON graph.
function M.index_graph(graph, warnings)
  if type(graph) ~= "table" then
    error("invalid graph: expected table")
  end

  local nodes_by_id = {}
  local nodes_by_file = {}
  local all_project_nodes = {}
  local outgoing = {}
  local incoming = {}

  for _, raw in ipairs(as_table(graph.nodes)) do
    if type(raw) == "table" and type(raw.id) == "string" then
      local node = {
        id = raw.id,
        name = raw.name or raw.id,
        qualified_name = raw.qualified_name or raw.name or raw.id,
        kind = raw.kind or "function",
        file = raw.file,
        line = tonumber(raw.line) or 0,
        end_line = tonumber(raw.end_line) or tonumber(raw.line) or 0,
        col = tonumber(raw.col) or 0,
        signature = raw.signature or "",
        is_entry_point = raw.is_entry_point == true,
        external = raw.external == true,
      }
      nodes_by_id[node.id] = node
      if not node.external and type(node.file) == "string" and node.file ~= "" then
        append(nodes_by_file, node.file, node)
        all_project_nodes[#all_project_nodes + 1] = node
      end
    end
  end

  for _, list in pairs(nodes_by_file) do
    table.sort(list, function(a, b)
      if a.line ~= b.line then
        return a.line < b.line
      end
      if a.col ~= b.col then
        return a.col < b.col
      end
      if a.end_line ~= b.end_line then
        return a.end_line < b.end_line
      end
      return a.id < b.id
    end)
  end

  table.sort(all_project_nodes, function(a, b)
    if a.file ~= b.file then
      return a.file < b.file
    end
    if a.line ~= b.line then
      return a.line < b.line
    end
    if a.col ~= b.col then
      return a.col < b.col
    end
    return a.id < b.id
  end)

  for _, raw in ipairs(as_table(graph.edges)) do
    if type(raw) == "table" and nodes_by_id[raw.caller_id] and nodes_by_id[raw.callee_id] then
      local edge = {
        caller_id = raw.caller_id,
        callee_id = raw.callee_id,
        file = raw.file or "",
        line = tonumber(raw.line) or 0,
        col = tonumber(raw.col) or 0,
        confidence = raw.confidence or "heuristic",
        source = "treesitter",
      }
      append(outgoing, edge.caller_id, edge)
      append(incoming, edge.callee_id, edge)
    end
  end

  for _, list in pairs(outgoing) do
    table.sort(list, function(a, b)
      if a.line ~= b.line then
        return a.line < b.line
      end
      if a.col ~= b.col then
        return a.col < b.col
      end
      local qa, qb = nodes_by_id[a.callee_id].qualified_name, nodes_by_id[b.callee_id].qualified_name
      if qa ~= qb then
        return qa < qb
      end
      return a.callee_id < b.callee_id
    end)
  end
  for _, list in pairs(incoming) do
    table.sort(list, function(a, b)
      local fa, fb = nodes_by_id[a.caller_id].file or "", nodes_by_id[b.caller_id].file or ""
      if fa ~= fb then
        return fa < fb
      end
      if a.line ~= b.line then
        return a.line < b.line
      end
      if a.col ~= b.col then
        return a.col < b.col
      end
      return a.caller_id < b.caller_id
    end)
  end

  local entry_points = {}
  local seen_ep = {}
  for _, ep_id in ipairs(as_table(graph.entry_points)) do
    if nodes_by_id[ep_id] and not seen_ep[ep_id] then
      seen_ep[ep_id] = true
      entry_points[#entry_points + 1] = ep_id
    end
  end

  return {
    graph = graph,
    root = M.realpath_or_norm(graph.root) or graph.root or "",
    version = graph.version,
    generated_at = graph.generated_at,
    files = as_table(graph.files),
    nodes_by_id = nodes_by_id,
    nodes_by_file = nodes_by_file,
    all_project_nodes = all_project_nodes,
    outgoing = outgoing,
    incoming = incoming,
    entry_points = entry_points,
    warnings = warnings or {},
  }
end

--- Lexicographic comparison of two equally long rank arrays.
local function rank_less(a, b)
  for i = 1, #a do
    if a[i] ~= b[i] then
      return a[i] < b[i]
    end
  end
  return false
end

--- Find the innermost project node enclosing `line` (1-based) and optional `col` (1-based)
--- in `buf_path`. Prefers real definitions over synthetic `<module>` nodes, falling back to
--- `<module>` when the cursor is at top-level code.
function M.find_node_at_cursor(index, buf_path, line, col)
  if type(index) ~= "table" or type(buf_path) ~= "string" or buf_path == "" or type(line) ~= "number" then
    return nil
  end

  local rel = index.nodes_by_file[buf_path] and buf_path or M.to_relative_path(index.root, buf_path)
  local best, best_rank, module_fallback

  -- Nodes are sorted by start line, so nothing after the cursor line can enclose it.
  for _, node in ipairs(index.nodes_by_file[rel] or {}) do
    if node.line > line then
      break
    end
    local end_line = math.max(node.end_line, node.line)
    if node.line > 0 and line <= end_line then
      if node.name == "<module>" then
        module_fallback = node
      else
        -- Rank enclosing definitions in three tiers (smaller rank wins, first wins ties):
        -- 1. Starts on the cursor line at or before cursor col (largest col, then smallest span).
        -- 2. Starts on the cursor line after cursor col (smallest col, then smallest span).
        -- 3. Started on an earlier line (smallest span, then deepest start line, then largest col).
        local span = end_line - node.line
        local rank
        if node.line < line then
          rank = { 3, span, -node.line, -node.col }
        elseif type(col) ~= "number" or node.col <= col then
          rank = { 1, -node.col, span }
        else
          rank = { 2, node.col, span }
        end
        if not best or rank_less(rank, best_rank) then
          best, best_rank = node, rank
        end
      end
    end
  end

  return best or module_fallback
end

local function truncate_msg(msg, max_len)
  max_len = max_len or 512
  if #msg <= max_len then
    return msg
  end
  return msg:sub(1, max_len) .. "... (truncated)"
end

local function parse_stderr_warnings(stderr)
  local warnings = {}
  for line in stderr:gmatch("[^\r\n]+") do
    line = vim.trim(line)
    if line ~= "" then
      warnings[#warnings + 1] = truncate_msg(line, 256)
      if #warnings >= 50 then
        break
      end
    end
  end
  return warnings
end

--- Turn a finished `viz scan` process into `err, index`.
local function parse_result(res, timeout_ms)
  if res.code == 124 then
    return "viz scan timed out after " .. timeout_ms .. "ms"
  end

  if res.signal ~= 0 or res.code ~= 0 then
    local msg = truncate_msg(vim.trim(res.stderr))
    if res.signal ~= 0 then
      return "viz scan terminated by signal " .. res.signal .. (msg ~= "" and ": " .. msg or "")
    end
    return "viz scan failed: " .. (msg ~= "" and msg or "exit code " .. res.code)
  end

  if res.stdout == "" then
    return "viz scan returned empty output"
  end

  local ok, decoded = pcall(vim.json.decode, res.stdout, { luanil = { object = true, array = true } })
  if not ok or type(decoded) ~= "table" then
    return "failed to decode viz JSON output: " .. truncate_msg(tostring(decoded))
  end
  if decoded.version ~= 1 then
    return "unsupported viz graph schema version: " .. tostring(decoded.version)
  end
  if type(decoded.nodes) ~= "table" or type(decoded.edges) ~= "table" then
    return "invalid viz JSON output: missing nodes or edges array"
  end
  for _, key in ipairs({ "entry_points", "files" }) do
    if decoded[key] ~= nil and type(decoded[key]) ~= "table" then
      return "invalid viz JSON output: " .. key .. " must be an array"
    end
  end

  local ok_idx, index = pcall(M.index_graph, decoded, parse_stderr_warnings(res.stderr))
  if not ok_idx then
    return "failed to index viz graph: " .. truncate_msg(tostring(index))
  end
  return nil, index
end

local function fail(callback, msg)
  vim.schedule(function()
    callback(msg, nil)
  end)
  return nil
end

--- Run `viz scan <root>` asynchronously using `vim.system`.
--- Returns a cancellable handle `{ cancel = function() ... end }`, or `nil` on immediate validation error.
--- `callback(err, index)` is always invoked on the main Neovim loop via `vim.schedule`.
function M.scan(opts, callback)
  opts = opts or {}
  local cfg = config.get()

  local bin, bin_err = config.resolve_bin(opts.bin and { bin = opts.bin } or cfg)
  if not bin then
    return fail(callback, bin_err)
  end

  local root = M.realpath_or_norm(opts.root or M.find_root())
  if not root then
    return fail(callback, "could not resolve project root directory")
  end
  if not is_dir(root) then
    return fail(callback, "project root is not a readable directory: " .. root)
  end

  local cmd = { bin, "scan", root }
  local use_cache = cfg.cache
  if type(opts.no_cache) == "boolean" then
    use_cache = not opts.no_cache
  end
  if not use_cache then
    cmd[#cmd + 1] = "--no-cache"
  end

  local timeout_ms = opts.timeout_ms
  if type(timeout_ms) ~= "number" or timeout_ms ~= timeout_ms or timeout_ms <= 0 then
    timeout_ms = cfg.scan_timeout_ms
  end

  local handle = { cancelled = false, root = root }

  function handle:cancel()
    if not self.cancelled then
      self.cancelled = true
      pcall(self._proc.kill, self._proc, 15)
    end
  end

  local ok, proc_or_err = pcall(vim.system, cmd, { text = true, timeout = timeout_ms }, function(res)
    vim.schedule(function()
      if not handle.cancelled then
        local err, index = parse_result(res, timeout_ms)
        callback(err, index)
      end
    end)
  end)
  if not ok then
    return fail(callback, "failed to spawn viz process: " .. tostring(proc_or_err))
  end

  handle._proc = proc_or_err
  return handle
end

return M
