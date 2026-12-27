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

-- Large graphs are indexed in slices of this many items so indexing never blocks the editor.
local SLICE = 20000

--- Visit `list` in order, yielding the builder coroutine after every `SLICE` items.
local function each_sliced(list, fn)
  for i, item in ipairs(list) do
    fn(item)
    if i % SLICE == 0 then
      coroutine.yield()
    end
  end
end

--- Return a table that sorts and caches `raw[key]` the first time `key` is read, so only the
--- lists that are read get sorted (`pairs` over it sees only those).
local function lazily_sorted(raw, less)
  return setmetatable({}, {
    __index = function(t, key)
      local list = raw[key]
      if list then
        table.sort(list, less)
        t[key] = list
      end
      return list
    end,
  })
end

local function node_less(a, b)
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
end

--- Coroutine body of `index_graph`: yields between slices of work, returns the index.
--- Node and edge tables are normalized in place, so no per-item copies are made.
local function build_index(graph, warnings)
  local nodes_by_id = {}
  local nodes_by_file = {}
  local raw_out, raw_in = {}, {}

  each_sliced(as_table(graph.nodes), function(node)
    if type(node) == "table" and type(node.id) == "string" then
      node.name = node.name or node.id
      node.qualified_name = node.qualified_name or node.name
      node.kind = node.kind or "function"
      node.line = tonumber(node.line) or 0
      node.end_line = tonumber(node.end_line) or node.line
      node.col = tonumber(node.col) or 0
      node.signature = node.signature or ""
      node.is_entry_point = node.is_entry_point == true
      node.external = node.external == true
      nodes_by_id[node.id] = node
      if not node.external and type(node.file) == "string" and node.file ~= "" then
        append(nodes_by_file, node.file, node)
      end
    end
  end)

  -- `all_project_nodes` is the per-file lists in file order.
  local files, all_project_nodes = {}, {}
  for file in pairs(nodes_by_file) do
    files[#files + 1] = file
  end
  table.sort(files)
  local yielded_at = 0
  for _, file in ipairs(files) do
    local list = nodes_by_file[file]
    table.sort(list, node_less)
    vim.list_extend(all_project_nodes, list)
    if #all_project_nodes - yielded_at >= SLICE then
      yielded_at = #all_project_nodes
      coroutine.yield()
    end
  end

  each_sliced(as_table(graph.edges), function(edge)
    if type(edge) == "table" and nodes_by_id[edge.caller_id] and nodes_by_id[edge.callee_id] then
      edge.file = edge.file or ""
      edge.line = tonumber(edge.line) or 0
      edge.col = tonumber(edge.col) or 0
      edge.confidence = edge.confidence or "heuristic"
      edge.source = "treesitter"
      append(raw_out, edge.caller_id, edge)
      append(raw_in, edge.callee_id, edge)
    end
  end)

  local outgoing = lazily_sorted(raw_out, function(a, b)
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
  local incoming = lazily_sorted(raw_in, function(a, b)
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

  local entry_points = {}
  local seen_ep = {}
  each_sliced(as_table(graph.entry_points), function(ep_id)
    if nodes_by_id[ep_id] and not seen_ep[ep_id] then
      seen_ep[ep_id] = true
      entry_points[#entry_points + 1] = ep_id
    end
  end)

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
    unsorted = { outgoing = raw_out, incoming = raw_in },
    entry_points = entry_points,
    warnings = warnings or {},
  }
end

--- Build fast adjacency and file-line lookup indexes from a decoded `viz` JSON graph.
function M.index_graph(graph, warnings)
  if type(graph) ~= "table" then
    error("invalid graph: expected table")
  end
  local step = coroutine.wrap(build_index)
  local index = step(graph, warnings)
  while not index do
    index = step()
  end
  return index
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

-- The CLI's JSON is decoded in slices of about this many bytes, for the same reason.
local DECODE_BYTES = 2 ^ 17

--- Decode the JSON object in `chunks`, yielding the running coroutine between slices. A slice ends
--- between two items of a list (`},{"` and a letter never meet inside a JSON string, where quotes are
--- escaped) and is made a whole object by closing that list and opening it again in the next slice.
local function decode_sliced(chunks)
  local graph, slice, size, open = {}, {}, 0, nil
  for i = 1, #chunks do
    local chunk = chunks[i]
    chunks[i] = false -- frees the text as it is decoded
    local cut = i < #chunks and size > DECODE_BYTES and chunk:find('},{"%a')
    slice[#slice + 1] = cut and chunk:sub(1, cut) .. "]}" or chunk
    size = size + #chunk
    if cut or i == #chunks then
      local text = table.concat(slice)
      local part = vim.json.decode(text, { luanil = { object = true, array = true } })
      for key, value in pairs(part) do
        graph[key] = graph[key] and vim.list_extend(graph[key], value) or value
      end
      if cut then
        if not open or next(part, next(part)) then
          open = text:match('^.*("[%w_]+":%[)') -- the last list that was opened
        end
        slice, size = { "{" .. open, chunk:sub(cut + 2) }, 0
        coroutine.yield()
      end
    end
  end
  return graph
end

--- Turn a finished `viz scan` process into `err, decoded_graph`; yields between slices of work.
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

  if #res.stdout == 0 then
    return "viz scan returned empty output"
  end

  local decoded = decode_sliced(res.stdout)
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

  return nil, decoded
end

--- Decode and index the output of a finished `viz scan` in slices, one per event-loop tick, then
--- call `done(err, index)`.
local function load_async(handle, res, timeout_ms, done)
  local co = coroutine.create(function()
    local err, graph = parse_result(res, timeout_ms)
    return err, not err and build_index(graph, parse_stderr_warnings(res.stderr)) or nil
  end)
  local function tick()
    if handle.cancelled then
      return
    end
    local ok, err, index = coroutine.resume(co)
    if not ok then
      done("failed to read viz JSON output: " .. truncate_msg(tostring(err)))
    elseif err or index then
      done(err, index)
    else
      vim.schedule(tick)
    end
  end
  tick()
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

  local chunks = {}
  local function on_stdout(_, data)
    chunks[#chunks + 1] = data
  end
  local ok, proc_or_err = pcall(vim.system, cmd, { stdout = on_stdout, timeout = timeout_ms }, function(res)
    vim.schedule(function()
      res.stdout = chunks
      load_async(handle, res, timeout_ms, callback)
    end)
  end)
  if not ok then
    return fail(callback, "failed to spawn viz process: " .. tostring(proc_or_err))
  end

  handle._proc = proc_or_err
  return handle
end

--- Translate `line` between a buffer and its saved file, which is what the scan indexed:
--- buffer line to saved line, or saved line to buffer line with `to_buffer`. The second result
--- is false when `line` lies in unsaved edits that add or remove lines.
function M.map_line(bufnr, line, to_buffer)
  local ok, disk = pcall(vim.fn.readfile, vim.api.nvim_buf_get_name(bufnr))
  if not ok then
    return line, true -- never saved: there is no file to translate to
  end
  local function text(lines)
    return table.concat(lines, "\n") .. "\n"
  end
  local to, from = text(disk), text(vim.api.nvim_buf_get_lines(bufnr, 0, -1, false))
  if to_buffer then
    to, from = from, to
  end
  local hunks = vim.diff(to, from, { result_type = "indices", ignore_cr_at_eol = true })
  local delta = 0
  for _, h in ipairs(hunks) do
    local sa, ca, sb, cb = unpack(h) -- `ca` lines of `to` from `sa` are `cb` lines of `from` from `sb`
    local first = cb == 0 and sb + 1 or sb
    if line < first then
      break
    elseif line < first + cb then
      return math.max(math.min(sa + line - sb, sa + math.max(ca, 1) - 1), 1), ca == cb
    end
    delta = delta + ca - cb
  end
  return line + delta, true
end

return M
