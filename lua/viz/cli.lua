local config = require("viz.config")

local M = {}

local uv = vim.uv or vim.loop

local function strip_trailing_slash(path)
  if #path > 1 and path:sub(-1) == "/" then
    return path:gsub("/+$", "")
  end
  return path
end

local NORM_OPTS = { expand_env = false }

local function expand_leading_tilde(path)
  if path == "~" or path:sub(1, 2) == "~/" then
    local home = uv.os_homedir()
    if home and home ~= "" then
      return home .. path:sub(2)
    end
  end
  return path
end

function M.realpath_or_norm(path)
  if type(path) ~= "string" or path == "" then
    return nil
  end
  local resolved = expand_leading_tilde(path)
  local abs = vim.fs.normalize(vim.fn.fnamemodify(resolved, ":p"), NORM_OPTS)
  local real = uv.fs_realpath(abs)
  return strip_trailing_slash(vim.fs.normalize(real or abs, NORM_OPTS))
end

local function is_uri_path(path)
  return type(path) == "string" and path:match("^[%w+.-]+://") ~= nil
end

local function path_exists(path)
  return uv.fs_stat(path) ~= nil
end

local function marker_exists(dir, marker)
  local candidate = (dir == "/" and ("/" .. marker)) or (dir .. "/" .. marker)
  return path_exists(candidate)
end

local function home_dir()
  local h = uv.os_homedir()
  if not h or h == "" then
    return nil
  end
  return M.realpath_or_norm(h)
end

--- Detect the project root for `bufnr` (or current buffer / cwd).
--- Prefers a `.git` repository root over nested sub-project markers (e.g. Cargo workspace
--- members or monorepo packages), while refusing to jump out to `$HOME/.git` when a closer
--- project marker was already found.
function M.find_root(bufnr, markers)
  markers = markers or config.get().root_markers
  local start_dir = nil

  if bufnr == nil then
    bufnr = vim.api.nvim_get_current_buf()
  end

  if type(bufnr) == "number" and vim.api.nvim_buf_is_valid(bufnr) then
    local buftype = vim.bo[bufnr].buftype
    local name = vim.api.nvim_buf_get_name(bufnr)
    if buftype == "" and name ~= "" and not is_uri_path(name) then
      local norm = M.realpath_or_norm(name)
      if norm then
        local st = uv.fs_stat(norm)
        if st and st.type == "directory" then
          start_dir = norm
        else
          -- Walk up to the nearest existing ancestor directory (supports new files in
          -- not-yet-created subdirectories like `repo/newdir/deep/new.lua`).
          local parent = strip_trailing_slash(vim.fs.dirname(norm))
          while parent and parent ~= "" do
            local pst = uv.fs_stat(parent)
            if pst and pst.type == "directory" then
              start_dir = M.realpath_or_norm(parent) or parent
              break
            end
            local next_parent = strip_trailing_slash(vim.fs.dirname(parent))
            if not next_parent or next_parent == parent then
              break
            end
            parent = next_parent
          end
        end
      end
    end
  end

  if not start_dir then
    start_dir = M.realpath_or_norm(vim.fn.getcwd())
  end
  if not start_dir then
    return vim.fn.getcwd()
  end

  local clean_markers = {}
  if type(markers) == "table" then
    for _, m in ipairs(markers) do
      if type(m) == "string" and m ~= "" then
        clean_markers[#clean_markers + 1] = m
      end
    end
  end
  if #clean_markers == 0 then
    clean_markers = config.defaults.root_markers
  end
  markers = clean_markers

  local has_git_marker = false
  for _, m in ipairs(markers) do
    if m == ".git" then
      has_git_marker = true
      break
    end
  end

  local home = home_dir()
  local nearest_project = nil
  local dir = start_dir

  while dir and dir ~= "" do
    if has_git_marker and marker_exists(dir, ".git") then
      if home and dir == home and nearest_project ~= nil then
        return nearest_project
      end
      return dir
    end

    if nearest_project == nil then
      for _, marker in ipairs(markers) do
        if marker ~= ".git" and marker_exists(dir, marker) then
          nearest_project = dir
          break
        end
      end
    end

    if not has_git_marker and nearest_project ~= nil then
      return nearest_project
    end

    local parent = strip_trailing_slash(vim.fs.dirname(dir))
    if not parent or parent == dir then
      break
    end
    dir = parent
  end

  return nearest_project or start_dir
end

--- Convert `path` to a POSIX path relative to `root`, or return `nil` if outside `root`.
function M.to_relative_path(root, path)
  if type(root) ~= "string" or root == "" or type(path) ~= "string" or path == "" then
    return nil
  end
  local abs_root = M.realpath_or_norm(root)
  local abs_path = M.realpath_or_norm(path)
  if not abs_root or not abs_path then
    return nil
  end

  if abs_root == "/" then
    if abs_path:sub(1, 1) == "/" and #abs_path > 1 then
      return abs_path:sub(2)
    end
    return nil
  end

  local prefix = abs_root .. "/"
  if abs_path:sub(1, #prefix) == prefix then
    local rel = abs_path:sub(#prefix + 1)
    if rel ~= "" then
      return rel
    end
  end
  return nil
end

local function scrub_nil(v)
  if v == vim.NIL then
    return nil
  end
  return v
end

local function sort_edges_outgoing(edges, nodes_by_id)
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

local function sort_edges_incoming(edges, nodes_by_id)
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
end

--- Build fast adjacency and file-line lookup indexes from a decoded `viz` JSON graph.
function M.index_graph(graph, warnings)
  if type(graph) ~= "table" then
    error("invalid graph: expected table")
  end
  local raw_nodes = type(graph.nodes) == "table" and graph.nodes or {}
  local raw_edges = type(graph.edges) == "table" and graph.edges or {}
  local raw_entry_points = type(graph.entry_points) == "table" and graph.entry_points or {}
  local raw_files = type(graph.files) == "table" and graph.files or {}

  local nodes_by_id = {}
  local nodes_by_file = {}
  local all_project_nodes = {}
  local outgoing = {}
  local incoming = {}

  for _, raw in ipairs(raw_nodes) do
    if type(raw) == "table" and type(raw.id) == "string" then
      local node = {
        id = raw.id,
        name = scrub_nil(raw.name) or raw.id,
        qualified_name = scrub_nil(raw.qualified_name) or scrub_nil(raw.name) or raw.id,
        kind = scrub_nil(raw.kind) or "function",
        file = scrub_nil(raw.file),
        line = tonumber(raw.line) or 0,
        end_line = tonumber(raw.end_line) or tonumber(raw.line) or 0,
        col = tonumber(raw.col) or 0,
        signature = scrub_nil(raw.signature) or "",
        is_entry_point = raw.is_entry_point == true,
        external = raw.external == true,
      }
      nodes_by_id[node.id] = node
      if not node.external and type(node.file) == "string" and node.file ~= "" then
        local list = nodes_by_file[node.file]
        if not list then
          list = {}
          nodes_by_file[node.file] = list
        end
        list[#list + 1] = node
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
    local fa = a.file or ""
    local fb = b.file or ""
    if fa ~= fb then
      return fa < fb
    end
    if a.line ~= b.line then
      return a.line < b.line
    end
    if a.col ~= b.col then
      return a.col < b.col
    end
    return a.id < b.id
  end)

  for _, raw in ipairs(raw_edges) do
    if
      type(raw) == "table"
      and type(raw.caller_id) == "string"
      and type(raw.callee_id) == "string"
      and nodes_by_id[raw.caller_id]
      and nodes_by_id[raw.callee_id]
    then
      local edge = {
        caller_id = raw.caller_id,
        callee_id = raw.callee_id,
        file = scrub_nil(raw.file) or "",
        line = tonumber(raw.line) or 0,
        col = tonumber(raw.col) or 0,
        confidence = scrub_nil(raw.confidence) or "heuristic",
        source = "treesitter",
      }
      local out_list = outgoing[edge.caller_id]
      if not out_list then
        out_list = {}
        outgoing[edge.caller_id] = out_list
      end
      out_list[#out_list + 1] = edge

      local in_list = incoming[edge.callee_id]
      if not in_list then
        in_list = {}
        incoming[edge.callee_id] = in_list
      end
      in_list[#in_list + 1] = edge
    end
  end

  for _, list in pairs(outgoing) do
    sort_edges_outgoing(list, nodes_by_id)
  end
  for _, list in pairs(incoming) do
    sort_edges_incoming(list, nodes_by_id)
  end

  local entry_points = {}
  local seen_ep = {}
  for _, ep_id in ipairs(raw_entry_points) do
    if type(ep_id) == "string" and nodes_by_id[ep_id] and not seen_ep[ep_id] then
      seen_ep[ep_id] = true
      entry_points[#entry_points + 1] = ep_id
    end
  end

  return {
    graph = graph,
    root = M.realpath_or_norm(scrub_nil(graph.root) or "") or scrub_nil(graph.root) or "",
    version = graph.version,
    generated_at = scrub_nil(graph.generated_at),
    files = raw_files,
    nodes_by_id = nodes_by_id,
    nodes_by_file = nodes_by_file,
    all_project_nodes = all_project_nodes,
    outgoing = outgoing,
    incoming = incoming,
    entry_points = entry_points,
    warnings = warnings or {},
  }
end

--- Find the innermost project node enclosing `line` (1-based) and optional `col` (1-based)
--- in `buf_path`. Prefers real definitions over synthetic `<module>` nodes, falling back to
--- `<module>` when the cursor is at top-level code.
function M.find_node_at_cursor(index, buf_path, line, col)
  if type(index) ~= "table" or type(buf_path) ~= "string" or buf_path == "" or type(line) ~= "number" then
    return nil
  end

  local rel = nil
  if index.nodes_by_file[buf_path] then
    rel = buf_path
  else
    rel = M.to_relative_path(index.root, buf_path)
  end
  if not rel then
    return nil
  end

  local nodes = index.nodes_by_file[rel]
  if not nodes or #nodes == 0 then
    return nil
  end

  local best = nil
  local best_tier = 4
  local best_span = math.huge
  local module_fallback = nil

  for _, node in ipairs(nodes) do
    local start_line = node.line or 0
    local end_line = math.max(node.end_line or start_line, start_line)
    if start_line > 0 and line >= start_line and line <= end_line then
      if node.name == "<module>" then
        module_fallback = node
      else
        local span = end_line - start_line
        local node_col = node.col or 0
        -- Rank enclosing definitions in three tiers:
        -- 1. Starts on the cursor line at or before cursor col (largest col, then smallest span).
        -- 2. Starts on the cursor line after cursor col (smallest col, then smallest span).
        -- 3. Started on an earlier line (smallest span, then deepest start_line, then largest col).
        local tier
        if start_line == line then
          if type(col) ~= "number" or node_col <= col then
            tier = 1
          else
            tier = 2
          end
        else
          tier = 3
        end

        local better = false
        if best == nil or tier < best_tier then
          better = true
        elseif tier == best_tier then
          local best_col = best.col or 0
          if tier == 1 then
            if node_col ~= best_col then
              better = node_col > best_col
            elseif span ~= best_span then
              better = span < best_span
            end
          elseif tier == 2 then
            if node_col ~= best_col then
              better = node_col < best_col
            elseif span ~= best_span then
              better = span < best_span
            end
          else
            if span ~= best_span then
              better = span < best_span
            elseif start_line ~= best.line then
              better = start_line > best.line
            elseif node_col ~= best_col then
              better = node_col > best_col
            end
          end
        end

        if better then
          best = node
          best_tier = tier
          best_span = span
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
  if type(stderr) ~= "string" or stderr == "" then
    return warnings
  end
  local max_warnings = 50
  for line in stderr:gmatch("[^\r\n]+") do
    local trimmed = vim.trim(line)
    if trimmed ~= "" then
      warnings[#warnings + 1] = truncate_msg(trimmed, 256)
      if #warnings >= max_warnings then
        break
      end
    end
  end
  return warnings
end

--- Run `viz scan <root>` asynchronously using `vim.system`.
--- Returns a cancellable handle `{ cancel = function() ... end }`, or `nil` on immediate validation error.
--- `callback(err, index)` is always invoked on the main Neovim loop via `vim.schedule`.
function M.scan(opts, callback)
  opts = opts or {}
  local cfg = config.get()

  local bin, bin_err = config.resolve_bin(opts.bin and { bin = opts.bin } or cfg)
  if not bin then
    vim.schedule(function()
      callback(bin_err, nil)
    end)
    return nil
  end

  local root = M.realpath_or_norm(opts.root or M.find_root())
  if not root then
    vim.schedule(function()
      callback("could not resolve project root directory", nil)
    end)
    return nil
  end

  local st = uv.fs_stat(root)
  if not st or st.type ~= "directory" then
    vim.schedule(function()
      callback("project root is not a readable directory: " .. root, nil)
    end)
    return nil
  end

  local cmd = { bin, "scan", root }
  local use_cache = cfg.cache
  if opts.no_cache == true then
    use_cache = false
  elseif opts.no_cache == false then
    use_cache = true
  end
  if not use_cache then
    cmd[#cmd + 1] = "--no-cache"
  end

  local timeout_ms = opts.timeout_ms
  if type(timeout_ms) ~= "number" or timeout_ms ~= timeout_ms or timeout_ms <= 0 then
    timeout_ms = cfg.scan_timeout_ms
  end
  local handle = {
    cancelled = false,
    root = root,
    _proc = nil,
  }

  function handle:cancel()
    if self.cancelled then
      return
    end
    self.cancelled = true
    if self._proc then
      pcall(function()
        self._proc:kill(15)
      end)
    end
  end

  local ok_spawn, proc_or_err = pcall(vim.system, cmd, { text = true, timeout = timeout_ms }, function(res)
    vim.schedule(function()
      if handle.cancelled then
        return
      end

      if res.code == 124 then
        callback("viz scan timed out after " .. tostring(timeout_ms) .. "ms", nil)
        return
      end

      if (res.signal or 0) ~= 0 then
        local msg = truncate_msg(vim.trim(res.stderr or ""))
        if msg ~= "" then
          callback("viz scan terminated by signal " .. tostring(res.signal) .. ": " .. msg, nil)
        else
          callback("viz scan terminated by signal " .. tostring(res.signal), nil)
        end
        return
      end

      if res.code ~= 0 then
        local msg = truncate_msg(vim.trim(res.stderr or ""))
        if msg == "" then
          msg = "exit code " .. tostring(res.code)
        end
        callback("viz scan failed: " .. msg, nil)
        return
      end

      local stdout = res.stdout or ""
      if stdout == "" then
        callback("viz scan returned empty output", nil)
        return
      end

      local ok_json, decoded = pcall(vim.json.decode, stdout, {
        luanil = { object = true, array = true },
      })
      if not ok_json or type(decoded) ~= "table" then
        callback("failed to decode viz JSON output: " .. truncate_msg(tostring(decoded)), nil)
        return
      end

      if decoded.version ~= 1 then
        callback("unsupported viz graph schema version: " .. tostring(decoded.version), nil)
        return
      end

      if type(decoded.nodes) ~= "table" or type(decoded.edges) ~= "table" then
        callback("invalid viz JSON output: missing nodes or edges array", nil)
        return
      end

      if decoded.entry_points ~= nil and type(decoded.entry_points) ~= "table" then
        callback("invalid viz JSON output: entry_points must be an array", nil)
        return
      end

      if decoded.files ~= nil and type(decoded.files) ~= "table" then
        callback("invalid viz JSON output: files must be an array", nil)
        return
      end

      local warnings = parse_stderr_warnings(res.stderr)
      local ok_idx, index_or_err = pcall(M.index_graph, decoded, warnings)
      if not ok_idx then
        callback("failed to index viz graph: " .. truncate_msg(tostring(index_or_err)), nil)
        return
      end
      callback(nil, index_or_err)
    end)
  end)

  if not ok_spawn then
    vim.schedule(function()
      if not handle.cancelled then
        callback("failed to spawn viz process: " .. tostring(proc_or_err), nil)
      end
    end)
    return nil
  end

  handle._proc = proc_or_err
  return handle
end

return M
