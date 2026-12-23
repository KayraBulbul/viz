local cli = require("viz.cli")
local config = require("viz.config")

local M = {}

local state = {
  -- The running scan: `{ handle = <cli handle>, opts = <options it was started with> }`.
  pending = nil,
  scan_seq = 0,
  last_index = nil,
  -- The session `ui.open` returned for `last_index`; its tree follows in-place refreshes.
  session = nil,
}

local function notify(msg, level)
  vim.notify("viz: " .. msg, level or vim.log.levels.INFO)
end

local function load_ui()
  local ok, ui = pcall(require, "viz.ui")
  if not ok then
    notify("failed to load viz.ui: " .. tostring(ui), vim.log.levels.ERROR)
    return nil
  end
  return ui
end

--- Translate buffer line `line` to the line of the saved file, which is what the scan indexed.
--- The second result is false when `line` lies in unsaved edits that add or remove lines.
local function saved_line(bufnr, line)
  local ok, disk = pcall(vim.fn.readfile, vim.api.nvim_buf_get_name(bufnr))
  if not ok then
    return line, true -- never saved: there is no file to translate to
  end
  local function text(lines)
    return table.concat(lines, "\n") .. "\n"
  end
  local hunks = vim.diff(text(disk), text(vim.api.nvim_buf_get_lines(bufnr, 0, -1, false)), { result_type = "indices", ignore_cr_at_eol = true })
  local delta = 0
  for _, h in ipairs(hunks) do
    local sa, ca, sb, cb = unpack(h) -- `ca` saved lines from `sa` became `cb` buffer lines from `sb`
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

function M.setup(opts)
  return config.setup(opts)
end

--- The index last scanned, or the one the modal shows now (an in-place refresh replaces it).
function M.get_last_index()
  return state.session and state.session.tree.index or state.last_index
end

function M.cancel_pending()
  state.scan_seq = state.scan_seq + 1
  if state.pending then
    state.pending.handle:cancel()
    state.pending = nil
  end
end

function M.open(opts)
  opts = opts or {}

  local origin_win = opts.win or vim.api.nvim_get_current_win()
  if not vim.api.nvim_win_is_valid(origin_win) then
    origin_win = vim.api.nvim_get_current_win()
  end
  local origin_buf = opts.bufnr or vim.api.nvim_win_get_buf(origin_win)
  local origin_buf_path = vim.api.nvim_buf_is_valid(origin_buf) and vim.api.nvim_buf_get_name(origin_buf) or ""
  local cursor = vim.api.nvim_win_get_cursor(origin_win)
  local cursor_line = opts.line or cursor[1]
  local cursor_col = opts.col or (cursor[2] + 1)
  local scan_line = cursor_line -- the cursor line in the saved file
  if opts.cursor and origin_buf_path ~= "" and vim.bo[origin_buf].modified then
    local exact
    scan_line, exact = saved_line(origin_buf, cursor_line)
    if not exact then
      notify("the cursor is on unsaved changes; using the nearest line of the saved file", vim.log.levels.WARN)
    end
  end

  local root = opts.root
  if type(root) ~= "string" or root == "" then
    root = cli.find_root(origin_buf)
  else
    root = cli.realpath_or_norm(root) or root
  end

  M.cancel_pending()
  local seq = state.scan_seq
  local pending_opts = {
    root = root,
    cursor = opts.cursor == true,
    win = origin_win,
    bufnr = origin_buf,
    line = cursor_line,
    col = cursor_col,
    mode = opts.mode,
    show_external = opts.show_external,
    filter = opts.filter,
  }

  local handle = cli.scan({
    root = root,
    no_cache = opts.no_cache,
    bin = opts.bin,
    timeout_ms = opts.timeout_ms,
  }, function(err, index)
    if seq ~= state.scan_seq then
      return
    end
    state.pending = nil

    if err then
      if type(opts.on_error) == "function" then
        opts.on_error(err)
      else
        notify(err, vim.log.levels.ERROR)
      end
      return
    end

    state.last_index, state.session = index, nil

    local root_node_ids, focus_node
    if opts.cursor then
      focus_node = cli.find_node_at_cursor(index, origin_buf_path, scan_line, cursor_col)
      if focus_node then
        root_node_ids = { focus_node.id }
      else
        notify("no function found at cursor; showing project entry points")
      end
    end

    if type(opts.on_ready) == "function" then
      opts.on_ready(index, focus_node)
    end

    local ui = load_ui()
    if ui then
      local valid_win = vim.api.nvim_win_is_valid(origin_win) and origin_win or vim.api.nvim_get_current_win()
      local valid_buf = vim.api.nvim_buf_is_valid(origin_buf) and origin_buf or vim.api.nvim_win_get_buf(valid_win)
      state.session = ui.open(index, {
        origin_win = valid_win,
        origin_buf = valid_buf,
        root_node_ids = root_node_ids,
        mode = opts.mode,
        show_external = opts.show_external,
        filter = opts.filter,
      })
    end
  end)

  state.pending = handle and { handle = handle, opts = pending_opts }
  return handle
end

function M.open_cursor(opts)
  return M.open(vim.tbl_extend("force", opts or {}, { cursor = true }))
end

function M.refresh(opts)
  opts = opts or {}
  local ui = load_ui()
  if not ui then
    return nil
  end
  if ui.is_open() then
    return ui.refresh(opts)
  end

  local refresh_opts = vim.tbl_extend("force", opts, { no_cache = true })
  if type(refresh_opts.root) ~= "string" or refresh_opts.root == "" then
    if state.pending then
      refresh_opts = vim.tbl_extend("keep", refresh_opts, state.pending.opts)
    else
      -- A named, regular buffer decides the root; otherwise reuse the last scanned root.
      local buf = refresh_opts.bufnr or vim.api.nvim_get_current_buf()
      local name = vim.api.nvim_buf_is_valid(buf) and vim.bo[buf].buftype == "" and vim.api.nvim_buf_get_name(buf) or ""
      local is_file = name ~= "" and not name:match("^[%w+.-]+://")
      refresh_opts.root = (not is_file and state.last_index and state.last_index.root) or cli.find_root(buf)
    end
  end
  return M.open(refresh_opts)
end

return M
