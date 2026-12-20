local cli = require("viz.cli")
local config = require("viz.config")

local M = {}

local state = {
  pending_scan = nil,
  pending_opts = nil,
  scan_seq = 0,
  last_root = nil,
  last_index = nil,
}

local function notify(msg, level)
  vim.notify("viz: " .. msg, level or vim.log.levels.INFO)
end

local function load_ui()
  local ok, ui = pcall(require, "viz.ui")
  if ok and type(ui) == "table" then
    return ui, nil
  end
  if not ok then
    local msg = tostring(ui)
    if msg:find("module 'viz%.ui' not found", 1, false) then
      return nil, nil
    end
    return nil, "failed to load viz.ui: " .. msg
  end
  return nil, nil
end

function M.setup(opts)
  return config.setup(opts)
end

function M.get_last_index()
  return state.last_index
end

function M.cancel_pending()
  state.scan_seq = state.scan_seq + 1
  state.pending_opts = nil
  if state.pending_scan then
    state.pending_scan:cancel()
    state.pending_scan = nil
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

  local root = opts.root
  if type(root) ~= "string" or root == "" then
    root = cli.find_root(origin_buf)
  else
    root = cli.realpath_or_norm(root) or root
  end

  M.cancel_pending()
  local seq = state.scan_seq
  state.pending_opts = {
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
    state.pending_scan = nil
    state.pending_opts = nil

    if err then
      if type(opts.on_error) == "function" then
        opts.on_error(err)
      else
        notify(err, vim.log.levels.ERROR)
      end
      return
    end

    state.last_root = index.root
    state.last_index = index

    local root_node_ids = nil
    local focus_node = nil
    if opts.cursor then
      focus_node = cli.find_node_at_cursor(index, origin_buf_path, cursor_line, cursor_col)
      if focus_node then
        root_node_ids = { focus_node.id }
      else
        notify("no function found at cursor; showing project entry points", vim.log.levels.INFO)
      end
    end

    if type(opts.on_ready) == "function" then
      opts.on_ready(index, focus_node)
    end

    local ui, ui_err = load_ui()
    if ui_err then
      notify(ui_err, vim.log.levels.ERROR)
      return
    end
    if ui and type(ui.open) == "function" then
      local valid_win = vim.api.nvim_win_is_valid(origin_win) and origin_win or vim.api.nvim_get_current_win()
      local valid_buf = vim.api.nvim_buf_is_valid(origin_buf) and origin_buf or vim.api.nvim_win_get_buf(valid_win)
      ui.open(index, {
        origin_win = valid_win,
        origin_buf = valid_buf,
        root_node_ids = root_node_ids,
        mode = opts.mode,
        show_external = opts.show_external,
        filter = opts.filter,
      })
    elseif type(opts.on_ready) ~= "function" then
      local edge_count = #(index.graph.edges or {})
      notify(
        string.format(
          "scanned %s (%d nodes, %d edges, %d entry points)",
          index.root,
          #index.all_project_nodes,
          edge_count,
          #index.entry_points
        ),
        vim.log.levels.INFO
      )
    end
  end)

  state.pending_scan = handle
  return handle
end

function M.open_cursor(opts)
  return M.open(vim.tbl_extend("force", opts or {}, { cursor = true }))
end

function M.refresh(opts)
  opts = opts or {}
  local ui, ui_err = load_ui()
  if ui_err then
    notify(ui_err, vim.log.levels.ERROR)
    return nil
  end
  if ui and type(ui.is_open) == "function" and ui.is_open() and type(ui.refresh) == "function" then
    return ui.refresh(opts)
  end
  local refresh_opts = vim.tbl_extend("force", opts, { no_cache = true })
  if type(refresh_opts.root) ~= "string" or refresh_opts.root == "" then
    if state.pending_scan and state.pending_opts then
      refresh_opts = vim.tbl_extend("keep", refresh_opts, state.pending_opts)
    else
      local cur_buf = refresh_opts.bufnr or vim.api.nvim_get_current_buf()
      local is_normal_buf = vim.api.nvim_buf_is_valid(cur_buf) and vim.bo[cur_buf].buftype == ""
      local buf_name = is_normal_buf and vim.api.nvim_buf_get_name(cur_buf) or ""
      if buf_name ~= "" and not buf_name:match("^[%w+.-]+://") then
        refresh_opts.root = cli.find_root(cur_buf)
      elseif state.last_root then
        refresh_opts.root = state.last_root
      else
        refresh_opts.root = cli.find_root(cur_buf)
      end
    end
  end
  return M.open(refresh_opts)
end

return M
