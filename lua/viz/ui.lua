local cli = require("viz.cli")
local config = require("viz.config")
local tree_mod = require("viz.tree")

local M = {}

local uv = vim.uv or vim.loop

local NS_TREE = vim.api.nvim_create_namespace("viz_tree")
local NS_PREVIEW = vim.api.nvim_create_namespace("viz_preview")
local AUGROUP_NAME = "VizUI"
local MAX_PREVIEW_BYTES = 2 * 1024 * 1024

local HIGHLIGHT_LINKS = {
  VizGlyph = "Directory",
  VizNodeName = "Function",
  VizExternal = "Comment",
  VizCycle = "DiagnosticWarn",
  VizLocation = "Comment",
  VizHeuristic = "DiagnosticHint",
  VizLspTag = "DiagnosticInfo",
  VizCount = "Number",
  VizPreviewLine = "Visual",
  VizTitle = "Title",
  VizBorder = "FloatBorder",
}

local WIN_OPTS = {
  cursorline = true,
  wrap = false,
  relativenumber = false,
  signcolumn = "no",
  foldenable = false,
  winhl = "FloatBorder:VizBorder,FloatTitle:VizTitle",
  winfixbuf = true,
}

-- Longest first; the first one that fits the tree pane width wins.
local TREE_FOOTERS = {
  " l:expand  h:collapse  <CR>:jump  o/i:dir  e:ext  /:filter  r:refresh  q:quit ",
  " l/h:fold <CR>:jump o/i e / r q ",
}

local session = nil

-- Row highlights are drawn per visible line instead of stored as extmarks for every row.
vim.api.nvim_set_decoration_provider(NS_TREE, {
  on_win = function(_, _, buf)
    return session ~= nil and buf == session.tree_buf
  end,
  on_line = function(_, _, buf, line)
    local row = session.rows[line + 1]
    for _, hl in ipairs(row and tree_mod.highlights(row) or {}) do
      pcall(vim.api.nvim_buf_set_extmark, buf, NS_TREE, line, hl[2], { end_col = hl[3], hl_group = hl[1], ephemeral = true })
    end
  end,
})

local function resolve_dim(spec, total, min_val)
  local val = math.floor(spec <= 1 and total * spec or spec)
  return math.max(math.min(val, total), math.min(min_val, total))
end

function M.compute_layout(cfg, border)
  local win_cfg = (cfg or config.get()).window
  border = border or win_cfg.border
  if type(border) ~= "string" and type(border) ~= "table" then
    border = "rounded" -- Neovim would accept `false` or a number and draw no border
  end
  local has_frame = border ~= "none" and border ~= ""
  local pad = has_frame and 2 or 0
  local gap = 1

  local total_cols = math.max(10, vim.o.columns)
  local status_h = vim.o.laststatus > 0 and 1 or 0
  local avail_lines = math.max(4, vim.o.lines - vim.o.cmdheight - status_h)

  local outer_w = resolve_dim(win_cfg.width, total_cols, 24)
  local outer_h = resolve_dim(win_cfg.height, avail_lines, 6)
  local row = math.max(0, math.floor((avail_lines - outer_h) / 2))
  local col = math.max(0, math.floor((total_cols - outer_w) / 2))

  local inner_h = math.max(1, outer_h - pad)
  local inner_w = math.max(2, outer_w - pad * 2 - gap)
  local tree_w = math.max(1, math.floor(inner_w * win_cfg.tree_ratio))
  local preview_col = col + tree_w + pad + gap
  -- Keep the right pane inside the screen even on very narrow terminals.
  local preview_w = math.max(1, math.min(inner_w - tree_w, total_cols - preview_col - pad))

  return {
    border = border,
    has_frame = has_frame,
    tree = { relative = "editor", row = row, col = col, width = tree_w, height = inner_h },
    preview = { relative = "editor", row = row, col = preview_col, width = preview_w, height = inner_h },
  }
end

local function tree_title(s)
  local t = s.tree
  return (" viz [%s]%s%s%s (%d) "):format(
    t.mode == "incoming" and "Incoming" or "Outgoing",
    s.refreshing and " [refreshing...]" or "",
    t.show_external and " [ext]" or "",
    t.filter ~= "" and (" [/" .. t.filter .. "]") or "",
    #s.rows
  )
end

local function apply_win_title(win, border, title, footer)
  if border == "none" then
    return
  end
  pcall(vim.api.nvim_win_set_config, win, {
    title = title,
    title_pos = "left",
    footer = footer or "",
    footer_pos = footer and "left" or nil,
  })
end

local function refresh_tree_title(s)
  local footer
  for _, text in ipairs(TREE_FOOTERS) do
    if s.layout.tree.width >= #text then
      footer = text
      break
    end
  end
  apply_win_title(s.tree_win, s.layout.border, tree_title(s), footer)
end

-- Replaces lines [first, last) (0-based) of `buf`; -1 for `last` means the end.
local function set_lines(buf, first, last, lines)
  vim.bo[buf].modifiable = true
  vim.api.nvim_buf_set_lines(buf, first, last, false, lines)
  vim.bo[buf].modifiable = false
end

local function single_line(text)
  return (text:gsub("[\r\n]+", " "))
end

-- Returns lines and filetype, or nil and an error message.
local function read_preview_file(s, abs_path)
  -- A buffer with unsaved edits wins over the file on disk.
  for _, buf in ipairs(vim.api.nvim_list_bufs()) do
    if vim.api.nvim_buf_is_loaded(buf) and vim.api.nvim_buf_get_name(buf) == abs_path and vim.bo[buf].modified then
      return vim.api.nvim_buf_get_lines(buf, 0, -1, false), vim.bo[buf].filetype, buf
    end
  end

  local cached = s.file_cache[abs_path]
  if cached then
    return cached.lines, cached.ft
  end

  local st = uv.fs_stat(abs_path)
  if not st or st.type ~= "file" then
    return nil, "File not found: " .. abs_path
  end
  if st.size > MAX_PREVIEW_BYTES then
    return nil, string.format("File too large to preview (%d bytes)", st.size)
  end

  local fd, open_err = uv.fs_open(abs_path, "r", 438)
  if not fd then
    return nil, "Cannot open file: " .. tostring(open_err)
  end
  local data, read_err = uv.fs_read(fd, st.size, 0)
  uv.fs_close(fd)
  if not data then
    return nil, "Cannot read file: " .. tostring(read_err)
  end

  local lines = vim.split(data:gsub("\r\n", "\n"), "\n", { plain = true })
  if #lines > 1 and lines[#lines] == "" then
    lines[#lines] = nil
  end
  local ft = vim.filetype.match({ filename = abs_path }) or ""
  s.file_cache[abs_path] = { lines = lines, ft = ft }
  return lines, ft
end

local function apply_preview_syntax(buf, ft)
  pcall(vim.treesitter.stop, buf)
  if ft == "" then
    vim.bo[buf].syntax = ""
  elseif not pcall(vim.treesitter.start, buf, vim.treesitter.language.get_lang(ft) or ft) then
    vim.bo[buf].syntax = ft
  end
end

local function set_preview_placeholder(s, title, lines)
  s.preview_key = nil
  s.preview_file = nil
  vim.api.nvim_buf_clear_namespace(s.preview_buf, NS_PREVIEW, 0, -1)
  pcall(vim.treesitter.stop, s.preview_buf)
  vim.bo[s.preview_buf].syntax = ""
  set_lines(s.preview_buf, 0, -1, vim.tbl_map(single_line, lines))
  apply_win_title(s.preview_win, s.layout.border, single_line(title))
end

local function cursor_row(s)
  if not vim.api.nvim_win_is_valid(s.tree_win) then
    return nil, 1
  end
  local line = vim.api.nvim_win_get_cursor(s.tree_win)[1]
  return s.rows[line], line
end

-- Where a row points to: its own definition, or else the call site of its edge.
-- Returns file, line, col (1-based, defaulted) and whether it is the call site.
local function row_target(row)
  local node, edge = row.node, row.edge
  if not node.external and node.file and node.file ~= "" then
    return node.file, math.max(1, node.line or 1), math.max(1, node.col or 1), false
  elseif edge and edge.file and edge.file ~= "" then
    return edge.file, math.max(1, edge.line or 1), math.max(1, edge.col or 1), true
  end
end

local function update_preview(s)
  -- `:edit!` can swap a pane's buffer out without closing its window (no WinClosed).
  if
    not vim.api.nvim_win_is_valid(s.tree_win)
    or not vim.api.nvim_win_is_valid(s.preview_win)
    or not vim.api.nvim_buf_is_valid(s.preview_buf)
  then
    return
  end
  local row = cursor_row(s)
  if not row then
    local msg = s.tree.filter ~= "" and ("No symbols match filter: " .. s.tree.filter) or "No symbols in call graph."
    return set_preview_placeholder(s, " Preview ", { msg })
  end

  local rel, target_line, _, call_site = row_target(row)
  if not rel then
    return set_preview_placeholder(s, " External ", {
      "External symbol: " .. row.node.qualified_name,
      "",
      "No local source file is associated with this symbol.",
    })
  end
  local suffix = call_site and (" (call site -> " .. row.node.qualified_name .. ")") or ""

  local abs_path = s.tree.index.root .. "/" .. rel
  local key = abs_path .. ":" .. target_line .. suffix
  if s.preview_key == key then
    return
  end

  local lines, ft_or_err, unsaved_buf = read_preview_file(s, abs_path)
  if not lines then
    return set_preview_placeholder(s, " " .. rel .. " ", { ft_or_err })
  end
  if unsaved_buf then
    target_line = cli.map_line(unsaved_buf, target_line, true) -- the scan saw the saved file
  end

  if s.preview_file ~= abs_path then
    set_lines(s.preview_buf, 0, -1, lines)
    apply_preview_syntax(s.preview_buf, ft_or_err)
    s.preview_file = abs_path
  end

  local line = math.min(target_line, #lines)
  vim.api.nvim_buf_clear_namespace(s.preview_buf, NS_PREVIEW, 0, -1)
  vim.api.nvim_buf_set_extmark(s.preview_buf, NS_PREVIEW, line - 1, 0, {
    line_hl_group = "VizPreviewLine",
    priority = 200,
  })
  pcall(vim.api.nvim_win_set_cursor, s.preview_win, { line, 0 })
  pcall(vim.api.nvim_win_call, s.preview_win, function()
    vim.cmd("normal! zz")
  end)

  apply_win_title(s.preview_win, s.layout.border, " " .. rel .. ":" .. line .. suffix .. " ")
  s.preview_key = key
end

-- Moves the cursor to `target_line`, else to the row with `target_path`, else keeps `prev_line`;
-- then updates the title and the preview.
local function place_cursor(s, target_line, target_path, prev_line)
  if not target_line and target_path then
    for i, row in ipairs(s.rows) do
      if row.path_key == target_path then
        target_line = i
        break
      end
    end
  end
  local count = vim.api.nvim_buf_line_count(s.tree_buf)
  pcall(vim.api.nvim_win_set_cursor, s.tree_win, { math.min(math.max(1, target_line or prev_line), count), 0 })

  refresh_tree_title(s)
  update_preview(s)
end

-- Redraws the whole tree and moves the cursor to `target_line`, else to the row with
-- `target_path` (default: the row under the cursor), else keeps the line number.
local function render_tree(s, target_line, target_path)
  if not vim.api.nvim_buf_is_valid(s.tree_buf) or not vim.api.nvim_win_is_valid(s.tree_win) then
    return
  end
  local prev_row, prev_line = cursor_row(s)

  local rows, lines = tree_mod.render(s.tree)
  s.rows = rows
  if #lines == 0 then
    lines = {
      s.tree.filter ~= "" and ("  (no matches for '" .. s.tree.filter .. "' — press <C-l> to clear)")
        or "  (empty call graph)",
    }
  end
  set_lines(s.tree_buf, 0, -1, lines)
  place_cursor(s, target_line, target_path or (prev_row and prev_row.path_key), prev_line)
end

-- Rewrites only the rows of line `i` and below that changed when that row was expanded or collapsed.
local function patch_row(s, i)
  local old_n, new_n = tree_mod.update_row(s.tree, s.rows, i)
  local lines = {}
  for k = i, i + new_n do
    lines[#lines + 1] = s.rows[k].text
  end
  set_lines(s.tree_buf, i - 1, i + old_n, lines)
end

local function lsp_want_key(mode, row)
  return mode .. "\0" .. row.path_key
end

local function cancel_lsp_handles(s)
  for handle in pairs(s.lsp_handles) do
    pcall(handle.cancel)
  end
  s.lsp_handles = {}
end

local enrich_expanded

-- Asks the language server for `row`'s edges; the row is expanded once they arrive.
local function maybe_enrich_lsp(s, row)
  if not config.get().lsp or row.node.external or row.is_cycle then
    return
  end
  local lsp = require("viz.lsp")
  local tree, mode, node_id = s.tree, s.tree.mode, row.node_id
  if tree_mod.has_lsp_edges(tree, mode, node_id) then
    return
  end
  local key = lsp_want_key(mode, row)
  s.lsp_want_expand[key] = true
  if tree_mod.is_lsp_pending(tree, mode, node_id) then
    return
  end
  tree_mod.mark_lsp_pending(tree, mode, node_id)

  local index = tree.index
  local handle
  local ok, res = pcall(lsp.enrich_node, index, row.node, mode, function(edges)
    if handle then
      s.lsp_handles[handle] = nil
    end
    -- Ignore results for a closed session or a graph that was refreshed meanwhile.
    if session ~= s or tree.index ~= index then
      return
    end
    tree_mod.set_lsp_edges(tree, mode, node_id, edges)
    local has_edges = edges and #edges > 0
    -- The reply serves every path that wanted this node expanded while it was pending.
    local prefix, tail = mode .. "\0", "\0" .. node_id
    for want in pairs(s.lsp_want_expand) do
      local path = vim.startswith(want, prefix) and want:sub(#prefix + 1)
      if path and (path == node_id or path:sub(-#tail) == tail) then
        s.lsp_want_expand[want] = nil
        if has_edges and tree.mode == mode then
          tree.expanded[path] = true
        end
      end
    end
    -- An empty answer changes nothing on screen.
    if not has_edges then
      return
    end
    -- New edges can change children and roots anywhere, so redraw everything (once per node and mode),
    -- then ask about the rows this reply brought on screen; the others were asked when they appeared.
    local shown = {}
    for _, r in ipairs(s.rows) do
      shown[r.path_key] = true
    end
    render_tree(s)
    enrich_expanded(s, shown)
  end)
  if not ok then
    tree_mod.set_lsp_edges(tree, mode, node_id, nil)
    s.lsp_want_expand[key] = nil
    vim.notify("viz: LSP enrichment failed: " .. tostring(res), vim.log.levels.WARN)
  elseif res then
    handle = res
    s.lsp_handles[handle] = true
  end
end

-- Asks the server about every shown row that is expanded and has no LSP edges yet, except rows
-- whose path is in `skip`.
function enrich_expanded(s, skip)
  for _, row in ipairs(s.rows) do
    if s.tree.expanded[row.path_key] and not (skip and skip[row.path_key]) then
      maybe_enrich_lsp(s, row)
    end
  end
end

function M.close()
  local s = session
  if not s then
    return
  end
  session = nil

  cancel_lsp_handles(s)
  if s.pending_refresh then
    s.pending_refresh:cancel()
  end
  pcall(vim.api.nvim_del_augroup_by_name, AUGROUP_NAME)

  -- Each call is a no-op (error swallowed) when the window or buffer is already gone.
  pcall(vim.api.nvim_win_close, s.preview_win, true)
  pcall(vim.api.nvim_win_close, s.tree_win, true)
  pcall(vim.api.nvim_buf_delete, s.preview_buf, { force = true })
  pcall(vim.api.nvim_buf_delete, s.tree_buf, { force = true })
  -- Set the origin as its own tab's current window, without switching tabs: opening a modal in
  -- another tab must not pull the user back.
  pcall(function()
    vim.api.nvim_tabpage_set_win(vim.api.nvim_win_get_tabpage(s.origin_win), s.origin_win)
  end)
end

local function find_jump_window(s)
  local function usable(win)
    return win ~= s.tree_win
      and win ~= s.preview_win
      and vim.api.nvim_win_is_valid(win)
      and vim.api.nvim_win_get_config(win).relative == ""
      and not vim.wo[win].winfixbuf
  end
  if usable(s.origin_win) then
    return s.origin_win
  end
  for _, win in ipairs(vim.api.nvim_tabpage_list_wins(0)) do
    if usable(win) then
      return win
    end
  end
end

local function jump_to_current(s)
  local row = cursor_row(s)
  if not row then
    return
  end
  local rel, target_line, target_col = row_target(row)
  if not rel then
    vim.notify("viz: external symbol has no local source file", vim.log.levels.INFO)
    return
  end

  local abs_path = s.tree.index.root .. "/" .. rel
  local st = uv.fs_stat(abs_path)
  if not st or st.type ~= "file" then
    vim.notify("viz: file no longer exists on disk: " .. rel, vim.log.levels.WARN)
    return
  end

  local target_win = find_jump_window(s)
  M.close()

  local bufnr = vim.fn.bufadd(abs_path)
  vim.bo[bufnr].buflisted = true

  -- An empty buffer from a window we create is removed again once the file is shown.
  local empty_buf
  if not target_win or not vim.api.nvim_win_is_valid(target_win) then
    if not pcall(vim.cmd, "botright new") then
      vim.notify("viz: could not open window to jump to " .. rel, vim.log.levels.WARN)
      return
    end
    target_win = vim.api.nvim_get_current_win()
    local cur_buf = vim.api.nvim_win_get_buf(target_win)
    if cur_buf ~= bufnr and vim.api.nvim_buf_get_name(cur_buf) == "" and not vim.bo[cur_buf].modified then
      empty_buf = cur_buf
    end
  end

  vim.api.nvim_set_current_win(target_win)
  pcall(vim.cmd, "normal! m'")

  local ok_set, set_err = pcall(vim.api.nvim_win_set_buf, target_win, bufnr)
  if not ok_set and vim.api.nvim_win_get_buf(target_win) ~= bufnr and pcall(vim.cmd, "split") then
    -- The window refused the buffer switch (`nohidden` + modified, `winfixbuf`): use a new split.
    target_win = vim.api.nvim_get_current_win()
    ok_set, set_err = pcall(vim.api.nvim_win_set_buf, target_win, bufnr)
  end

  local shown = vim.api.nvim_win_get_buf(target_win) == bufnr
  if empty_buf and shown and vim.api.nvim_buf_is_valid(empty_buf) then
    pcall(vim.api.nvim_buf_delete, empty_buf, { force = true })
  end
  if not shown then
    vim.notify("viz: failed to jump to " .. rel .. ": " .. tostring(set_err), vim.log.levels.WARN)
    return
  end
  if not ok_set then
    vim.notify("viz: " .. tostring(set_err), vim.log.levels.WARN)
  end

  if vim.bo[bufnr].modified then
    target_line = cli.map_line(bufnr, target_line, true) -- the scan saw the saved file
  end
  local line = math.min(target_line, math.max(1, vim.api.nvim_buf_line_count(bufnr)))
  local line_text = vim.api.nvim_buf_get_lines(bufnr, line - 1, line, false)[1] or ""
  pcall(vim.api.nvim_win_set_cursor, target_win, { line, math.min(target_col - 1, #line_text) })
  pcall(vim.cmd, "normal! zz")
end

function M.refresh(opts)
  local s = session
  if not s then
    return nil
  end
  opts = opts or {}

  if s.pending_refresh then
    s.pending_refresh:cancel()
  end

  s.refreshing = true
  s.refresh_seq = s.refresh_seq + 1
  local seq = s.refresh_seq
  refresh_tree_title(s)

  s.pending_refresh = cli.scan({
    root = s.tree.index.root,
    no_cache = opts.no_cache,
    bin = opts.bin,
    timeout_ms = opts.timeout_ms,
  }, function(err, new_index)
    if session ~= s or seq ~= s.refresh_seq then
      return
    end
    s.pending_refresh = nil
    s.refreshing = false

    if err then
      refresh_tree_title(s)
      vim.notify("viz: " .. err, vim.log.levels.ERROR)
      return
    end

    cancel_lsp_handles(s)
    s.file_cache = {}
    s.preview_key = nil
    s.preview_file = nil
    s.lsp_want_expand = {}
    local prev_row = cursor_row(s)
    local remap = tree_mod.update_index(s.tree, new_index, prev_row and prev_row.path_key)
    render_tree(s, nil, remap and remap.cursor_path)
    if remap and remap.lost_cursor_root then
      vim.notify("viz: previous cursor function was removed; showing project entry points", vim.log.levels.INFO)
    end
    enrich_expanded(s)
  end)
  return s.pending_refresh
end

function M.is_open()
  return session ~= nil
    and vim.api.nvim_win_is_valid(session.tree_win)
    and vim.api.nvim_win_is_valid(session.preview_win)
end

function M.get_session()
  return session
end

local function scratch_buf(filetype)
  local buf = vim.api.nvim_create_buf(false, true)
  vim.bo[buf].buftype = "nofile"
  vim.bo[buf].bufhidden = "wipe"
  vim.bo[buf].swapfile = false
  vim.bo[buf].modifiable = false
  if filetype then
    vim.bo[buf].filetype = filetype
  end
  return buf
end

local function float_config(layout, pane, title)
  local win_cfg = vim.tbl_extend("force", layout[pane], { style = "minimal", border = layout.border })
  if layout.has_frame then
    win_cfg.title = title
    win_cfg.title_pos = "left"
  end
  return win_cfg
end

local function style_win(win, show_numbers)
  for name, val in pairs(WIN_OPTS) do
    vim.wo[win][name] = val
  end
  vim.wo[win].number = show_numbers
end

function M.open(index, opts)
  opts = opts or {}
  for group, target in pairs(HIGHLIGHT_LINKS) do
    vim.api.nvim_set_hl(0, group, { default = true, link = target })
  end

  -- Close any existing modal cleanly so floating windows never leak.
  M.close()

  local cfg = config.get()
  local km = cfg.keymaps
  local layout = M.compute_layout(cfg)

  local origin_win = opts.origin_win
  if not origin_win or not vim.api.nvim_win_is_valid(origin_win) then
    origin_win = vim.api.nvim_get_current_win()
  end

  local show_external = opts.show_external
  if show_external == nil then
    show_external = cfg.show_external
  end

  local tree = tree_mod.new(index, {
    mode = opts.mode,
    show_external = show_external,
    filter = opts.filter,
    root_node_ids = opts.root_node_ids,
  })

  local tree_buf = scratch_buf("viz_tree")
  local preview_buf = scratch_buf()
  local ok, preview_win, tree_win
  repeat
    ok, preview_win = pcall(vim.api.nvim_open_win, preview_buf, false, float_config(layout, "preview", " Preview "))
    tree_win = nil
    if ok then
      ok, tree_win = pcall(vim.api.nvim_open_win, tree_buf, true, float_config(layout, "tree", " viz "))
    end
    if ok then
      break
    end
    -- `tree_win` is only set when the preview opened and the tree failed.
    pcall(vim.api.nvim_win_close, tree_win and preview_win, true)
    -- A bad border fails the preview first, with an error that names it.
    if tree_win or layout.border == "rounded" or not tostring(preview_win):lower():find("border") then
      break
    end
    vim.notify("viz: " .. tostring(tree_win or preview_win) .. "; using the rounded border", vim.log.levels.WARN)
    layout = M.compute_layout(cfg, "rounded")
  until false
  if not ok then
    pcall(vim.api.nvim_buf_delete, tree_buf, { force = true })
    pcall(vim.api.nvim_buf_delete, preview_buf, { force = true })
    vim.notify(
      "viz: failed to open " .. (tree_win and "tree" or "preview") .. " window: " .. tostring(tree_win or preview_win),
      vim.log.levels.ERROR
    )
    return nil
  end
  style_win(tree_win, false)
  style_win(preview_win, true)
  vim.cmd.stopinsert() -- the panes are read-only; insert mode would swallow every key

  local s = {
    origin_win = origin_win,
    tree = tree,
    tree_buf = tree_buf,
    tree_win = tree_win,
    preview_buf = preview_buf,
    preview_win = preview_win,
    layout = layout,
    rows = {},
    file_cache = {},
    lsp_want_expand = {},
    lsp_handles = {},
    refreshing = false,
    refresh_seq = 0,
  }
  session = s

  local function bind(buf, name, desc, fn)
    local spec = km[name]
    for _, lhs in ipairs(type(spec) == "table" and spec or { spec }) do
      if type(lhs) == "string" and lhs ~= "" then
        vim.keymap.set("n", lhs, function()
          if session == s then
            fn()
          end
        end, { buffer = buf, nowait = true, silent = true, desc = "Viz: " .. desc })
      end
    end
  end

  local function switch_mode(mode)
    return function()
      if tree_mod.set_mode(s.tree, mode) then
        render_tree(s, 1)
        enrich_expanded(s)
      end
    end
  end

  bind(tree_buf, "toggle", "toggle expand/collapse", function()
    local row, line = cursor_row(s)
    if not row then
      return
    end
    local was_expanded = row.expanded == true
    local changed = tree_mod.toggle(s.tree, row)
    if was_expanded then
      s.lsp_want_expand[lsp_want_key(s.tree.mode, row)] = nil
    end
    if changed then
      patch_row(s, line)
      place_cursor(s, line)
    end
    if not was_expanded then
      maybe_enrich_lsp(s, row)
      -- Rows below that stayed expanded while this one was collapsed are back on screen.
      local i = line + 1
      while changed and s.rows[i] and s.rows[i].depth > row.depth do
        if s.tree.expanded[s.rows[i].path_key] then
          maybe_enrich_lsp(s, s.rows[i])
        end
        i = i + 1
      end
    end
  end)

  bind(tree_buf, "collapse", "collapse or jump to parent", function()
    local row = cursor_row(s)
    if row then
      s.lsp_want_expand[lsp_want_key(s.tree.mode, row)] = nil
    end
    local action, target = tree_mod.collapse_or_parent(s.tree, row)
    if action == "collapsed" then
      patch_row(s, target)
      place_cursor(s, target)
    elseif action == "parent" then
      pcall(vim.api.nvim_win_set_cursor, s.tree_win, { target, 0 })
      update_preview(s)
    end
  end)

  bind(tree_buf, "jump", "jump to definition", function()
    jump_to_current(s)
  end)
  bind(tree_buf, "outgoing", "outgoing calls", switch_mode("outgoing"))
  bind(tree_buf, "incoming", "incoming calls", switch_mode("incoming"))

  bind(tree_buf, "toggle_external", "toggle external calls", function()
    tree_mod.toggle_external(s.tree)
    render_tree(s)
    enrich_expanded(s)
  end)

  bind(tree_buf, "filter", "filter symbols", function()
    vim.ui.input({ prompt = "Viz filter: ", default = s.tree.filter }, function(input)
      if session == s and input ~= nil then
        tree_mod.set_filter(s.tree, input)
        render_tree(s, 1)
        enrich_expanded(s)
      end
    end)
  end)

  bind(tree_buf, "clear_filter", "clear filter", function()
    if tree_mod.set_filter(s.tree, "") then
      render_tree(s, 1)
      enrich_expanded(s)
    end
  end)

  bind(tree_buf, "refresh", "refresh call graph", function()
    M.refresh()
  end)
  bind(tree_buf, "close", "close", M.close)
  bind(preview_buf, "close", "close", M.close)

  local augroup = vim.api.nvim_create_augroup(AUGROUP_NAME, { clear = true })
  vim.api.nvim_create_autocmd("CursorMoved", {
    group = augroup,
    buffer = tree_buf,
    callback = function()
      if session == s then
        update_preview(s)
      end
    end,
  })

  vim.api.nvim_create_autocmd("VimResized", {
    group = augroup,
    callback = function()
      if session ~= s then
        return
      end
      s.layout = M.compute_layout(config.get(), s.layout.border)
      pcall(vim.api.nvim_win_set_config, s.tree_win, s.layout.tree)
      pcall(vim.api.nvim_win_set_config, s.preview_win, s.layout.preview)
      refresh_tree_title(s)
    end,
  })

  vim.api.nvim_create_autocmd("WinClosed", {
    group = augroup,
    callback = function(ev)
      local closed_win = tonumber(ev.match)
      if session == s and (closed_win == s.tree_win or closed_win == s.preview_win) then
        M.close()
      end
    end,
  })

  render_tree(s, 1)
  enrich_expanded(s)
  return s
end

return M
