local cli = require("viz.cli")
local config = require("viz.config")
local tree_mod = require("viz.tree")

local M = {}

local uv = vim.uv or vim.loop

local NS_TREE = vim.api.nvim_create_namespace("viz_tree")
local NS_PREVIEW = vim.api.nvim_create_namespace("viz_preview")
local AUGROUP_NAME = "VizUI"
local MAX_PREVIEW_BYTES = 2 * 1024 * 1024

local session = nil

local function setup_highlights()
  local links = {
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
  for group, target in pairs(links) do
    vim.api.nvim_set_hl(0, group, { default = true, link = target })
  end
end

local function is_valid_border_char(val)
  if type(val) ~= "string" then
    return false
  end
  return vim.fn.strchars(val) <= 1 and vim.fn.strdisplaywidth(val) <= 1
end

local function normalize_border(border)
  if type(border) == "string" then
    local allowed = {
      none = true,
      single = true,
      double = true,
      rounded = true,
      solid = true,
      shadow = true,
    }
    if allowed[border] then
      return border
    end
  elseif type(border) == "table" and (#border == 1 or #border == 2 or #border == 4 or #border == 8) then
    local valid = true
    for i = 1, #border do
      local item = border[i]
      if type(item) == "string" then
        if not is_valid_border_char(item) then
          valid = false
          break
        end
      elseif type(item) == "table" then
        if not is_valid_border_char(item[1]) or (item[2] ~= nil and type(item[2]) ~= "string") then
          valid = false
          break
        end
      else
        valid = false
        break
      end
    end
    if valid then
      return border
    end
  end
  return "rounded"
end

local function border_has_frame(border)
  return border ~= "none"
end

local function resolve_dim(spec, total, min_val)
  local val
  if type(spec) ~= "number" or spec ~= spec or spec <= 0 then
    val = math.floor(total * 0.8)
  elseif spec <= 1 then
    val = math.floor(total * spec)
  else
    val = math.floor(spec)
  end
  if val > total then
    val = total
  end
  if val < min_val then
    val = math.min(min_val, total)
  end
  return math.max(1, val)
end

function M.compute_layout(cfg)
  cfg = cfg or config.get()
  local win_cfg = cfg.window or config.defaults.window
  local border = normalize_border(win_cfg.border)
  local has_frame = border_has_frame(border)
  local pad_w = has_frame and 2 or 0
  local pad_h = has_frame and 2 or 0
  local gap = has_frame and 1 or 1

  local total_cols = math.max(10, vim.o.columns)
  local status_h = vim.o.laststatus > 0 and 1 or 0
  local avail_lines = math.max(4, vim.o.lines - vim.o.cmdheight - status_h)

  local outer_w = resolve_dim(win_cfg.width, total_cols, 24)
  local outer_h = resolve_dim(win_cfg.height, avail_lines, 6)

  local start_col = math.max(0, math.floor((total_cols - outer_w) / 2))
  local start_row = math.max(0, math.floor((avail_lines - outer_h) / 2))

  local inner_h = math.max(1, outer_h - pad_h)
  local usable_inner_w = math.max(2, outer_w - (pad_w * 2) - gap)
  local ratio = win_cfg.tree_ratio or 0.42
  local tree_w = math.max(1, math.floor(usable_inner_w * ratio))
  local preview_w = math.max(1, usable_inner_w - tree_w)

  -- Ensure right pane stays inside total_cols even on very narrow terminals.
  local preview_col = start_col + tree_w + pad_w + gap
  if preview_col + preview_w + pad_w > total_cols then
    local overflow = (preview_col + preview_w + pad_w) - total_cols
    preview_w = math.max(1, preview_w - overflow)
  end

  return {
    border = border,
    has_frame = has_frame,
    tree = {
      relative = "editor",
      row = start_row,
      col = start_col,
      width = tree_w,
      height = inner_h,
    },
    preview = {
      relative = "editor",
      row = start_row,
      col = preview_col,
      width = preview_w,
      height = inner_h,
    },
  }
end

local function make_tree_title(s)
  local mode_label = s.tree.mode == "incoming" and "Incoming" or "Outgoing"
  local parts = { " viz [" .. mode_label .. "]" }
  if s.refreshing then
    parts[#parts + 1] = " [refreshing...]"
  end
  if s.tree.show_external then
    parts[#parts + 1] = " [ext]"
  end
  if s.tree.filter ~= "" then
    parts[#parts + 1] = " [/" .. s.tree.filter .. "]"
  end
  parts[#parts + 1] = " (" .. tostring(#s.rows) .. ") "
  return table.concat(parts)
end

local function make_tree_footer(width)
  local full = " l:expand  h:collapse  <CR>:jump  o/i:dir  e:ext  /:filter  r:refresh  q:quit "
  if width >= #full then
    return full
  end
  local short = " l/h:fold <CR>:jump o/i e / r q "
  if width >= #short then
    return short
  end
  return nil
end

local function apply_win_title(win, border, title, footer)
  if not vim.api.nvim_win_is_valid(win) or not border_has_frame(border) then
    return
  end
  local cfg = {
    title = title,
    title_pos = "left",
  }
  if footer then
    cfg.footer = footer
    cfg.footer_pos = "left"
  else
    cfg.footer = ""
  end
  pcall(vim.api.nvim_win_set_config, win, cfg)
end

local function find_loaded_buffer_exact(abs_path)
  for _, bufnr in ipairs(vim.api.nvim_list_bufs()) do
    if vim.api.nvim_buf_is_loaded(bufnr) and vim.api.nvim_buf_get_name(bufnr) == abs_path then
      return bufnr
    end
  end
  return -1
end

local function read_preview_file(s, abs_path)
  -- If file is currently loaded in a Neovim buffer with unsaved edits, show live buffer lines.
  local existing_buf = find_loaded_buffer_exact(abs_path)
  if existing_buf ~= -1 and vim.bo[existing_buf].modified then
    local lines = vim.api.nvim_buf_get_lines(existing_buf, 0, -1, false)
    local ft = vim.bo[existing_buf].filetype
    return lines, ft, nil
  end

  local cached = s.file_cache[abs_path]
  if cached then
    return cached.lines, cached.ft, nil
  end

  local st = uv.fs_stat(abs_path)
  if not st or st.type ~= "file" then
    return nil, nil, "File not found: " .. abs_path
  end
  if st.size > MAX_PREVIEW_BYTES then
    return nil, nil, string.format("File too large to preview (%d bytes)", st.size)
  end

  local fd, open_err = uv.fs_open(abs_path, "r", 438)
  if not fd then
    return nil, nil, "Cannot open file: " .. tostring(open_err)
  end
  local data, read_err = uv.fs_read(fd, st.size, 0)
  pcall(uv.fs_close, fd)
  if not data then
    return nil, nil, "Cannot read file: " .. tostring(read_err)
  end

  data = data:gsub("\r\n", "\n")
  local lines = vim.split(data, "\n", { plain = true })
  if #lines > 1 and lines[#lines] == "" then
    lines[#lines] = nil
  end
  local ft = vim.filetype.match({ filename = abs_path }) or ""
  s.file_cache[abs_path] = { lines = lines, ft = ft }
  return lines, ft, nil
end

local function apply_preview_syntax(buf, ft)
  pcall(vim.treesitter.stop, buf)
  if type(ft) ~= "string" or ft == "" then
    vim.bo[buf].syntax = ""
    return
  end
  local lang = vim.treesitter.language.get_lang(ft) or ft
  local ok_ts = pcall(vim.treesitter.start, buf, lang)
  if not ok_ts then
    vim.bo[buf].syntax = ft
  end
end

local function sanitize_single_line(s)
  if type(s) ~= "string" then
    return ""
  end
  return (s:gsub("[\r\n]+", " "))
end

local function set_preview_placeholder(s, title, lines)
  if not s or not vim.api.nvim_buf_is_valid(s.preview_buf) then
    return
  end
  s.preview_key = nil
  s.preview_file = nil
  local clean_lines = {}
  for i, line in ipairs(lines) do
    clean_lines[i] = sanitize_single_line(line)
  end
  vim.api.nvim_buf_clear_namespace(s.preview_buf, NS_PREVIEW, 0, -1)
  pcall(vim.treesitter.stop, s.preview_buf)
  vim.bo[s.preview_buf].syntax = ""
  vim.bo[s.preview_buf].modifiable = true
  vim.api.nvim_buf_set_lines(s.preview_buf, 0, -1, false, clean_lines)
  vim.bo[s.preview_buf].modifiable = false
  apply_win_title(s.preview_win, s.layout.border, sanitize_single_line(title), nil)
end

local function update_preview(s)
  if not s or not vim.api.nvim_win_is_valid(s.tree_win) or not vim.api.nvim_win_is_valid(s.preview_win) then
    return
  end
  if not vim.api.nvim_buf_is_valid(s.preview_buf) then
    return
  end

  local cur_line = vim.api.nvim_win_get_cursor(s.tree_win)[1]
  local row = s.rows[cur_line]
  if not row then
    local msg = s.tree.filter ~= "" and ("No symbols match filter: " .. s.tree.filter) or "No symbols in call graph."
    set_preview_placeholder(s, " Preview ", { msg })
    return
  end

  local node = row.node
  local target_rel = nil
  local target_line = 1
  local title_suffix = ""

  if not node.external and node.file and node.file ~= "" then
    target_rel = node.file
    target_line = math.max(1, node.line or 1)
  elseif row.edge and row.edge.file and row.edge.file ~= "" then
    target_rel = row.edge.file
    target_line = math.max(1, row.edge.line or 1)
    title_suffix = " (call site -> " .. node.qualified_name .. ")"
  else
    set_preview_placeholder(s, " External ", {
      "External symbol: " .. node.qualified_name,
      "",
      "No local source file is associated with this symbol.",
    })
    return
  end

  local abs_path = s.tree.index.root .. "/" .. target_rel
  local key = abs_path .. ":" .. tostring(target_line) .. title_suffix
  if s.preview_key == key then
    return
  end

  local lines, ft, err = read_preview_file(s, abs_path)
  if err or not lines then
    set_preview_placeholder(s, " " .. target_rel .. " ", { err or ("Cannot preview " .. target_rel) })
    return
  end

  if #lines == 0 then
    lines = { "" }
  end

  local same_file = s.preview_file == abs_path
  if not same_file then
    vim.bo[s.preview_buf].modifiable = true
    vim.api.nvim_buf_set_lines(s.preview_buf, 0, -1, false, lines)
    vim.bo[s.preview_buf].modifiable = false
    apply_preview_syntax(s.preview_buf, ft)
    s.preview_file = abs_path
  end

  local clamped_line = math.min(math.max(1, target_line), #lines)
  vim.api.nvim_buf_clear_namespace(s.preview_buf, NS_PREVIEW, 0, -1)
  vim.api.nvim_buf_set_extmark(s.preview_buf, NS_PREVIEW, clamped_line - 1, 0, {
    line_hl_group = "VizPreviewLine",
    priority = 200,
  })

  pcall(vim.api.nvim_win_set_cursor, s.preview_win, { clamped_line, 0 })
  pcall(vim.api.nvim_win_call, s.preview_win, function()
    vim.cmd("normal! zz")
  end)

  local title = " " .. target_rel .. ":" .. tostring(clamped_line) .. title_suffix .. " "
  apply_win_title(s.preview_win, s.layout.border, title, nil)
  s.preview_key = key
end

local function render_tree(s, target_line, target_path_override)
  if not s or not vim.api.nvim_buf_is_valid(s.tree_buf) or not vim.api.nvim_win_is_valid(s.tree_win) then
    return
  end

  local prev_line = vim.api.nvim_win_get_cursor(s.tree_win)[1]
  local prev_row = s.rows and s.rows[prev_line] or nil
  local prev_path = target_path_override or (prev_row and prev_row.path_key or nil)

  local rows, lines = tree_mod.render(s.tree)
  s.rows = rows

  local display_lines = lines
  if #display_lines == 0 then
    if s.tree.filter ~= "" then
      display_lines = { "  (no matches for '" .. s.tree.filter .. "' — press <C-l> to clear)" }
    else
      display_lines = { "  (empty call graph)" }
    end
  end

  vim.bo[s.tree_buf].modifiable = true
  vim.api.nvim_buf_set_lines(s.tree_buf, 0, -1, false, display_lines)
  vim.bo[s.tree_buf].modifiable = false

  vim.api.nvim_buf_clear_namespace(s.tree_buf, NS_TREE, 0, -1)
  for i, row in ipairs(rows) do
    for _, hl in ipairs(row.highlights) do
      pcall(vim.api.nvim_buf_set_extmark, s.tree_buf, NS_TREE, i - 1, hl[2], {
        end_col = hl[3],
        hl_group = hl[1],
      })
    end
  end

  local next_line = target_line
  if not next_line and prev_path then
    for i, row in ipairs(rows) do
      if row.path_key == prev_path then
        next_line = i
        break
      end
    end
  end
  next_line = math.min(math.max(1, next_line or prev_line), #display_lines)
  pcall(vim.api.nvim_win_set_cursor, s.tree_win, { next_line, 0 })

  local footer = make_tree_footer(s.layout.tree.width)
  apply_win_title(s.tree_win, s.layout.border, make_tree_title(s), footer)
  update_preview(s)
end

local function is_usable_jump_window(win, tree_win, preview_win)
  if not win or win == tree_win or win == preview_win or not vim.api.nvim_win_is_valid(win) then
    return false
  end
  local wcfg = vim.api.nvim_win_get_config(win)
  if wcfg.relative ~= "" then
    return false
  end
  local ok_fix, fixed = pcall(function()
    return vim.wo[win].winfixbuf
  end)
  if ok_fix and fixed then
    return false
  end
  return true
end

local function find_jump_window(origin_win, tree_win, preview_win)
  if is_usable_jump_window(origin_win, tree_win, preview_win) then
    return origin_win
  end
  for _, win in ipairs(vim.api.nvim_tabpage_list_wins(0)) do
    if is_usable_jump_window(win, tree_win, preview_win) then
      return win
    end
  end
  return nil
end

local function cancel_lsp_handles(s)
  if not s or not s.pending_lsp_handles then
    return
  end
  for handle in pairs(s.pending_lsp_handles) do
    if type(handle) == "table" and type(handle.cancel) == "function" then
      pcall(handle.cancel)
    end
  end
  s.pending_lsp_handles = {}
end

local function lsp_expand_key(mode, path_key)
  return mode .. "\0" .. path_key
end

local function maybe_enrich_lsp(s, row, want_expand)
  if not s or not row or not config.get().lsp then
    return
  end
  if row.node.external or row.is_cycle then
    return
  end
  local ok_lsp, lsp_mod = pcall(require, "viz.lsp")
  if not ok_lsp or type(lsp_mod) ~= "table" or type(lsp_mod.enrich_node) ~= "function" then
    return
  end
  local mode = s.tree.mode
  if tree_mod.has_lsp_queried(s.tree, mode, row.node_id) then
    return
  end
  local exp_key = lsp_expand_key(mode, row.path_key)
  if want_expand then
    s.lsp_want_expand[exp_key] = true
  end
  if tree_mod.is_lsp_pending(s.tree, mode, row.node_id) then
    return
  end
  tree_mod.mark_lsp_pending(s.tree, mode, row.node_id)
  local current_session = s
  local req_index = s.tree.index
  local handle_ref = nil
  local ok_call, handle_or_err = pcall(lsp_mod.enrich_node, req_index, row.node, mode, function(edges, meta)
    if handle_ref and current_session.pending_lsp_handles then
      current_session.pending_lsp_handles[handle_ref] = nil
    end
    if session ~= current_session or current_session.closing or current_session.tree.index ~= req_index then
      return
    end
    if type(meta) == "table" and meta.timed_out then
      -- Timed-out requests are retryable once the language server finishes indexing.
      tree_mod.clear_lsp_pending(current_session.tree, mode, row.node_id)
      current_session.lsp_want_expand[exp_key] = nil
      return
    end
    tree_mod.set_lsp_edges(current_session.tree, mode, row.node_id, edges)
    local should_expand = current_session.lsp_want_expand[exp_key] == true
    current_session.lsp_want_expand[exp_key] = nil
    if should_expand and edges and #edges > 0 and current_session.tree.mode == mode then
      current_session.tree.expanded[row.path_key] = true
    end
    render_tree(current_session)
  end)
  if not ok_call then
    if current_session.tree.index == req_index then
      tree_mod.set_lsp_edges(current_session.tree, mode, row.node_id, nil)
      current_session.lsp_want_expand[exp_key] = nil
    end
    vim.notify("viz: LSP enrichment failed: " .. tostring(handle_or_err), vim.log.levels.WARN)
  elseif type(handle_or_err) == "table" and current_session.pending_lsp_handles then
    handle_ref = handle_or_err
    current_session.pending_lsp_handles[handle_ref] = true
  end
end

function M.close()
  local s = session
  if not s or s.closing then
    return
  end
  s.closing = true
  session = nil

  cancel_lsp_handles(s)
  if s.pending_refresh then
    s.pending_refresh:cancel()
    s.pending_refresh = nil
  end

  if s.augroup then
    pcall(vim.api.nvim_del_augroup_by_id, s.augroup)
    s.augroup = nil
  end

  local origin_win = s.origin_win
  if s.preview_win and vim.api.nvim_win_is_valid(s.preview_win) then
    pcall(vim.api.nvim_win_close, s.preview_win, true)
  end
  if s.tree_win and vim.api.nvim_win_is_valid(s.tree_win) then
    pcall(vim.api.nvim_win_close, s.tree_win, true)
  end
  if s.preview_buf and vim.api.nvim_buf_is_valid(s.preview_buf) then
    pcall(vim.api.nvim_buf_delete, s.preview_buf, { force = true })
  end
  if s.tree_buf and vim.api.nvim_buf_is_valid(s.tree_buf) then
    pcall(vim.api.nvim_buf_delete, s.tree_buf, { force = true })
  end

  if origin_win and vim.api.nvim_win_is_valid(origin_win) then
    pcall(vim.api.nvim_set_current_win, origin_win)
  end
end

local function jump_to_current(s)
  if not s or not vim.api.nvim_win_is_valid(s.tree_win) then
    return
  end
  local cur_line = vim.api.nvim_win_get_cursor(s.tree_win)[1]
  local row = s.rows[cur_line]
  if not row then
    return
  end

  local target_rel = nil
  local target_line = 1
  local target_col = 0
  if not row.node.external and row.node.file and row.node.file ~= "" then
    target_rel = row.node.file
    target_line = math.max(1, row.node.line or 1)
    target_col = math.max(0, (row.node.col or 1) - 1)
  elseif row.edge and row.edge.file and row.edge.file ~= "" then
    target_rel = row.edge.file
    target_line = math.max(1, row.edge.line or 1)
    target_col = math.max(0, (row.edge.col or 1) - 1)
  else
    vim.notify("viz: external symbol has no local source file", vim.log.levels.INFO)
    return
  end

  local abs_path = s.tree.index.root .. "/" .. target_rel
  local st = uv.fs_stat(abs_path)
  if not st or st.type ~= "file" then
    vim.notify("viz: file no longer exists on disk: " .. target_rel, vim.log.levels.WARN)
    return
  end

  local target_win = find_jump_window(s.origin_win, s.tree_win, s.preview_win)
  M.close()

  local bufnr = vim.fn.bufadd(abs_path)
  vim.bo[bufnr].buflisted = true

  local created_scratch_buf = nil
  if not target_win or not vim.api.nvim_win_is_valid(target_win) then
    local ok_split = pcall(vim.cmd, "botright new")
    if not ok_split then
      vim.notify("viz: could not open window to jump to " .. target_rel, vim.log.levels.WARN)
      return
    end
    target_win = vim.api.nvim_get_current_win()
    local cur_b = vim.api.nvim_win_get_buf(target_win)
    if cur_b ~= bufnr and vim.api.nvim_buf_get_name(cur_b) == "" and not vim.bo[cur_b].modified then
      created_scratch_buf = cur_b
    end
  end

  vim.api.nvim_set_current_win(target_win)
  pcall(vim.cmd, "normal! m'")

  local ok_set, set_err = pcall(vim.api.nvim_win_set_buf, target_win, bufnr)
  if not ok_set and vim.api.nvim_win_get_buf(target_win) ~= bufnr then
    -- Fallback to a new split when the current window refuses buffer switch (e.g. `nohidden` + modified or `winfixbuf`).
    local ok_split = pcall(vim.cmd, "split")
    if ok_split then
      target_win = vim.api.nvim_get_current_win()
      ok_set, set_err = pcall(vim.api.nvim_win_set_buf, target_win, bufnr)
    end
  end

  if created_scratch_buf and vim.api.nvim_buf_is_valid(created_scratch_buf) and vim.api.nvim_win_get_buf(target_win) == bufnr then
    pcall(vim.api.nvim_buf_delete, created_scratch_buf, { force = true })
  end

  if vim.api.nvim_win_get_buf(target_win) ~= bufnr then
    vim.notify("viz: failed to jump to " .. target_rel .. ": " .. tostring(set_err), vim.log.levels.WARN)
    return
  end

  if not ok_set and set_err then
    vim.notify("viz: " .. tostring(set_err), vim.log.levels.WARN)
  end

  local line_count = math.max(1, vim.api.nvim_buf_line_count(bufnr))
  local clamped_line = math.min(math.max(1, target_line), line_count)
  local line_text = vim.api.nvim_buf_get_lines(bufnr, clamped_line - 1, clamped_line, false)[1] or ""
  local clamped_col = math.min(target_col, math.max(0, #line_text))
  pcall(vim.api.nvim_win_set_cursor, target_win, { clamped_line, clamped_col })
  pcall(vim.cmd, "normal! zz")
end

local function bind_keys(buf, spec, fn, desc)
  if spec == false or spec == nil then
    return
  end
  local keys = type(spec) == "table" and spec or { spec }
  for _, lhs in ipairs(keys) do
    if type(lhs) == "string" and lhs ~= "" then
      vim.keymap.set("n", lhs, fn, {
        buffer = buf,
        nowait = true,
        silent = true,
        desc = desc,
      })
    end
  end
end

function M.refresh(opts)
  local s = session
  if not s or s.closing then
    return nil
  end
  opts = opts or {}

  if s.pending_refresh then
    s.pending_refresh:cancel()
    s.pending_refresh = nil
  end

  s.refreshing = true
  s.refresh_seq = (s.refresh_seq or 0) + 1
  local seq = s.refresh_seq
  local current_session = s
  apply_win_title(
    s.tree_win,
    s.layout.border,
    make_tree_title(s),
    make_tree_footer(s.layout.tree.width)
  )

  local handle = cli.scan({
    root = s.tree.index.root,
    no_cache = true,
    bin = opts.bin,
    timeout_ms = opts.timeout_ms,
  }, function(err, new_index)
    if session ~= current_session or current_session.closing or seq ~= current_session.refresh_seq then
      return
    end
    current_session.pending_refresh = nil
    current_session.refreshing = false

    if err then
      apply_win_title(
        current_session.tree_win,
        current_session.layout.border,
        make_tree_title(current_session),
        make_tree_footer(current_session.layout.tree.width)
      )
      vim.notify("viz: " .. err, vim.log.levels.ERROR)
      return
    end

    cancel_lsp_handles(current_session)
    current_session.file_cache = {}
    current_session.preview_key = nil
    current_session.preview_file = nil
    current_session.lsp_want_expand = {}
    local cur_line = vim.api.nvim_win_is_valid(current_session.tree_win)
        and vim.api.nvim_win_get_cursor(current_session.tree_win)[1]
      or 1
    local prev_row = current_session.rows and current_session.rows[cur_line] or nil
    local prev_path = prev_row and prev_row.path_key or nil
    local remap = tree_mod.update_index(current_session.tree, new_index, prev_path)
    render_tree(current_session, nil, remap and remap.cursor_path or nil)
    if remap and remap.lost_cursor_root then
      vim.notify("viz: previous cursor function was removed; showing project entry points", vim.log.levels.INFO)
    end
    if current_session.rows[1] and current_session.tree.expanded[current_session.rows[1].path_key] then
      maybe_enrich_lsp(current_session, current_session.rows[1], true)
    end
  end)

  s.pending_refresh = handle
  return handle
end

function M.is_open()
  return session ~= nil
    and not session.closing
    and vim.api.nvim_win_is_valid(session.tree_win)
    and vim.api.nvim_win_is_valid(session.preview_win)
end

function M.get_session()
  return session
end

function M.open(index, opts)
  opts = opts or {}
  setup_highlights()

  -- Close any existing modal cleanly so floating windows never leak.
  if session then
    M.close()
  end

  local cfg = config.get()
  local km = cfg.keymaps or config.defaults.keymaps
  local layout = M.compute_layout(cfg)

  local origin_win = opts.origin_win
  if not origin_win or not vim.api.nvim_win_is_valid(origin_win) then
    origin_win = vim.api.nvim_get_current_win()
  end

  local show_ext = cfg.show_external
  if opts.show_external ~= nil then
    show_ext = opts.show_external == true
  end

  local tree_state = tree_mod.new(index, {
    mode = opts.mode or "outgoing",
    show_external = show_ext,
    filter = opts.filter or "",
    root_node_ids = opts.root_node_ids,
  })

  local tree_buf = vim.api.nvim_create_buf(false, true)
  vim.bo[tree_buf].buftype = "nofile"
  vim.bo[tree_buf].bufhidden = "wipe"
  vim.bo[tree_buf].swapfile = false
  vim.bo[tree_buf].modifiable = false
  vim.bo[tree_buf].filetype = "viz_tree"

  local preview_buf = vim.api.nvim_create_buf(false, true)
  vim.bo[preview_buf].buftype = "nofile"
  vim.bo[preview_buf].bufhidden = "wipe"
  vim.bo[preview_buf].swapfile = false
  vim.bo[preview_buf].modifiable = false

  local tree_win_opts = {
    relative = layout.tree.relative,
    row = layout.tree.row,
    col = layout.tree.col,
    width = layout.tree.width,
    height = layout.tree.height,
    style = "minimal",
    border = layout.border,
  }
  if layout.has_frame then
    tree_win_opts.title = " viz "
    tree_win_opts.title_pos = "left"
  end

  local preview_win_opts = {
    relative = layout.preview.relative,
    row = layout.preview.row,
    col = layout.preview.col,
    width = layout.preview.width,
    height = layout.preview.height,
    style = "minimal",
    border = layout.border,
  }
  if layout.has_frame then
    preview_win_opts.title = " Preview "
    preview_win_opts.title_pos = "left"
  end

  local ok_preview, preview_win = pcall(vim.api.nvim_open_win, preview_buf, false, preview_win_opts)
  if not ok_preview then
    pcall(vim.api.nvim_buf_delete, tree_buf, { force = true })
    pcall(vim.api.nvim_buf_delete, preview_buf, { force = true })
    vim.notify("viz: failed to open preview window: " .. tostring(preview_win), vim.log.levels.ERROR)
    return nil
  end

  local ok_tree, tree_win = pcall(vim.api.nvim_open_win, tree_buf, true, tree_win_opts)
  if not ok_tree then
    pcall(vim.api.nvim_win_close, preview_win, true)
    pcall(vim.api.nvim_buf_delete, tree_buf, { force = true })
    pcall(vim.api.nvim_buf_delete, preview_buf, { force = true })
    vim.notify("viz: failed to open tree window: " .. tostring(tree_win), vim.log.levels.ERROR)
    return nil
  end

  vim.wo[tree_win].cursorline = true
  vim.wo[tree_win].wrap = false
  vim.wo[tree_win].number = false
  vim.wo[tree_win].relativenumber = false
  vim.wo[tree_win].signcolumn = "no"
  vim.wo[tree_win].foldenable = false
  vim.wo[tree_win].winhl = "FloatBorder:VizBorder,FloatTitle:VizTitle"
  pcall(function()
    vim.wo[tree_win].winfixbuf = true
  end)

  vim.wo[preview_win].cursorline = true
  vim.wo[preview_win].wrap = false
  vim.wo[preview_win].number = true
  vim.wo[preview_win].relativenumber = false
  vim.wo[preview_win].signcolumn = "no"
  vim.wo[preview_win].foldenable = false
  vim.wo[preview_win].winhl = "FloatBorder:VizBorder,FloatTitle:VizTitle"
  pcall(function()
    vim.wo[preview_win].winfixbuf = true
  end)

  local augroup = vim.api.nvim_create_augroup(AUGROUP_NAME, { clear = true })

  session = {
    origin_win = origin_win,
    tree = tree_state,
    tree_buf = tree_buf,
    tree_win = tree_win,
    preview_buf = preview_buf,
    preview_win = preview_win,
    layout = layout,
    augroup = augroup,
    rows = {},
    file_cache = {},
    lsp_want_expand = {},
    pending_lsp_handles = {},
    preview_key = nil,
    preview_file = nil,
    refreshing = false,
    refresh_seq = 0,
    pending_refresh = nil,
    closing = false,
  }

  local s = session

  bind_keys(tree_buf, km.toggle, function()
    if session ~= s then
      return
    end
    local cur = vim.api.nvim_win_get_cursor(s.tree_win)[1]
    local row = s.rows[cur]
    if not row then
      return
    end
    local was_expanded = row.expanded == true
    local changed = tree_mod.toggle(s.tree, row)
    if was_expanded then
      s.lsp_want_expand[lsp_expand_key(s.tree.mode, row.path_key)] = nil
    end
    if changed then
      render_tree(s, cur)
    end
    if not was_expanded then
      maybe_enrich_lsp(s, row, true)
    end
  end, "Viz: toggle expand/collapse")

  bind_keys(tree_buf, km.collapse, function()
    if session ~= s then
      return
    end
    local cur = vim.api.nvim_win_get_cursor(s.tree_win)[1]
    local row = s.rows[cur]
    if row then
      s.lsp_want_expand[lsp_expand_key(s.tree.mode, row.path_key)] = nil
    end
    local action, target = tree_mod.collapse_or_parent(s.tree, row)
    if action == "collapsed" then
      render_tree(s, target)
    elseif action == "parent" then
      pcall(vim.api.nvim_win_set_cursor, s.tree_win, { target, 0 })
      update_preview(s)
    end
  end, "Viz: collapse or jump to parent")

  bind_keys(tree_buf, km.jump, function()
    if session == s then
      jump_to_current(s)
    end
  end, "Viz: jump to definition")

  bind_keys(tree_buf, km.outgoing, function()
    if session == s and tree_mod.set_mode(s.tree, "outgoing") then
      render_tree(s, 1)
      if s.rows[1] and s.tree.expanded[s.rows[1].path_key] then
        maybe_enrich_lsp(s, s.rows[1], true)
      end
    end
  end, "Viz: outgoing calls")

  bind_keys(tree_buf, km.incoming, function()
    if session == s and tree_mod.set_mode(s.tree, "incoming") then
      render_tree(s, 1)
      if s.rows[1] and s.tree.expanded[s.rows[1].path_key] then
        maybe_enrich_lsp(s, s.rows[1], true)
      end
    end
  end, "Viz: incoming calls")

  bind_keys(tree_buf, km.toggle_external, function()
    if session == s then
      tree_mod.toggle_external(s.tree)
      render_tree(s)
    end
  end, "Viz: toggle external calls")

  bind_keys(tree_buf, km.filter, function()
    if session ~= s then
      return
    end
    vim.ui.input({ prompt = "Viz filter: ", default = s.tree.filter }, function(input)
      if session ~= s or s.closing or input == nil then
        return
      end
      tree_mod.set_filter(s.tree, input)
      render_tree(s, 1)
    end)
  end, "Viz: filter symbols")

  bind_keys(tree_buf, km.clear_filter, function()
    if session == s and tree_mod.set_filter(s.tree, "") then
      render_tree(s, 1)
    end
  end, "Viz: clear filter")

  bind_keys(tree_buf, km.refresh, function()
    if session == s then
      M.refresh()
    end
  end, "Viz: refresh call graph")

  bind_keys(tree_buf, km.close, M.close, "Viz: close")
  bind_keys(preview_buf, km.close, M.close, "Viz: close")

  vim.api.nvim_create_autocmd("CursorMoved", {
    group = augroup,
    buffer = tree_buf,
    callback = function()
      if session == s and not s.closing then
        update_preview(s)
      end
    end,
  })

  vim.api.nvim_create_autocmd("VimResized", {
    group = augroup,
    callback = function()
      if session ~= s or s.closing then
        return
      end
      local next_layout = M.compute_layout(config.get())
      s.layout = next_layout
      if vim.api.nvim_win_is_valid(s.tree_win) then
        pcall(vim.api.nvim_win_set_config, s.tree_win, {
          relative = next_layout.tree.relative,
          row = next_layout.tree.row,
          col = next_layout.tree.col,
          width = next_layout.tree.width,
          height = next_layout.tree.height,
        })
        apply_win_title(
          s.tree_win,
          next_layout.border,
          make_tree_title(s),
          make_tree_footer(next_layout.tree.width)
        )
      end
      if vim.api.nvim_win_is_valid(s.preview_win) then
        pcall(vim.api.nvim_win_set_config, s.preview_win, {
          relative = next_layout.preview.relative,
          row = next_layout.preview.row,
          col = next_layout.preview.col,
          width = next_layout.preview.width,
          height = next_layout.preview.height,
        })
      end
    end,
  })

  vim.api.nvim_create_autocmd("WinClosed", {
    group = augroup,
    callback = function(ev)
      if session ~= s or s.closing then
        return
      end
      local closed_win = tonumber(ev.match)
      if closed_win == s.tree_win or closed_win == s.preview_win then
        M.close()
      end
    end,
  })

  render_tree(s, 1)
  if s.rows[1] and s.tree.expanded[s.rows[1].path_key] then
    maybe_enrich_lsp(s, s.rows[1], true)
  end
  return s
end

return M
