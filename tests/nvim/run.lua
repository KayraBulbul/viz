-- Headless Neovim integration & unit test suite for viz.
-- Run from repo root (or anywhere): `nvim --headless -u NONE -l tests/nvim/run.lua`

local uv = vim.uv or vim.loop

local function get_repo_root()
  local info = debug.getinfo(1, "S")
  local src = info and info.source or ""
  if src:sub(1, 1) == "@" then
    src = src:sub(2)
  end
  local real = uv.fs_realpath(src) or vim.fs.normalize(vim.fn.fnamemodify(src, ":p"))
  -- <repo>/tests/nvim/run.lua -> <repo>
  return vim.fs.dirname(vim.fs.dirname(vim.fs.dirname(real)))
end

local REPO_ROOT = get_repo_root()
vim.opt.rtp:prepend(REPO_ROOT)

local passed = 0
local failed = 0

local function assert_eq(got, want, msg)
  if not vim.deep_equal(got, want) then
    error(string.format("%s: got %s, want %s", msg or "assert_eq", vim.inspect(got), vim.inspect(want)), 2)
  end
end

local function run_test(name, fn)
  local ok, err = pcall(fn)
  if ok then
    passed = passed + 1
    print("PASS  " .. name)
  else
    failed = failed + 1
    io.stderr:write("FAIL  " .. name .. "\n  " .. tostring(err) .. "\n")
  end
end

local function make_temp_dir(prefix)
  local dir = vim.fn.tempname() .. "_" .. prefix
  vim.fn.mkdir(dir, "p")
  return uv.fs_realpath(dir) or dir
end

local function cleanup_dir(dir)
  if dir and dir ~= "" then
    pcall(vim.fn.delete, dir, "rf")
  end
end

-- Load plugin modules
vim.cmd("runtime plugin/viz.lua")
vim.cmd("runtime plugin/viz.lua") -- double-source guard

local config = require("viz.config")
local cli = require("viz.cli")
local viz = require("viz")
local tree_mod = require("viz.tree")
local ui = require("viz.ui")
local lsp = require("viz.lsp")

-- ============================================================================
-- Suite 1: Plugin commands & config
-- ============================================================================

run_test("plugin registers Viz, VizCursor, VizRefresh commands", function()
  local cmds = vim.api.nvim_get_commands({})
  assert(cmds.Viz ~= nil, "Viz command missing")
  assert(cmds.VizCursor ~= nil, "VizCursor command missing")
  assert(cmds.VizRefresh ~= nil, "VizRefresh command missing")
end)

run_test("config setup merges, validates, resets, and resolves binary safely", function()
  local cfg = config.setup({
    show_external = true,
    lsp_timeout_ms = 999999,
    window = { tree_ratio = 0.99, width = -5 },
    root_markers = { 123, "", ".git", "Cargo.toml" },
  })
  assert_eq(cfg.show_external, true, "show_external")
  assert_eq(cfg.lsp_timeout_ms, 30000, "clamped lsp_timeout_ms")
  assert_eq(cfg.window.tree_ratio, 0.85, "clamped tree_ratio")
  assert_eq(cfg.window.width, config.defaults.window.width, "fallback width")
  assert_eq(cfg.root_markers, { ".git", "Cargo.toml" }, "filtered root_markers")
  assert_eq(config.defaults.show_external, false, "defaults untouched")

  -- Non-table opts do not throw and reset to defaults
  local reset = config.setup("invalid")
  assert_eq(reset.show_external, false, "reset show_external")

  -- Auto-resolved binary exists in repo target/release/viz or PATH
  local bin, err = config.resolve_bin(reset)
  assert(bin and not err, "resolve_bin failed: " .. tostring(err))

  -- Non-string and non-executable custom bins return errors without executing shell commands
  local bad_num, err_num = config.resolve_bin({ bin = 42 })
  assert(bad_num == nil and err_num ~= nil, "numeric bin should error")

  local tmp = make_temp_dir("bin_sec")
  local pwn = tmp .. "/PWNED"
  local bad_cmd, err_cmd = config.resolve_bin({ bin = "x`touch " .. pwn .. "`" })
  assert(bad_cmd == nil and err_cmd ~= nil, "backtick bin should fail")
  assert(uv.fs_stat(pwn) == nil, "backtick command must never execute")
  cleanup_dir(tmp)
end)

-- ============================================================================
-- Suite 2: CLI runner, root detection, indexing, and cursor lookup
-- ============================================================================

run_test("cli paths handle special characters, prefix boundaries, and symlinks without shell expansion", function()
  local tmp = make_temp_dir("paths")
  local pwn = tmp .. "/PWNED"
  local odd_dirs = {
    "with space",
    "br[ab]x",
    "dol$HOME",
    "tick`touch " .. pwn .. "`",
  }
  for _, name in ipairs(odd_dirs) do
    local d = tmp .. "/" .. name
    vim.fn.mkdir(d .. "/.git", "p")
    vim.fn.writefile({ "local function hi() end", "hi()" }, d .. "/a.lua")
    local buf = vim.fn.bufadd(d .. "/a.lua")
    vim.fn.bufload(buf)
    local root = cli.find_root(buf)
    assert_eq(root, d, "find_root for " .. name)
    assert_eq(cli.to_relative_path(root, d .. "/a.lua"), "a.lua", "rel path for " .. name)
    pcall(vim.api.nvim_buf_delete, buf, { force = true })
  end
  assert(uv.fs_stat(pwn) == nil, "find_root must never run backticks")

  -- Prefix boundary check
  assert_eq(cli.to_relative_path("/a/viz", "/a/viz2/x.rs"), nil, "prefix boundary")
  assert_eq(cli.to_relative_path("/a/viz", "/a/viz/x.rs"), "x.rs", "valid relative path")

  -- Nested workspace under .git and nonexistent nested subdir
  local ws = tmp .. "/ws"
  vim.fn.mkdir(ws .. "/.git", "p")
  vim.fn.mkdir(ws .. "/crates/sub/src", "p")
  vim.fn.writefile({ "[package]\nname='sub'" }, ws .. "/crates/sub/Cargo.toml")
  vim.fn.writefile({ "fn main() {}" }, ws .. "/crates/sub/src/main.rs")
  local sub_buf = vim.fn.bufadd(ws .. "/crates/sub/src/main.rs")
  assert_eq(cli.find_root(sub_buf), ws, "workspace root prefers .git over member Cargo.toml")
  local new_buf = vim.fn.bufadd(ws .. "/crates/sub/newdir/deep/new.rs")
  assert_eq(cli.find_root(new_buf), ws, "new file in nonexistent subdir finds repo root")
  pcall(vim.api.nvim_buf_delete, sub_buf, { force = true })
  pcall(vim.api.nvim_buf_delete, new_buf, { force = true })

  -- C# checkout without .git
  vim.fn.mkdir(tmp .. "/cs/src/App", "p")
  vim.fn.writefile({ "{}" }, tmp .. "/cs/global.json")
  local cs_buf = vim.fn.bufadd(tmp .. "/cs/src/App/Program.cs")
  assert_eq(cli.find_root(cs_buf), tmp .. "/cs", "global.json marks a C# root")
  pcall(vim.api.nvim_buf_delete, cs_buf, { force = true })

  -- Symlinked project directory resolves to canonical root
  local link_ws = tmp .. "/ws_link"
  local ok_link = uv.fs_symlink(ws, link_ws)
  if ok_link then
    local link_buf = vim.fn.bufadd(link_ws .. "/crates/sub/src/main.rs")
    assert_eq(cli.find_root(link_buf), ws, "symlinked buffer resolves to canonical repo root")
    assert_eq(cli.to_relative_path(link_ws, ws .. "/crates/sub/src/main.rs"), "crates/sub/src/main.rs", "symlinked rel path")
    pcall(vim.api.nvim_buf_delete, link_buf, { force = true })
  end

  -- Special buftype buffer ignored (falls back to cwd root, not the fake buffer name's workspace)
  local scratch = vim.api.nvim_create_buf(false, true)
  vim.bo[scratch].buftype = "nofile"
  vim.api.nvim_buf_set_name(scratch, ws .. "/crates/sub/src/fake")
  local scratch_root = cli.find_root(scratch)
  assert_eq(scratch_root, cli.find_root(-1), "nofile buffer matches cwd fallback root")
  assert(scratch_root ~= ws, "nofile buffer must not adopt its fake name's workspace")
  pcall(vim.api.nvim_buf_delete, scratch, { force = true })

  cleanup_dir(tmp)
end)

run_test("cli scans real viz repo asynchronously and indexes nodes without vim.NIL leaks", function()
  local done, err_got, idx = false, nil, nil
  cli.scan({ root = REPO_ROOT, no_cache = true }, function(err, index)
    err_got = err
    idx = index
    done = true
  end)
  assert(vim.wait(15000, function() return done end, 20), "scan timed out")
  assert(err_got == nil, "scan failed: " .. tostring(err_got))
  assert(idx and #idx.all_project_nodes > 50, "expected >50 project nodes in viz repo")
  assert(#idx.entry_points > 0, "expected entry points")

  for _, n in pairs(idx.nodes_by_id) do
    assert(n.file ~= vim.NIL, "node.file must never be vim.NIL")
    if n.external then
      assert(n.file == nil, "external node file must be nil")
    end
  end

  -- Error path on missing directory
  local err_done, bad_err = false, nil
  cli.scan({ root = "/nonexistent/viz/path/12345" }, function(err)
    bad_err = err
    err_done = true
  end)
  assert(vim.wait(3000, function() return err_done end, 10), "error callback timed out")
  assert(bad_err ~= nil, "expected error on nonexistent root")
end)

run_test("cli find_node_at_cursor ranks nested declaration lines and same-line functions accurately", function()
  local idx = cli.index_graph({
    version = 1,
    root = "/proj",
    files = {},
    nodes = {
      { id = "a.ts::<module>:1", name = "<module>", qualified_name = "a.ts::<module>", kind = "function", file = "a.ts", line = 1, end_line = 20, col = 1, is_entry_point = true, external = false },
      { id = "a.ts::outer:2", name = "outer", qualified_name = "outer", kind = "function", file = "a.ts", line = 2, end_line = 10, col = 1, is_entry_point = true, external = false },
      { id = "a.ts::outer.inner:4", name = "inner", qualified_name = "outer.inner", kind = "function", file = "a.ts", line = 4, end_line = 6, col = 9, is_entry_point = false, external = false },
      { id = "a.ts::one:12", name = "one", qualified_name = "one", kind = "function", file = "a.ts", line = 12, end_line = 12, col = 1, is_entry_point = false, external = false },
      { id = "a.ts::two:12", name = "two", qualified_name = "two", kind = "function", file = "a.ts", line = 12, end_line = 12, col = 25, is_entry_point = false, external = false },
    },
    edges = {},
    entry_points = { "a.ts::outer:2" },
  })

  -- Cursor on nested declaration line at col 1 (before `col = 9`) picks `inner`, not `outer`
  assert_eq(cli.find_node_at_cursor(idx, "/proj/a.ts", 4, 1).id, "a.ts::outer.inner:4", "nested decl col 1")
  assert_eq(cli.find_node_at_cursor(idx, "/proj/a.ts", 5, 1).id, "a.ts::outer.inner:4", "nested body")
  assert_eq(cli.find_node_at_cursor(idx, "/proj/a.ts", 8, 1).id, "a.ts::outer:2", "outer body")
  -- Two functions on one line
  assert_eq(cli.find_node_at_cursor(idx, "/proj/a.ts", 12, 10).id, "a.ts::one:12", "same line first")
  assert_eq(cli.find_node_at_cursor(idx, "/proj/a.ts", 12, 30).id, "a.ts::two:12", "same line second")
  -- Top-level line falls back to `<module>`
  assert_eq(cli.find_node_at_cursor(idx, "/proj/a.ts", 18, 1).id, "a.ts::<module>:1", "module fallback")
end)

run_test("init commands :Viz, :VizCursor, :VizRefresh, get_last_index, and cancel_pending work end-to-end", function()
  local tmp = make_temp_dir("init_e2e")
  vim.fn.mkdir(tmp .. "/.git", "p")
  local f_lua = tmp .. "/app.lua"
  vim.fn.writefile({
    "local function leaf()",
    "  return 1",
    "end",
    "local function entry()",
    "  return leaf()",
    "end",
    "entry()",
  }, f_lua)

  viz.setup({ cache = false })

  -- :Viz <path> opens floating modal and updates get_last_index()
  vim.cmd("Viz " .. vim.fn.fnameescape(tmp))
  assert(vim.wait(5000, function() return ui.is_open() end, 15), ":Viz did not open modal")
  local last_idx = viz.get_last_index()
  assert(last_idx and last_idx.root == tmp, "get_last_index reflects :Viz root")
  ui.close()
  assert(not ui.is_open(), "modal closed")

  -- :VizCursor roots the modal at the function under the cursor
  vim.cmd("edit " .. vim.fn.fnameescape(f_lua))
  vim.api.nvim_win_set_cursor(0, { 4, 0 })
  vim.cmd("VizCursor")
  assert(vim.wait(5000, function() return ui.is_open() end, 15), ":VizCursor did not open modal")
  local s = ui.get_session()
  assert(s and s.rows[1] and s.rows[1].node.name == "entry", "expected cursor root 'entry'")

  -- :VizRefresh refreshes the open modal in place after an edit
  vim.fn.writefile({
    "-- added header",
    "local function leaf()",
    "  return 1",
    "end",
    "local function entry()",
    "  return leaf()",
    "end",
    "entry()",
  }, f_lua)
  vim.cmd("VizRefresh")
  assert(vim.wait(5000, function()
    return s.rows[1] and s.rows[1].node.line == 5
  end, 15), ":VizRefresh did not update shifted line")
  ui.close()

  -- cancel_pending suppresses an in-flight open callback
  local cancelled_cb_fired = false
  viz.open({
    root = tmp,
    no_cache = true,
    on_ready = function()
      cancelled_cb_fired = true
    end,
  })
  viz.cancel_pending()
  vim.wait(300)
  assert(not cancelled_cb_fired, "cancel_pending must suppress callback")
  assert(not ui.is_open(), "cancelled open must not open UI")

  vim.cmd("enew!")
  viz.setup({})
  cleanup_dir(tmp)
end)

run_test(":VizCursor maps the cursor through unsaved buffer changes to the saved file", function()
  local tmp = make_temp_dir("unsaved")
  vim.fn.mkdir(tmp .. "/.git", "p")
  local file = tmp .. "/a.py"
  vim.fn.writefile({ "def first():", "    return 1", "def second():", "    return 2", "def third():", "    return 3" }, file)
  viz.setup({ lsp = false })
  vim.cmd("edit " .. vim.fn.fnameescape(file))
  local function root_at(line, msgs)
    vim.api.nvim_win_set_cursor(0, { line, 0 })
    local notify = vim.notify
    vim.notify = function(msg) msgs[#msgs + 1] = msg end
    vim.cmd("VizCursor")
    assert(vim.wait(5000, function() return ui.is_open() end, 15), ":VizCursor did not open the modal")
    vim.notify = notify
    local name = ui.get_session().rows[1].node.name
    ui.close()
    return name
  end

  vim.api.nvim_buf_set_lines(0, 0, 0, false, { "# one", "# two" }) -- everything shifts down by two
  local msgs = {}
  assert_eq(root_at(3, msgs), "first", "cursor on `def first` after inserting lines above")
  assert_eq(root_at(7, msgs), "third", "cursor on `def third`")
  assert_eq(msgs, {}, "exactly mapped lines do not warn")

  -- The preview and the jump translate the scanned line back to the unsaved text.
  assert_eq({ cli.map_line(0, 1, true) }, { 3, true }, "saved line 1 is buffer line 3")
  vim.api.nvim_win_set_cursor(0, { 7, 0 })
  vim.cmd("VizCursor")
  assert(vim.wait(5000, function() return ui.is_open() end, 15), ":VizCursor did not open the modal")
  local preview = ui.get_session().preview_buf
  local function highlighted()
    local mark = vim.api.nvim_buf_get_extmarks(preview, -1, 0, -1, {})[1]
    return mark and vim.api.nvim_buf_get_lines(preview, mark[2], mark[2] + 1, false)[1]
  end
  assert(vim.wait(2000, function() return highlighted() == "def third():" end, 10), "preview highlights " .. tostring(highlighted()))
  vim.api.nvim_feedkeys(vim.api.nvim_replace_termcodes("<CR>", true, false, true), "tx", false)
  assert_eq(vim.api.nvim_get_current_line(), "def third():", "jump lands on the function in the unsaved buffer")

  vim.api.nvim_buf_set_lines(0, 5, 6, false, { "    return 22", "    x = 1" }) -- grow `second`'s body
  assert_eq(root_at(8, msgs), "third", "cursor below grown lines")
  assert_eq(#msgs, 0, "no warning below the edit")
  assert_eq(root_at(7, msgs), "second", "cursor on an added line uses the nearest saved line")
  assert_eq(#msgs, 1, "added lines warn: " .. vim.inspect(msgs))

  -- a longer multi-line edit: replace lines 3-6 so the new `def third(a):` sits inside the hunk
  vim.cmd("edit!")
  vim.api.nvim_buf_set_lines(0, 2, 6, false, { "def second(a):", "    return 2 + a", "def third(a):", "    return 3 + a", "    # x" })
  msgs = {}
  assert_eq(root_at(5, msgs), "third", "cursor inside a hunk stays within the saved hunk lines")

  vim.cmd("enew!")
  viz.setup({})
  cleanup_dir(tmp)
end)

run_test("scan indexes a large graph over several event-loop ticks and honours cancel mid-index", function()
  local tmp = make_temp_dir("slices")
  local nodes = {}
  for i = 1, 45000 do
    nodes[i] = { id = "f" .. math.floor(i / 100) .. ".py::fn" .. i, name = "fn" .. i, file = "f" .. math.floor(i / 100) .. ".py", line = i % 100 + 1, col = 1 }
  end
  vim.fn.writefile({ vim.json.encode({ version = 1, root = tmp, nodes = nodes, edges = {}, entry_points = {} }) }, tmp .. "/graph.json")
  vim.fn.writefile({ "#!/bin/sh", "cat '" .. tmp .. "/graph.json'" }, tmp .. "/fakeviz")
  vim.fn.setfperm(tmp .. "/fakeviz", "rwxr-xr-x")

  -- count the event-loop ticks the indexing asks for after the JSON has been decoded
  local ticks, decoded = 0, false
  local schedule, decode = vim.schedule, vim.json.decode
  vim.schedule = function(fn)
    ticks = ticks + (decoded and 1 or 0)
    return schedule(fn)
  end
  local on_decoded
  vim.json.decode = function(...)
    local r = decode(...)
    decoded = true
    if on_decoded then on_decoded() end
    return r
  end
  local function scan(cb) return cli.scan({ root = tmp, bin = tmp .. "/fakeviz", no_cache = true }, cb) end

  local idx
  scan(function(err, index)
    assert(not err, err)
    idx = index
  end)
  assert(vim.wait(10000, function() return idx end, 10), "large scan did not finish")
  assert(ticks >= 2, "indexing must yield to the event loop, saw " .. ticks .. " ticks")
  assert_eq(#idx.all_project_nodes, 45000, "all nodes indexed")

  local fired, handle = false, nil
  on_decoded = function() vim.schedule(function() handle:cancel() end) end
  handle = scan(function() fired = true end)
  vim.wait(1500, function() return fired end, 10)
  assert(not fired, "cancel during indexing must suppress the callback")

  vim.schedule, vim.json.decode = schedule, decode
  cleanup_dir(tmp)
end)

run_test("scan decodes JSON of several slices like JSON decoded at once", function()
  local tmp = make_temp_dir("decode")
  -- the text that slices are cut at, inside strings
  local tricky = '},{"id":"x"},{ "}],"edges":[{' .. ("x"):rep(400) .. "},{"
  local files, nodes, edges, eps = {}, {}, {}, {}
  for i = 1, 6000 do
    files[i] = ('{"path":"f%d.py","size":%d}'):format(i, i)
    nodes[i] = ('{"id":"n%d","name":"n%d","file":"f%d.py","line":1,"signature":%s}'):format(i, i, i, vim.json.encode(tricky))
    edges[i] = ('{"caller_id":"n%d","callee_id":"n1","file":%s,"line":%d,"col":1}'):format(i, vim.json.encode(tricky), i)
    eps[i] = ('"n%d"'):format(i)
  end
  local parts = {
    '"version":1,"root":"' .. tmp .. '","files":[' .. table.concat(files, ",") .. "]",
    '"nodes":[' .. table.concat(nodes, ",") .. "]",
    '"edges":[' .. table.concat(edges, ",") .. "]",
    '"entry_points":[' .. table.concat(eps, ",") .. "]",
  }
  vim.fn.writefile({ "#!/bin/sh", "cat '" .. tmp .. "/graph.json'" }, tmp .. "/fakeviz")
  vim.fn.setfperm(tmp .. "/fakeviz", "rwxr-xr-x")

  local decode = vim.json.decode
  -- the order the CLI writes, and one that starts with a list
  for _, order in ipairs({ { 1, 2, 3, 4 }, { 3, 2, 1, 4 } }) do
    local json = "{" .. table.concat(vim.tbl_map(function(i) return parts[i] end, order), ",") .. "}"
    vim.fn.writefile({ json }, tmp .. "/graph.json")
    local calls, idx = 0, nil
    vim.json.decode = function(...)
      calls = calls + 1
      return decode(...)
    end
    cli.scan({ root = tmp, bin = tmp .. "/fakeviz" }, function(err, index) idx = assert(index, err) end)
    local done = vim.wait(10000, function() return idx end, 10)
    vim.json.decode = decode
    assert(done, "scan did not finish")
    assert(calls > 3, "decoded in slices, saw " .. calls)
    assert(vim.deep_equal(idx.graph, cli.index_graph(decode(json)).graph), "same graph")
  end
  cleanup_dir(tmp)
end)

run_test("config setup warns once per unknown or invalid option and uses the default", function()
  local warnings, notify = {}, vim.notify
  vim.notify = function(msg) warnings[#warnings + 1] = msg end
  local cfg = config.setup({
    cache = "no",
    keymaps = { close = 5, jump = { "<CR>", "o" }, jumpp = "x", refresh = false, filter = {} },
    lsp_timout_ms = 3,
    window = { width = -5, border = "bold", tree_ratio = 0.5 },
    root_markers = { 1, ".git" },
  })
  vim.notify = notify
  assert_eq(cfg.cache, true, "invalid boolean falls back")
  assert_eq(cfg.keymaps.close, config.defaults.keymaps.close, "invalid keymap falls back")
  assert_eq(cfg.keymaps.jump, { "<CR>", "o" }, "valid key list is kept")
  assert_eq({ cfg.keymaps.refresh, cfg.keymaps.filter }, { false, {} }, "keys can be disabled")
  assert_eq(cfg.window.tree_ratio, 0.5, "valid nested option is kept")
  assert_eq(cfg.window.border, "bold", "border is left to the UI")
  assert_eq(cfg.root_markers, { ".git" }, "bad markers dropped")
  assert_eq(#warnings, 6, "one warning per bad option: " .. vim.inspect(warnings))
  for _, name in ipairs({ "'cache'", "'keymaps.close'", "'keymaps.jumpp'", "'lsp_timout_ms'", "'window.width'", "'root_markers'" }) do
    assert(vim.iter(warnings):any(function(w) return w:find(name, 1, true) end), "no warning naming " .. name)
  end

  warnings = {}
  vim.notify = function(msg) warnings[#warnings + 1] = msg end
  config.setup({ lsp = false, window = { width = 0.5 }, keymaps = { close = "q" }, bin = "viz" })
  vim.notify = notify
  assert_eq(warnings, {}, "valid options do not warn")
  config.setup({})
end)

run_test("get_last_index follows the modal's index after an in-place refresh", function()
  local tmp = make_temp_dir("last_index")
  vim.fn.mkdir(tmp .. "/.git", "p")
  vim.fn.writefile({ "def a(): pass" }, tmp .. "/a.py")
  viz.setup({ lsp = false })
  viz.open({ root = tmp })
  assert(vim.wait(5000, function() return ui.is_open() end, 15), "modal did not open")
  local before = viz.get_last_index()
  ui.refresh()
  assert(vim.wait(5000, function() return ui.get_session().tree.index ~= before end, 15), "refresh did not replace the index")
  assert(viz.get_last_index() == ui.get_session().tree.index, "get_last_index returns the refreshed index")

  -- a refresh uses the cache unless asked not to
  local system, cmd = vim.system, nil
  vim.system = function(c, ...)
    cmd = c
    return system(c, ...)
  end
  ui.refresh({ no_cache = true })
  assert(vim.tbl_contains(cmd, "--no-cache"), "refresh({ no_cache = true }) bypasses the cache")
  ui.refresh()
  assert(not vim.tbl_contains(cmd, "--no-cache"), "refresh reads and writes the cache")
  assert(vim.wait(5000, function() return not ui.get_session().refreshing end, 15), "refresh finished")
  local refreshed = viz.get_last_index()
  ui.close()
  assert(viz.get_last_index() == refreshed, "the refreshed index survives closing the modal")
  viz.refresh({ root = tmp, no_cache = true })
  viz.refresh()
  assert(vim.tbl_contains(cmd, "--no-cache"), "a refresh keeps the no_cache of the scan it replaces")
  viz.refresh({ root = tmp })
  assert(not vim.tbl_contains(cmd, "--no-cache"), "a refresh without an open tree uses the cache")
  viz.cancel_pending()
  vim.system = system

  -- while a new scan is handed to on_ready, the open modal's index is already superseded
  viz.open({ root = tmp })
  assert(vim.wait(5000, ui.is_open, 15), "modal did not reopen")
  local seen
  viz.open({ root = tmp, on_ready = function(index) seen = { index, viz.get_last_index() } end })
  assert(vim.wait(5000, function() return seen end, 15), "on_ready did not run")
  assert(seen[1] == seen[2], "get_last_index is the new index inside on_ready")
  ui.close()
  viz.setup({})
  cleanup_dir(tmp)
end)

run_test("cli index_graph sorts per-file nodes eagerly and edge lists lazily on first read", function()
  local function node(file, name, line, col)
    return { id = file .. "::" .. name, name = name, file = file, line = line, col = col }
  end
  local idx = cli.index_graph({
    version = 1,
    root = "/proj",
    nodes = { node("b.py", "z", 9, 1), node("a.py", "y", 5, 1), node("a.py", "x", 2, 1), node("b.py", "w", 3, 1), { id = "ext::p", external = true } },
    edges = {
      { caller_id = "a.py::y", callee_id = "b.py::z", file = "a.py", line = 7, col = 1 },
      { caller_id = "a.py::y", callee_id = "a.py::x", file = "a.py", line = 6, col = 1 },
      { caller_id = "b.py::z", callee_id = "a.py::x", file = "b.py", line = 10, col = 1 },
      { caller_id = "b.py::w", callee_id = "a.py::x", file = "b.py", line = 4, col = 1 },
      { caller_id = "a.py::y", callee_id = "missing", line = 1 },
    },
    entry_points = { "a.py::y", "a.py::y", "missing" },
  })
  local ids = vim.tbl_map(function(n) return n.id end, idx.all_project_nodes)
  assert_eq(ids, { "a.py::x", "a.py::y", "b.py::w", "b.py::z" }, "all_project_nodes order")
  assert_eq(vim.tbl_map(function(n) return n.id end, idx.nodes_by_file["b.py"]), { "b.py::w", "b.py::z" }, "per-file order")
  assert_eq(idx.entry_points, { "a.py::y" }, "entry points deduped and filtered")

  assert(rawget(idx.outgoing, "a.py::y") == nil, "edge lists are not sorted before they are read")
  assert_eq(vim.tbl_map(function(e) return e.callee_id end, idx.outgoing["a.py::y"]), { "a.py::x", "b.py::z" }, "outgoing sorted by line")
  assert_eq(vim.tbl_map(function(e) return e.caller_id end, idx.incoming["a.py::x"]), { "a.py::y", "b.py::w", "b.py::z" }, "incoming sorted by caller file, line")
  assert(idx.outgoing["a.py::y"][1].source == "treesitter" and idx.outgoing["a.py::y"][1].confidence == "heuristic", "edges are normalized")
  assert(idx.outgoing["a.py::x"] == nil and idx.incoming["missing"] == nil, "missing lists stay nil")
end)

-- ============================================================================
-- Suite 3: Pure call tree engine
-- ============================================================================

run_test("tree handles cycles, incoming without fallback, dedup, externals, Unicode filter, and overload remapping", function()
  local idx = cli.index_graph({
    version = 1,
    root = "/proj",
    files = {},
    nodes = {
      { id = "a.py::main:1", name = "main", qualified_name = "main", kind = "function", file = "a.py", line = 1, end_line = 5, col = 1, signature = "def main()", is_entry_point = true, external = false },
      { id = "a.py::Éclair:6", name = "Éclair", qualified_name = "Éclair", kind = "function", file = "a.py", line = 6, end_line = 9, col = 1, signature = "def Éclair()", is_entry_point = false, external = false },
      { id = "a.py::lonely:10", name = "lonely", qualified_name = "lonely", kind = "function", file = "a.py", line = 10, end_line = 12, col = 1, signature = "def lonely()", is_entry_point = true, external = false },
      { id = "ext::print", name = "print", qualified_name = "print", kind = "external", file = nil, line = 0, end_line = 0, col = 0, signature = "print", is_entry_point = false, external = true },
    },
    edges = {
      { caller_id = "a.py::main:1", callee_id = "a.py::Éclair:6", file = "a.py", line = 2, col = 5, confidence = "heuristic" },
      { caller_id = "a.py::main:1", callee_id = "a.py::Éclair:6", file = "a.py", line = 3, col = 5, confidence = "exact" },
      { caller_id = "a.py::Éclair:6", callee_id = "a.py::main:1", file = "a.py", line = 7, col = 5, confidence = "exact" },
      { caller_id = "a.py::main:1", callee_id = "ext::print", file = "a.py", line = 4, col = 5, confidence = "external" },
      { caller_id = "a.py::lonely:10", callee_id = "a.py::Éclair:6", file = "a.py", line = 11, col = 5, confidence = "exact" },
    },
    entry_points = { "a.py::main:1" },
  })

  local st = tree_mod.new(idx)
  local rows, lines = tree_mod.render(st)
  -- Single root auto-expands; deduped Éclair x2 with exact confidence; external hidden
  assert_eq(#rows, 2, "initial row count")
  assert_eq(rows[2].call_count, 2, "deduped call count")
  assert_eq(rows[2].edge.confidence, "exact", "best confidence selected")
  assert(lines[2]:find("×2", 1, true), "repeat marker shown")

  -- Cycle detection
  assert(tree_mod.toggle(st, rows[2]), "expand Éclair")
  rows, lines = tree_mod.render(st)
  assert_eq(#rows, 3, "cycle child shown")
  assert(rows[3].is_cycle and not rows[3].expandable, "cycle row not expandable")
  assert(lines[3]:find("[cycle]", 1, true), "[cycle] tag present")
  assert(not tree_mod.toggle(st, rows[3]), "cannot expand cycle")

  -- Toggle external
  tree_mod.toggle_external(st)
  rows = tree_mod.render(st)
  assert_eq(#rows, 4, "external shown")

  -- Unicode case-insensitive filter, also when an ASCII filter meets a letter that lowercases to ASCII
  local lonely = idx.nodes_by_id["a.py::lonely:10"]
  lonely.name = "\196\176stanbul"
  tree_mod.set_filter(st, "istanbul")
  assert_eq(tree_mod.get_root_ids(st), { lonely.id }, "an ASCII filter finds a dotted capital I")
  lonely.name = "lonely"
  tree_mod.set_filter(st, "éCLAIR")
  rows = tree_mod.render(st)
  assert_eq(#rows, 1, "unicode filter matched")
  assert_eq(rows[1].node_id, "a.py::Éclair:6", "matched Éclair")
  tree_mod.set_filter(st, "")

  -- Incoming mode on `lonely` (which has 0 incoming callers and 1 outgoing edge) must NOT fall back to outgoing!
  local st_in = tree_mod.new(idx, { root_node_ids = { "a.py::lonely:10" }, mode = "incoming" })
  rows = tree_mod.render(st_in)
  assert_eq(#rows, 1, "lonely has zero callers in incoming mode")
  assert_eq(rows[1].node_id, "a.py::lonely:10", "only lonely itself")

  -- Overload remapping across swapped order
  local old_ov = cli.index_graph({
    version = 1,
    root = "/proj",
    files = {},
    nodes = {
      { id = "o.cpp::f:3", name = "f", qualified_name = "f", kind = "function", file = "o.cpp", line = 3, end_line = 3, col = 1, signature = "void f(int a)", is_entry_point = true, external = false },
      { id = "o.cpp::f:4", name = "f", qualified_name = "f", kind = "function", file = "o.cpp", line = 4, end_line = 4, col = 1, signature = "void f(double a)", is_entry_point = true, external = false },
    },
    edges = {},
    entry_points = { "o.cpp::f:3", "o.cpp::f:4" },
  })
  local new_ov = cli.index_graph({
    version = 1,
    root = "/proj",
    files = {},
    nodes = {
      { id = "o.cpp::f:3", name = "f", qualified_name = "f", kind = "function", file = "o.cpp", line = 3, end_line = 3, col = 1, signature = "void f(double a)", is_entry_point = true, external = false },
      { id = "o.cpp::f:4", name = "f", qualified_name = "f", kind = "function", file = "o.cpp", line = 4, end_line = 4, col = 1, signature = "void f(int a)", is_entry_point = true, external = false },
    },
    edges = {},
    entry_points = { "o.cpp::f:3", "o.cpp::f:4" },
  })
  local ov_st = tree_mod.new(old_ov, { root_node_ids = { "o.cpp::f:4" } })
  local remap = tree_mod.update_index(ov_st, new_ov, "o.cpp::f:4")
  assert_eq(ov_st.root_node_ids, { "o.cpp::f:3" }, "swapped overload remapped by signature")
  assert_eq(remap.cursor_path, "o.cpp::f:3", "cursor path remapped")
  assert_eq(remap.lost_cursor_root, false, "cursor root kept")
end)

-- ============================================================================
-- Suite 4: Two-pane floating UI, preview, jump, refresh, and teardown
-- ============================================================================

run_test("ui opens two-pane modal, updates preview safely, survives placeholders, refreshes, jumps, and cleans up", function()
  local tmp = make_temp_dir("ui")
  local f_main = tmp .. "/main.lua"
  vim.fn.writefile({
    "local function leaf()",
    "  return 1",
    "end",
    "local function helper()",
    "  return leaf()",
    "end",
    "helper()",
  }, f_main)

  local done, idx = false, nil
  cli.scan({ root = tmp, no_cache = true }, function(err, res)
    assert(not err, err)
    idx = res
    done = true
  end)
  assert(vim.wait(5000, function() return done end, 10), "fixture scan timed out")

  -- Track FileType autocmds to verify preview never triggers FileType
  local ft_fired_on_preview = false
  local aug = vim.api.nvim_create_augroup("VizTestFT", { clear = true })
  vim.api.nvim_create_autocmd("FileType", {
    group = aug,
    callback = function(ev)
      local s = ui.get_session()
      if s and ev.buf == s.preview_buf then
        ft_fired_on_preview = true
      end
    end,
  })

  local helper_node = cli.find_node_at_cursor(idx, f_main, 4, 1)
  assert(helper_node and helper_node.name == "helper", "found helper node")

  local s = ui.open(idx, { root_node_ids = { helper_node.id } })
  assert(ui.is_open(), "ui open")
  assert(not ft_fired_on_preview, "preview must never trigger FileType autocmd")
  assert_eq(vim.wo[s.tree_win].winfixbuf, true, "tree winfixbuf")
  assert_eq(vim.wo[s.preview_win].winfixbuf, true, "preview winfixbuf")

  -- Preview shows main.lua content
  local pv_lines = vim.api.nvim_buf_get_lines(s.preview_buf, 0, -1, false)
  assert_eq(pv_lines[4], "local function helper()", "preview loaded source")

  -- Filter via `/` to a no-match placeholder, verify placeholder renders, then clear with <C-l>
  -- and verify the preview reloads real source lines cleanly.
  local orig_ui_input = vim.ui.input
  vim.ui.input = function(_, on_confirm)
    on_confirm("zzz_no_match")
  end
  vim.api.nvim_feedkeys("/", "tx", false)
  vim.ui.input = orig_ui_input
  local ph_lines = vim.api.nvim_buf_get_lines(s.preview_buf, 0, -1, false)
  assert_eq(ph_lines[1], "No symbols match filter: zzz_no_match", "placeholder rendered on no-match filter")
  vim.api.nvim_feedkeys(vim.api.nvim_replace_termcodes("<C-l>", true, false, true), "tx", false)
  pv_lines = vim.api.nvim_buf_get_lines(s.preview_buf, 0, -1, false)
  assert_eq(pv_lines[4], "local function helper()", "preview recovered after filter clear")

  -- Insert a line at top of main.lua on disk, press `r`, verify cursor root & expansion survive shift
  vim.fn.writefile({
    "-- shifted line",
    "local function leaf()",
    "  return 1",
    "end",
    "local function helper()",
    "  return leaf()",
    "end",
    "helper()",
  }, f_main)
  ui.refresh()
  assert(vim.wait(5000, function()
    return s.rows[1] and s.rows[1].node.line == 5
  end, 15), "refresh should remap helper to line 5")
  assert_eq(#s.rows, 2, "helper stays expanded after refresh")
  assert_eq(s.rows[2].node.line, 2, "leaf remapped to line 2")

  -- Resize handling
  vim.api.nvim_exec_autocmds("VimResized", {})
  assert(ui.is_open(), "still open after VimResized")

  -- Jump to leaf (row 2) with <CR>
  vim.api.nvim_win_set_cursor(s.tree_win, { 2, 0 })
  vim.api.nvim_feedkeys(vim.api.nvim_replace_termcodes("<CR>", true, false, true), "tx", false)
  assert(not ui.is_open(), "modal closed after jump")
  assert_eq(vim.api.nvim_buf_get_name(0), f_main, "jumped to main.lua")
  assert_eq(vim.api.nvim_win_get_cursor(0)[1], 2, "cursor positioned on shifted leaf line 2")

  -- Verify border="none" and malformed borders fall back cleanly + WinClosed cleans up
  config.setup({ window = { border = "none" } })
  local s2 = ui.open(idx)
  assert(ui.is_open(), "border=none opens")
  local pwin, tbuf, pbuf = s2.preview_win, s2.tree_buf, s2.preview_buf
  vim.api.nvim_win_close(s2.tree_win, true)
  assert(not ui.is_open(), "WinClosed tore down modal")
  assert(not vim.api.nvim_win_is_valid(pwin), "preview win closed")
  assert(not vim.api.nvim_buf_is_valid(tbuf), "tree buf wiped")
  assert(not vim.api.nvim_buf_is_valid(pbuf), "preview buf wiped")

  config.setup({ window = { border = { "你" } } })
  ui.open(idx)
  assert(ui.is_open(), "double-width border falls back cleanly")
  ui.close()
  config.setup({})

  pcall(vim.api.nvim_del_augroup_by_id, aug)
  cleanup_dir(tmp)
end)

run_test("ui expand and collapse rewrite only the affected rows and skip no-op LSP re-renders", function()
  config.setup({ lsp = true })
  local nodes, edges, entry_points = {}, {}, {}
  for i = 1, 20000 do
    nodes[i] = { id = "f.py::n" .. i, name = "n" .. i, qualified_name = "n" .. i, kind = "function", file = "f.py", line = i, end_line = i, col = 1, signature = "", is_entry_point = true, external = false }
    entry_points[i] = nodes[i].id
  end
  for _, call in ipairs({ { 7, 8 }, { 7, 9 }, { 7, 10 }, { 8, 7 } }) do
    edges[#edges + 1] = { caller_id = "f.py::n" .. call[1], callee_id = "f.py::n" .. call[2], file = "f.py", line = call[1], col = 1, confidence = "exact" }
  end
  local idx = cli.index_graph({ version = 1, root = "/proj", files = {}, nodes = nodes, edges = edges, entry_points = entry_points })
  local s = ui.open(idx)

  local written, orig_set_lines = 0, vim.api.nvim_buf_set_lines
  vim.api.nvim_buf_set_lines = function(buf, first, last, strict, lines)
    if buf == s.tree_buf then
      written = written + #lines
    end
    return orig_set_lines(buf, first, last, strict, lines)
  end
  local function press(line, key)
    vim.api.nvim_win_set_cursor(s.tree_win, { line, 0 })
    vim.api.nvim_feedkeys(key, "tx", false)
  end
  -- The incrementally patched buffer and rows must equal a fresh render of the same state.
  local function check(msg)
    local _, lines = tree_mod.render(s.tree)
    assert_eq(vim.api.nvim_buf_get_lines(s.tree_buf, 0, -1, false), lines, msg .. ": buffer lines")
    assert_eq(#s.rows, #lines, msg .. ": row count")
    for i, row in ipairs(s.rows) do
      assert(row.line_nr == i and row.text == lines[i], msg .. ": row " .. i)
      assert(row.parent == nil or s.rows[row.parent.line_nr] == row.parent, msg .. ": parent of row " .. i)
    end
  end

  press(7, "l")
  assert_eq(written, 4, "expanding one row rewrites it and its 3 children only")
  assert_eq(#s.rows, 20003, "children inserted")
  assert_eq(vim.api.nvim_win_get_cursor(s.tree_win)[1], 7, "cursor stays on the expanded row")
  check("expand")
  -- The no-client LSP lookup finishes without anything changing, so nothing is redrawn.
  vim.wait(100, function() return false end)
  assert_eq(written, 4, "no-op LSP result does not re-render")

  press(9, "l") -- children are sorted: n10, n8, n9
  assert_eq(written, 6, "expanding a child rewrites it and its cycle row only")
  assert(s.rows[10].is_cycle, "n8 -> n7 is shown as a cycle")
  check("nested expand")

  press(7, "h")
  assert_eq(written, 7, "collapsing rewrites one row")
  assert_eq(#s.rows, 20000, "descendants removed")
  check("collapse")

  press(7, "l")
  assert_eq(#s.rows, 20004, "re-expanding restores the nested expansion")
  check("re-expand")

  local hls = tree_mod.highlights(s.rows[7])
  assert_eq(
    hls,
    { { "VizGlyph", 0, 4 }, { "VizNodeName", 4, 6 }, { "VizLocation", 6, 14 } },
    "row highlights"
  )
  assert_eq(s.rows[7].text, "▾ n7  f.py:7", "row text")

  vim.api.nvim_buf_set_lines = orig_set_lines
  ui.close()
  config.setup({})
end)

-- Mock LSP clients are written in the Neovim 0.11 shape, `client.method(client, ...)`; Neovim 0.10's real
-- clients have methods that are closures already bound to the client, so bind the mock there.
local function lsp_client(client)
  if vim.fn.has("nvim-0.11") == 0 then
    for name, fn in pairs(client) do
      if type(fn) == "function" then
        client[name] = function(...) return fn(client, ...) end
      end
    end
  end
  return client
end

run_test("ui redraws roots when a non-empty LSP reply changes what a filter reaches", function()
  local tmp = make_temp_dir("lsp_filter")
  vim.fn.writefile({ "def main():", "    pass", "def helper():", "    pass" }, tmp .. "/a.py")
  local idx
  cli.scan({ root = tmp, no_cache = true }, function(err, res)
    assert(not err, err)
    idx = res
  end)
  assert(vim.wait(5000, function() return idx end, 10), "fixture scan timed out")
  local main_id
  for id, node in pairs(idx.nodes_by_id) do
    if node.name == "main" then
      main_id = id
    end
  end

  local function range(line, a, b)
    return { start = { line = line, character = a }, ["end"] = { line = line, character = b } }
  end
  local function item(name, line)
    return { name = name, kind = 12, uri = vim.uri_from_fname(tmp .. "/a.py"), range = range(line, 0, 99), selectionRange = range(line, 4, 4 + #name) }
  end
  local orig_get_clients, orig_input = vim.lsp.get_clients, vim.ui.input
  local client = lsp_client({
    id = 901,
    offset_encoding = "utf-16",
    config = { root_dir = tmp },
    is_stopped = function() return false end,
    supports_method = function() return true end,
    cancel_request = function() end,
    request = function(_, method, _, cb)
      vim.schedule(function()
        if method:find("prepare") then
          cb(nil, { item("main", 0) })
        else
          cb(nil, { { to = item("helper", 2), fromRanges = { range(1, 4, 5) } } })
        end
      end)
      return true, 1
    end,
  })
  vim.lsp.get_clients = function() return { client } end
  config.setup({ lsp = true, lsp_timeout_ms = 2000 })

  local s = ui.open(idx, { root_node_ids = { main_id } })
  vim.ui.input = function(_, on_confirm) on_confirm("helper") end
  vim.api.nvim_feedkeys("/", "tx", false) -- before the reply: `helper` is not reachable from `main`
  assert_eq(#s.rows, 0, "no match before the LSP reply")
  assert(vim.wait(2000, function() return #s.rows == 1 end, 10), "LSP reply must surface the match")
  assert_eq(s.rows[1].node.name, "helper", "filtered root appears")
  local _, lines = tree_mod.render(s.tree)
  assert_eq(vim.api.nvim_buf_get_lines(s.tree_buf, 0, -1, false), lines, "buffer equals a fresh render")

  vim.lsp.get_clients, vim.ui.input = orig_get_clients, orig_input
  ui.close()
  config.setup({})
  cleanup_dir(tmp)
end)

run_test("ui stays consistent when an LSP reply lands after a mode switch", function()
  local tmp = make_temp_dir("lsp_mode")
  vim.fn.writefile({ "def main():", "    pass", "def helper():", "    pass", "def synth():", "    pass" }, tmp .. "/a.py")
  local function node(name, line)
    return { id = "a.py::" .. name .. ":" .. line, name = name, qualified_name = name, kind = "function", file = "a.py", line = line, end_line = line + 1, col = 1, signature = "", is_entry_point = false, external = false }
  end
  local idx = cli.index_graph({
    version = 1, root = tmp, files = {}, nodes = { node("main", 1), node("helper", 3) }, edges = {}, entry_points = {},
  })
  local function range(line, a, b)
    return { start = { line = line, character = a }, ["end"] = { line = line, character = b } }
  end
  local function item(name, line)
    return { name = name, kind = 12, uri = vim.uri_from_fname(tmp .. "/a.py"), range = range(line, 0, 99), selectionRange = range(line, 4, 4 + #name) }
  end
  local orig_get_clients = vim.lsp.get_clients
  local replied = false
  vim.lsp.get_clients = function()
    return { lsp_client({
      id = 902,
      offset_encoding = "utf-16",
      config = { root_dir = tmp },
      is_stopped = function() return false end,
      supports_method = function() return true end,
      cancel_request = function() end,
      request = function(_, method, _, cb)
        vim.schedule(function()
          cb(nil, method:find("prepare") and { item("main", 0) } or { { to = item("synth", 4), fromRanges = { range(1, 4, 5) } } })
          replied = not method:find("prepare")
        end)
        return true, 1
      end,
    }) }
  end
  config.setup({ lsp = true, lsp_timeout_ms = 2000 })

  local s = ui.open(idx)
  assert_eq(#s.rows, 2, "roots are the project nodes")
  vim.api.nvim_win_set_cursor(s.tree_win, { 1, 0 })
  vim.api.nvim_feedkeys("l", "tx", false) -- asks the server about `main` (outgoing)
  vim.api.nvim_feedkeys("i", "tx", false) -- switches to incoming before the reply lands
  assert(vim.wait(2000, function() return replied end, 10), "LSP reply did not arrive")
  local flushed = false
  vim.schedule(function() flushed = true end) -- queued after the enrichment callback
  assert(vim.wait(2000, function() return flushed end, 10))
  assert_eq(#s.rows, 2, "a synthesised node does not become a root")
  local _, lines = tree_mod.render(s.tree)
  assert_eq(vim.api.nvim_buf_get_lines(s.tree_buf, 0, -1, false), lines, "buffer equals a fresh render")

  vim.lsp.get_clients = orig_get_clients
  ui.close()
  config.setup({})
  cleanup_dir(tmp)
end)

-- ============================================================================
-- Suite 5: Optional LSP call hierarchy enrichment
-- ============================================================================

run_test("lsp computes positions accurately across keywords, qualifiers, K&R headers, UTF-16, and skips stale buffers", function()
  local tmp = make_temp_dir("lsp_pos")
  local f_cpp = tmp .. "/a.cpp"
  vim.fn.writefile({
    "static int",
    "knr_style(int x) { return x; }",
    "Widget::Widget() {}",
    "struct node *node(int v) { return nullptr; }",
    "/* 🚀 */ void café() {}",
    "class X { get get() { return 1; } };",
  }, f_cpp)

  local pos_knr = lsp.compute_lsp_position(f_cpp, -1, { name = "knr_style", line = 1, end_line = 2, col = 1 }, "utf-16")
  assert_eq(pos_knr, { line = 1, character = 0 }, "K&R multiline header")

  local pos_ctor = lsp.compute_lsp_position(f_cpp, -1, { name = "Widget", line = 3, end_line = 3, col = 1 }, "utf-16")
  assert_eq(pos_ctor, { line = 2, character = 8 }, "Widget::Widget skips qualifier")

  local pos_node = lsp.compute_lsp_position(f_cpp, -1, { name = "node", line = 4, end_line = 4, col = 1 }, "utf-16")
  assert_eq(pos_node, { line = 3, character = 13 }, "struct node *node skips type")

  -- UTF-16 surrogate pair (`🚀` is 2 UTF-16 code units, 4 UTF-8 bytes): `/* 🚀 */ void ` = 14 UTF-16 units, 16 UTF-8 bytes
  local pos_utf16 = lsp.compute_lsp_position(f_cpp, -1, { name = "café", line = 5, end_line = 5, col = 1 }, "utf-16")
  assert_eq(pos_utf16, { line = 4, character = 14 }, "UTF-16 surrogate pair offset for café")
  local pos_utf8 = lsp.compute_lsp_position(f_cpp, -1, { name = "café", line = 5, end_line = 5, col = 1 }, "utf-8")
  assert_eq(pos_utf8, { line = 4, character = 16 }, "UTF-8 byte offset for café")

  -- Keyword collision (`get get()`): picks declared method name before `(`, not leading `get`
  local pos_kw = lsp.compute_lsp_position(f_cpp, -1, { name = "get", line = 6, end_line = 6, col = 1 }, "utf-16")
  assert_eq(pos_kw, { line = 5, character = 14 }, "keyword collision picks declared name")

  local pos_mod = lsp.compute_lsp_position(f_cpp, -1, { name = "<module>", line = 1, end_line = 6, col = 1 }, "utf-16")
  assert_eq(pos_mod, nil, "<module> returns nil")

  local pos_missing = lsp.compute_lsp_position(f_cpp, -1, { name = "not_here", line = 3, end_line = 3, col = 1 }, "utf-16")
  assert_eq(pos_missing, nil, "missing identifier on shifted line returns nil")

  -- Stale modified buffer skips LSP enrichment without issuing any request
  local buf = vim.fn.bufadd(f_cpp)
  vim.fn.bufload(buf)
  vim.api.nvim_buf_set_lines(buf, 0, 0, false, { "// unsaved edit" })
  assert(vim.bo[buf].modified, "buffer should be modified")
  local orig_get_clients = vim.lsp.get_clients
  local req_count = 0
  vim.lsp.get_clients = function()
    return {
      {
        id = 888,
        offset_encoding = "utf-16",
        config = { root_dir = tmp },
        is_stopped = function() return false end,
        supports_method = function() return true end,
        request = function()
          req_count = req_count + 1
          return true, 1
        end,
      },
    }
  end
  local stale_done, stale_res = false, "unset"
  lsp.enrich_node({ root = tmp, nodes_by_id = {}, nodes_by_file = {}, outgoing = {}, incoming = {} }, {
    id = "a.cpp::Widget::Widget:3",
    name = "Widget",
    file = "a.cpp",
    line = 3,
    end_line = 3,
    col = 1,
    external = false,
  }, "outgoing", function(res)
    stale_res = res
    stale_done = true
  end)
  assert(vim.wait(1000, function() return stale_done end, 10), "stale callback did not fire")
  assert_eq(stale_res, nil, "stale buffer returns nil")
  assert_eq(req_count, 0, "stale modified buffer sends zero LSP requests")

  vim.lsp.get_clients = orig_get_clients
  pcall(vim.api.nvim_buf_delete, buf, { force = true })
  cleanup_dir(tmp)
end)

run_test("lsp merges edges cleanly, disambiguates calls per column, respects constructors, and falls back on timeout", function()
  local tmp = make_temp_dir("lsp_merge")
  local f_a = tmp .. "/a.py"
  vim.fn.writefile({
    "def main():",
    "    log(dyn.process())",
    "    Fake()",
    "def log(x):",
    "    pass",
    "class Fake:",
    "    pass",
    "class Real:",
    "    def __init__(self):",
    "        pass",
    "main()",
  }, f_a)

  local idx = cli.index_graph({
    version = 1,
    root = tmp,
    files = {},
    nodes = {
      { id = "a.py::<module>:1", name = "<module>", qualified_name = "a.py::<module>", kind = "function", file = "a.py", line = 1, end_line = 11, col = 1, is_entry_point = true, external = false },
      { id = "a.py::main:1", name = "main", qualified_name = "main", kind = "function", file = "a.py", line = 1, end_line = 3, col = 1, is_entry_point = false, external = false },
      { id = "a.py::log:4", name = "log", qualified_name = "log", kind = "function", file = "a.py", line = 4, end_line = 5, col = 1, is_entry_point = false, external = false },
      { id = "a.py::Real.__init__:9", name = "__init__", qualified_name = "Real.__init__", kind = "method", file = "a.py", line = 9, end_line = 10, col = 5, is_entry_point = false, external = false },
      { id = "ext::dyn.process", name = "process", qualified_name = "dyn.process", kind = "external", file = nil, line = 0, end_line = 0, col = 0, is_entry_point = false, external = true },
    },
    edges = {
      { caller_id = "a.py::main:1", callee_id = "a.py::log:4", file = "a.py", line = 2, col = 5, confidence = "exact" },
      { caller_id = "a.py::main:1", callee_id = "ext::dyn.process", file = "a.py", line = 2, col = 13, confidence = "external" },
      { caller_id = "a.py::<module>:1", callee_id = "a.py::main:1", file = "a.py", line = 11, col = 1, confidence = "exact" },
    },
    entry_points = { "a.py::<module>:1" },
  })

  -- 1. Outgoing merge: resolving `log` at col 5 keeps `dyn.process` at col 13; `Fake` without __init__ does not steal `Real.__init__`; duplicate ranges deduped
  local merged_out = lsp.merge_edges(idx, idx.nodes_by_id["a.py::main:1"], "outgoing", {
    {
      to = {
        name = "log",
        kind = 12,
        uri = vim.uri_from_fname(f_a),
        range = { start = { line = 3, character = 0 }, ["end"] = { line = 4, character = 8 } },
        selectionRange = { start = { line = 3, character = 4 }, ["end"] = { line = 3, character = 7 } },
      },
      fromRanges = {
        { start = { line = 1, character = 4 }, ["end"] = { line = 1, character = 7 } },
        { start = { line = 1, character = 4 }, ["end"] = { line = 1, character = 7 } },
      },
    },
    {
      to = {
        name = "Fake",
        kind = 5,
        uri = vim.uri_from_fname(f_a),
        range = { start = { line = 5, character = 6 }, ["end"] = { line = 5, character = 10 } },
        selectionRange = { start = { line = 5, character = 6 }, ["end"] = { line = 5, character = 10 } },
      },
      fromRanges = {
        { start = { line = 2, character = 4 }, ["end"] = { line = 2, character = 8 } },
      },
    },
  })
  assert_eq(#merged_out, 3, "expected log [LSP], dyn.process [TS], Fake [LSP]")
  assert_eq(merged_out[1].callee_id, "a.py::log:4", "log matched")
  assert_eq(merged_out[1].source, "lsp", "log from lsp")
  assert_eq(merged_out[2].callee_id, "ext::dyn.process", "sibling call dyn.process preserved")
  assert_eq(merged_out[3].callee_id, "lsp::a.py::Fake:6", "Fake synthesized without stealing Real.__init__")

  -- 2. Incoming merge: Module item maps to `<module>`, never false self-call to line-1 `main`
  local merged_in = lsp.merge_edges(idx, idx.nodes_by_id["a.py::main:1"], "incoming", {
    {
      from = {
        name = "(module) a.py",
        kind = 2,
        uri = vim.uri_from_fname(f_a),
        range = { start = { line = 0, character = 0 }, ["end"] = { line = 0, character = 0 } },
        selectionRange = { start = { line = 0, character = 0 }, ["end"] = { line = 0, character = 0 } },
      },
      fromRanges = {
        { start = { line = 10, character = 0 }, ["end"] = { line = 10, character = 4 } },
      },
    },
  })
  assert_eq(#merged_in, 1, "single incoming caller")
  assert_eq(merged_in[1].caller_id, "a.py::<module>:1", "module item mapped to <module>")
  assert_eq(merged_in[1].source, "lsp", "lsp source")

  -- 3. Async timeout cancels the request and reports no edges
  local orig_get_clients = vim.lsp.get_clients
  local cancelled = {}
  local mock_client = lsp_client({
    id = 777,
    offset_encoding = "utf-16",
    config = { root_dir = tmp, filetypes = { "python" } },
    is_stopped = function() return false end,
    supports_method = function() return true end,
    cancel_request = function(_, rid) cancelled[#cancelled + 1] = rid end,
    request = function() return true, 42 end,
  })
  vim.lsp.get_clients = function() return { mock_client } end
  config.setup({ lsp = true, lsp_timeout_ms = 80 })

  local td_done, td_res = false, "unset"
  lsp.enrich_node(idx, idx.nodes_by_id["a.py::main:1"], "outgoing", function(res)
    td_res = res
    td_done = true
  end)
  assert(vim.wait(1000, function() return td_done end, 10), "timeout callback did not fire")
  assert_eq(td_res, nil, "timeout returns nil")
  assert_eq(cancelled, { 42 }, "timeout cancelled request 42")

  vim.lsp.get_clients = orig_get_clients
  config.setup({})
  cleanup_dir(tmp)
end)

run_test("lsp enrichment works with the Neovim 0.10 client methods", function()
  local tmp = make_temp_dir("lsp_010")
  local f = tmp .. "/a.ts"
  vim.fn.writefile({ "/* 🚀 */ function foo() { bar() }", "function bar() {}" }, f)
  local function node(name, line, col)
    return { id = "a.ts::" .. name .. ":" .. line, name = name, qualified_name = name, kind = "function", file = "a.ts", line = line, end_line = line, col = col, external = false }
  end
  local idx = cli.index_graph({ version = 1, root = tmp, files = {}, nodes = { node("foo", 1, 12), node("bar", 2, 1) }, edges = {}, entry_points = {} })
  local function rng(l, a, b) return { start = { line = l, character = a }, ["end"] = { line = l, character = b } } end

  -- 0.10 shape: methods are closures that already bind the client.
  local requests = {}
  local client = { id = 5, offset_encoding = "utf-16", config = { root_dir = tmp } }
  client.is_stopped = function() return false end
  client.supports_method = function(method, opts) return type(method) == "string" and type(opts) == "table" end
  client.cancel_request = function() end
  client.request = function(method, params, cb, bufnr)
    assert(type(method) == "string" and type(cb) == "function" and (bufnr == nil or type(bufnr) == "number"), "0.10 request signature")
    requests[#requests + 1] = params
    if method == "textDocument/prepareCallHierarchy" then
      cb(nil, { { name = "foo", kind = 12, uri = vim.uri_from_fname(f), range = rng(0, 0, 40), selectionRange = rng(0, 18, 21) } })
    else
      cb(nil, { { to = { name = "bar", kind = 12, uri = vim.uri_from_fname(f), range = rng(1, 0, 17), selectionRange = rng(1, 9, 12) }, fromRanges = { rng(0, 26, 29) } } })
    end
    return true, #requests
  end
  local orig_clients, orig_has = vim.lsp.get_clients, vim.fn.has
  vim.lsp.get_clients = function() return { client } end
  vim.fn.has = function(feature) return feature == "nvim-0.11" and 0 or orig_has(feature) end
  local loaded = package.loaded["viz.lsp"]
  package.loaded["viz.lsp"] = nil
  local lsp10 = require("viz.lsp")
  package.loaded["viz.lsp"] = loaded
  vim.fn.has = orig_has

  config.setup({ lsp = true })
  local done, res = false, nil
  lsp10.enrich_node(idx, idx.nodes_by_id["a.ts::foo:1"], "outgoing", function(r)
    res, done = r, true
  end)
  assert(vim.wait(1000, function() return done end, 10), "enrichment callback did not fire")
  vim.lsp.get_clients = orig_clients
  config.setup({})
  assert_eq(requests[1].position, { line = 0, character = 18 }, "UTF-16 position on the 0.10 API")
  assert_eq(res and #res, 1, "one merged edge")
  assert_eq(res[1].source, "lsp", "edge comes from LSP")
  assert_eq(res[1].callee_id, "a.ts::bar:2", "callee mapped to bar")
  cleanup_dir(tmp)
end)

run_test("lsp converts server columns to byte columns using the client's offset encoding", function()
  local tmp = make_temp_dir("lsp_enc")
  local f = tmp .. "/a.py"
  local call_line = '    x = "🚀🚀🚀ééé"; dyn(1)'
  vim.fn.writefile({ "def main():", call_line, 'x = "é"; def late(): pass' }, f)
  local function node(name, line, kind, external)
    return { id = name .. line, name = name, qualified_name = name, kind = kind or "function", file = not external and "a.py" or nil, line = line, end_line = line, col = 1, external = external or false }
  end
  local function new_index()
    return cli.index_graph({
      version = 1,
      root = tmp,
      files = {},
      nodes = { node("main", 1), node("dyn", 0, "external", true) },
      edges = { { caller_id = "main1", callee_id = "dyn0", file = "a.py", line = 2, col = call_line:find("dyn"), confidence = "external" } },
      entry_points = {},
    })
  end
  local function rng(l, a, b) return { start = { line = l, character = a }, ["end"] = { line = l, character = b } } end
  local utf16 = 21 -- the three rockets count twice in UTF-16
  local calls = {
    { to = { name = "dyn", kind = 12, uri = "file:///usr/lib/dyn.py", range = rng(9, 0, 9), selectionRange = rng(9, 0, 3) }, fromRanges = { rng(1, utf16, utf16 + 3) } },
    { to = { name = "late", kind = 12, uri = vim.uri_from_fname(f), range = rng(2, 0, 30), selectionRange = rng(2, 13, 17) }, fromRanges = { rng(1, 4, 5) } },
  }
  for enc, units in pairs({ ["utf-16"] = utf16, ["utf-32"] = utf16 - 3, ["utf-8"] = call_line:find("dyn") - 1 }) do
    local idx = new_index()
    calls[1].fromRanges[1] = rng(1, units, units + 3)
    calls[2].to.selectionRange = rng(2, enc == "utf-8" and 14 or 13, 18)
    local merged = lsp.merge_edges(idx, idx.nodes_by_id.main1, "outgoing", calls, enc)
    assert_eq(#merged, 2, enc .. ": dyn and late edges, no stale heuristic edge")
    assert_eq(merged[1].col, 5, enc .. ": ASCII column unchanged")
    assert_eq(merged[2].col, call_line:find("dyn"), enc .. ": byte column of dyn")
    assert_eq(idx.nodes_by_id["lsp::a.py::late:3"].col, 15, enc .. ": synthesized node column is a byte column")
  end
  cleanup_dir(tmp)
end)

run_test("lsp merge replaces only the Tree-sitter edge of the same call site", function()
  local tmp = make_temp_dir("lsp_site")
  local f = tmp .. "/a.py"
  vim.fn.writefile({ "def main():", "    f(len(x))", "    run(); q.w.run()", "    m.get(1)", "def f(x):", "    pass", "def run():", "    std::move(s)", "    size_of::<u8>()" }, f)
  local function node(id, name, line, external)
    return { id = id, name = name, qualified_name = name, kind = external and "external" or "function", file = not external and "a.py" or nil, line = line, end_line = line + 1, col = 1, external = external or false }
  end
  local function edge(callee, line, col, confidence)
    return { caller_id = "main", callee_id = callee, file = "a.py", line = line, col = col, confidence = confidence }
  end
  local idx = cli.index_graph({
    version = 1,
    root = tmp,
    files = {},
    nodes = { node("main", "main", 1), node("f", "f", 5), node("run", "run", 7), node("ext::len", "len", 0, true), node("ext::run", "run", 0, true), node("guess", "run", 4), node("guess2", "get", 4), node("ext::std::move", "move", 0, true), node("ext::size_of", "size_of", 0, true) },
    edges = {
      edge("f", 2, 5, "exact"),
      edge("ext::len", 2, 7, "external"),
      edge("guess", 3, 5, "heuristic"),
      edge("ext::run", 3, 16, "external"),
      edge("guess2", 4, 7, "heuristic"),
      edge("ext::std::move", 8, 5, "external"),
      edge("ext::size_of", 9, 5, "external"),
    },
    entry_points = {},
  })
  idx.nodes_by_id["ext::std::move"].qualified_name = "std::move"
  local function item(name, line)
    local r = { start = { line = line, character = 4 }, ["end"] = { line = line, character = 5 } }
    return { name = name, kind = 12, uri = vim.uri_from_fname(f), range = r, selectionRange = r }
  end
  local function from(line, col, len) return { start = { line = line, character = col }, ["end"] = { line = line, character = col + (len or 1) } } end
  local function external(name) return { name = name, kind = 12, uri = "file:///usr/lib/x.rs", range = from(0, 0), selectionRange = from(0, 0) } end
  local merged = lsp.merge_edges(idx, idx.nodes_by_id.main, "outgoing", {
    { to = item("f", 4), fromRanges = { from(1, 4), from(3, 4, 5) } }, -- 4:5 starts at the receiver `m` of `m.get`
    { to = item("run", 6), fromRanges = { from(2, 4, 3) } },
    { to = external("move"), fromRanges = { from(7, 9, 4) } }, -- the TS column is at `std`, the range at `move`
    { to = external("size_of"), fromRanges = { from(8, 4, 13) } }, -- the range spans `size_of::<u8>`
  })
  local got = {}
  for _, e in ipairs(merged) do
    got[#got + 1] = string.format("%s %d:%d %s", e.callee_id, e.line, e.col, e.source)
  end
  assert_eq(got, { "f 2:5 lsp", "ext::len 2:7 treesitter", "run 3:5 lsp", "ext::run 3:16 treesitter", "f 4:5 lsp", "lsp_ext::file:///usr/lib/x.rs::move:1 8:10 lsp", "lsp_ext::file:///usr/lib/x.rs::size_of:1 9:5 lsp" }, "other calls on the line survive; guesses at resolved sites are replaced")

  -- Incoming: the covered text is the callee's (`get`), not the LSP caller's.
  local idx2 = cli.index_graph({
    version = 1,
    root = tmp,
    files = {},
    nodes = { node("outer", "outer", 1), node("inner", "inner", 5), node("get", "get", 1) },
    edges = { { caller_id = "outer", callee_id = "get", file = "a.py", line = 4, col = 7, confidence = "heuristic" } },
    entry_points = {},
  })
  local incoming = lsp.merge_edges(idx2, idx2.nodes_by_id.get, "incoming", { { from = item("inner", 4), fromRanges = { from(3, 4, 5) } } })
  assert_eq({ #incoming, incoming[1].caller_id, incoming[1].source }, { 1, "inner", "lsp" }, "stale heuristic caller replaced")
  cleanup_dir(tmp)
end)

run_test("lsp merge drops a Tree-sitter guess only when the LSP range ends where its callee text ends", function()
  -- Each case: source lines by number, the LSP range {line, col, end line, end col} (1-based, end exclusive) and its
  -- text, and the Tree-sitter guesses {qualified name, line, col, kept}. One LSP edge is always produced.
  local cases = {
    { "pyright: np.array(ab()) keeps np.array", { [2] = "    np.array(ab())" }, { 2, 14, 2, 16 }, "ab", { { "np.array", 2, 8, true } } },
    { "m.get(b.run()) keeps Cache.get", { [2] = "    m.get(b.run())" }, { 2, 11, 2, 16 }, "b.run", { { "Cache.get", 2, 7, true } } },
    { "json.loads(read()) keeps json.loads", { [2] = "    json.loads(read())" }, { 2, 16, 2, 20 }, "read", { { "json.loads", 2, 10, true } } },
    { "Go y.Get(f()) keeps y.Get", { [2] = "    y.Get(f())" }, { 2, 11, 2, 12 }, "f", { { "y.Get", 2, 7, true } } },
    { "tsserver new m2.Cache replaces the constructor guess", { [5] = "  new m2.Cache(1);" }, { 5, 7, 5, 15 }, "m2.Cache", { { "Cache.constructor", 5, 10, false } } },
    { "range of just Foo in new m.Foo()", { [5] = "  new m.Foo()" }, { 5, 9, 5, 12 }, "Foo", { { "Foo.constructor", 5, 9, false } } },
    { "clangd new ns::Point(2): the range covers only ns", { [7] = "  new ns::Point(2)" }, { 7, 7, 7, 9 }, "ns", { { "ns::Point", 7, 7, false } } },
    { "clangd ns::Point(3)", { [7] = "  ns::Point(3)" }, { 7, 3, 7, 5 }, "ns", { { "ns::Point", 7, 3, false } } },
    { "clangd Stack<int>::make(): the edge name has no <int>", { [10] = "  Stack<int>::make()" }, { 10, 15, 10, 19 }, "make", { { "Stack::make", 10, 3, false } } },
    { "Roslyn this.Get(b.Run(1)) covers the whole call", { [2] = "    this.Get(b.Run(1))" }, { 2, 5, 2, 23 }, "this.Get(b.Run(1))", { { "Cache.Get", 2, 10, false }, { "Cache.Run", 2, 16, true } } },
    { "Roslyn b.Run(1) as an argument keeps Get", { [2] = "    this.Get(b.Run(1))" }, { 2, 14, 2, 22 }, "b.Run(1)", { { "Cache.Get", 2, 10, true }, { "Cache.Run", 2, 16, false } } },
    { "Roslyn a.Get().Run<int>(1)", { [2] = "    a.Get().Run<int>(1)" }, { 2, 5, 2, 24 }, "a.Get().Run<int>(1)", { { "Cache.Get", 2, 7, true }, { "Cache.Run", 2, 13, false } } },
    { "Roslyn new Dto { Id = Next() }", { [2] = "    new Dto { Id = Next() }" }, { 2, 5, 2, 28 }, "new Dto { Id = Next() }", { { "Dto", 2, 9, false }, { "Next", 2, 20, true } } },
    { "Roslyn b.Save(Next()) over two lines", { [2] = "    b.Save(", [3] = "      Next())" }, { 2, 5, 3, 14 }, "b.Save(\n      Next())", { { "Repo.Save", 2, 7, false }, { "Next", 3, 7, true } } },
    { "inner get survives the outer c.wrap(...).get range", { [4] = "    c.wrap(m.get(1)).get(2)" }, { 4, 5, 4, 25 }, "c.wrap(m.get(1)).get", { { "Cache.get", 4, 14, true } } },
    {
      "both inner gets survive a multi-line outer range",
      { [4] = "  c", [5] = "    .a(m.get(1), m.get(2)).get(2)" },
      { 4, 3, 5, 31 },
      "c\n    .a(m.get(1), m.get(2)).get",
      { { "Cache.get", 5, 10, true }, { "Cache.get", 5, 20, true } },
    },
  }
  local tmp = make_temp_dir("lsp_text")
  for _, case in ipairs(cases) do
    local label, src, r, text, guesses = unpack(case)
    local lines = { "def main():" }
    for i = 2, math.max(unpack(vim.tbl_keys(src))) do
      lines[i] = src[i] or ""
    end
    vim.fn.writefile(lines, tmp .. "/a.py")
    local covered = r[1] == r[3] and lines[r[1]]:sub(r[2], r[4] - 1)
      or lines[r[1]]:sub(r[2]) .. "\n" .. lines[r[3]]:sub(1, r[4] - 1)
    assert_eq(covered, text, label .. ": the range covers the text it claims")

    local nodes, edges, want = { { id = "main", name = "main", qualified_name = "main", kind = "function", file = "a.py", line = 1, end_line = 1, col = 1, external = false } }, {}, {}
    for i, g in ipairs(guesses) do
      local id = "guess" .. i
      nodes[#nodes + 1] = { id = id, name = g[1]:match("[%w_]+$"), qualified_name = g[1], kind = "function", file = "a.py", line = 1, end_line = 1, col = 1, external = false }
      edges[#edges + 1] = { caller_id = "main", callee_id = id, file = "a.py", line = g[2], col = g[3], confidence = "heuristic" }
      if g[4] then
        want[#want + 1] = id
      end
    end
    local idx = cli.index_graph({ version = 1, root = tmp, files = {}, nodes = nodes, edges = edges, entry_points = {} })
    local pos = function(l, c) return { line = l - 1, character = c - 1 } end
    local target = { name = "x", kind = 12, uri = "file:///usr/lib/x.rs", range = { start = pos(1, 1), ["end"] = pos(1, 2) }, selectionRange = { start = pos(1, 1), ["end"] = pos(1, 2) } }
    local merged = lsp.merge_edges(idx, idx.nodes_by_id.main, "outgoing", { { to = target, fromRanges = { { start = pos(r[1], r[2]), ["end"] = pos(r[3], r[4]) } } } })
    local got = {}
    for _, e in ipairs(merged) do
      if e.source ~= "lsp" then
        got[#got + 1] = e.callee_id
      end
    end
    table.sort(got)
    assert_eq(got, want, label)
    assert_eq(#merged, #want + 1, label .. ": exactly one LSP edge")
  end
  cleanup_dir(tmp)
end)

run_test("lsp position picks the declaration, not a later qualified call, on one-line definitions", function()
  local tmp = make_temp_dir("lsp_decl")
  local f = tmp .. "/a.src"
  vim.fn.writefile({
    "impl W { fn len(&self) -> usize { helper(); self.v.len() } }",
    "function close(cb) { return srv.close(cb); }",
    "void A::run() { B::run(); run(); }",
    "function M.run() return M.run() end",
    "template <typename T> Stack<T>::Stack(int n) { helper(); }",
    "func Len[T any](c C) int { return c.Len(1) }",
    "def get[T](x): return x.get()",
    "  foo?(x) { return this.b.foo(x) }",
    "func (e *Error[T]) Error() string { return fmt.Sprint(e) }",
    "func (s Set[T]) Set(x T) { s.m.Set(x) }",
  }, f)
  local function at(name, line, col)
    return lsp.compute_lsp_position(f, -1, { name = name, line = line, end_line = line, col = col }, "utf-16")
  end
  assert_eq(at("len", 1, 10), { line = 0, character = 12 }, "Rust method before self.v.len()")
  assert_eq(at("close", 2, 1), { line = 1, character = 9 }, "JS function before srv.close()")
  assert_eq(at("run", 3, 1), { line = 2, character = 8 }, "qualified C++ definition")
  assert_eq(at("run", 4, 1), { line = 3, character = 11 }, "qualified Lua definition")
  assert_eq(at("Stack", 5, 1), { line = 4, character = 32 }, "out-of-class template constructor")
  assert_eq(at("Len", 6, 1), { line = 5, character = 5 }, "generic Go function")
  assert_eq(at("get", 7, 1), { line = 6, character = 4 }, "generic Python function")
  assert_eq(at("foo", 8, 1), { line = 7, character = 2 }, "optional TypeScript method")
  assert_eq(at("Error", 9, 1), { line = 8, character = 19 }, "method named like its generic receiver type")
  assert_eq(at("Set", 10, 1), { line = 9, character = 16 }, "method named like its generic receiver type, value receiver")
  cleanup_dir(tmp)
end)

-- Item names as sent by Roslyn's language server and csharp-ls.
run_test("lsp matches C# item names to their nodes", function()
  local cases = {
    { "Box<int>.Put<U>(U)", "Box.Put" },
    { "Put<U>(U)", "Box.Put" },
    { "Dictionary<string, List<int>>.Add(System.Func<int, bool>)", "Dictionary.Add" },
    { "Store.System.IComparable<Shop.Order>.CompareTo(Shop.Order)", "Store.CompareTo" },
    { "Store.this[Shop.Order]", "Store.this[]" },
    { "this[int]", "Store.this[]" },
    { "Store.Store()", "Store.static Store" },
    { "~Store()", "Store.~Store" },
    { "Box<T>.explicit operator int(Shop.Box<T>)", "Box.operator int" },
    { "operator +(Box<T>, Box<T>)", "Box.operator +" },
    { "Box<T>.operator <(Shop.Box<T>, Shop.Box<T>)", "Box.operator <" },
  }
  local range = { start = { line = 1, character = 0 }, ["end"] = { line = 1, character = 1 } }
  local site = { start = { line = 0, character = 0 }, ["end"] = { line = 0, character = 1 } } -- the call site in `Main` (line 1)
  for _, case in ipairs(cases) do
    local function node(id, qualified_name, line)
      return { id = id, name = qualified_name:match("[^.]+$"), qualified_name = qualified_name, kind = "method", file = "A.cs", line = line, end_line = line, col = 1, external = false }
    end
    local idx = cli.index_graph({ version = 1, root = "/p", files = {}, nodes = { node("caller", "Main", 1), node("callee", case[2], 2) }, edges = {}, entry_points = {} })
    local item = { name = case[1], kind = 6, uri = "file:///p/A.cs", range = range, selectionRange = range }
    local merged = lsp.merge_edges(idx, idx.nodes_by_id.caller, "outgoing", { { to = item, fromRanges = { site } } })
    assert_eq(merged[1].callee_id, "callee", case[1])
  end
end)

run_test("lsp maps the caller of C# top-level statements to <module>", function()
  local function node(name, line, end_line)
    return { id = name, name = name, qualified_name = name, kind = "function", file = "Program.cs", line = line, end_line = end_line, col = 1, external = false }
  end
  local idx = cli.index_graph({ version = 1, root = "/p", files = {}, nodes = { node("<module>", 1, 3), node("Helper", 3, 3) }, edges = {}, entry_points = {} })
  local range = { start = { line = 0, character = 0 }, ["end"] = { line = 3, character = 0 } }
  for _, name in ipairs({ "Program.<top-level-statements-entry-point>", "<top-level-statements-entry-point>" }) do -- Roslyn, csharp-ls
    local item = { name = name, kind = 6, uri = "file:///p/Program.cs", range = range, selectionRange = range }
    local merged = lsp.merge_edges(idx, idx.nodes_by_id.Helper, "incoming", { { from = item, fromRanges = {} } })
    assert_eq(merged[1].caller_id, "<module>", name)
  end
end)

run_test("lsp ignores the fields and auto-properties a C# method reads", function()
  local function node(name, line)
    return { id = name, name = name, qualified_name = "Order." .. name, kind = "method", file = "A.cs", line = line, end_line = line, col = 1, external = false }
  end
  local idx = cli.index_graph({ version = 1, root = "/p", files = {}, nodes = { node("Save", 1), node("Total", 2) }, edges = {}, entry_points = {} })
  local function call(name, kind, line)
    local range = { start = { line = line - 1, character = 0 }, ["end"] = { line = line - 1, character = 1 } }
    local site = { start = { line = 0, character = 0 }, ["end"] = { line = 0, character = 1 } } -- the call site in `Save` (line 1)
    return { to = { name = "Order." .. name, kind = kind, uri = "file:///p/A.cs", range = range, selectionRange = range }, fromRanges = { site } }
  end
  -- `Total` has a body, so it is a node; `Id` and `_name` are not.
  local merged = lsp.merge_edges(idx, idx.nodes_by_id.Save, "outgoing", { call("Total", 7, 2), call("Id", 7, 3), call("_name", 8, 4), call("Order()", 6, 5) })
  local got = vim.tbl_map(function(e) return e.callee_id end, merged)
  table.sort(got)
  assert_eq(got, { "Total", "lsp::A.cs::Order.Order:5" }, "callees")
end)

run_test("lsp keeps the calls of a C# local function apart from those of its method", function()
  local function node(name, line, end_line)
    return { id = name, name = name, qualified_name = name, kind = "method", file = "A.cs", line = line, end_line = end_line, col = 1, external = false }
  end
  local idx = cli.index_graph({ version = 1, root = "/p", files = {}, nodes = { node("Save", 1, 5), node("Local", 3, 4), node("Log", 7, 7) }, edges = {}, entry_points = {} })
  local function from(line) return { start = { line = line - 1, character = 8 }, ["end"] = { line = line - 1, character = 11 } } end
  local calls = { { to = { name = "Log(string)", kind = 6, uri = "file:///p/A.cs", range = from(7), selectionRange = from(7) }, fromRanges = { from(2), from(4) } } }
  for name, line in pairs({ Save = 2, Local = 4 }) do
    local merged = lsp.merge_edges(idx, idx.nodes_by_id[name], "outgoing", calls)
    assert_eq({ #merged, merged[1].line }, { 1, line }, name .. " keeps its own call")
  end
end)

run_test("lsp drops same-name foreign calls that carry no call site", function()
  local function node(id, name, file, line)
    return { id = id, name = name, qualified_name = name, kind = "function", file = file, line = line, end_line = line, col = 1, external = false }
  end
  local function def(line, a, b)
    return { start = { line = line - 1, character = a }, ["end"] = { line = line - 1, character = b } }
  end
  -- Two `main`s (src/main.c and build.c) in the same compilation database: clangd answers
  -- for BOTH, so `src/main.c::main` also receives build.c::main's call to compile_build_file.
  local idx = cli.index_graph({ version = 1, root = "/p", files = {}, nodes = {
    node("src_main", "main", "src/main.c", 15),
    node("build_main", "main", "build.c", 766),
    node("helper", "helper", "src/main.c", 40),
    node("compile_build_file", "compile_build_file", "build.c", 10),
  }, edges = {}, entry_points = {} })
  -- The foreign call arrives with an empty fromRanges (its call site is in the other file).
  local calls = {
    { to = { name = "compile_build_file", kind = 12, uri = "file:///p/build.c", range = def(10, 4, 21), selectionRange = def(10, 4, 21) }, fromRanges = {} },
    { to = { name = "puts", kind = 12, uri = "file:///usr/include/stdio.h", range = def(1, 4, 8), selectionRange = def(1, 4, 8) }, fromRanges = {} },
    { to = { name = "helper", kind = 12, uri = "file:///p/src/main.c", range = def(40, 4, 10), selectionRange = def(40, 4, 10) }, fromRanges = { def(20, 4, 10) } },
  }
  local merged = lsp.merge_edges(idx, idx.nodes_by_id.src_main, "outgoing", calls)
  local got = vim.tbl_map(function(e) return e.callee_id end, merged)
  table.sort(got)
  assert_eq(got, { "helper" }, "the foreign call with no call site is dropped")
  assert_eq(vim.tbl_count(idx.nodes_by_id), 4, "a dropped call gets no node")
end)

run_test("lsp-synthesized nodes never become fallback roots", function()
  local tmp = make_temp_dir("lsp_roots")
  local f = tmp .. "/a.py"
  vim.fn.writefile({ "def x():", "    y()", "def y():", "    pass", "class Klass: pass" }, f)
  local function node(name, line)
    return { id = name, name = name, qualified_name = name, kind = "function", file = "a.py", line = line, end_line = line + 1, col = 1, external = false }
  end
  local idx = cli.index_graph({ version = 1, root = tmp, files = {}, nodes = { node("x", 1), node("y", 3) }, edges = {}, entry_points = {} })
  local state = tree_mod.new(idx, {})
  local before = tree_mod.get_root_ids(state)
  local r = { start = { line = 4, character = 6 }, ["end"] = { line = 4, character = 11 } }
  local merged = lsp.merge_edges(idx, idx.nodes_by_id.x, "outgoing", {
    { to = { name = "Klass", kind = 5, uri = vim.uri_from_fname(f), range = r, selectionRange = r }, fromRanges = { r } },
  })
  assert_eq(merged[1].callee_id, "lsp::a.py::Klass:5", "Klass synthesized")
  assert_eq(tree_mod.get_root_ids(state), before, "root list unchanged by LSP-synthesized nodes")
  tree_mod.set_filter(state, "klass")
  assert_eq(tree_mod.get_root_ids(state), { "lsp::a.py::Klass:5" }, "the project filter still finds them")
  -- A module item for a file the scan has no nodes in becomes that file's `<module>` node.
  vim.fn.writefile({ "x()" }, tmp .. "/z.py")
  local top = { start = { line = 0, character = 0 }, ["end"] = { line = 0, character = 0 } }
  lsp.merge_edges(idx, idx.nodes_by_id.y, "incoming", {
    { from = { name = "z.py", kind = 2, uri = vim.uri_from_fname(tmp .. "/z.py"), range = top, selectionRange = top }, fromRanges = {} },
  })
  tree_mod.set_filter(state, "z.py")
  assert_eq(tree_mod.get_root_ids(state), { "z.py::<module>:1" }, "including module nodes the server added")
  cleanup_dir(tmp)
end)

run_test("lsp merge skips malformed items and keeps the rest", function()
  local tmp = make_temp_dir("lsp_bad")
  local f = tmp .. "/a.py"
  vim.fn.writefile({ "def main():", "    f(); g()", "def f(): pass", "def g(): pass" }, f)
  local function node(name, line)
    return { id = name, name = name, qualified_name = name, kind = "function", file = "a.py", line = line, end_line = line, col = 1, external = false }
  end
  local idx = cli.index_graph({ version = 1, root = tmp, files = {}, nodes = { node("main", 1), node("f", 3), node("g", 4) }, edges = {}, entry_points = {} })
  local function rng(l, a) return { start = { line = l, character = a }, ["end"] = { line = l, character = a + 1 } } end
  local function item(name, line) return { name = name, kind = 12, uri = vim.uri_from_fname(f), range = rng(line, 4), selectionRange = rng(line, 4) } end
  local no_uri = item("f", 2)
  no_uri.uri = nil
  local merged = lsp.merge_edges(idx, idx.nodes_by_id.main, "outgoing", {
    { to = no_uri, fromRanges = { rng(1, 4) } },
    { to = { name = "f", kind = 12, uri = vim.uri_from_fname(f) }, fromRanges = { rng(1, 4) } },
    { to = item("f", 2), fromRanges = { rng(1, 4), "bad" } },
    { fromRanges = { rng(1, 4) } },
    { to = item("g", 3), fromRanges = { rng(1, 9) } },
  })
  assert_eq(#merged, 1, "only the well-formed item is merged")
  assert_eq({ merged[1].callee_id, merged[1].line, merged[1].col }, { "g", 2, 10 }, "g edge")
  cleanup_dir(tmp)
end)

run_test("ui accepts any border Neovim does and falls back to rounded with one warning", function()
  local idx = cli.index_graph({ version = 1, root = "/proj", files = {}, nodes = {}, edges = {}, entry_points = {} })
  local warnings, orig_notify = {}, vim.notify
  vim.notify = function(msg) warnings[#warnings + 1] = msg end
  config.setup({ window = { border = vim.fn.has("nvim-0.11") == 1 and "bold" or "double" } })
  local s = ui.open(idx)
  assert_eq(vim.api.nvim_win_get_config(s.tree_win).border[1], vim.fn.has("nvim-0.11") == 1 and "┏" or "╔", "configured border is used")
  assert_eq(#warnings, 0, "valid border does not warn")
  config.setup({ window = { border = "bogus" } })
  s = ui.open(idx)
  assert_eq(vim.api.nvim_win_get_config(s.tree_win).border[1], "╭", "unknown border falls back to rounded")
  assert_eq(#warnings, 1, "one warning")
  vim.api.nvim_exec_autocmds("VimResized", {})
  assert(ui.is_open(), "resize keeps the fallback border")
  config.setup({ window = { border = false } })
  s = ui.open(idx)
  assert_eq(vim.api.nvim_win_get_config(s.tree_win).border[1], "╭", "a non-string, non-table border means rounded")
  vim.notify = orig_notify
  ui.close()
  config.setup({})
end)

run_test("ui opened from another tab replaces the old modal without jumping back to its tab", function()
  local idx = cli.index_graph({ version = 1, root = "/proj", files = {}, nodes = {}, edges = {}, entry_points = {} })
  local first_tab = vim.api.nvim_get_current_tabpage()
  vim.cmd("vsplit")
  local origin = vim.api.nvim_get_current_win()
  vim.cmd("wincmd p")
  ui.open(idx, { origin_win = origin })
  vim.cmd("tabnew")
  local second_tab = vim.api.nvim_get_current_tabpage()
  local s = ui.open(idx)
  assert_eq(vim.api.nvim_get_current_tabpage(), second_tab, "still in the second tab")
  assert_eq(vim.api.nvim_get_current_win(), s.tree_win, "new tree has focus")
  ui.close()
  assert_eq(vim.api.nvim_get_current_tabpage(), second_tab, "closing returns to the origin in this tab")
  vim.cmd("tabclose")
  assert_eq(vim.api.nvim_get_current_tabpage(), first_tab, "back in the first tab")
  assert_eq(vim.api.nvim_get_current_win(), origin, "the first tab kept its origin window focused")
  vim.cmd("only")
end)

run_test("ui opened from insert mode leaves insert mode so keys reach the modal", function()
  local chan = vim.fn.jobstart({ vim.v.progpath, "--embed", "--headless", "-u", "NONE", "-i", "NONE", "-n", "--cmd", "set rtp^=" .. REPO_ROOT }, { rpc = true })
  local function lua(code) return vim.rpcrequest(chan, "nvim_exec_lua", code, {}) end
  vim.rpcrequest(chan, "nvim_input", "i")
  assert(vim.wait(2000, function() return vim.rpcrequest(chan, "nvim_get_mode").mode == "i" end, 5), "child enters insert mode")
  lua([[require("viz.ui").open(require("viz.cli").index_graph({ version = 1, root = "/proj", files = {}, nodes = {}, edges = {}, entry_points = {} }))]])
  local left = vim.wait(2000, function() return vim.rpcrequest(chan, "nvim_get_mode").mode == "n" end, 5)
  vim.rpcrequest(chan, "nvim_input", "q")
  local closed = vim.wait(2000, function() return not lua("return require('viz.ui').is_open()") end, 5)
  vim.fn.jobstop(chan)
  assert(left, "modal must not stay in insert mode")
  assert(closed, "q must reach the modal's keymap")
end)

run_test("cursor-mode filter reaches every node of a long call chain", function()
  local nodes, edges = {}, {}
  for i = 1, 6000 do
    nodes[i] = { id = "f.py::c" .. i, name = "c" .. i, qualified_name = "c" .. i, kind = "function", file = "f.py", line = i, end_line = i, col = 1, signature = "", is_entry_point = false, external = false }
    edges[i] = { caller_id = "f.py::c" .. i, callee_id = "f.py::c" .. i + 1, file = "f.py", line = i, col = 1, confidence = "exact" }
  end
  edges[6000] = nil
  local idx = cli.index_graph({ version = 1, root = "/proj", files = {}, nodes = nodes, edges = edges, entry_points = {} })
  local state = tree_mod.new(idx, { root_node_ids = { "f.py::c1" }, filter = "c6000" })
  assert_eq(tree_mod.get_root_ids(state), { "f.py::c6000" }, "node 6000 calls deep is found")
end)

run_test("ui asks the language server again after a missing client or an empty reply", function()
  local tmp = make_temp_dir("lsp_retry")
  vim.fn.writefile({ "def main():", "    pass", "def helper():", "    pass" }, tmp .. "/a.py")
  local idx
  cli.scan({ root = tmp, no_cache = true }, function(err, res)
    assert(not err, err)
    idx = res
  end)
  assert(vim.wait(5000, function() return idx end, 10), "fixture scan timed out")
  local main_id
  for id, node in pairs(idx.nodes_by_id) do
    if node.name == "main" then
      main_id = id
    end
  end
  local function range(line, a, b)
    return { start = { line = line, character = a }, ["end"] = { line = line, character = b } }
  end
  local function item(name, line)
    return { name = name, kind = 12, uri = vim.uri_from_fname(tmp .. "/a.py"), range = range(line, 0, 99), selectionRange = range(line, 4, 4 + #name) }
  end
  local calls, reply = 0, {}
  local client = lsp_client({
    id = 903,
    offset_encoding = "utf-16",
    config = { root_dir = tmp },
    is_stopped = function() return false end,
    supports_method = function() return true end,
    cancel_request = function() end,
    request = function(_, method, _, cb)
      vim.schedule(function()
        if method:find("prepare") then
          cb(nil, { item("main", 0) })
        else
          calls = calls + 1
          cb(nil, reply)
        end
      end)
      return true, 1
    end,
  })
  local orig_get_clients = vim.lsp.get_clients
  vim.lsp.get_clients = function() return {} end
  config.setup({ lsp = true, lsp_timeout_ms = 2000 })

  local s = ui.open(idx, { root_node_ids = { main_id } })
  local function wait_idle() vim.wait(100, function() return false end) end
  local function reopen_row() -- collapse and expand the root again
    vim.api.nvim_win_set_cursor(s.tree_win, { 1, 0 })
    vim.api.nvim_feedkeys("h", "tx", false)
    vim.api.nvim_feedkeys("l", "tx", false)
    wait_idle()
  end
  wait_idle() -- no client attached yet
  vim.lsp.get_clients = function() return { client } end
  reopen_row()
  assert_eq(calls, 1, "a missing client must not stop later queries")
  assert_eq(#s.rows, 1, "empty reply shows nothing new")
  reopen_row()
  assert_eq(calls, 2, "an empty reply must not stop later queries")
  reply = { { to = item("helper", 2), fromRanges = { range(1, 4, 5) } } }
  reopen_row()
  assert_eq(calls, 3, "asked again")
  assert_eq(#s.rows, 2, "the non-empty reply adds the child")
  reopen_row()
  assert_eq(calls, 3, "edges that arrived are kept, not requested again")
  assert_eq(#s.rows, 2, "child still shown")

  vim.lsp.get_clients = orig_get_clients
  ui.close()
  config.setup({})
  cleanup_dir(tmp)
end)

run_test("ui refresh asks the language server again for every expanded row, nested ones included", function()
  local tmp = make_temp_dir("lsp_refresh")
  vim.fn.writefile({ "def main():", "    pass", "def helper():", "    pass", "def leaf():", "    pass" }, tmp .. "/a.py")
  local idx
  cli.scan({ root = tmp, no_cache = true }, function(err, res)
    assert(not err, err)
    idx = res
  end)
  assert(vim.wait(5000, function() return idx end, 10), "fixture scan timed out")
  local main_id
  for id, node in pairs(idx.nodes_by_id) do
    if node.name == "main" then
      main_id = id
    end
  end
  local function range(line, a, b)
    return { start = { line = line, character = a }, ["end"] = { line = line, character = b } }
  end
  local function item(name, line)
    return { name = name, kind = 12, uri = vim.uri_from_fname(tmp .. "/a.py"), range = range(line, 0, 99), selectionRange = range(line, 4, 4 + #name) }
  end
  local items = { main = item("main", 0), helper = item("helper", 2), leaf = item("leaf", 4) }
  local callee = { main = "helper", helper = "leaf" }
  local client = lsp_client({
    id = 904,
    offset_encoding = "utf-16",
    config = { root_dir = tmp },
    is_stopped = function() return false end,
    supports_method = function() return true end,
    cancel_request = function() end,
    request = function(_, method, params, cb)
      vim.schedule(function()
        if method:find("prepare") then
          cb(nil, vim.tbl_values(items))
        else
          local to = callee[params.item.name]
          cb(nil, to and { { to = items[to], fromRanges = { range(1, 4, 5) } } } or {})
        end
      end)
      return true, 1
    end,
  })
  local orig_get_clients = vim.lsp.get_clients
  vim.lsp.get_clients = function() return { client } end
  config.setup({ lsp = true, lsp_timeout_ms = 2000 })

  local s = ui.open(idx, { root_node_ids = { main_id } })
  assert(vim.wait(2000, function() return #s.rows == 2 end, 10), "main expands to helper")
  vim.api.nvim_win_set_cursor(s.tree_win, { 2, 0 })
  vim.api.nvim_feedkeys("l", "tx", false)
  assert(vim.wait(2000, function() return #s.rows == 3 end, 10), "helper expands to leaf")

  ui.refresh()
  assert(vim.wait(5000, function() return not s.refreshing end, 10), "refresh finished")
  assert(vim.wait(2000, function() return #s.rows == 3 end, 10), "LSP subtrees survive a refresh")
  assert_eq(s.rows[3].node.name, "leaf", "nested LSP child is back")
  local _, lines = tree_mod.render(s.tree)
  assert_eq(vim.api.nvim_buf_get_lines(s.tree_buf, 0, -1, false), lines, "buffer equals a fresh render")

  vim.lsp.get_clients = orig_get_clients
  ui.close()
  config.setup({})
  cleanup_dir(tmp)
end)

run_test("ui refresh restores LSP subtrees below collapsed, filtered and repeated rows", function()
  local tmp = make_temp_dir("lsp_refresh2")
  vim.fn.writefile({ "def r1():", "    mid()", "def r2():", "    mid()", "def mid():", "    pass", "def helper():", "    pass", "def leaf():", "    pass" }, tmp .. "/a.py")
  local idx
  cli.scan({ root = tmp, no_cache = true }, function(err, res)
    assert(not err, err)
    idx = res
  end)
  assert(vim.wait(5000, function() return idx end, 10), "fixture scan timed out")
  local ids = {}
  for id, node in pairs(idx.nodes_by_id) do
    ids[node.name] = id
  end
  local function range(line, a, b)
    return { start = { line = line, character = a }, ["end"] = { line = line, character = b } }
  end
  local function item(name, line)
    return { name = name, kind = 12, uri = vim.uri_from_fname(tmp .. "/a.py"), range = range(line, 0, 99), selectionRange = range(line, 4, 4 + #name) }
  end
  local items = { mid = item("mid", 4), helper = item("helper", 6), leaf = item("leaf", 8) }
  local callee = { mid = "helper", helper = "leaf" } -- LSP-only edges
  local client = lsp_client({
    id = 905,
    offset_encoding = "utf-16",
    config = { root_dir = tmp },
    is_stopped = function() return false end,
    supports_method = function() return true end,
    cancel_request = function() end,
    request = function(_, method, params, cb)
      vim.schedule(function()
        if method:find("prepare") then
          cb(nil, vim.tbl_values(vim.tbl_extend("force", items, { r1 = item("r1", 0), r2 = item("r2", 2) })))
        else
          local to = callee[params.item.name]
          cb(nil, to and { { to = items[to], fromRanges = { range(1, 4, 5) } } } or {})
        end
      end)
      return true, 1
    end,
  })
  local orig_get_clients, orig_input = vim.lsp.get_clients, vim.ui.input
  vim.lsp.get_clients = function() return { client } end
  config.setup({ lsp = true, lsp_timeout_ms = 2000 })

  local s = ui.open(idx, { root_node_ids = { ids.r1, ids.r2 } })
  local function leaves(prefix) -- shown `leaf` rows below the root with id `prefix`
    local n = 0
    for _, row in ipairs(s.rows) do
      n = n + (row.node.name == "leaf" and vim.startswith(row.path_key, prefix) and 1 or 0)
    end
    return n
  end
  local function refresh()
    ui.refresh()
    assert(vim.wait(5000, function() return not s.refreshing end, 10), "refresh finished")
  end
  -- `helper` is expanded below r2 only, but a reply for `mid` arrives through r1's path.
  local r1, r2, mid, helper = ids.r1, ids.r2, ids.mid, ids.helper
  s.tree.expanded = { [r1] = true, [r1 .. "\0" .. mid] = true, [r2] = true, [r2 .. "\0" .. mid] = true, [r2 .. "\0" .. mid .. "\0" .. helper] = true }
  refresh()
  assert(vim.wait(2000, function() return leaves(r2) == 1 end, 10), "a reply restores the subtree expanded under another path")

  -- Collapse both roots, refresh, expand r1 again: nothing was asked while its rows were hidden.
  s.tree.expanded[r1 .. "\0" .. mid .. "\0" .. helper] = true
  for line = 1, 2 do
    vim.api.nvim_win_set_cursor(s.tree_win, { line, 0 })
    vim.api.nvim_feedkeys("h", "tx", false)
  end
  assert_eq(#s.rows, 2, "both roots collapsed")
  refresh()
  vim.api.nvim_win_set_cursor(s.tree_win, { 1, 0 })
  vim.api.nvim_feedkeys("l", "tx", false)
  assert(vim.wait(2000, function() return leaves(r1) == 1 end, 10), "expanding restores rows that stayed expanded")

  -- Refresh behind a filter, then clear it.
  vim.ui.input = function(_, on_confirm) on_confirm("zzz_no_match") end
  vim.api.nvim_feedkeys("/", "tx", false)
  assert_eq(#s.rows, 0, "filter hides everything")
  refresh()
  vim.api.nvim_feedkeys(vim.api.nvim_replace_termcodes("<C-l>", true, false, true), "tx", false)
  assert(vim.wait(2000, function() return leaves(r1) == 1 end, 10), "clearing the filter restores the subtrees")

  -- Expanding the same node under two roots while its first request is pending expands both rows.
  s = ui.open(idx, { root_node_ids = { r1, r2 } })
  for _, step in ipairs({ { 1, "l" }, { 3, "l" }, { 2, "l" }, { 4, "l" } }) do -- r1, r2, mid below r1, mid below r2
    vim.api.nvim_win_set_cursor(s.tree_win, { step[1], 0 })
    vim.api.nvim_feedkeys(step[2], "tx", false)
  end
  assert(vim.wait(2000, function() return #s.rows == 6 end, 10), "both `mid` rows show helper")

  -- A filter turns reachable nodes into top-level rows, so a reply can reveal expanded rows anywhere.
  s = ui.open(idx, { root_node_ids = { r1 }, filter = "a.py" })
  s.tree.expanded = { [mid] = true, [helper] = true }
  refresh()
  assert(vim.wait(2000, function() return #vim.tbl_filter(function(row) return row.node.name == "leaf" end, s.rows) > 0 end, 10), "filtered top-level rows are asked too")

  vim.lsp.get_clients, vim.ui.input = orig_get_clients, orig_input
  ui.close()
  config.setup({})
  cleanup_dir(tmp)
end)

run_test("tree keeps expanded paths through LSP-synthesised nodes across an index update", function()
  local function node(id, name, line)
    return { id = id, name = name, qualified_name = name, kind = "function", file = "f.py", line = line, end_line = line, col = 1, signature = "", is_entry_point = false, external = false }
  end
  local function graph(nodes)
    return cli.index_graph({ version = 1, root = "/proj", files = {}, nodes = nodes, edges = {}, entry_points = {} })
  end
  local old = graph({ node("f.py::a:1", "a", 1), node("lsp::f.py::x:3", "x", 3) })
  local state = tree_mod.new(old, {})
  state.expanded = { ["f.py::a:1"] = true, ["f.py::a:1\0lsp::f.py::x:3"] = true }
  tree_mod.update_index(state, graph({ node("f.py::a:1", "a", 1) }))
  assert_eq(state.expanded, { ["f.py::a:1"] = true, ["f.py::a:1\0lsp::f.py::x:3"] = true }, "synthesised segment survives")
  state = tree_mod.new(old, {})
  state.expanded = { ["f.py::a:1"] = true, ["f.py::a:1\0lsp::f.py::x:3"] = true }
  tree_mod.update_index(state, graph({ node("f.py::a:1", "a", 1), node("f.py::x:4", "x", 4) }))
  assert_eq(state.expanded, { ["f.py::a:1"] = true, ["f.py::a:1\0f.py::x:4"] = true }, "a node the scan now finds is remapped")
  -- A same-named node the scan knew all along is a different function.
  local both = { node("f.py::a:1", "a", 1), node("f.py::x:5", "x", 5), node("lsp::f.py::x:3", "x", 3) }
  state = tree_mod.new(graph(both), {})
  state.expanded = { ["f.py::a:1"] = true, ["f.py::a:1\0lsp::f.py::x:3"] = true }
  tree_mod.update_index(state, graph({ both[1], both[2] }))
  assert_eq(state.expanded, { ["f.py::a:1"] = true, ["f.py::a:1\0lsp::f.py::x:3"] = true }, "not remapped onto another x")
end)

run_test("ui asks the language server once per expanded row when replies arrive at different times", function()
  local tmp = make_temp_dir("lsp_once")
  vim.fn.writefile({ "def main():", "    a()", "    b()", "def a():", "    e1()", "def b():", "    e2()", "def e1():", "    pass", "def e2():", "    pass" }, tmp .. "/a.py")
  local idx
  cli.scan({ root = tmp, no_cache = true }, function(err, res)
    assert(not err, err)
    idx = res
  end)
  assert(vim.wait(5000, function() return idx end, 10), "fixture scan timed out")
  local main_id
  for id, node in pairs(idx.nodes_by_id) do
    if node.name == "main" then
      main_id = id
    end
  end
  local function range(line, a, b)
    return { start = { line = line, character = a }, ["end"] = { line = line, character = b } }
  end
  local function item(name, line)
    return { name = name, kind = 12, uri = vim.uri_from_fname(tmp .. "/a.py"), range = range(line, 0, 99), selectionRange = range(line, 4, 4 + #name) }
  end
  local items = { main = item("main", 0), a = item("a", 3), b = item("b", 5), e1 = item("e1", 7), e2 = item("e2", 9) }
  local function call(to, line, len)
    return { to = items[to], fromRanges = { range(line, 4, 4 + len) } }
  end
  -- `b` answers empty; `main` and `a` answer with edges, each after its own delay.
  local replies = { main = { call("a", 1, 1), call("b", 2, 1) }, a = { call("e1", 4, 2) } }
  local delay, asked, inflight = {}, {}, 0
  local client = lsp_client({
    id = 906,
    offset_encoding = "utf-16",
    config = { root_dir = tmp },
    is_stopped = function() return false end,
    supports_method = function() return true end,
    cancel_request = function() end,
    request = function(_, method, params, cb)
      local name = not method:find("prepare") and params.item.name
      if name then
        asked[name] = (asked[name] or 0) + 1
      end
      inflight = inflight + 1
      vim.defer_fn(function()
        inflight = inflight - 1
        cb(nil, name and (replies[name] or {}) or vim.tbl_values(items))
      end, name and delay[name] or 0)
      return true, 1
    end,
  })
  local function settle()
    assert(vim.wait(3000, function() return inflight == 0 end, 10), "requests still pending")
    vim.wait(60)
    assert_eq(inflight, 0, "no request follows the last reply")
  end
  local orig_get_clients = vim.lsp.get_clients
  vim.lsp.get_clients = function() return { client } end
  config.setup({ lsp = true, lsp_timeout_ms = 2000 })

  local s = ui.open(idx, { root_node_ids = { main_id } })
  settle()
  for _, name in ipairs({ "a", "b" }) do
    for line, row in ipairs(s.rows) do
      if row.node.name == name and not row.expanded then
        vim.api.nvim_win_set_cursor(s.tree_win, { line, 0 })
        vim.api.nvim_feedkeys("l", "tx", false)
        break
      end
    end
    settle()
  end
  local names = vim.tbl_map(function(row) return row.node.name end, s.rows)
  assert_eq(names, { "main", "a", "e1", "b", "e2" }, "main, a and b are expanded")

  -- After a refresh all three are asked again: `b` answers first, then `main`, then `a`.
  asked, delay = {}, { main = 30, a = 60 }
  ui.refresh()
  assert(vim.wait(5000, function() return not s.refreshing end, 10), "refresh finished")
  settle()
  assert_eq(asked, { main = 1, a = 1, b = 1 }, "one request per expanded row")

  vim.lsp.get_clients = orig_get_clients
  ui.close()
  config.setup({})
  cleanup_dir(tmp)
end)

run_test("lsp merge reads a caller's file only when an LSP range ends on the caller's line", function()
  local tmp = make_temp_dir("lsp_reads")
  vim.fn.writefile({ "def t():", "    pass" }, tmp .. "/a.py")
  for _, name in ipairs({ "b", "c" }) do
    vim.fn.writefile({ "def " .. name .. "():", "    o.t()" }, tmp .. "/" .. name .. ".py")
  end
  local function node(file, name)
    return { id = file .. "::" .. name .. ":1", name = name, qualified_name = name, kind = "function", file = file, line = 1, end_line = 2, col = 1, external = false }
  end
  local function guess(file, name)
    return { caller_id = file .. "::" .. name .. ":1", callee_id = "a.py::t:1", file = file, line = 2, col = 7, confidence = "heuristic" }
  end
  local idx = cli.index_graph({
    version = 1, root = tmp, files = {}, entry_points = {},
    nodes = { node("a.py", "t"), node("b.py", "b"), node("c.py", "c") },
    edges = { guess("b.py", "b"), guess("c.py", "c") },
  })
  local opened, fs_open = {}, vim.uv.fs_open
  vim.uv.fs_open = function(path, ...)
    opened[vim.fs.basename(path)] = true
    return fs_open(path, ...)
  end
  local def = { start = { line = 0, character = 4 }, ["end"] = { line = 0, character = 5 } }
  local site = { start = { line = 1, character = 6 }, ["end"] = { line = 1, character = 7 } }
  local ok, merged = pcall(lsp.merge_edges, idx, idx.nodes_by_id["a.py::t:1"], "incoming", {
    { from = { name = "b", kind = 12, uri = vim.uri_from_fname(tmp .. "/b.py"), range = def, selectionRange = def }, fromRanges = { site } },
  })
  vim.uv.fs_open = fs_open
  assert(ok, merged)
  local got = vim.tbl_map(function(e) return e.caller_id .. " " .. e.confidence end, merged)
  assert_eq(got, { "b.py::b:1 exact", "c.py::c:1 heuristic" }, "the LSP caller replaces its guess, the other guess stays")
  assert_eq(opened["c.py"], nil, "c.py has no LSP range, so it is not read")
  cleanup_dir(tmp)
end)

print(string.format("\nSUMMARY: %d passed, %d failed", passed, failed))
if failed > 0 then
  vim.cmd("cq 1")
end
vim.cmd("qa!")
