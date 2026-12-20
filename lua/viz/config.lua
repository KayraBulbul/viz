local M = {}

local uv = vim.uv or vim.loop

M.defaults = {
  bin = nil,
  cache = true,
  show_external = false,
  lsp = true,
  lsp_timeout_ms = 800,
  scan_timeout_ms = 30000,
  root_markers = {
    ".git",
    "Cargo.toml",
    "go.mod",
    "package.json",
    "pyproject.toml",
    "compile_commands.json",
    ".stylua.toml",
  },
  window = {
    width = 0.85,
    height = 0.80,
    tree_ratio = 0.42,
    border = "rounded",
  },
  keymaps = {
    toggle = { "l", "<Tab>", "zo" },
    collapse = { "h", "zc" },
    jump = "<CR>",
    outgoing = "o",
    incoming = "i",
    toggle_external = "e",
    filter = "/",
    clear_filter = "<C-l>",
    refresh = "r",
    close = { "q", "<Esc>" },
  },
}

local active = nil

local function clamp(val, lo, hi, fallback)
  if type(val) ~= "number" or val ~= val then
    return fallback
  end
  if val < lo then
    return lo
  end
  if val > hi then
    return hi
  end
  return val
end

local function sanitize(cfg)
  if type(cfg.cache) ~= "boolean" then
    cfg.cache = M.defaults.cache
  end
  if type(cfg.show_external) ~= "boolean" then
    cfg.show_external = M.defaults.show_external
  end
  if type(cfg.lsp) ~= "boolean" then
    cfg.lsp = M.defaults.lsp
  end
  cfg.lsp_timeout_ms = clamp(cfg.lsp_timeout_ms, 50, 30000, M.defaults.lsp_timeout_ms)
  cfg.scan_timeout_ms = clamp(cfg.scan_timeout_ms, 500, 300000, M.defaults.scan_timeout_ms)

  if type(cfg.root_markers) ~= "table" then
    cfg.root_markers = vim.deepcopy(M.defaults.root_markers)
  else
    local valid_markers = {}
    for _, m in ipairs(cfg.root_markers) do
      if type(m) == "string" and m ~= "" then
        valid_markers[#valid_markers + 1] = m
      end
    end
    if #valid_markers == 0 then
      cfg.root_markers = vim.deepcopy(M.defaults.root_markers)
    else
      cfg.root_markers = valid_markers
    end
  end

  if type(cfg.window) ~= "table" then
    cfg.window = vim.deepcopy(M.defaults.window)
  end
  if type(cfg.window.width) ~= "number" or cfg.window.width <= 0 or cfg.window.width ~= cfg.window.width then
    cfg.window.width = M.defaults.window.width
  end
  if type(cfg.window.height) ~= "number" or cfg.window.height <= 0 or cfg.window.height ~= cfg.window.height then
    cfg.window.height = M.defaults.window.height
  end
  cfg.window.tree_ratio = clamp(cfg.window.tree_ratio, 0.15, 0.85, M.defaults.window.tree_ratio)

  if type(cfg.keymaps) ~= "table" then
    cfg.keymaps = vim.deepcopy(M.defaults.keymaps)
  end

  return cfg
end

function M.setup(opts)
  local user_opts = type(opts) == "table" and opts or {}
  local merged = vim.tbl_deep_extend("force", vim.deepcopy(M.defaults), user_opts)
  active = sanitize(merged)
  return active
end

function M.get()
  if not active then
    active = vim.deepcopy(M.defaults)
  end
  return active
end

function M.plugin_root()
  local info = debug.getinfo(1, "S")
  local src = info and info.source or ""
  if src:sub(1, 1) == "@" then
    src = src:sub(2)
  end
  if src == "" then
    return nil
  end
  local real = uv.fs_realpath(src) or vim.fs.normalize(vim.fn.fnamemodify(src, ":p"))
  -- <plugin_root>/lua/viz/config.lua -> <plugin_root>
  local dir = vim.fs.dirname(real)
  dir = vim.fs.dirname(dir)
  dir = vim.fs.dirname(dir)
  return dir
end

local function expand_leading_tilde(path)
  if path == "~" or path:sub(1, 2) == "~/" then
    local home = uv.os_homedir()
    if home and home ~= "" then
      return home .. path:sub(2)
    end
  end
  return path
end

function M.resolve_bin(cfg)
  cfg = cfg or M.get()
  if cfg.bin ~= nil and cfg.bin ~= "" then
    if type(cfg.bin) ~= "string" then
      return nil, "configured viz binary must be a string"
    end
    local expanded = expand_leading_tilde(cfg.bin)
    if vim.fn.executable(expanded) == 1 then
      local exe = vim.fn.exepath(expanded)
      return (exe ~= "" and exe) or expanded, nil
    end
    return nil, "configured viz binary is not executable: " .. expanded
  end

  if vim.fn.executable("viz") == 1 then
    local exe = vim.fn.exepath("viz")
    if exe ~= "" then
      return exe, nil
    end
    return "viz", nil
  end

  local root = M.plugin_root()
  if root then
    local candidates = {
      root .. "/target/release/viz",
      root .. "/target/debug/viz",
    }
    for _, path in ipairs(candidates) do
      if vim.fn.executable(path) == 1 then
        return path, nil
      end
    end
  end

  return nil, "viz binary not found on PATH or in plugin target/release/viz (run `cargo build --release`)"
end

return M
