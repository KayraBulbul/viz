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
    "global.json",
    "compile_commands.json",
    "ols.json",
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
  return math.min(math.max(val, lo), hi)
end

local function is(kind)
  return function(v)
    return type(v) == kind
  end
end

local function positive(v)
  return type(v) == "number" and v > 0
end

--- A key string or a list of them; `false`, `""` and `{}` disable the key.
local function keys(v)
  return v == false or type(v) == "string" or (type(v) == "table" and vim.islist(v) and vim.iter(v):all(is("string")))
end

-- Every accepted option and its validator; nested tables mirror `defaults`. Unknown or invalid
-- options are reported by `setup` and dropped, so the default applies. `border` is the UI's to check.
local schema = {
  bin = is("string"),
  cache = is("boolean"),
  show_external = is("boolean"),
  lsp = is("boolean"),
  lsp_timeout_ms = is("number"),
  scan_timeout_ms = is("number"),
  root_markers = is("table"),
  window = { width = positive, height = positive, tree_ratio = is("number"), border = function() return true end },
  keymaps = vim.tbl_map(function() return keys end, M.defaults.keymaps),
}

local function warn(msg)
  vim.notify("viz: " .. msg, vim.log.levels.WARN)
end

--- Drop (and warn about) every entry of `opts` that `spec` does not accept.
local function validate(opts, spec, prefix)
  for key, val in pairs(opts) do
    local check = spec[key]
    if check == nil then
      warn("unknown option '" .. prefix .. key .. "'")
      opts[key] = nil
    elseif type(check) == "table" and type(val) == "table" then
      validate(val, check, prefix .. key .. ".")
    elseif type(check) == "table" or not check(val) then
      warn("invalid option '" .. prefix .. key .. "'; using the default")
      opts[key] = nil
    end
  end
end

--- Keep the non-empty string markers; fall back to the defaults when none remain.
function M.clean_markers(markers)
  local clean = {}
  for _, m in ipairs(type(markers) == "table" and markers or {}) do
    if type(m) == "string" and m ~= "" then
      clean[#clean + 1] = m
    end
  end
  return #clean > 0 and clean or vim.deepcopy(M.defaults.root_markers)
end

local function sanitize(cfg)
  local d = M.defaults
  cfg.lsp_timeout_ms = clamp(cfg.lsp_timeout_ms, 50, 30000, d.lsp_timeout_ms)
  cfg.scan_timeout_ms = clamp(cfg.scan_timeout_ms, 500, 300000, d.scan_timeout_ms)
  cfg.window.tree_ratio = clamp(cfg.window.tree_ratio, 0.15, 0.85, d.window.tree_ratio)
  return cfg
end

function M.setup(opts)
  local user_opts = vim.deepcopy(type(opts) == "table" and opts or {})
  validate(user_opts, schema, "")
  local markers = user_opts.root_markers
  if markers and not vim.deep_equal(M.clean_markers(markers), markers) then
    warn("ignoring entries of 'root_markers' that are not non-empty strings")
  end
  active = sanitize(vim.tbl_deep_extend("force", vim.deepcopy(M.defaults), user_opts))
  active.root_markers = M.clean_markers(active.root_markers)
  return active
end

function M.get()
  active = active or vim.deepcopy(M.defaults)
  return active
end

-- <plugin_root>/lua/viz/config.lua -> <plugin_root>
local function plugin_root()
  local src = debug.getinfo(1, "S").source:gsub("^@", "")
  return vim.fs.dirname(vim.fs.dirname(vim.fs.dirname(uv.fs_realpath(src) or vim.fs.normalize(src))))
end

--- Expand a leading `~` / `~/` only (no `$VAR`, `~user` or wildcard expansion).
function M.expand_leading_tilde(path)
  local home = uv.os_homedir()
  if home and home ~= "" and (path == "~" or path:sub(1, 2) == "~/") then
    return home .. path:sub(2)
  end
  return path
end

function M.resolve_bin(cfg)
  cfg = cfg or M.get()
  if cfg.bin ~= nil and cfg.bin ~= "" then
    if type(cfg.bin) ~= "string" then
      return nil, "configured viz binary must be a string"
    end
    local expanded = M.expand_leading_tilde(cfg.bin)
    local exe = vim.fn.exepath(expanded)
    if exe ~= "" then
      return exe
    end
    return nil, "configured viz binary is not executable: " .. expanded
  end

  local exe = vim.fn.exepath("viz")
  if exe ~= "" then
    return exe
  end

  local root = plugin_root()
  for _, path in ipairs({ root .. "/target/release/viz", root .. "/target/debug/viz" }) do
    if vim.fn.executable(path) == 1 then
      return path
    end
  end

  return nil, "viz binary not found on PATH or in plugin target/release/viz (run `cargo build --release`)"
end

return M
