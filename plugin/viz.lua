if vim.g.loaded_viz then
  return
end
vim.g.loaded_viz = true

vim.api.nvim_create_user_command("Viz", function(cmd_opts)
  local arg = vim.trim(cmd_opts.args or "")
  local root = arg ~= "" and arg or nil
  require("viz").open({ root = root })
end, {
  nargs = "?",
  complete = "dir",
  desc = "Open viz call graph for the project (or given directory)",
})

vim.api.nvim_create_user_command("VizCursor", function()
  require("viz").open_cursor()
end, {
  nargs = 0,
  desc = "Open viz call graph rooted at the function under the cursor",
})

vim.api.nvim_create_user_command("VizRefresh", function()
  require("viz").refresh()
end, {
  nargs = 0,
  desc = "Re-scan the project without cache and refresh viz",
})
