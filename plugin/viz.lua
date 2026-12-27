if vim.g.loaded_viz then
  return
end
vim.g.loaded_viz = true

vim.api.nvim_create_user_command("Viz", function(cmd_opts)
  require("viz").open({ root = vim.trim(cmd_opts.args) })
end, {
  nargs = "?",
  complete = "dir",
  desc = "Open viz call graph for the project (or given directory)",
})

vim.api.nvim_create_user_command("VizCursor", function()
  require("viz").open_cursor()
end, { desc = "Open viz call graph rooted at the function under the cursor" })

vim.api.nvim_create_user_command("VizRefresh", function()
  require("viz").refresh()
end, { desc = "Re-scan the project if files changed and refresh viz" })
