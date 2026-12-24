# viz

`viz` extracts static call graphs from source code with Tree-sitter and renders an interactive two-pane floating call tree inside Neovim, with optional LSP call hierarchy enrichment.

## Features

- Static call-graph CLI written in Rust that prints deterministic JSON to stdout.
- Language support for TypeScript, JavaScript, TSX, JSX, Python, Rust, Go, Lua, C, and C++.
- Respects `.gitignore` and skips build outputs, dependency caches, and virtual environments.
- On-disk graph cache invalidated by file mtimes, sizes, and manifest changes, plus `--no-cache` refresh.
- Two-pane Neovim floating modal with an expandable call tree on the left and live read-only syntax-highlighted source preview on the right.
- Whole-project entry points with `:Viz` and cursor-rooted exploration with `:VizCursor`.
- Outgoing and incoming traversal, cycle markers, external-call filtering, substring filter (`/`, applied on `<CR>`), jump to definition, and in-place refresh.
- Optional LSP call hierarchy enrichment on node expansion with automatic fallback to Tree-sitter edges.

## Requirements

- Rust toolchain to build the `viz` binary.
- Neovim 0.10 or newer for the Lua plugin.

## Installation

### Neovim with lazy.nvim

```lua
{
  "KayraBulbul/viz",
  build = "cargo build --release",
  cmd = { "Viz", "VizCursor", "VizRefresh" },
  opts = {},
}
```

### Build the CLI standalone

```sh
cargo build --release
```

The binary is written to `target/release/viz`. The Neovim plugin checks `viz` on `$PATH` first, then falls back to `<plugin_root>/target/release/viz`.

## CLI Usage

```sh
viz scan [OPTIONS] [PATH]
```

- `PATH` defaults to the current directory.
- `--no-cache` bypasses reading and writing the on-disk cache.
- `--cache-dir <CACHE_DIR>` overrides the cache directory.
- `--pretty` pretty-prints the JSON output.
- Default cache files are stored under `$XDG_CACHE_HOME/viz` or `~/.cache/viz`.

### JSON Output Schema

`viz scan` outputs a version 1 JSON object on stdout:

```json
{
  "version": 1,
  "root": "/abs/path/to/project",
  "generated_at": 1700000000,
  "files": [
    {
      "path": "src/main.rs",
      "language": "rust",
      "mtime_secs": 1700000000,
      "mtime_nanos": 0,
      "size": 1024
    }
  ],
  "nodes": [
    {
      "id": "src/main.rs::main:1",
      "name": "main",
      "qualified_name": "main",
      "kind": "function",
      "file": "src/main.rs",
      "line": 1,
      "end_line": 10,
      "col": 1,
      "signature": "fn main()",
      "is_entry_point": true,
      "external": false
    }
  ],
  "edges": [
    {
      "caller_id": "src/main.rs::main:1",
      "callee_id": "src/lib.rs::run:5",
      "file": "src/main.rs",
      "line": 3,
      "col": 5,
      "confidence": "exact"
    }
  ],
  "entry_points": ["src/main.rs::main:1"]
}
```

Edge confidence values are `exact`, `heuristic`, and `external`. Line and column offsets are 1-based, and `generated_at` is Unix epoch seconds.

## Neovim Usage

### Commands

| Command | Action |
|---|---|
| `:Viz [path]` | Open the call graph rooted at project entry points |
| `:VizCursor` | Open the call graph rooted at the function under the cursor |
| `:VizRefresh` | Re-scan without cache and refresh the open modal or current project |

### Tree Keymaps

| Key | Action |
|---|---|
| `l`, `<Tab>`, `zo` | Expand or collapse the highlighted node |
| `h`, `zc` | Collapse the highlighted node, or jump to its parent |
| `<CR>` | Jump to the definition or call site and close the modal |
| `o` | Switch to outgoing calls |
| `i` | Switch to incoming calls |
| `e` | Toggle external symbols |
| `/` | Filter symbols by case-insensitive substring |
| `<C-l>` | Clear the active filter |
| `r` | Re-scan without cache and refresh the tree in place |
| `q`, `<Esc>` | Close the modal |

### Configuration

All options are optional. Defaults:

```lua
require("viz").setup({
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
})
```

## Development and Testing

```sh
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo build --release
nvim --headless -u NONE -l tests/nvim/run.lua
```
