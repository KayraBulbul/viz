<h1 align="center">viz</h1>

<p align="center">
  See who calls what in a codebase, as an interactive call tree inside Neovim or Emacs.
</p>

<p align="center">
  <a href="https://github.com/KayraBulbul/viz/actions/workflows/ci.yml"><img src="https://github.com/KayraBulbul/viz/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-MIT-blue.svg" alt="License: MIT"></a>
  <img src="https://img.shields.io/badge/Neovim-0.10%2B-57A143?logo=neovim&logoColor=white" alt="Neovim 0.10+">
  <img src="https://img.shields.io/badge/Emacs-30.1%2B-7F5AB6?logo=gnuemacs&logoColor=white" alt="Emacs 30.1+">
</p>

![The viz call tree for its own main function, with a source preview beside it](assets/screenshot.png)

[Watch the 50-second trailer](https://www.youtube.com/watch?v=Dysj2LvUifI)

viz has three parts:

- A **Rust CLI** that scans a project with Tree-sitter and prints its call graph as JSON.
- A **Neovim plugin** that shows that graph as a floating call tree with a live source preview.
- An **Emacs package** that shows the same tree and preview. See [Emacs](#emacs).

It needs no language server and no build of your project. When a language server is attached, viz also asks it for calls, to confirm and add to what static analysis found.

## Features

- **10 languages**: TypeScript (with TSX), JavaScript (with JSX), Python, Rust, Go, Lua, Odin, C, C++ and C#.
- **Both directions**: outgoing calls (what does this call?) and incoming calls (who calls this?).
- **Start anywhere**: from the project's entry points with `:Viz`, or from the function under the cursor with `:VizCursor`.
- **Live preview**: the right pane shows the highlighted source of the selected function.
- **Find and jump**: find functions by name or file path, then press `<CR>` to open the definition.
- **Fast rescans**: the graph is cached on disk and rebuilt when files or manifests change.
- **Stays out of the noise**: respects `.gitignore` and skips build output, dependency and virtual environment directories.
- **Scriptable**: the CLI prints versioned JSON, so the graph can be used without an editor.

## Requirements

- Neovim 0.10 or newer, or Emacs 30.1 or newer
- A Rust toolchain, to build the `viz` binary

## Installation

### lazy.nvim

```lua
{
  "KayraBulbul/viz",
  build = "cargo build --release",
  cmd = { "Viz", "VizCursor", "VizRefresh" },
  opts = {},
}
```

### Other plugin managers

Install `KayraBulbul/viz` as a plugin, then run `cargo build --release` in the plugin directory. Calling `setup()` is optional.

The plugin uses `viz` from `$PATH` if there is one, and otherwise the binary it built in `target/release/viz`.

### CLI only

```sh
cargo install --locked --git https://github.com/KayraBulbul/viz
```

## Usage

Open a file in a project and run `:Viz`. Full documentation is in `:help viz`.

### Commands

| Command | Action |
|---|---|
| `:Viz [path]` | Open the call tree rooted at the project's entry points |
| `:VizCursor` | Open the call tree rooted at the function under the cursor |
| `:VizRefresh` | Scan again if files changed, and refresh the open tree or open one |

### Keymaps

| Key | Action |
|---|---|
| `l`, `<Tab>`, `zo` | Expand or collapse the node |
| `h`, `zc` | Collapse the node, or go to its parent |
| `<CR>` | Jump to the definition, or to the call site for an external symbol |
| `o` | Show outgoing calls |
| `i` | Show incoming calls |
| `e` | Show or hide external and unresolved symbols |
| `/` | Find functions by name or file path (case-insensitive substring) |
| `<C-l>` | Clear the filter |
| `r` | Scan again if files changed |
| `q`, `<Esc>` | Close the tree |

### Reading the tree

| Marker | Meaning |
|---|---|
| `▸` `▾` | A node that can be expanded, and one that is expanded |
| `•` | A node with no visible calls below it. Press `e` to include external ones |
| `×3` | Three call sites |
| `~` | A best guess: the target could not be determined for certain |
| `[LSP]` | The call was reported by the language server |
| `[ext]` | An external or unresolved symbol |
| `↺` | A cycle, also tagged `[cycle]`: this function is already an ancestor in this branch |

### Configuration

Every option is optional. These are the defaults:

```lua
require("viz").setup({
  bin = nil,              -- path to the viz binary
  cache = true,           -- reuse the on-disk graph cache
  show_external = false,  -- show external and unresolved calls
  lsp = true,             -- add LSP call hierarchy results on expand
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
    width = 0.85,       -- fraction of the editor, or columns when > 1
    height = 0.80,      -- fraction of the editor, or lines when > 1
    tree_ratio = 0.42,  -- share of the width given to the tree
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

Colors come from `Viz*` highlight groups that link to standard groups. They are listed in `:help viz-highlights`.

## Emacs

The package in `emacs/` shows the same call tree in Emacs 30.1 or newer. It runs the same `viz` binary as the Neovim plugin and reads the same JSON.

![The viz call tree in Emacs, with a source preview beside it](assets/emacs.png)

### Doom Emacs

Add this to `packages.el`, then run `doom sync`, which also builds the `viz` binary with cargo:

```elisp
(package! viz
  :recipe (:host github :repo "KayraBulbul/viz"
           :files ("emacs/*.el")
           :pre-build ("cargo" "build" "--release")))
```

The package has commands and no global keys. Bind them in `config.el`, for example:

```elisp
(map! :leader
      :desc "Call graph from cursor" "c v" #'viz-cursor
      :desc "Project call graph"     "c V" #'viz
      :desc "Refresh call graph"     "c R" #'viz-refresh)
```

### Other setups

Clone the repository, run `cargo build --release` in it, and put its `emacs` directory on the `load-path`:

```elisp
(add-to-list 'load-path "~/src/viz/emacs")
(autoload 'viz "viz" nil t)
(autoload 'viz-cursor "viz" nil t)
(autoload 'viz-refresh "viz" nil t)
```

The package uses `viz` from `exec-path` if there is one, and otherwise the binary that cargo built in the checkout.

### Commands and keys

| Command | Action |
|---|---|
| `M-x viz` | Open the call tree rooted at the project's entry points. With `C-u`, ask for the directory |
| `M-x viz-cursor` | Open the call tree rooted at the function at point |
| `M-x viz-refresh` | Scan again if files changed, and refresh the open tree or open one |

The tree and its preview fill the frame. `q` puts your windows back, and so does `RET` before it goes to the definition. From there, `M-,` goes back to where you were (`C-o` in Doom).

The keys and markers in the tree are those of the [Neovim plugin](#keymaps), with `TAB`, `RET`, `C-l` and `<escape>` for `<Tab>`, `<CR>`, `<C-l>` and `<Esc>`. They work in evil's normal state and without evil, where `j` and `k` also move. To change a key, bind it in `viz-mode-map`.

### Options

Set these with `setq`, or with `M-x customize-group RET viz` once the package is loaded. These are the defaults:

```elisp
(setq viz-bin nil             ; path to the viz binary
      viz-cache t             ; reuse the on-disk graph cache
      viz-show-external nil   ; show external and unresolved calls
      viz-lsp t               ; add the language server's calls on expand
      viz-lsp-timeout 0.8     ; seconds
      viz-scan-timeout 30     ; seconds
      viz-tree-width 0.42     ; share of the frame's width given to the tree
      viz-root-markers '(".git" "Cargo.toml" "go.mod" "package.json"
                         "pyproject.toml" "global.json"
                         "compile_commands.json" "ols.json" ".stylua.toml"))
```

Colors come from the `viz-*` faces, which inherit from standard faces.

When [eglot](https://www.gnu.org/software/emacs/manual/html_mono/eglot.html) runs a language server for the file of a function, viz asks that server for calls when you expand the function, as the Neovim plugin does. Those calls are tagged `[LSP]`.

## CLI

```sh
viz scan [OPTIONS] [PATH]
```

| Option | Action |
|---|---|
| `PATH` | Project directory to scan. Defaults to the current directory |
| `--pretty` | Pretty-print the JSON |
| `--no-cache` | Do not read or write the cache |
| `--cache-dir <DIR>` | Cache directory. Defaults to `$XDG_CACHE_HOME/viz`, or `~/.cache/viz` |

The graph is printed on stdout as one JSON object:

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

- `kind` is `function`, `method`, `closure` or `external`.
- `confidence` is `exact`, `heuristic` or `external`.
- Lines and columns start at 1. External nodes have `file: null` and 0 for `line`, `end_line` and `col`.
- `generated_at` is in Unix seconds.
- An entry point is a `main` function, the top-level code of a script file that makes calls there (a `<module>` node), or a function that nothing else in the project calls.

## Limitations

viz reads syntax and does not run a compiler or type checker. Calls made through dynamic dispatch, function pointers or reflection can be missed, matched as a best guess (`~`), or left unresolved and shown as external.

A call through a function kept as a value (`command.run()`, `COMMANDS[name]()`, or a variable read from either) shows the functions that the project stores in a field or table of that name as best guesses. Only the name is compared, not the type, so unrelated fields that share a name are mixed up; C# also uses the type where it is known. A place with more than 64 functions is left out, and functions passed to other functions as arguments are not followed. That includes some ways to fill a list, such as `append` in Go and Odin, `table.insert` in Lua and `push_back` in C++. The `lsp` option, on by default, fills in some of these when a language server is attached.

Odin packages are directories: a call resolves within its file, then its package, then through `import` paths. Relative imports and the `core:`, `vendor:` and `base:` collections resolve when those directories are inside the scanned tree, so scan an Odin installation root to link `core:fmt` and friends (a `core/` directory of your own takes its place); other imports are external. `when`-conditional or OS-suffixed duplicates are best guesses.

C# types are read from the source, across files, `partial` declarations and `global using`s. A call through an interface or abstract method also shows what implements it as best guesses, and so do overloads that the argument types do not tell apart. Reading a property and using an operator are not shown as calls, and a delegate that was passed as a parameter is shown as external.

## Contributing

Issues and pull requests are welcome. Before opening a pull request, run the checks that CI runs:

```sh
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test --release
cargo build --release
nvim --headless -u NONE -l tests/nvim/run.lua
emacs --batch -Q -L emacs --eval '(setq byte-compile-error-on-warn t)' -f batch-byte-compile emacs/*.el
emacs --batch -Q -L emacs -l tests/emacs/viz-tests.el -f ert-run-tests-batch-and-exit
```

## License

[MIT](LICENSE)
