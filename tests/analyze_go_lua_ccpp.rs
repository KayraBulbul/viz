use std::fs;
use tempfile::TempDir;
use viz::schema::{Confidence, Graph, Node, SymbolKind};
use viz::{scan_project, ScanOptions};

fn scan_no_cache(dir: &TempDir) -> Graph {
    scan_project(
        dir.path(),
        &ScanOptions {
            use_cache: false,
            cache_dir: None,
        },
    )
    .expect("scan succeeds")
}

fn find_node<'a>(graph: &'a Graph, file: &str, qualified_name: &str) -> &'a Node {
    graph
        .nodes
        .iter()
        .find(|n| n.file.as_deref() == Some(file) && n.qualified_name == qualified_name)
        .unwrap_or_else(|| {
            let available: Vec<&str> = graph
                .nodes
                .iter()
                .filter(|n| n.file.as_deref() == Some(file))
                .map(|n| n.qualified_name.as_str())
                .collect();
            panic!("node {file}::{qualified_name} not found; available: {available:?}");
        })
}

fn edges_from<'a>(graph: &'a Graph, caller_id: &str) -> Vec<(&'a str, Confidence)> {
    graph
        .edges
        .iter()
        .filter(|e| e.caller_id == caller_id)
        .map(|e| (e.callee_id.as_str(), e.confidence))
        .collect()
}

#[test]
fn analyzes_go_packages_methods_embedding_go_mod_generics_and_stdlib() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("pkg/auth")).expect("create pkg/auth");
    fs::create_dir_all(dir.path().join("cmd/app")).expect("create cmd/app");
    fs::create_dir_all(dir.path().join("fmt")).expect("create fake fmt");

    fs::write(
        dir.path().join("go.mod"),
        "module example.com/myproj\n\ngo 1.22\n",
    )
    .expect("write go.mod");

    // Local `fmt` directory must NOT hijack stdlib `"fmt"` when `go.mod` is present.
    fs::write(
        dir.path().join("fmt/fmt.go"),
        "package fmt\nfunc Println(_ string) {}\n",
    )
    .expect("write fake fmt.go");

    // Same package split across two `.go` files (`server.go` + `handlers.go`) with struct embedding.
    fs::write(
        dir.path().join("pkg/auth/base.go"),
        r#"package auth

type Base struct{}

func (b *Base) Audit() {}

func internalHelper() {}
"#,
    )
    .expect("write base.go");

    fs::write(
        dir.path().join("pkg/auth/server.go"),
        r#"package auth

type Server struct {
	Base
}

func NewServer() *Server {
	internalHelper()
	return &Server{}
}

func (s *Server) Start() {
	s.handle()
	s.Audit()
}

func (s *Server) handle() {
	internalHelper()
}

func Identity[T any](v T) T { return v }
"#,
    )
    .expect("write server.go");

    fs::write(
        dir.path().join("cmd/app/main.go"),
        r#"package main

import (
	"fmt"
	authpkg "example.com/myproj/pkg/auth"
)

func cleanup() {}

func main() {
	srv := authpkg.NewServer()
	go func() {
		srv.Start()
	}()
	defer cleanup()
	_ = authpkg.Identity[int](42)
	fmt.Println("ready")
	_ = len("hello")
}
"#,
    )
    .expect("write main.go");

    let graph = scan_no_cache(&dir);

    let audit = find_node(&graph, "pkg/auth/base.go", "Base.Audit");
    let internal_helper = find_node(&graph, "pkg/auth/base.go", "internalHelper");
    let new_server = find_node(&graph, "pkg/auth/server.go", "NewServer");
    let srv_start = find_node(&graph, "pkg/auth/server.go", "Server.Start");
    let srv_handle = find_node(&graph, "pkg/auth/server.go", "Server.handle");
    let identity = find_node(&graph, "pkg/auth/server.go", "Identity");
    let cleanup = find_node(&graph, "cmd/app/main.go", "cleanup");
    let main_fn = find_node(&graph, "cmd/app/main.go", "main");

    // Same-package cross-file call (`NewServer` -> `internalHelper` in `base.go`).
    assert_eq!(
        edges_from(&graph, &new_server.id),
        vec![(internal_helper.id.as_str(), Confidence::Exact)]
    );

    // Receiver method call (`s.handle()`) and embedded struct promoted method (`s.Audit()`).
    assert_eq!(
        edges_from(&graph, &srv_start.id),
        vec![
            (srv_handle.id.as_str(), Confidence::Exact),
            (audit.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&graph, &srv_handle.id),
        vec![(internal_helper.id.as_str(), Confidence::Exact)]
    );

    // Cross-package aliased import (`authpkg.NewServer`, `authpkg.Identity[int]`), goroutine,
    // defer, stdlib `fmt.Println`, and built-in `len`.
    assert_eq!(
        edges_from(&graph, &main_fn.id),
        vec![
            (new_server.id.as_str(), Confidence::Exact),
            (srv_start.id.as_str(), Confidence::Heuristic),
            (cleanup.id.as_str(), Confidence::Exact),
            (identity.id.as_str(), Confidence::Exact),
            ("ext::fmt.Println", Confidence::External),
            ("ext::len", Confidence::External),
        ]
    );
    assert!(main_fn.is_entry_point);
}

#[test]
fn analyzes_lua_modules_neovim_layout_methods_self_and_stdlib() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("lua/myapp/util")).expect("create lua/myapp/util");
    fs::create_dir_all(dir.path().join("plugin")).expect("create plugin");

    fs::write(
        dir.path().join("lua/myapp/util/init.lua"),
        r#"
local U = {}

function U.format(name)
  return string.upper(name)
end

return U
"#,
    )
    .expect("write util/init.lua");

    fs::write(
        dir.path().join("lua/myapp/core.lua"),
        r#"
local util = require("myapp.util")

local M = {}

local function helper()
  return util.format("ok")
end

function M:step()
  return helper()
end

function M:run()
  self:step()
  vim.notify("done")
end

return M
"#,
    )
    .expect("write core.lua");

    fs::write(
        dir.path().join("plugin/myapp.lua"),
        r#"
local core = require("myapp.core")
core:run()
print("loaded")
"#,
    )
    .expect("write plugin/myapp.lua");

    // Colliding global file should NOT hijack `string.upper` or `vim.notify`.
    fs::write(
        dir.path().join("lua/myapp/collide.lua"),
        r#"
local S = {}
function S.upper() end
function S.notify() end
return S
"#,
    )
    .expect("write collide.lua");

    let graph = scan_no_cache(&dir);

    let util_format = find_node(&graph, "lua/myapp/util/init.lua", "U.format");
    let helper = find_node(&graph, "lua/myapp/core.lua", "helper");
    let core_step = find_node(&graph, "lua/myapp/core.lua", "M.step");
    let core_run = find_node(&graph, "lua/myapp/core.lua", "M.run");
    let plugin_mod = find_node(&graph, "plugin/myapp.lua", "plugin/myapp.lua::<module>");

    assert_eq!(
        edges_from(&graph, &util_format.id),
        vec![("ext::string.upper", Confidence::External)]
    );
    assert_eq!(
        edges_from(&graph, &helper.id),
        vec![(util_format.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &core_step.id),
        vec![(helper.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &core_run.id),
        vec![
            (core_step.id.as_str(), Confidence::Exact),
            ("ext::vim.notify", Confidence::External),
        ]
    );
    assert_eq!(
        edges_from(&graph, &plugin_mod.id),
        vec![
            (core_run.id.as_str(), Confidence::Exact),
            ("ext::print", Confidence::External),
        ]
    );
    assert!(plugin_mod.is_entry_point);
}

#[test]
fn analyzes_c_headers_static_linkage_and_cpp_classes_namespaces_and_std() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("include")).expect("create include");
    fs::create_dir_all(dir.path().join("src")).expect("create src");

    // C project with split `include/math.h` + `src/math.c` + `static` private helper isolation.
    fs::write(
        dir.path().join("include/math.h"),
        r#"
#pragma once
int add(int a, int b);
static inline int double_it(int x) { return add(x, x); }
"#,
    )
    .expect("write math.h");

    fs::write(
        dir.path().join("src/math.c"),
        r#"
#include "math.h"

static int secret_helper(int x) { return x + 1; }

int add(int a, int b) {
    return secret_helper(a) + b;
}
"#,
    )
    .expect("write math.c");

    fs::write(
        dir.path().join("src/main.c"),
        r#"
#include <stdio.h>
#include "math.h"

int main(void) {
    int r = double_it(3);
    secret_helper(r);
    printf("%d\n", r);
    return 0;
}
"#,
    )
    .expect("write main.c");

    // C++ project with namespace, class inheritance, out-of-line method, `this->`, `new`, `std::`.
    fs::write(
        dir.path().join("src/widget.hpp"),
        r#"
#pragma once
namespace ui {
class Base {
public:
    void paint() {}
};

class Widget : public Base {
public:
    Widget();
    void render();
    static void create();
};
}
"#,
    )
    .expect("write widget.hpp");

    fs::write(
        dir.path().join("src/widget.cpp"),
        r#"
#include <vector>
#include "widget.hpp"

namespace ui {
Widget::Widget() {}

void Widget::render() {
    this->paint();
}

void Widget::create() {}
}

void boot_ui() {
    ui::Widget::create();
    auto* w = new ui::Widget();
    w->render();
    std::sort(0, 0);
}
"#,
    )
    .expect("write widget.cpp");

    let graph = scan_no_cache(&dir);

    let c_add = find_node(&graph, "src/math.c", "add");
    let c_secret = find_node(&graph, "src/math.c", "secret_helper");
    let h_double = find_node(&graph, "include/math.h", "double_it");
    let c_main = find_node(&graph, "src/main.c", "main");

    assert_eq!(
        edges_from(&graph, &h_double.id),
        vec![(c_add.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &c_add.id),
        vec![(c_secret.id.as_str(), Confidence::Exact)]
    );
    // `main.c` calls `double_it` (Exact), `printf` (External), and MUST NOT link to `math.c`'s
    // `static secret_helper`.
    assert_eq!(
        edges_from(&graph, &c_main.id),
        vec![
            (h_double.id.as_str(), Confidence::Exact),
            ("ext::secret_helper", Confidence::External),
            ("ext::printf", Confidence::External),
        ]
    );
    assert!(c_main.is_entry_point);

    let base_paint = find_node(&graph, "src/widget.hpp", "ui::Base::paint");
    let widget_ctor = find_node(&graph, "src/widget.cpp", "ui::Widget::Widget");
    let widget_render = find_node(&graph, "src/widget.cpp", "ui::Widget::render");
    let widget_create = find_node(&graph, "src/widget.cpp", "ui::Widget::create");
    let boot_ui = find_node(&graph, "src/widget.cpp", "boot_ui");

    assert_eq!(
        edges_from(&graph, &widget_render.id),
        vec![(base_paint.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &boot_ui.id),
        vec![
            (widget_create.id.as_str(), Confidence::Exact),
            (widget_ctor.id.as_str(), Confidence::Exact),
            (widget_render.id.as_str(), Confidence::Heuristic),
            ("ext::std::sort", Confidence::External),
        ]
    );
}

#[test]
fn go_lua_and_c_deep_expressions_do_not_overflow_stack() {
    let dir = TempDir::new().expect("temp dir");

    let mut go_src = String::from("package main\nfunc deepGo() int {\n\treturn 1");
    for _ in 0..4000 {
        go_src.push_str(" + 1");
    }
    go_src.push_str("\n}\n");
    fs::write(dir.path().join("deep.go"), go_src).expect("write deep.go");

    let mut lua_src = String::from("local function deepLua()\n  return 1");
    for _ in 0..4000 {
        lua_src.push_str(" + 1");
    }
    lua_src.push_str("\nend\n");
    fs::write(dir.path().join("deep.lua"), lua_src).expect("write deep.lua");

    let mut c_src = String::from("int deepC(void) {\n  return 1");
    for _ in 0..4000 {
        c_src.push_str(" + 1");
    }
    c_src.push_str(";\n}\n");
    fs::write(dir.path().join("deep.c"), c_src).expect("write deep.c");

    let graph = scan_no_cache(&dir);
    assert!(graph.nodes.iter().any(|n| n.name == "deepGo"));
    assert!(graph.nodes.iter().any(|n| n.name == "deepLua"));
    assert!(graph.nodes.iter().any(|n| n.name == "deepC"));
}

#[test]
fn review_b1_b2_b3_b4_b5_go_pkg_mismatch_cpp_headers_bases_outofline_and_lua_refs() {
    let dir = TempDir::new().expect("temp dir");

    // B1: Go unaliased import whose declared package name differs from its directory name
    // (`internal/go-auth` declares `package auth`), including embedded struct promotion.
    fs::create_dir_all(dir.path().join("internal/go-auth")).expect("create go-auth");
    fs::create_dir_all(dir.path().join("other")).expect("create other");
    fs::write(
        dir.path().join("go.mod"),
        "module example.com/p\n\ngo 1.22\n",
    )
    .expect("write go.mod");
    fs::write(
        dir.path().join("internal/go-auth/a.go"),
        r#"package auth

type User struct{}
func (u *User) Name() {}

func New() {}
func Run() {}
"#,
    )
    .expect("write go-auth/a.go");
    fs::write(
        dir.path().join("other/o.go"),
        "package other\ntype T struct{}\nfunc (T) Run() {}\n",
    )
    .expect("write other/o.go");
    fs::write(
        dir.path().join("main.go"),
        r#"package main

import "example.com/p/internal/go-auth"

type Admin struct {
	auth.User
}

func (a *Admin) Greet() {
	a.Name()
}

func main() {
	auth.New()
	auth.Run()
}
"#,
    )
    .expect("write main.go");

    // B2: C++ `.h` headers with `namespace` and export macros must NOT produce phantom functions.
    fs::write(
        dir.path().join("util.h"),
        r#"
#pragma once
namespace util {
inline int helper(int x) { return x + 1; }
}
"#,
    )
    .expect("write util.h");
    fs::write(
        dir.path().join("macro_cls.h"),
        r#"
#pragma once
class MY_API Panel {
public:
    void show() { paint(); }
    void paint() {}
};
"#,
    )
    .expect("write macro_cls.h");
    fs::write(
        dir.path().join("use_hdr.cpp"),
        r#"
#include "util.h"
using namespace util;
int call_via_using() { return helper(1); }
namespace util {
int call_in_ns() { return helper(2); }
}
"#,
    )
    .expect("write use_hdr.cpp");

    // B3, B5, Should-fix #1 & #7: C++ bare calls to inherited base methods, out-of-line
    // namespace functions (`void app::outer() {}`), value-style construction (`Child()`), and
    // anonymous namespace translation-unit isolation.
    fs::write(
        dir.path().join("app.hpp"),
        r#"
#pragma once
namespace app {
void outer();
class Base {
public:
    void log();
};
class Child : public Base {
public:
    Child();
    void go();
};
}
"#,
    )
    .expect("write app.hpp");
    fs::write(
        dir.path().join("app.cpp"),
        r#"
#include "app.hpp"
namespace {
void hidden_internal() {}
}
void app::outer() { hidden_internal(); }
void app::Base::log() {}
app::Child::Child() {}
void app::Child::go() {
    log();
    this->log();
}
"#,
    )
    .expect("write app.cpp");
    fs::write(
        dir.path().join("caller.cpp"),
        r#"
#include "app.hpp"
namespace app {
void call_outer_in_ns() { outer(); }
}
void call_from_root() {
    using namespace app;
    outer();
    app::Child();
    hidden_internal();
}
"#,
    )
    .expect("write caller.cpp");

    // B4 & Should-fix #6: Lua functions exported by reference (`return { a = a }`, `M.lf = lf`)
    // and inline `require("...").fn()` (including external isolation).
    fs::write(
        dir.path().join("r.lua"),
        r#"
local function a() end
return { a = a }
"#,
    )
    .expect("write r.lua");
    fs::write(
        dir.path().join("m.lua"),
        r#"
local M = {}
local function lf() end
M.lf = lf
function M.setup() end
return M
"#,
    )
    .expect("write m.lua");
    fs::write(
        dir.path().join("use_lua.lua"),
        r#"
local r, m = require("r"), require("m")
r.a()
m.lf()
require("r").a()
require("telescope").setup()
"#,
    )
    .expect("write use_lua.lua");

    let graph = scan_no_cache(&dir);

    // Verify B1
    let go_new = find_node(&graph, "internal/go-auth/a.go", "New");
    let go_run = find_node(&graph, "internal/go-auth/a.go", "Run");
    let go_user_name = find_node(&graph, "internal/go-auth/a.go", "User.Name");
    let go_main = find_node(&graph, "main.go", "main");
    let go_greet = find_node(&graph, "main.go", "Admin.Greet");
    assert_eq!(
        edges_from(&graph, &go_main.id),
        vec![
            (go_new.id.as_str(), Confidence::Exact),
            (go_run.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&graph, &go_greet.id),
        vec![(go_user_name.id.as_str(), Confidence::Exact)]
    );

    // Verify B2
    let util_helper = find_node(&graph, "util.h", "util::helper");
    assert!(!graph
        .nodes
        .iter()
        .any(|n| n.file.as_deref() == Some("util.h") && n.name == "util"));
    assert!(!graph
        .nodes
        .iter()
        .any(|n| n.file.as_deref() == Some("macro_cls.h") && n.name == "Panel"));
    let call_via_using = find_node(&graph, "use_hdr.cpp", "call_via_using");
    let call_in_ns = find_node(&graph, "use_hdr.cpp", "util::call_in_ns");
    assert_eq!(
        edges_from(&graph, &call_via_using.id),
        vec![(util_helper.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &call_in_ns.id),
        vec![(util_helper.id.as_str(), Confidence::Exact)]
    );

    // Verify B3, B5, Should-fix #1 & #7
    let app_outer = find_node(&graph, "app.cpp", "app::outer");
    let base_log = find_node(&graph, "app.cpp", "app::Base::log");
    let child_ctor = find_node(&graph, "app.cpp", "app::Child::Child");
    let child_go = find_node(&graph, "app.cpp", "app::Child::go");
    let call_outer_ns = find_node(&graph, "caller.cpp", "app::call_outer_in_ns");
    let call_from_root = find_node(&graph, "caller.cpp", "call_from_root");
    assert_eq!(
        edges_from(&graph, &child_go.id),
        vec![
            (base_log.id.as_str(), Confidence::Exact),
            (base_log.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&graph, &call_outer_ns.id),
        vec![(app_outer.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &call_from_root.id),
        vec![
            (app_outer.id.as_str(), Confidence::Exact),
            (child_ctor.id.as_str(), Confidence::Exact),
            ("ext::hidden_internal", Confidence::External),
        ]
    );

    // Verify B4 & Should-fix #6
    let lua_a = find_node(&graph, "r.lua", "a");
    let lua_lf = find_node(&graph, "m.lua", "lf");
    let use_lua = find_node(&graph, "use_lua.lua", "use_lua.lua::<module>");
    assert_eq!(
        edges_from(&graph, &use_lua.id),
        vec![
            (lua_a.id.as_str(), Confidence::Exact),
            (lua_lf.id.as_str(), Confidence::Exact),
            (lua_a.id.as_str(), Confidence::Exact),
            ("ext::require(\"telescope\").setup", Confidence::External),
        ]
    );
}

#[test]
fn review2_n1_n5_cpp_macros_qt_namespaces_member_precedence_lua_multi_and_go_build_ignore() {
    let dir = TempDir::new().expect("temp dir");

    // N1 & N3: Macro-decorated classes (`class MYLIB_API Client`), Qt `Q_OBJECT`, and namespace/class
    // name clash across unrelated files.
    fs::write(
        dir.path().join("client.h"),
        r#"
#pragma once
namespace mylib {
class MYLIB_API Client {
    Q_OBJECT
public:
    void show() { paint(); }
    void paint() {}
    void Connect();
    void DoHandshake();
};
}
"#,
    )
    .expect("write client.h");
    fs::write(
        dir.path().join("client.cc"),
        r#"
#include "client.h"
namespace mylib {
void Client::Connect() { this->DoHandshake(); }
void Client::DoHandshake() {}
}
"#,
    )
    .expect("write client.cc");

    // N4 & N5: Enclosing/global namespace lookup in same file + class member & base precedence over free fn.
    fs::write(
        dir.path().join("scoping.cpp"),
        r#"
static void helper() {}
void init() {}
void base_fn() {}

namespace app {
namespace detail {
void run() { helper(); }
}
}

class Base {
public:
    void base_fn() {}
};

class App : public Base {
public:
    void init() {}
    void start() {
        init();
        base_fn();
    }
};

union Data {
    int x;
    void clear() {}
    void reset() { clear(); }
};
"#,
    )
    .expect("write scoping.cpp");

    // N2 & Should-fix #1/#2: Lua multi-variable `require` preserving sibling defs/calls, `pcall(require, ...)`,
    // and table re-exports (`M.fn = require("a").go`, `M.alias = M.local_m`, `M.n = { r = require("a") }`).
    fs::create_dir_all(dir.path().join("lua")).expect("create lua");
    fs::write(
        dir.path().join("lua/a.lua"),
        r#"
local M = {}
function M.go() end
return M
"#,
    )
    .expect("write lua/a.lua");
    fs::write(
        dir.path().join("lua/b.lua"),
        r#"
local function helper() end
local a, b = require("a"), function() helper() end
local c, d = require("a"), helper()
local ok, m = pcall(require, "a")
local M = {}
M.fn = require("a").go
function M.orig() end
M.alias = M.orig
M.n = { r = require("a") }
b()
m.go()
return M
"#,
    )
    .expect("write lua/b.lua");
    fs::write(
        dir.path().join("lua/c.lua"),
        r#"
local b = require("b")
b.fn()
b.alias()
b.n.r.go()
"#,
    )
    .expect("write lua/c.lua");

    // Should-fix #6: Go `package main` file in an imported package dir must not pollute aliased imports.
    fs::create_dir_all(dir.path().join("pkg/go-store")).expect("create go-store");
    fs::write(dir.path().join("go.mod"), "module example.com/g\n").expect("write go.mod");
    fs::write(
        dir.path().join("pkg/go-store/gen.go"),
        "//go:build ignore\npackage main\nfunc Open() {}\nfunc main() { Open() }\n",
    )
    .expect("write gen.go");
    fs::write(
        dir.path().join("pkg/go-store/store.go"),
        "package store\nfunc Open() {}\n",
    )
    .expect("write store.go");
    fs::write(
        dir.path().join("use_store.go"),
        r#"package main
import st "example.com/g/pkg/go-store"
func main() { st.Open() }
"#,
    )
    .expect("write use_store.go");

    let graph = scan_no_cache(&dir);

    // N1 & N3 assertions
    let cli_show = find_node(&graph, "client.h", "mylib::Client::show");
    let cli_paint = find_node(&graph, "client.h", "mylib::Client::paint");
    let cli_connect = find_node(&graph, "client.cc", "mylib::Client::Connect");
    let cli_hs = find_node(&graph, "client.cc", "mylib::Client::DoHandshake");
    assert_eq!(
        edges_from(&graph, &cli_show.id),
        vec![(cli_paint.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &cli_connect.id),
        vec![(cli_hs.id.as_str(), Confidence::Exact)]
    );

    // N4, N5, union assertions
    let helper_fn = find_node(&graph, "scoping.cpp", "helper");
    let detail_run = find_node(&graph, "scoping.cpp", "app::detail::run");
    let app_init = find_node(&graph, "scoping.cpp", "App::init");
    let base_fn_m = find_node(&graph, "scoping.cpp", "Base::base_fn");
    let app_start = find_node(&graph, "scoping.cpp", "App::start");
    let union_clear = find_node(&graph, "scoping.cpp", "Data::clear");
    let union_reset = find_node(&graph, "scoping.cpp", "Data::reset");
    assert_eq!(
        edges_from(&graph, &detail_run.id),
        vec![(helper_fn.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &app_start.id),
        vec![
            (app_init.id.as_str(), Confidence::Exact),
            (base_fn_m.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&graph, &union_reset.id),
        vec![(union_clear.id.as_str(), Confidence::Exact)]
    );

    // N2 & Lua exports assertions
    let lua_a_go = find_node(&graph, "lua/a.lua", "M.go");
    let lua_b_helper = find_node(&graph, "lua/b.lua", "helper");
    let lua_b_fn = find_node(&graph, "lua/b.lua", "b");
    let lua_b_orig = find_node(&graph, "lua/b.lua", "M.orig");
    let lua_b_mod = find_node(&graph, "lua/b.lua", "lua/b.lua::<module>");
    let lua_c_mod = find_node(&graph, "lua/c.lua", "lua/c.lua::<module>");
    assert_eq!(
        edges_from(&graph, &lua_b_fn.id),
        vec![(lua_b_helper.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &lua_b_mod.id),
        vec![
            (lua_b_helper.id.as_str(), Confidence::Exact),
            (lua_b_fn.id.as_str(), Confidence::Exact),
            (lua_a_go.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&graph, &lua_c_mod.id),
        vec![
            (lua_a_go.id.as_str(), Confidence::Exact),
            (lua_b_orig.id.as_str(), Confidence::Exact),
            (lua_a_go.id.as_str(), Confidence::Exact),
        ]
    );

    // Go `//go:build ignore` `package main` exclusion assertion
    let store_open = find_node(&graph, "pkg/go-store/store.go", "Open");
    let use_store_main = find_node(&graph, "use_store.go", "main");
    assert_eq!(
        edges_from(&graph, &use_store_main.id),
        vec![(store_open.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn review3_p1_p2_utf8_cpp_global_scope_nsclash_enclosing_header_and_macro_variants() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("a")).expect("create a");
    fs::create_dir_all(dir.path().join("b")).expect("create b");

    // P1: Non-ASCII UTF-8 comments/strings in `.cpp` and `.h` must never panic.
    fs::write(
        dir.path().join("utf8.cpp"),
        "/* Copyright © 2024 — café */\nint main() { return 0; } // café\n",
    )
    .expect("write utf8.cpp");
    fs::write(
        dir.path().join("utf8.h"),
        "namespace u { // café\ninline int f() { return 1; }\n}\n",
    )
    .expect("write utf8.h");

    // P2: Global-qualified `::reset()` and `::close(fd)` must skip class members and never self-loop.
    fs::write(
        dir.path().join("global_qual.cpp"),
        r#"
void reset() {}
class Socket {
public:
    void reset() { ::reset(); }
    void close() { ::close(0); }
};
"#,
    )
    .expect("write global_qual.cpp");

    // Should-fix 1 (`nsclash`): `class Logger` in `a/logger.h` must keep `Logger::` methods even when
    // an unrelated `b/other.cpp` declares `namespace Logger {}`.
    fs::write(
        dir.path().join("a/logger.h"),
        "class Logger { public: void write(); void flush(); };\n",
    )
    .expect("write a/logger.h");
    fs::write(
        dir.path().join("a/logger.cpp"),
        "#include \"logger.h\"\nvoid Logger::write() { this->flush(); }\nvoid Logger::flush() {}\n",
    )
    .expect("write a/logger.cpp");
    fs::write(
        dir.path().join("b/other.cpp"),
        "namespace Logger { void zap() {} }\n",
    )
    .expect("write b/other.cpp");

    // Should-fix 2 (`scope2`): Enclosing namespace in included header beats global fn in same file.
    fs::write(
        dir.path().join("g.hpp"),
        "namespace ns { inline void g() {} }\n",
    )
    .expect("write g.hpp");
    fs::write(
        dir.path().join("use_g.cpp"),
        "#include \"g.hpp\"\nvoid g() {}\nnamespace ns { void f() { g(); } }\n",
    )
    .expect("write use_g.cpp");

    // Should-fix 3: Macro variants (`Q_OBJECT // comment`, two macros, `MY_API(1)`, `Spec<int>`).
    fs::write(
        dir.path().join("mac_variants.hpp"),
        r#"
class MY_API(1) Spec {
    Q_OBJECT // qt macro with trailing comment
public:
    void show() { paint(); }
    void paint() {}
};
class A_API B_API Dual { // trailing comment
public:
    void one() { two(); }
    void two() {}
};
"#,
    )
    .expect("write mac_variants.hpp");

    let graph = scan_no_cache(&dir);

    assert!(graph
        .nodes
        .iter()
        .any(|n| n.file.as_deref() == Some("utf8.cpp") && n.name == "main"));
    assert!(graph
        .nodes
        .iter()
        .any(|n| n.file.as_deref() == Some("utf8.h") && n.qualified_name == "u::f"));

    let free_reset = find_node(&graph, "global_qual.cpp", "reset");
    let sock_reset = find_node(&graph, "global_qual.cpp", "Socket::reset");
    let sock_close = find_node(&graph, "global_qual.cpp", "Socket::close");
    assert_eq!(
        edges_from(&graph, &sock_reset.id),
        vec![(free_reset.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &sock_close.id),
        vec![("ext::::close", Confidence::External)]
    );

    let log_write = find_node(&graph, "a/logger.cpp", "Logger::write");
    let log_flush = find_node(&graph, "a/logger.cpp", "Logger::flush");
    assert_eq!(
        edges_from(&graph, &log_write.id),
        vec![(log_flush.id.as_str(), Confidence::Exact)]
    );

    let hdr_ns_g = find_node(&graph, "g.hpp", "ns::g");
    let use_ns_f = find_node(&graph, "use_g.cpp", "ns::f");
    assert_eq!(
        edges_from(&graph, &use_ns_f.id),
        vec![(hdr_ns_g.id.as_str(), Confidence::Exact)]
    );

    let spec_show = find_node(&graph, "mac_variants.hpp", "Spec::show");
    let spec_paint = find_node(&graph, "mac_variants.hpp", "Spec::paint");
    let dual_one = find_node(&graph, "mac_variants.hpp", "Dual::one");
    let dual_two = find_node(&graph, "mac_variants.hpp", "Dual::two");
    assert_eq!(
        edges_from(&graph, &spec_show.id),
        vec![(spec_paint.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &dual_one.id),
        vec![(dual_two.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn review4_b1_b2_allcaps_classes_raw_fallback_and_cpp_should_fixes() {
    let dir = TempDir::new().expect("temp dir");

    // B1: Export macro before an all-caps class name (`URL`, `HTTP final`).
    fs::write(
        dir.path().join("caps.hpp"),
        r#"
#define MY_API
class MY_API URL {
public:
    void parse() { reset(); }
    void reset() {}
};
class Base {
public:
    void send() {}
};
class MY_API HTTP final : public Base {
public:
    void fetch() { send(); }
};
void reset() {}
"#,
    )
    .expect("write caps.hpp");

    // B2: Header where sanitizing a macro triggers error-recovery collapse (doctest.h shape);
    // raw parse keeps all trailing definitions.
    fs::write(
        dir.path().join("doctest_like.h"),
        r#"
namespace doctest {
struct DOCTEST_INTERFACE Result // NOLINT(*-member-init)
{
    DOCTEST_FORBIT_EXPRESSION(Result, &)
};
void after_one() {}
void after_two() { after_one(); }
void after_three() { after_two(); }
}
"#,
    )
    .expect("write doctest_like.h");

    // Should-fix 1: `::engine_reset()` heuristic fallback across unpaired `.cpp`, `::W(1)` ctor,
    // while `::SetWindowPos()` stays External.
    fs::write(dir.path().join("engine.h"), "void engine_reset();\n").expect("write engine.h");
    fs::write(
        dir.path().join("engine_impl.cpp"),
        "void engine_reset() {}\n",
    )
    .expect("write engine_impl.cpp");
    fs::write(
        dir.path().join("caller.cpp"),
        r#"
#include "engine.h"
struct W { W(int) {} };
class Runner {
public:
    void engine_reset() {}
    void go() {
        ::engine_reset();
        ::W(1);
        ::SetWindowPos();
    }
};
"#,
    )
    .expect("write caller.cpp");

    // Should-fix 2: Out-of-line method `void app::Widget::draw()` sees `app::helper`.
    fs::write(
        dir.path().join("ool_ns.cpp"),
        r#"
void helper() {}
namespace app {
void helper() {}
class Widget {
public:
    void draw();
};
}
void app::Widget::draw() { helper(); }
"#,
    )
    .expect("write ool_ns.cpp");

    // Should-fix 3: `gui::util` class must NOT block `app::util::run` namespace reclassification.
    fs::write(
        dir.path().join("gui.hpp"),
        "namespace gui { class util { public: void x() {} }; }\n",
    )
    .expect("write gui.hpp");
    fs::write(
        dir.path().join("app_util.cpp"),
        r#"
#include "gui.hpp"
namespace app { namespace util { void run(); } }
void app::util::run() {}
void call_app_util() { app::util::run(); }
"#,
    )
    .expect("write app_util.cpp");

    // Should-fix 4: Transitive include (`widget.cpp -> widget_p.h -> widget.h`) classifies
    // `Box::draw` as a class method even when `namespace Box` exists elsewhere.
    fs::write(
        dir.path().join("widget.h"),
        "class Box { public: void draw(); void paint(); };\n",
    )
    .expect("write widget.h");
    fs::write(dir.path().join("widget_p.h"), "#include \"widget.h\"\n").expect("write widget_p.h");
    fs::write(
        dir.path().join("widget.cpp"),
        "#include \"widget_p.h\"\nvoid Box::draw() { paint(); }\nvoid Box::paint() {}\n",
    )
    .expect("write widget.cpp");
    fs::write(
        dir.path().join("other_box.cpp"),
        "namespace Box { void unrelated() {} }\n",
    )
    .expect("write other_box.cpp");

    // Should-fix 5: Repeated unclosed `class AA(` stays linear time.
    let pathological = "class AA(".repeat(5000);
    fs::write(
        dir.path().join("pathological.hpp"),
        format!("{pathological}\nvoid ok_after_pathological() {{}}\n"),
    )
    .expect("write pathological.hpp");

    let graph = scan_no_cache(&dir);

    // B1 assertions
    let url_parse = find_node(&graph, "caps.hpp", "URL::parse");
    let url_reset = find_node(&graph, "caps.hpp", "URL::reset");
    let base_send = find_node(&graph, "caps.hpp", "Base::send");
    let http_fetch = find_node(&graph, "caps.hpp", "HTTP::fetch");
    assert_eq!(
        edges_from(&graph, &url_parse.id),
        vec![(url_reset.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &http_fetch.id),
        vec![(base_send.id.as_str(), Confidence::Exact)]
    );

    // B2 assertions
    let dt_one = find_node(&graph, "doctest_like.h", "doctest::after_one");
    let dt_two = find_node(&graph, "doctest_like.h", "doctest::after_two");
    let dt_three = find_node(&graph, "doctest_like.h", "doctest::after_three");
    assert_eq!(
        edges_from(&graph, &dt_two.id),
        vec![(dt_one.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &dt_three.id),
        vec![(dt_two.id.as_str(), Confidence::Exact)]
    );

    // Should-fix 1 assertions
    let eng_reset = find_node(&graph, "engine_impl.cpp", "engine_reset");
    let w_ctor = find_node(&graph, "caller.cpp", "W::W");
    let runner_go = find_node(&graph, "caller.cpp", "Runner::go");
    assert_eq!(
        edges_from(&graph, &runner_go.id),
        vec![
            (eng_reset.id.as_str(), Confidence::Heuristic),
            (w_ctor.id.as_str(), Confidence::Exact),
            ("ext::::SetWindowPos", Confidence::External),
        ]
    );

    // Should-fix 2 assertions
    let app_helper = find_node(&graph, "ool_ns.cpp", "app::helper");
    let widget_draw = find_node(&graph, "ool_ns.cpp", "app::Widget::draw");
    assert_eq!(
        edges_from(&graph, &widget_draw.id),
        vec![(app_helper.id.as_str(), Confidence::Exact)]
    );

    // Should-fix 3 assertions
    let app_util_run = find_node(&graph, "app_util.cpp", "app::util::run");
    assert_eq!(app_util_run.kind, SymbolKind::Function);
    let call_app_util = find_node(&graph, "app_util.cpp", "call_app_util");
    assert_eq!(
        edges_from(&graph, &call_app_util.id),
        vec![(app_util_run.id.as_str(), Confidence::Exact)]
    );

    // Should-fix 4 assertions
    let box_draw = find_node(&graph, "widget.cpp", "Box::draw");
    let box_paint = find_node(&graph, "widget.cpp", "Box::paint");
    assert_eq!(box_draw.kind, SymbolKind::Method);
    assert_eq!(
        edges_from(&graph, &box_draw.id),
        vec![(box_paint.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn review5_raw_fallback_preserves_class_methods_and_global_new_expr() {
    let dir = TempDir::new().expect("temp dir");

    // Repro `raw6`: raw parse has slightly more total defs due to Qt deprecation macros,
    // but drops `class MY_API Ev` (losing class methods). Sanitized parse must win so
    // `Ev::parse -> Ev::reset` stays Exact instead of wrongly linking to global `::reset`.
    fs::write(
        dir.path().join("ev.h"),
        r#"#pragma once
struct Pt { int x; };
class MY_API Ev {
public:
  explicit Ev(int a);
  void parse() { reset(); }
  void reset();
#if QT_DEPRECATED_SINCE(6, 0)
#ifndef QT_NO_INTEGERPOS
  QT_DEPRECATED_VERSION_X_6_0("Use globalPosition()")
  Pt globalPos() const { return p; }
#endif
  QT_DEPRECATED_VERSION_X_6_0("Use position()")
  Pt localPos() const { return p; }
#endif
  Pt p;
};
"#,
    )
    .expect("write ev.h");
    fs::write(
        dir.path().join("ev.cpp"),
        "#include \"ev.h\"\nvoid reset() {}\nvoid Ev::reset() {}\n",
    )
    .expect("write ev.cpp");

    // `new ::W(1)` inside `namespace n` (which has its own `n::W`) must resolve Exact to global `W::W`.
    fs::write(
        dir.path().join("new_global.cpp"),
        r#"
struct W { W(int) {} };
namespace n {
struct W { W(int) {} };
void make() { new ::W(1); }
}
"#,
    )
    .expect("write new_global.cpp");

    let graph = scan_no_cache(&dir);

    let ev_parse = find_node(&graph, "ev.h", "Ev::parse");
    let ev_reset = find_node(&graph, "ev.cpp", "Ev::reset");
    assert_eq!(ev_parse.kind, SymbolKind::Method);
    assert_eq!(
        edges_from(&graph, &ev_parse.id),
        vec![(ev_reset.id.as_str(), Confidence::Exact)]
    );

    let global_w = find_node(&graph, "new_global.cpp", "W::W");
    let n_make = find_node(&graph, "new_global.cpp", "n::make");
    assert_eq!(
        edges_from(&graph, &n_make.id),
        vec![(global_w.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn go_package_level_initializer_calls_belong_to_module_caller() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("main.go"),
        r#"package main

var cmd = &Command{Run: func() { runServe() }}
var cfg = load()

func runServe() {}
func load() int { return 1 }
func main() { cmd.Execute() }
"#,
    )
    .expect("write main.go");

    let graph = scan_no_cache(&dir);
    let module = find_node(&graph, "main.go", "main.go::<module>");
    let edges = edges_from(&graph, &module.id);
    for callee in ["runServe", "load"] {
        let node = find_node(&graph, "main.go", callee);
        assert!(!node.is_entry_point, "{callee} has a caller");
        assert!(edges.iter().any(|(id, _)| *id == node.id), "{callee} edge");
    }
    let main = find_node(&graph, "main.go", "main");
    assert_eq!(graph.entry_points, [main.id.clone(), module.id.clone()]);
}

/// Writes the files of a Go module called `example.com/app` and scans it.
fn scan_go(files: &[(&str, &str)]) -> Graph {
    let dir = TempDir::new().expect("temp dir");
    fs::write(dir.path().join("go.mod"), "module example.com/app\n").expect("write go.mod");
    for (name, source) in files {
        let path = dir.path().join(name);
        fs::create_dir_all(path.parent().expect("parent")).expect("create dir");
        fs::write(path, source).expect("write file");
    }
    scan_no_cache(&dir)
}

/// The project functions that `caller` calls: exact ones, and guesses as `~name`.
fn go_callees(graph: &Graph, file: &str, caller: &str) -> Vec<String> {
    let caller = &find_node(graph, file, caller).id;
    let edges = graph.edges.iter().filter(|e| e.caller_id == *caller);
    let edges = edges.filter(|e| e.confidence != Confidence::External);
    edges
        .map(|e| {
            let callee = graph.nodes.iter().find(|n| n.id == e.callee_id);
            let name = &callee.expect("callee").qualified_name;
            match e.confidence {
                Confidence::Exact => name.clone(),
                _ => format!("~{name}"),
            }
        })
        .collect()
}

#[test]
fn go_calls_through_struct_fields_lead_to_the_functions_stored_in_them() {
    let graph = scan_go(&[
        (
            "main.go",
            r#"package main

import "example.com/app/cmds"

var builtins = []Command{
	{"echo", echo}, // the first
	{"exit", cmds.Exit},
	{name: "type", run: typeOf},
}
var pointers = map[string]*Command{"help": {"help", help}, "cd": &Command{run: cd}}
var embedded = Embedded{Shell{}, name}
var other = Other{run: unrelated}

func main() {
	for _, command := range builtins {
		command.run()
	}
	if command, ok := pointers["help"]; ok {
		command.run()
	}
}

func (s *Shell) assigned() {
	h := &Hooks{}
	h.OnExit = s.exit
	(h.OnExit)()
	start := h.OnExit
	start()
	cmds.Exit()
}

func locals(echo func()) {
	type Command struct{ last func() }
	x := Late{echo}
	x.late()
	embedded.after()
}

func echo()      {}
func typeOf()    {}
func help()      {}
func cd()        {}
func unrelated() {}
func name()      {}
"#,
        ),
        (
            "command.go",
            r#"package main

type Command struct {
	name string
	run  func()
}
type Hooks struct{ OnStart, OnExit func() }
type Late struct{ late func() }
type Shell struct{}
type Embedded struct {
	Shell
	after func()
}

func (s *Shell) exit() {}

func TestShell(t *testing.T) { t.Run("", nil) }
"#,
        ),
        (
            "cmds/cmds.go",
            r#"package cmds

type Runner struct {
	Run func()
	run func()
}

var runner = Runner{Exit, private}

func Exit()    { runner.run() }
func private() {}
"#,
        ),
    ]);
    let from = |caller| go_callees(&graph, "main.go", caller);
    let run = ["~Exit", "~cd", "~echo", "~help", "~typeOf", "~unrelated"];
    assert_eq!(from("main"), [run, run].concat());
    // `cmds.Exit` is known, whatever is stored in a field `Exit`.
    assert_eq!(
        from("Shell.assigned"),
        ["~Shell.exit", "~Shell.exit", "Exit"]
    );
    assert_eq!(from("locals"), ["~name"]);
    // This package has no field `Run`, and a lowercase one belongs to its package.
    assert_eq!(go_callees(&graph, "command.go", "TestShell"), [""; 0]);
    assert_eq!(go_callees(&graph, "cmds/cmds.go", "Exit"), ["~private"]);
}

#[test]
fn go_stored_functions_follow_scopes_named_tables_and_imports() {
    let graph = scan_go(&[
        (
            "main.go",
            r#"package main

import "slices"

type commands []command
type fns []func()

var tbl = commands{{name: "y", run: a}, {"z", b}}
var fs = fns{c}
var Sort = []func(){a}

func named() {
	tbl[0].run()
	fs[0]()
}

func param(x command) {
	run := x.run
	func(run func()) { run() }(nil)
	for _, run := range fs {
		run()
	}
	run()
}

func scopes(x command) {
	run := x.run
	{
		run := func() {}
		run()
	}
}

func values(xs []int) {
	slices.Sort[[]int](xs)
	c := config{exit: c}
	c.exit()
}

func (s *server) start() {
	o := opts{cb: s.onDone}
	o.cb()
}

var now = func() {}

func replaced(x command) {
	run := func() {}
	if x.name != "" {
		run = x.run
	}
	run()
}

func setNow(x command) {
	now = x.run
	now()
}

func copied(x command) {
	run := x.run
	var cb func(run int)
	run()
	{
		run := run
		run()
	}
}

func a() {}
func b() {}
func c() {}
"#,
        ),
        (
            "types.go",
            r#"package main

type command struct {
	name string
	run  func()
}
type config struct{ exit func() }
type opts struct{ cb func() }
type server struct{ onDone func() }
type other struct{}

var more = Elsewhere{{exit: b}}

func (o *other) onDone() {}
"#,
        ),
    ]);
    let from = |caller| go_callees(&graph, "main.go", caller);
    assert_eq!(from("named"), ["~a", "~b", "~c"]);
    assert_eq!(from("param"), ["~c", "~a", "~b"]);
    assert_eq!(from("scopes"), ["scopes.run"]);
    // `config{exit: c}` means the function `c`: the variable is only there after it.
    assert_eq!(from("values"), ["~b", "~c"]);
    // `s.onDone` is a field, not the method of another type.
    assert_eq!(from("server.start"), [""; 0]);
    // A closure that is replaced sometimes is still called.
    assert_eq!(from("replaced"), ["~a", "~b", "replaced.run"]);
    assert_eq!(from("setNow"), ["~a", "~b", "now"]);
    // The parameter in the type of `cb` is no variable.
    assert_eq!(from("copied"), ["~a", "~b", "~a", "~b"]);
}

#[test]
fn go_calls_through_tables_and_variables_lead_to_the_functions_stored_in_them() {
    let graph = scan_go(&[
        (
            "main.go",
            r#"package main

import "example.com/app/lib"

var table = map[string]func(int){"a": a, /* last */ "b": b}

type server struct{ handlers map[string]func(int) }

func indexed(key string, s *server) {
	table["a"](1)
	table[key](1)
	s.handlers["c"] = c
	s.handlers[key](1)
}

func checked(key string) {
	if f, ok := table[key]; ok {
		f(1)
	}
	f(1)
	var g func(int)
	if key != "" {
		g = table[key]
	}
	g(1)
}

func looped() {
	list := []func(int){b, nil, c}
	for i, f := range list {
		f(i)
	}
	f(1)
}

func others(key string, hooks []func(int)) {
	hooks[0](1)
	Map[int](1)
	Map[int, string](1, "x")
	(lib.Number)(1)
	x, y := lib.Two(), table[key]
	x(1)
	y(1)
}

func Map[T any](x ...any) {}
func a(x int) {}
func b(x int) {}
func c(x int) {}
func f(x int) {}
"#,
        ),
        (
            "lib/lib.go",
            r#"package lib

type Number int

var hooks = []func(int){wrong}

func Two() func(int) { return nil }
func wrong(x int) {}
"#,
        ),
    ]);
    let from = |caller| go_callees(&graph, "main.go", caller);
    assert_eq!(from("indexed"), ["~a", "~b", "~a", "~b", "~c"]);
    assert!(graph.nodes.iter().all(|node| node.id != "ext::table"));
    // Outside the `if` and the loop, `f` is the function again.
    assert_eq!(from("checked"), ["~a", "~b", "f", "~a", "~b"]);
    assert_eq!(from("looped"), ["~b", "~c", "f"]);
    // The `hooks` of another package are others.
    assert_eq!(from("others"), ["Map", "Map", "Two", "~a", "~b"]);
}

#[test]
fn cpp_qualified_call_written_with_spaces_resolves() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.cpp"),
        "namespace ns { class Widget { public: static void run(); }; }\n\
         void ns::Widget::run() {}\n\
         void f() { ns :: Widget :: run(); }\n",
    )
    .expect("write a.cpp");

    let graph = scan_no_cache(&dir);
    let run = find_node(&graph, "a.cpp", "ns::Widget::run");
    let f = find_node(&graph, "a.cpp", "f");
    assert_eq!(
        edges_from(&graph, &f.id),
        [(run.id.as_str(), Confidence::Exact)]
    );
    assert!(graph.nodes.iter().all(|n| !n.external), "no external node");
}

#[test]
fn cpp_new_with_missing_name_part_is_not_a_constructor_call() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.cpp"),
        "struct Foo { Foo() {} };\nvoid g() { auto p = new Foo::; }\n",
    )
    .expect("write a.cpp");

    let graph = scan_no_cache(&dir);
    let g = find_node(&graph, "a.cpp", "g");
    assert!(edges_from(&graph, &g.id).is_empty());
}

#[test]
fn cpp_macro_prefixed_out_of_line_methods_keep_their_class() {
    let dir = TempDir::new().expect("temp dir");
    // `API std::string App::name()` parses with the class inside an `ERROR` node.
    fs::write(
        dir.path().join("a.cpp"),
        "int size() { return 1; }\n\
         class Opt { public: std::string name() const; };\n\
         class App { public: std::string name() const; std::string help() const; };\n\
         API std::string Opt::name() const { return \"o\"; }\n\
         API std::string App::name() const { return \"a\"; }\n\
         API std::string App::help() const { return name(); }\n\
         API std::string Q::size() { return \"q\"; }\n\
         API std::string R::run() { return size(); }\n",
    )
    .expect("write a.cpp");

    let graph = scan_no_cache(&dir);
    let help = find_node(&graph, "a.cpp", "std::string App::help");
    let app_name = find_node(&graph, "a.cpp", "std::string App::name");
    assert_eq!(
        edges_from(&graph, &help.id),
        [(app_name.id.as_str(), Confidence::Exact)]
    );
    let run = find_node(&graph, "a.cpp", "std::string R::run");
    let size = find_node(&graph, "a.cpp", "size");
    assert_eq!(
        edges_from(&graph, &run.id),
        [(size.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn cpp_base_and_delegating_constructors_in_member_initializer_lists_are_calls() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.cpp"),
        "class Base { public: Base(int x) {} };\n\
         int member_(int v) { return v; }\n\
         class Derived : public Base {\n\
         public:\n\
         \x20 Derived(int x);\n\
         \x20 Derived() : Derived(1) {}\n\
         \x20 Derived(int x, int y) : Base(x), member_(y) {}\n\
         \x20 int member_;\n\
         };\n\
         Derived::Derived(int x) : Base(x), member_(x) {}\n",
    )
    .expect("write a.cpp");

    let graph = scan_no_cache(&dir);
    let callees = |line: usize| -> Vec<String> {
        let caller = graph
            .nodes
            .iter()
            .find(|n| n.qualified_name == "Derived::Derived" && n.line == line)
            .unwrap_or_else(|| panic!("no Derived::Derived at line {line}"));
        let mut ids: Vec<_> = edges_from(&graph, &caller.id)
            .into_iter()
            .map(|(id, _)| id.to_string())
            .collect();
        ids.sort();
        ids
    };
    // `Derived() : Derived(1)` delegates to the `(int)` overload defined at line 10.
    assert!(callees(6).contains(&"a.cpp::Derived::Derived:10".to_string()));
    // Base constructors are called by both the in-class and the out-of-line constructor.
    assert_eq!(callees(7), ["a.cpp::Base::Base:1"]);
    assert_eq!(callees(10), ["a.cpp::Base::Base:1"]);
    // The bases of a class declared in a header are unknown here: no junk edge for `member_`.
    fs::write(
        dir.path().join("b.h"),
        "class B : public Base { B(int x); int member_; };\n",
    )
    .expect("write b.h");
    fs::write(
        dir.path().join("b.cpp"),
        "#include \"b.h\"\nB::B(int x) : Base(x), member_(x) {}\n",
    )
    .expect("write b.cpp");
    let graph = scan_no_cache(&dir);
    let b_ctor = find_node(&graph, "b.cpp", "B::B");
    assert!(edges_from(&graph, &b_ctor.id).is_empty());
    assert!(graph.nodes.iter().all(|n| !n.external), "no external node");
}

#[test]
fn cpp_file_scope_initializer_calls_belong_to_module_caller() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.cpp"),
        "struct Registry {};\n\
         Registry make_registry() { return Registry(); }\n\
         int compute() { return 1; }\n\
         void helper() {}\n\
         int pick(int) { return 0; }\n\
         int (*fp)(int) = pick(1);\n\
         static Registry reg = make_registry();\n\
         namespace { int x = compute(); }\n\
         auto cb = [] { helper(); };\n\
         MODULE_LICENSE(\"GPL\");\n\
         int main() { return 0; }\n",
    )
    .expect("write a.cpp");
    fs::write(
        dir.path().join("macro.cpp"),
        "MODULE_LICENSE(\"GPL\");\nDEFINE_TEST(x);\n",
    )
    .expect("write macro.cpp");
    // Plain C initializers are constant expressions: `SHIFT(5)` there is a macro.
    fs::write(
        dir.path().join("tbl.c"),
        "int t[] = { SHIFT(5) };\nint x = f();\n",
    )
    .expect("write tbl.c");

    let graph = scan_no_cache(&dir);
    let module = find_node(&graph, "a.cpp", "a.cpp::<module>");
    let edges = edges_from(&graph, &module.id);
    for callee in ["make_registry", "compute", "helper", "pick"] {
        let node = find_node(&graph, "a.cpp", callee);
        assert!(!node.is_entry_point, "{callee} has a caller");
        assert!(edges.iter().any(|(id, _)| *id == node.id), "{callee} edge");
    }
    assert_eq!(edges.len(), 4, "macro invocations are not calls: {edges:?}");
    let main = find_node(&graph, "a.cpp", "main");
    assert_eq!(graph.entry_points, [main.id.clone(), module.id.clone()]);
    let no_module = |file: &str| graph.nodes.iter().all(|n| n.file.as_deref() != Some(file));
    assert!(no_module("macro.cpp") && no_module("tbl.c"));
}

#[test]
fn cpp_file_scope_initializer_scope_and_block_edge_cases() {
    let dir = TempDir::new().expect("temp dir");
    // Named-namespace initializers would resolve in the global scope: skipped, no wrong edge.
    fs::write(
        dir.path().join("ns.cpp"),
        "int compute() { return 0; }\n\
         namespace a { int compute() { return 1; } int x = compute(); }\n",
    )
    .expect("write ns.cpp");
    // Local variables of bodies that are not recognised functions are not file-scope initializers.
    fs::write(
        dir.path().join("body.cpp"),
        "int check() { return 1; }\n\
         struct T { operator bool() const { int x = check(); return x; } };\n\
         TEST_CASE(\"adds\") { int y = check(); }\n",
    )
    .expect("write body.cpp");
    // A local inside an initializer's lambda must not end the initializer early.
    fs::write(
        dir.path().join("lambda.cpp"),
        "int one() { return 1; }\nvoid helper() {}\n\
         auto cb = [] { int x = one(); helper(); };\n",
    )
    .expect("write lambda.cpp");
    let graph = scan_no_cache(&dir);
    let has_module = |file: &str| {
        graph
            .nodes
            .iter()
            .any(|n| n.file.as_deref() == Some(file) && n.name == "<module>")
    };
    assert!(!has_module("ns.cpp") && !has_module("body.cpp"));
    let global = find_node(&graph, "ns.cpp", "compute");
    assert!(global.is_entry_point, "no wrong edge to the global compute");

    let module = find_node(&graph, "lambda.cpp", "lambda.cpp::<module>");
    let callees = edges_from(&graph, &module.id);
    for callee in ["one", "helper"] {
        let node = find_node(&graph, "lambda.cpp", callee);
        assert!(
            callees.iter().any(|(id, _)| *id == node.id),
            "{callee} edge"
        );
    }
}

#[test]
fn cpp_file_scope_initializer_ignores_qualified_declarators_and_misparsed_bodies() {
    let dir = TempDir::new().expect("temp dir");
    // `int a::x = mk();` looks `mk` up in `a` first, which the module caller cannot do.
    fs::write(
        dir.path().join("qual.cpp"),
        "namespace a { extern int x; int mk() { return 2; } }\n\
         int mk() { return 1; }\n\
         int a::x = mk();\n",
    )
    .expect("write qual.cpp");
    // A class swallowed by error recovery into the next function: its locals are not initializers.
    fs::write(
        dir.path().join("swallow.cpp"),
        "int size() { return 1; }\n\
         struct Log {\n\
         \x20 void first() { size(); }\n\
         \x20 void add(const char* f, ...) FMTARGS(2) { int old = size(); }\n\
         \x20 void draw() { size(); }\n\
         };\n\
         static void Show() { size(); }\n",
    )
    .expect("write swallow.cpp");
    // A body without a final `;` parses as an initializer of `body(...)`.
    fs::write(
        dir.path().join("body.cpp"),
        "int helper(int) { return 1; }\nstatic void body(int t) { helper(1) }\n",
    )
    .expect("write body.cpp");

    // Qualified declarators behind references, arrays and function pointers; operator bodies.
    fs::write(
        dir.path().join("shapes.cpp"),
        "struct S { static int& r; static int t[2]; static int (*fp)(int); static int mk(); };\n\
         int mk() { return 1; }\n\
         int& S::r = mk();\n\
         int S::t[2] = { mk(), 0 };\n\
         int (*S::fp)(int) = mk();\n\
         static S& body(int t) { mk() }\n\
         S operator+(S a, S b) { mk() }\n",
    )
    .expect("write shapes.cpp");
    // Constructor initializer lists and `#ifdef`-split bodies that error recovery turns into
    // declarations: their `value{ make_node(1) }` / locals are not file-scope initializers.
    fs::write(
        dir.path().join("macro_ctor.cpp"),
        "int make_node(int) { return 1; }\n\
         struct pair_t {\n\
         \x20 int key; int value;\n\
         \x20 template <typename K, typename V>\n\
         \x20 TOML_NODISCARD_CTOR\n\
         \x20 pair_t(K&& k, V&& v, int flags = 0)\n\
         \x20   : key{ static_cast<K&&>(k) },\n\
         \x20     value{ make_node(flags) }\n\
         \x20 {}\n\
         };\n\
         T_DEC\n\
         C_DEC::\n\
         NAME(const int& a) :\n\
         \x20 Base(a), m_p(make_node(1)), m_size(0)\n\
         {\n\
         \x20 init();\n\
         }\n",
    )
    .expect("write macro_ctor.cpp");
    fs::write(
        dir.path().join("ifdef.cpp"),
        "int calc(int) { return 1; }\n\
         int Stat(int p) {\n\
         #ifdef _WIN32\n\
         \x20 int d = calc(p);\n\
         \x20 return d;\n\
         #else\n\
         #ifdef L64\n\
         \x20 if (p < 0) {\n\
         #else\n\
         \x20 if (p < 1) {\n\
         #endif\n\
         \x20   return 0;\n\
         \x20 }\n\
         \x20 return 1;\n\
         #endif\n\
         }\n",
    )
    .expect("write ifdef.cpp");

    // A function that recovery closed early spills its remaining locals to file scope.
    fs::write(
        dir.path().join("spill.cpp"),
        "int call(int) { return 1; }\n\
         int mk() { return 2; }\n\
         void t(int x) {\n\
         \x20 if (x) {\n\
         \x20   call(1);\n\
         #ifdef A\n\
         \x20 } else {\n\
         \x20   call(2);\n\
         \x20 }\n\
         #else\n\
         \x20 }\n\
         #endif\n\
         \x20 int a = mk();\n\
         \x20 call(a);\n\
         }\n",
    )
    .expect("write spill.cpp");
    fs::write(
        dir.path().join("spill2.cpp"),
        "int call(int) { return 1; }\n\
         int mk() { return 2; }\n\
         int run() {\n\
         \x20 ASSIGN_OR_RAISE(ns::Datum d, ns::call(\"x\", {1, 2}));\n\
         \x20 int b = mk();\n\
         \x20 return b;\n\
         }\n",
    )
    .expect("write spill2.cpp");

    // A macro in the parameter list (`STACK_OF(X509) *chain`) makes the whole definition a declaration.
    fs::write(
        dir.path().join("stack_of.cpp"),
        "int size() { return 1; }\n\
         static bool set_chain(CERT *cert, STACK_OF(X509) *chain) {\n\
         \x20 if (size()) { return false; }\n\
         \x20 return true;\n\
         }\n",
    )
    .expect("write stack_of.cpp");

    let graph = scan_no_cache(&dir);
    let module_edges = |file: &str| {
        graph
            .nodes
            .iter()
            .filter(|n| n.file.as_deref() == Some(file) && n.name == "<module>")
            .flat_map(|n| edges_from(&graph, &n.id))
            .count()
    };
    for file in [
        "qual.cpp",
        "swallow.cpp",
        "body.cpp",
        "shapes.cpp",
        "macro_ctor.cpp",
        "ifdef.cpp",
        "spill.cpp",
        "spill2.cpp",
        "stack_of.cpp",
    ] {
        assert_eq!(module_edges(file), 0, "{file}");
    }
    // Methods of a swallowed class keep their calls.
    let first = (graph.nodes.iter())
        .find(|n| n.file.as_deref() == Some("swallow.cpp") && n.name == "first");
    assert_eq!(edges_from(&graph, &first.expect("first").id).len(), 1);
}

#[test]
fn cpp_calls_of_macro_prefixed_methods_in_local_class_belong_to_the_outer_function() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.cpp"),
        "int call(int a) { return a; }\n\
         void grow(int) {}\n\
         void outer(int q) {\n\
         \x20 class Visitor { public:\n\
         \x20   INLINE Visitor(int in) : mA(call(in)), mB(in) { grow(1); }\n\
         \x20   INLINE bool ok() const { return mA; }\n\
         \x20   int mA; int mB;\n\
         \x20 };\n\
         }\n",
    )
    .expect("write a.cpp");

    let graph = scan_no_cache(&dir);
    let outer = find_node(&graph, "a.cpp", "outer");
    let edges = edges_from(&graph, &outer.id);
    for callee in ["call", "grow"] {
        let node = find_node(&graph, "a.cpp", callee);
        assert!(edges.iter().any(|(id, _)| *id == node.id), "{callee} edge");
    }
}

/// Scans `files` and returns what each call in the Lua file `caller` resolves to, in source order.
fn lua_callees(files: &[(&str, &str)], caller: &str) -> Vec<(String, Confidence)> {
    let dir = TempDir::new().expect("temp dir");
    for (path, source) in files {
        let path = dir.path().join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create dirs");
        fs::write(path, source).expect("write file");
    }
    let mut edges = scan_no_cache(&dir).edges;
    edges.retain(|e| e.file == caller);
    edges.sort_by_key(|e| (e.line, e.col));
    (edges.into_iter())
        .map(|e| (e.callee_id, e.confidence))
        .collect()
}

fn exact(id: &str) -> (String, Confidence) {
    (id.to_string(), Confidence::Exact)
}

fn heuristic(id: &str) -> (String, Confidence) {
    (id.to_string(), Confidence::Heuristic)
}

fn external(label: &str) -> (String, Confidence) {
    (format!("ext::{label}"), Confidence::External)
}

#[test]
fn lua_paths_lead_through_requires_and_tables_exported_by_reference() {
    let files = [
        (
            "app/util.lua",
            "local M, U = {}, {}\nfunction U.go() end\nfunction M.go() end\nM.sub = U\nreturn M\n",
        ),
        (
            "main.lua",
            r#"require("app.util").go()
local sub = require("app.util").sub
sub.go()
require("else.where").go()
"#,
        ),
    ];
    assert_eq!(
        lua_callees(&files, "main.lua"),
        [
            exact("app/util.lua::M.go:3"),
            exact("app/util.lua::U.go:2"),
            external("require(\"else.where\").go"),
        ]
    );
}

#[test]
fn lua_require_finds_modules_of_other_plugins() {
    let module = "local M = {}\nfunction M.go() end\nreturn M\n";
    let files = [
        ("a/lua/shared.lua", module),
        ("b/lua/shared.lua", module),
        ("b/lua/only_b.lua", module),
        ("b/lua/deep/lua/json.lua", module),
        (
            "a/plugin/a.lua",
            "require('shared').go()\nrequire('only_b').go()\nrequire('json').go()\nrequire('deep.lua.json').go()\n",
        ),
    ];
    assert_eq!(
        lua_callees(&files, "a/plugin/a.lua"),
        [
            exact("a/lua/shared.lua::M.go:2"),
            exact("b/lua/only_b.lua::M.go:2"),
            external("require(\"json\").go"),
            exact("b/lua/deep/lua/json.lua::M.go:2"),
        ]
    );
}

#[test]
fn lua_locals_alias_fields_of_required_modules_and_own_tables() {
    let files = [
        (
            "t.lua",
            "local M = { sub = {} }\nfunction M.eq() end\nfunction M.sub.ok() end\nreturn M\n",
        ),
        (
            "n.lua",
            "local M = {}\nfunction M.clear() end\nreturn function(opts)\n  return M\nend\n",
        ),
        // Reachable from nowhere else, so never the target of `eq` below.
        ("other.lua", "local function eq() end\neq()\n"),
        (
            "spec.lua",
            r#"local t = require("t")
local n = require("n")()
local eq, ok = t.eq, t.sub.ok
local direct = require("t").eq
local sub = t.sub
local clear = n.clear
eq()
ok()
direct()
sub.ok()
clear()
local M = {}
function M.own() end
local own = M.own
own()
local gone = t.gone
gone()
"#,
        ),
    ];
    assert_eq!(
        lua_callees(&files, "spec.lua"),
        [
            exact("t.lua::M.eq:2"),
            exact("t.lua::M.sub.ok:3"),
            exact("t.lua::M.eq:2"),
            exact("t.lua::M.sub.ok:3"),
            exact("n.lua::M.clear:2"),
            exact("spec.lua::M.own:13"),
            external("gone"),
        ]
    );
}

#[test]
fn lua_names_are_bound_per_block() {
    let files = [
        ("t.lua", "local M = {}\nfunction M.eq() end\nreturn M\n"),
        ("u.lua", "local M = {}\nfunction M.eq() end\nreturn M\n"),
        (
            "main.lua",
            r#"local t = require("t")
local eq = t.eq
local function param(eq) eq() end
for _, eq in ipairs({}) do eq() end
for eq = 1, 2 do eq() end
local function other_local() local eq = make() eq() end
local function rebound()
  local ok, t = pcall(require, "u")
  local eq = t.eq
  eq()
end
local function missing() local ok, t = pcall(require, "not.here") t.eq() end
repeat local eq = require("u").eq until eq()
do local t = require("u") t.eq() end
local t = t
t.eq()
eq()
local self = require("t")
local M = {}
function M:method() local eq = self.eq eq() end
"#,
        ),
    ];
    assert_eq!(
        lua_callees(&files, "main.lua"),
        [
            external("eq"),
            external("ipairs"),
            external("eq"),
            external("eq"),
            external("make"),
            external("eq"),
            exact("u.lua::M.eq:2"),
            external("t.eq"),
            exact("u.lua::M.eq:2"),
            exact("u.lua::M.eq:2"),
            exact("t.lua::M.eq:2"),
            exact("t.lua::M.eq:2"),
            external("eq"),
        ]
    );
}

#[test]
fn lua_names_that_may_hold_something_else_are_guesses() {
    let files = [
        ("t.lua", "local M = {}\nfunction M.eq() end\nreturn M\n"),
        ("u.lua", "local M = {}\nfunction M.eq() end\nreturn M\n"),
        (
            "main.lua",
            r#"local either
if x then either = require("t") else either = require("u") end
local eq = either.eq
eq()
local A, B = {}, {}
function A.find() end
function B.find() end
local class = (x and A) or B
class.find()
class = B
class.find()
local maybe = nil
maybe = require("t")
maybe.eq()
local gone = require("not.here")
if x then gone = require("t") end
gone.eq()
require("fallback").clear()
"#,
        ),
        (
            "fallback.lua",
            r#"local has, clear = pcall(require, "table.clear")
if not has then clear = function() end end
return { clear = clear }
"#,
        ),
    ];
    assert_eq!(
        lua_callees(&files, "main.lua"),
        [
            heuristic("t.lua::M.eq:2"),
            heuristic("u.lua::M.eq:2"),
            heuristic("main.lua::B.find:7"),
            heuristic("main.lua::B.find:7"),
            exact("t.lua::M.eq:2"),
            heuristic("t.lua::M.eq:2"),
            heuristic("fallback.lua::clear:2"),
        ]
    );
}

/// Checks what each `main.lua` calls, next to a module `t` with a function `f`.
fn assert_lua_calls(cases: &[(&str, &[(String, Confidence)])]) {
    let module = "local M = {}\nfunction M.f() end\nreturn M\n";
    for (source, expected) in cases {
        let callees = lua_callees(&[("t.lua", module), ("main.lua", source)], "main.lua");
        assert_eq!(callees, *expected, "{source}");
    }
}

#[test]
fn lua_saved_functions_that_the_file_also_sets_are_guesses() {
    let original = || heuristic("t.lua::M.f:2");
    assert_lua_calls(&[
        // The override calls the original.
        (
            "local t = require('t')\nlocal f = t.f\nt.f = function() f() end\n",
            &[heuristic("main.lua::t.f:3"), original()],
        ),
        (
            "local t = require('t')\nlocal M = {}\nM.keep = t.f\nt.f = function() M.keep() end\n",
            &[heuristic("main.lua::t.f:4"), original()],
        ),
        // Saved by a function that runs before the override further down.
        (
            "local t = require('t')\nlocal f\nlocal function init() f = t.f end\nt.f = function() f() end\n",
            &[heuristic("main.lua::t.f:4"), original()],
        ),
        // Read again after the override.
        (
            "local t = require('t')\nlocal f = t.f\nt.f = function() end\nf = t.f\nf()\n",
            &[heuristic("main.lua::t.f:3"), original()],
        ),
        // Overridden on a condition, or by a function that may not have run.
        (
            "local t = require('t')\nif X then t.f = function() end end\nlocal f = t.f\nf()\n",
            &[heuristic("main.lua::t.f:2"), original()],
        ),
        (
            "local t = require('t')\nfunction X() t.f = function() end end\nlocal f = t.f\nf()\n",
            &[heuristic("main.lua::X.t.f:2"), original()],
        ),
        // The original is not in the project.
        (
            "local f = vim.f\nvim.f = function() f() end\n",
            &[external("f")],
        ),
        (
            "local M = {}\nM.f = vim.f\nvim.f = function() M.f() end\n",
            &[heuristic("main.lua::vim.f:3")],
        ),
        (
            "local M = {}\nM.sub = X.sub()\nlocal sub = M.sub\nM.sub = { f = function() sub.f() end }\n",
            &[external(".sub"), heuristic("main.lua::M.sub.f:4")],
        ),
        (
            "local t = require('t')\nt.f = X(t.f)\nlocal f = t.f\nf()\n",
            &[external("X"), original()],
        ),
        // The original is inherited.
        (
            "local M = {}\nsetmetatable(M, { __index = X })\nlocal f = M.f\nfunction M.f() f() end\n",
            &[external("setmetatable"), heuristic("main.lua::M.f:4")],
        ),
        // Set twice to the same function.
        (
            "local t = require('t')\nlocal f = t.f\nf = t.f\nf()\n",
            &[exact("t.lua::M.f:2")],
        ),
        // Nothing but this file sets `M.f`.
        (
            "local M = {}\nlocal alias = M\nfunction M.f() end\nlocal f = M.f\nf()\nalias.f()\n",
            &[exact("main.lua::M.f:3"), exact("main.lua::M.f:3")],
        ),
    ]);
}

#[test]
fn lua_calls_of_what_the_file_sets_and_binds_are_guesses() {
    let original = || heuristic("t.lua::M.f:2");
    assert_lua_calls(&[
        (
            "local t = require('t')\nif X then t.f = function() end end\nt.f()\n",
            &[heuristic("main.lua::t.f:2"), original()],
        ),
        (
            "local function f() end\nf = require('t').f\nf()\n",
            &[heuristic("main.lua::f:1"), original()],
        ),
        (
            "local t = require('t')\nt.f = X(t.f)\nt.f()\n",
            &[external("X"), original()],
        ),
        (
            "local t = require('t')\nt.f = vim.f\nt.f()\n",
            &[original()],
        ),
        (
            "local gone = require('gone')\ngone.f = function() end\ngone.f()\n",
            &[exact("main.lua::gone.f:2")],
        ),
        (
            "local gone = require('gone')\nfunction gone.f() end\ngone.f = vim.f\ngone.f()\n",
            &[heuristic("main.lua::gone.f:2")],
        ),
    ]);
}

#[test]
fn lua_functions_added_to_a_required_module_are_exact() {
    let files = [
        ("t.lua", "local M = {}\nfunction M.f() end\nreturn M\n"),
        (
            "more.lua",
            "local t = require('t')\nlocal function g() end\nt.g = g\nreturn t\n",
        ),
        (
            "main.lua",
            "local more = require('more')\nmore.g()\nmore.f()\n",
        ),
    ];
    assert_eq!(
        lua_callees(&files, "main.lua"),
        [exact("more.lua::g:2"), exact("t.lua::M.f:2")]
    );
}

#[test]
fn lua_functions_that_may_be_replaced_later_are_guesses() {
    let files = [
        ("t.lua", "local M = {}\nfor k, v in pairs(X) do M[k] = v end\nreturn M\n"),
        (
            "main.lua",
            "local t = require('t')\nlocal old = t.f\nlocal function new() old() end\nt.f()\nt.f = new\nreturn t\n",
        ),
        ("other.lua", "require('main').f()\n"),
    ];
    let guess = || heuristic("main.lua::new:3");
    assert_eq!(lua_callees(&files, "main.lua"), [guess(), guess()]);
    assert_eq!(lua_callees(&files, "other.lua"), [exact("main.lua::new:3")]);
}

#[test]
fn lua_functions_a_module_wraps_are_guesses() {
    let files = [
        (
            "t.lua",
            "local M = {}\nfunction M.f() end\nfunction M.g() end\nreturn M\n",
        ),
        ("w.lua", "local M = require('t')\nM.f = X(M.f)\nreturn M\n"),
        (
            "main.lua",
            "local w = require('w')\nw.f()\nlocal f = w.f\nf()\nw.g()\n",
        ),
    ];
    let original = || heuristic("t.lua::M.f:2");
    assert_eq!(
        lua_callees(&files, "main.lua"),
        [original(), original(), exact("t.lua::M.g:3")]
    );
}

#[test]
fn lua_functions_added_to_a_missing_module_are_exact_in_other_files() {
    let files = [
        (
            "helpers.lua",
            "local M = require('gone')\nfunction M.edit() end\nfunction M.wrapped() end\nM.wrapped = X(M.wrapped)\nreturn M\n",
        ),
        ("main.lua", "local h = require('helpers')\nh.edit()\nh.wrapped()\n"),
    ];
    assert_eq!(
        lua_callees(&files, "main.lua"),
        [
            exact("helpers.lua::M.edit:2"),
            heuristic("helpers.lua::M.wrapped:3"),
        ]
    );
}

#[test]
fn lua_functions_added_to_a_table_of_unknown_origin_are_exact_in_other_files() {
    let files = [
        (
            "c.lua",
            "local M = {}\nM.sub = M.sub or {}\nfunction M.sub.f() end\nreturn M\n",
        ),
        ("main.lua", "local c = require('c')\nc.sub.f()\n"),
    ];
    assert_eq!(lua_callees(&files, "main.lua"), [exact("c.lua::M.sub.f:3")]);
}

#[test]
fn lua_guesses_list_every_definition_up_to_the_limit() {
    let module = format!(
        "local M = {{}}\n{}return M\n",
        "function M.f() end\n".repeat(8)
    );
    let files = [
        ("t.lua", module.as_str()),
        ("main.lua", "local f = require('t').f\nf()\n"),
    ];
    let expected: Vec<_> = (2..10)
        .map(|line| heuristic(&format!("t.lua::M.f:{line}")))
        .collect();
    assert_eq!(lua_callees(&files, "main.lua"), expected);
}

#[test]
fn lua_module_functions_with_several_returns_are_guesses() {
    let module = |early: &str| {
        format!("return function()\n  if X then return {early} end\n  local M = {{}}\n  function M.f() end\n  return M\nend\n")
    };
    for (early, expected) in [
        ("nil", exact("n.lua::M.f:4")),
        ("{ f = X }", heuristic("n.lua::M.f:4")),
        ("X", heuristic("n.lua::M.f:4")),
    ] {
        let files = [
            ("n.lua", module(early)),
            ("main.lua", "local n = require('n')()\nn.f()\n".into()),
        ];
        let files = files
            .each_ref()
            .map(|(path, source)| (*path, source.as_str()));
        assert_eq!(lua_callees(&files, "main.lua"), [expected], "{early}");
    }
}

#[test]
fn lua_names_match_only_what_the_calling_file_can_reach() {
    let files = [
        (
            "defs.lua",
            r#"local function hidden() end
local assigned = function() end
local forward
function forward() end
function shared() end
local M = {}
function M.go() end
Global = {}
function Global.run() end
"#,
        ),
        ("more.lua", "Other = {}\nfunction Other.run() end\n"),
        (
            "main.lua",
            r#"hidden()
assigned()
forward()
shared()
Global.run()
local M = {}
M.run()
"#,
        ),
    ];
    assert_eq!(
        lua_callees(&files, "main.lua"),
        [
            external("hidden"),
            external("assigned"),
            external("forward"),
            heuristic("defs.lua::shared:5"),
            heuristic("defs.lua::Global.run:9"),
            // Not `defs.lua`'s `M`, so only the method name is left to go by.
            heuristic("defs.lua::Global.run:9"),
            heuristic("more.lua::Other.run:2"),
        ]
    );
}

#[test]
fn lua_common_method_names_match_a_table_called_like_the_receiver() {
    let common: String = (0..9)
        .map(|i| format!("function T{i}.stop() end\n"))
        .collect();
    let files = [
        ("common.lua", common.as_str()),
        ("win.lua", "local M = { win = {} }\nfunction M.win.stop() end\nreturn M\n"),
        (
            "spinner.lua",
            "return function(spinner)\n  spinner.stop = function() end\nend\n",
        ),
        (
            "main.lua",
            "local spinner, timer = ...\nspinner:stop()\ntimer:stop()\nlocal M = {}\nM.win:stop()\n",
        ),
    ];
    assert_eq!(
        lua_callees(&files, "main.lua"),
        [
            heuristic("spinner.lua::spinner.stop:2"),
            external(".stop"),
            // This file's `M` is not the one in `win.lua`.
            external(".stop"),
        ]
    );
}

#[test]
fn lua_method_guesses_skip_string_methods_and_prefer_functions_taking_self() {
    let files = [
        (
            "defs.lua",
            r#"local M = {}
function M.format(opts) end
function M:gsub() end
function M.expect(text) end
local Screen = {}
function Screen:expect() end
function Screen.resize(self) end
local function patch(screen)
  function screen.expect(self) end
end
function M.find() end
return M
"#,
        ),
        (
            "main.lua",
            r#"local s, screen = ...
("%s"):format(s)
s:gsub("a", "b")
screen:expect()
screen:resize()
s.find()
function screen:own() self:gsub() end
"#,
        ),
    ];
    assert_eq!(
        lua_callees(&files, "main.lua"),
        [
            external(".format"),
            external(".gsub"),
            heuristic("defs.lua::Screen.expect:6"),
            heuristic("defs.lua::Screen.resize:7"),
            heuristic("defs.lua::M.find:11"),
            // `self` is an object, so this may be inherited.
            heuristic("defs.lua::M.gsub:3"),
        ]
    );
}

#[test]
fn lua_calls_through_fields_lead_to_the_functions_stored_in_them() {
    let files = [
        (
            "main.lua",
            r#"local cmds = require("cmds")
local function echo() end
local function run() end
local function unrelated() end
local commands = {
  { name = "echo", run = echo }, -- the first
  { name = "exit", run = cmds.exit },
}
local M = { other = unrelated }
M.run = run
function M.main(line)
  for _, command in ipairs(commands) do
    command.run(line)
    command:run()
    local go = command and command.run or echo
    go(line)
  end
  commands[1].run()
  M.run()
  vim.fn.run()
  line:other()
  line:format()
end
function M.set(command)
  command.stop = run
  command.format = echo
  command.stop()
  command.start()
end
return M
"#,
        ),
        (
            "cmds.lua",
            "local M = {}\nfunction M.exit() end\nreturn M\n",
        ),
    ];
    let stored = [
        heuristic("cmds.lua::M.exit:2"),
        heuristic("main.lua::echo:2"),
    ];
    let mut expected = vec![external("ipairs")];
    expected.extend(stored.iter().cycle().take(8).cloned());
    expected.extend([
        // What a module exports is not a field of anything else.
        exact("main.lua::run:3"),
        external("vim.fn.run"),
        external(".other"),
        // Mostly a string.
        external(".format"),
        heuristic("main.lua::run:3"),
        external(".start"),
    ]);
    assert_eq!(lua_callees(&files, "main.lua"), expected);
}

#[test]
fn lua_calls_through_tables_lead_to_the_functions_stored_in_them() {
    let source = r#"local function exit() end
local function echo() end
local function run() end
local commands = { exit = exit, ["echo"] = echo }
local late = {}
late.stop = function() end
function late.start() end
return function(name)
  commands[name](1)
  local f = commands[name]
  if f then f(1) end
  for _, --[[ each ]] g in pairs(commands) do g() end
  late[name]()
  local set = {}
  set[name] = run
  set[name]()
  do
    local run = commands[name]
    run()
  end
  run()
  local cb = name.cb
  cb = function() end
  cb()
  g()
  vim.fn[name]()
  commands["echo"]()
  local echo = name.echo or echo
  echo()
end
"#;
    let commands = [heuristic("main.lua::echo:2"), heuristic("main.lua::exit:1")];
    let mut expected = [commands.clone(), commands.clone()].concat();
    expected.push(external("pairs"));
    expected.extend(commands.clone());
    expected.extend([
        heuristic("main.lua::late.start:7"),
        heuristic("main.lua::late.stop:6"),
        heuristic("main.lua::run:3"),
    ]);
    expected.extend(commands);
    expected.extend([
        // `run` and `g` only mean the element inside their blocks.
        exact("main.lua::run:3"),
        exact("main.lua::cb:23"),
        external("g"),
        // A constant key names one of them, and a variable may default to what it hides.
        exact("main.lua::echo:2"),
        exact("main.lua::echo:2"),
    ]);
    assert_eq!(lua_callees(&[("main.lua", source)], "main.lua"), expected);
}

#[test]
fn lua_stored_functions_keep_to_the_names_and_values_that_hold_them() {
    let main = r#"local function echo() end
local fn = { echo = echo }
local key = "x"
return function(obj, name)
  local map = { [key] = echo, ["quoted"] = echo }
  obj.key()
  obj.quoted()
  local cb = name.quoted
  cb = require("t").f
  cb()
  local ok, m = false, name.quoted
  ok, m = pcall(require, "t")
  m.f()
  local g = name.quoted
  obj, name[g()] = (function() local function g() end g() end)(), 1
  g()
  local cmd = fn[name]
  cmd.meta = {}
  cmd()
  obj, name[cmd()] = cmd(), 1
  for _, f in pairs(vim.fn) do f() end
  local t = require("t")
  t.f = wrap(t.f)
  local command = { run = t.f }
  t.f()
end
"#;
    let files = [
        ("main.lua", main),
        ("t.lua", "local M = {}\nfunction M.f() end\nreturn M\n"),
    ];
    let echo = heuristic("main.lua::echo:1");
    assert_eq!(
        lua_callees(&files, "main.lua"),
        [
            external(".key"),
            echo.clone(),
            heuristic("t.lua::M.f:2"),
            heuristic("t.lua::M.f:2"),
            echo.clone(),
            exact("main.lua::g:15"),
            echo.clone(),
            echo.clone(),
            echo.clone(),
            echo,
            external("pairs"),
            external("f"),
            external("wrap"),
            heuristic("t.lua::M.f:2"),
        ]
    );
}

#[test]
fn lua_stored_functions_do_not_stand_in_for_too_many_methods() {
    let mut classes = String::new();
    for i in 0..9 {
        classes += &format!("local C{i} = {{}}\nfunction C{i}:new() end\n");
    }
    let main = r#"local function make() end
return function(x)
  x.factory = { new = make, build = make }
  x:new()
  x:build()
end
"#;
    let files = [("classes.lua", classes.as_str()), ("main.lua", main)];
    assert_eq!(
        lua_callees(&files, "main.lua"),
        [external(".new"), heuristic("main.lua::make:1")]
    );
}

#[test]
fn c_calls_through_fields_and_tables_lead_to_the_functions_stored_in_them() {
    let dir = TempDir::new().expect("temp dir");
    let write = |name: &str, text: &str| fs::write(dir.path().join(name), text).expect("write");
    write(
        "command.h",
        "struct command { const char *name; /* what it does */ void (*run)(int), (*help)(int); };\n",
    );
    write(
        "main.c",
        r#"#include "command.h"
typedef void (*Handler)(int);
enum { LIMIT = 2 };
int count = 1;
static void cmd_exit(int x) {}
static void cmd_echo(int x) {}
static void cmd_type(int x) {}
static void on_a(int x) {}
static void on_b(int x) {}
static void help(int x) {}
static void run(int x) {}
static void size(int x) {}
static const struct command commands[] = {
    // first
    {"exit", /* why */ cmd_exit, help},
    {"echo", (Handler)cmd_echo},
    [LIMIT] = {.name = "type", .run = cmd_type},
};
static struct { int limit; Handler on; } hooks[] = {{count, on_a}, {LIMIT, on_b}};
void (*handlers[])(int) = {on_a, count};

int main(int argc, char **argv) {
    const struct command *c = &commands[argc];
    c->run(1);
    (*c->run)(2);
    c->help(3);
    handlers[argc](4);
    (*handlers[argc])(5);
    hooks[0].on(6);
    if (argc) {
        void (*run)(int) = handlers[0];
        run(7);
        (*run)(8);
    }
    run(9);
    (*argv)(10);
}

void init(struct command *c, int size) {
    Handler g;
    c->on_exit = on_b;
    c->size = size;
    g = c->on_exit;
    g(1);
    c->size(2);
}
"#,
    );
    let graph = scan_no_cache(&dir);
    let to = |name, confidence| (find_node(&graph, "main.c", name).id.as_str(), confidence);
    let guess = |name| to(name, Confidence::Heuristic);
    let run = [guess("cmd_echo"), guess("cmd_exit"), guess("cmd_type")];
    let mut expected = run.repeat(2);
    expected.extend([guess("help"), guess("on_a"), guess("on_a")]);
    expected.extend([guess("on_a"), guess("on_b"), guess("on_a"), guess("on_a")]);
    // Outside the `if`, `run` is the function again.
    expected.push(to("run", Confidence::Exact));
    let edges = |name| edges_from(&graph, &find_node(&graph, "main.c", name).id);
    assert_eq!(edges("main"), expected);
    // The parameter `size` is not the function.
    assert_eq!(
        edges("init"),
        [guess("on_b"), ("ext::.size", Confidence::External)]
    );
}

#[test]
fn cpp_calls_through_containers_lead_to_the_functions_stored_in_them() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("main.cpp"),
        r#"#include <map>
#include <vector>
using Handler = void (*)(int);
struct Command { std::string name; Handler run; };
struct Shell {
    int count;
    int size() { return count; }
    static void help(int) {}
    void set(int size) { box.size = size; }
};
void a(int) {}
void b(int) {}
void c(int) {}
void run(int) {}
std::vector<Command> commands = {{"a", a}, {"b", b}};
std::map<std::string, void (*)(int)> table{{"c", /* why */ &c}, {"help", Shell::help}};
Command single{"c", c};
void f(int) {}
Command *made() { return new Command{"f", f}; }
namespace app {
void d(int) {}
namespace detail { void e(int) {} }
Handler handlers[] = {d, detail::e, a};
void in_namespace(int i) { handlers[i](1); }
}
struct Clock { void second() {} };
std::vector<Clock> clocks;
void tick() { for (auto& clock : clocks) clock.second(); }
auto value = (table["c"])(0);

void in_loops() {
    for (const auto& command : commands) command.run(1);
    for (const auto& [name, run] : table) run(2);
    run(3);
}

void looked_up() {
    if (auto it = table.find("c"); it != table.end()) it->second(1);
    if (auto run = table.at("c")) run(2);
    table["b"](3);
    run(4);
}
"#,
    )
    .expect("write");
    let graph = scan_no_cache(&dir);
    let to = |name, confidence| (find_node(&graph, "main.cpp", name).id.as_str(), confidence);
    let guess = |name| to(name, Confidence::Heuristic);
    let project = |name| {
        let mut edges = edges_from(&graph, &find_node(&graph, "main.cpp", name).id);
        edges.retain(|&(_, confidence)| confidence != Confidence::External);
        edges
    };
    let table = [guess("Shell::help"), guess("c")];
    let run = to("run", Confidence::Exact);
    let in_commands = [guess("a"), guess("b"), guess("c"), guess("f")];
    assert_eq!(
        project("in_loops"),
        [&in_commands[..], &table, &[run]].concat()
    );
    let mut looked_up = table.repeat(3);
    // By its name alone, `it->second()` may be this method too.
    looked_up.insert(2, guess("Clock::second"));
    looked_up.push(run);
    assert_eq!(project("looked_up"), looked_up);
    let handlers = [guess("a"), guess("app::d"), guess("app::detail::e")];
    assert_eq!(project("app::in_namespace"), handlers);
    assert_eq!(project("tick"), [guess("Clock::second")]);
    assert!(graph.nodes.iter().all(|node| node.name != "<module>"));
}

#[test]
fn c_stored_functions_keep_to_their_scope_and_position() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("main.c"),
        r#"typedef void (*Handler)(int);
typedef struct device Device;
struct device {
    enum { ON, OFF };
    union { int id; void *ptr; };
    unsigned : 4;
    void (__stdcall *open)(int);
    Handler close;
};
static void on_open(int x) {}
static void on_close(int x) {}
static void flush(int x) {}
static Device device = {{1}, on_open, on_close};

void scoped(Device *d) {
    while (1) {
        void (*flush /* it */)(int);
        flush = d->open;
        flush(1);
    }
    flush(2);
    (flush /* 2 * 3 */)(3);
}

void pointer(Device *d) {
    Handler flush = d->unknown;
    (*flush)(1);
    flush = d->close;
    ((*flush))(2);
}

void cast(void *flush) { (*(Handler *)flush)(1); }
"#,
    )
    .expect("write");
    let graph = scan_no_cache(&dir);
    let to = |name, confidence| (find_node(&graph, "main.c", name).id.as_str(), confidence);
    let edges = |name| edges_from(&graph, &find_node(&graph, "main.c", name).id);
    let flush = to("flush", Confidence::Exact);
    let on_open = to("on_open", Confidence::Heuristic);
    assert_eq!(edges("scoped"), [on_open, flush, flush]);
    // Nothing is known to be in the first, but it is not the function `flush`.
    assert_eq!(edges("pointer"), [to("on_close", Confidence::Heuristic)]);
    assert_eq!(edges("cast"), []);
}

#[test]
fn c_tables_hold_functions_that_a_header_only_declares() {
    let dir = TempDir::new().expect("temp dir");
    let write = |name: &str, text: &str| fs::write(dir.path().join(name), text).expect("write");
    let header = "typedef struct { const char *name; void (*run)(int); } command;\n";
    let declared = "void cmd_exit(int x);\nvoid cmd_echo(int x);\nextern int limit;\n";
    write("builtins.h", &format!("{header}{declared}"));
    write("exit.c", "void cmd_exit(int x) {}\nvoid twice(int x) {}\n");
    write("echo.c", "void cmd_echo(int x) {}\nvoid twice(int x) {}\n");
    write("other.c", "static void hidden(int x) {}\n");
    write("inline.h", "inline void in_header(int x) {}\n");
    write(
        "main.c",
        r#"#include "builtins.h"
static command builtins[] = {
    {"exit", cmd_exit}, {"echo", cmd_echo}, {"a", twice}, {"b", hidden}, {"c", in_header},
};
int main(void) { builtins[0].run(1); }
"#,
    );
    let graph = scan_no_cache(&dir);
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    assert_eq!(
        edges_from(&graph, id("main.c", "main")),
        [
            (id("echo.c", "cmd_echo"), Confidence::Heuristic),
            (id("exit.c", "cmd_exit"), Confidence::Heuristic),
        ]
    );
}
