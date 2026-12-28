use std::fs;
use tempfile::TempDir;
use viz::schema::{Confidence, Graph, Node, SymbolKind};
use viz::{scan_project, ScanOptions};

/// Writes `(path, source)` files into a temp project and scans it.
fn scan(files: &[(&str, &str)]) -> (TempDir, Graph) {
    let dir = TempDir::new().expect("temp dir");
    for (path, source) in files {
        let path = dir.path().join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create dir");
        fs::write(path, source).expect("write file");
    }
    let options = ScanOptions {
        use_cache: false,
        cache_dir: None,
    };
    let graph = scan_project(dir.path(), &options).expect("scan succeeds");
    (dir, graph)
}

fn find_node<'a>(graph: &'a Graph, file: &str, qualified_name: &str) -> &'a Node {
    graph
        .nodes
        .iter()
        .find(|n| n.file.as_deref() == Some(file) && n.qualified_name == qualified_name)
        .unwrap_or_else(|| {
            let available: Vec<&str> = (graph.nodes.iter())
                .filter(|n| n.file.as_deref() == Some(file))
                .map(|n| n.qualified_name.as_str())
                .collect();
            panic!("node {file}::{qualified_name} not found; available: {available:?}");
        })
}

/// `(callee id, confidence)` of every edge leaving `caller`, in graph order.
fn edges_from<'a>(graph: &'a Graph, caller: &Node) -> Vec<(&'a str, Confidence)> {
    let edges = graph.edges.iter().filter(|e| e.caller_id == caller.id);
    edges
        .map(|e| (e.callee_id.as_str(), e.confidence))
        .collect()
}

#[test]
fn defines_procedures_groups_foreign_and_conditional_declarations() {
    let (_dir, graph) = scan(&[(
        "main.odin",
        r#"package main

import "core:fmt"

@(private)
helper :: proc(x: int) -> int { return x }

@(private="file")
file_only :: proc() {}

add :: proc{add_int, add_float}
add_int :: proc(a, b: int) -> int { return a + b }
add_float :: proc(a, b: f32) -> f32 { return a + b }

multi :: proc(
	a: int,
	b := Config{},
) -> (r: int, ok: bool) where size_of(int) == 8 {
	return
}

foreign import libc "system:c"

@(default_calling_convention="c")
foreign libc {
	puts :: proc(s: cstring) -> i32 ---
}

when ODIN_OS == .Windows {
	win_only :: proc() {}
} else {
	posix_only :: proc() {}
}

Handler :: struct { cb: proc(x: int), n: int }
Callback :: #type proc "c" (x: int)

with_locals :: proc() {
	local := proc() {}
	nested :: proc() { deeper :: proc() {} }
	fmt.println(local, nested)
}

global := proc() {}

main :: proc() {}
"#,
    )]);
    let node = |name| find_node(&graph, "main.odin", name);

    assert_eq!(node("helper").signature, "helper :: proc(x: int) -> int");
    assert_eq!(
        node("helper").line,
        6,
        "the name's line, not the attribute's"
    );
    assert!(!node("helper").external);
    assert_eq!(node("add").signature, "add :: proc{add_int, add_float}");
    assert_eq!(node("add").kind, SymbolKind::Function);
    assert_eq!(
        node("multi").signature,
        "multi :: proc( a: int, b := Config{}, ) -> (r: int, ok: bool) where size_of(int) == 8"
    );
    assert_eq!(node("multi").line, 15);
    assert_eq!(node("multi").end_line, 20);
    assert_eq!(node("puts").signature, "puts :: proc(s: cstring) -> i32");
    assert_eq!(node("win_only").line, 30);
    assert_eq!(node("posix_only").line, 32);
    assert_eq!(node("with_locals.local").signature, "local := proc()");
    assert_eq!(node("with_locals.nested.deeper").name, "deeper");
    assert_eq!(node("global").signature, "global := proc()");
    // Struct fields and procedure types hold procedures but declare none.
    let names: Vec<&str> = (graph.nodes.iter())
        .map(|n| n.qualified_name.as_str())
        .collect();
    assert!(!names
        .iter()
        .any(|n| matches!(*n, "cb" | "Callback" | "Handler")));
    assert!(names.contains(&"file_only"));
}

#[test]
fn only_main_in_package_main_is_the_main_entry_point() {
    let (_dir, graph) = scan(&[
        ("z_app/main.odin", "package main\n\nmain :: proc() {}\n"),
        ("a_lib/lib.odin", "package lib\n\nmain :: proc() {}\n"),
    ]);
    let app = find_node(&graph, "z_app/main.odin", "main");
    let lib = find_node(&graph, "a_lib/lib.odin", "main");
    // `lib`'s `main` is merely uncalled, so it sorts by path, after the real one.
    assert_eq!(graph.entry_points.first(), Some(&app.id));
    assert!(graph.entry_points.contains(&lib.id));
}

#[test]
fn same_file_calls_nested_procs_groups_and_initializers() {
    let (_dir, graph) = scan(&[(
        "main.odin",
        r#"package main

counter := make_counter()

make_counter :: proc() -> int { return 0 }

add :: proc{add_int, add_float}
add_int :: proc(a, b: int) -> int { return a + b }
add_float :: proc(a, b: f32) -> f32 { return a + b }

main :: proc() {
	n := add(1, 2)
	f := proc(x: int) { inner(x) }
	inner :: proc(x: int) {}
	f(u32(n))
	#force_inline make_counter()
	handler.cb(1)
	obj->method(2)
	a.b(1).c(2)
	run_later(proc() { make_counter() })
}
"#,
    )]);
    let node = |name| find_node(&graph, "main.odin", name);
    let id = |name| node(name).id.as_str();
    let module = graph
        .nodes
        .iter()
        .find(|n| n.name == "<module>")
        .expect("module node");

    // Package-level initializers get a synthetic caller that is never the main entry.
    assert_eq!(
        edges_from(&graph, module),
        [(id("make_counter"), Confidence::Exact)]
    );
    assert_eq!(graph.entry_points, [id("main"), module.id.as_str()]);

    // A group reaches its members; callers reach the group.
    assert_eq!(
        edges_from(&graph, node("add")),
        [
            (id("add_int"), Confidence::Exact),
            (id("add_float"), Confidence::Exact)
        ]
    );
    let main_edges = edges_from(&graph, node("main"));
    assert!(main_edges.contains(&(id("add"), Confidence::Exact)));
    assert!(main_edges.contains(&(id("main.f"), Confidence::Exact)));
    assert!(!main_edges.contains(&(id("main.inner"), Confidence::Exact)));
    assert_eq!(
        edges_from(&graph, node("main.f")),
        [(id("main.inner"), Confidence::Exact)]
    );
    // `#force_inline` is not the callee, `u32(n)` is a conversion, and the literal's call
    // belongs to `main`.
    assert_eq!(
        main_edges
            .iter()
            .filter(|e| e.0 == id("make_counter"))
            .count(),
        2
    );
    assert!(!main_edges
        .iter()
        .any(|e| e.0.contains("u32") || e.0.contains("force_inline")));
    // Fields holding procedures and calls on call results never become project edges.
    let externals: Vec<&str> = main_edges
        .iter()
        .map(|e| e.0)
        .filter(|e| e.starts_with("ext::"))
        .collect();
    assert_eq!(
        externals,
        [
            "ext::.cb",
            "ext::.method",
            "ext::.b",
            "ext::.c",
            "ext::run_later"
        ]
    );
}

#[test]
fn unqualified_calls_resolve_in_the_file_then_the_whole_package() {
    let (_dir, graph) = scan(&[
        (
            "app/main.odin",
            "package main\n\nmain :: proc() {\n\tshared()\n\tonly_here()\n\tplatform()\n\tlen(x)\n}\nonly_here :: proc() {}\n",
        ),
        ("app/util.odin", "package main\n\nshared :: proc() { only_here() }\n"),
        ("app/os_windows.odin", "package main\n\nplatform :: proc() {}\n"),
        ("app/os_linux.odin", "package main\n\nplatform :: proc() {}\n"),
        // Another package in another directory is not in scope without an import.
        ("other/lib.odin", "package other\n\nshared :: proc() {}\nonly_here :: proc() {}\n"),
    ]);
    let main = find_node(&graph, "app/main.odin", "main");
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    assert_eq!(
        edges_from(&graph, main),
        [
            (id("app/util.odin", "shared"), Confidence::Exact),
            (id("app/main.odin", "only_here"), Confidence::Exact),
            // Two files define `platform`: either may be built, so both are guesses.
            (id("app/os_linux.odin", "platform"), Confidence::Heuristic),
            (id("app/os_windows.odin", "platform"), Confidence::Heuristic),
            ("ext::len", Confidence::External),
        ]
    );
    // The sibling file's call stays in the same package, not in `other`.
    let shared = find_node(&graph, "app/util.odin", "shared");
    assert_eq!(
        edges_from(&graph, shared),
        [(id("app/main.odin", "only_here"), Confidence::Exact)]
    );
}

#[test]
fn imported_packages_resolve_with_and_without_alias() {
    let (_dir, graph) = scan(&[
        (
            "app/main.odin",
            r#"package main

import "../util"
import u "../util/deep"
import "core:fmt"

main :: proc() {
	util.exported()
	util.hidden()
	util.missing()
	u.deeper()
	util.exported(1).chained()
	fmt.println("x")
}
"#,
        ),
        (
            "util/util.odin",
            "package util\n\nexported :: proc() {}\n\n@(private)\nhidden :: proc() {}\n",
        ),
        (
            "util/deep/deep.odin",
            "package deep\n\ndeeper :: proc() {}\n",
        ),
    ]);
    let main = find_node(&graph, "app/main.odin", "main");
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    assert_eq!(
        edges_from(&graph, main),
        [
            (id("util/util.odin", "exported"), Confidence::Exact),
            // Private and unknown members are not part of the package's interface.
            ("ext::.hidden", Confidence::External),
            ("ext::.missing", Confidence::External),
            (id("util/deep/deep.odin", "deeper"), Confidence::Exact),
            (id("util/util.odin", "exported"), Confidence::Exact),
            ("ext::.chained", Confidence::External),
            ("ext::fmt.println", Confidence::External),
        ]
    );
}

#[test]
fn collections_resolve_inside_an_installation_tree_and_are_external_outside() {
    let (_dir, graph) = scan(&[
        (
            "core/io/io.odin",
            "package io\n\nwrite :: proc() {}\n",
        ),
        (
            "core/fmt/fmt.odin",
            "package fmt\n\nimport \"core:io\"\nimport \"base:runtime\"\n\nprintln :: proc() {\n\tio.write()\n\truntime.panic_handler()\n\tappend(&xs, 1)\n\tdelete(xs)\n\tlen(xs)\n}\n",
        ),
        (
            "base/runtime/core.odin",
            "package runtime\n\npanic_handler :: proc() {}\n\n@(builtin)\nappend :: proc{append_elem}\nappend_elem :: proc() {}\n",
        ),
        (
            "vendor/raylib/raylib.odin",
            "package raylib\n\nforeign import lib \"system:raylib\"\n\nforeign lib {\n\tInitWindow :: proc(w, h: i32, title: cstring) ---\n}\n",
        ),
        (
            "game/main.odin",
            "package main\n\nimport \"core:fmt\"\nimport rl \"vendor:raylib\"\nimport \"vendor:sdl2\"\nimport \"shared:missing\"\n\nmain :: proc() {\n\tfmt.println()\n\trl.InitWindow(1, 2, \"t\")\n\tsdl2.Init()\n\tmissing.run()\n}\n",
        ),
    ]);
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    let fmt = find_node(&graph, "core/fmt/fmt.odin", "println");
    assert_eq!(
        edges_from(&graph, fmt),
        [
            (id("core/io/io.odin", "write"), Confidence::Exact),
            (
                id("base/runtime/core.odin", "panic_handler"),
                Confidence::Exact
            ),
            // Procedures of `base:runtime` marked `@(builtin)` are in every package's scope.
            (id("base/runtime/core.odin", "append"), Confidence::Exact),
            ("ext::delete", Confidence::External),
            ("ext::len", Confidence::External),
        ]
    );
    let main = find_node(&graph, "game/main.odin", "main");
    assert_eq!(
        edges_from(&graph, main),
        [
            (id("core/fmt/fmt.odin", "println"), Confidence::Exact),
            (
                id("vendor/raylib/raylib.odin", "InitWindow"),
                Confidence::Exact
            ),
            ("ext::sdl2.Init", Confidence::External),
            ("ext::missing.run", Confidence::External),
        ]
    );
}

#[test]
fn same_directory_and_package_name_do_not_mix_languages() {
    let (_dir, graph) = scan(&[
        (
            "mixed/a.odin",
            "package main\n\nmain :: proc() { helper() }\n",
        ),
        ("mixed/b.go", "package main\n\nfunc helper() {}\n"),
    ]);
    let main = find_node(&graph, "mixed/a.odin", "main");
    assert_eq!(
        edges_from(&graph, main),
        [("ext::helper", Confidence::External)]
    );
}

#[test]
fn aliases_lead_to_the_procedures_they_name() {
    let (_dir, graph) = scan(&[
        (
            "mem/mem.odin",
            "package mem\n\nimport \"base:runtime\"\n\ncopy :: runtime.mem_copy\nfree :: release\nrelease :: proc() {}\nloop_a :: loop_b\nloop_b :: loop_a\nOffset :: uintptr\n",
        ),
        ("base/runtime/mem.odin", "package runtime\n\nmem_copy :: proc() {}\n"),
        (
            "app/main.odin",
            "package main\n\nimport \"../mem\"\n\nmain :: proc() {\n\tmem.copy()\n\tmem.free()\n\tmem.loop_a()\n\tmem.Offset(1)\n\tshort()\n\tget().len = 1\n}\n\nshort :: mem.copy\nget :: proc() -> ^T { return nil }\n",
        ),
    ]);
    let main = find_node(&graph, "app/main.odin", "main");
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    assert_eq!(
        edges_from(&graph, main),
        [
            (id("base/runtime/mem.odin", "mem_copy"), Confidence::Exact),
            (id("mem/mem.odin", "release"), Confidence::Exact),
            // An alias cycle leads nowhere, and `mem.Offset(1)` is a conversion, not a call.
            ("ext::.loop_a", Confidence::External),
            (id("base/runtime/mem.odin", "mem_copy"), Confidence::Exact),
            (id("app/main.odin", "get"), Confidence::Exact),
        ]
    );
}

#[test]
fn conversions_to_declared_types_are_not_calls() {
    let (_dir, graph) = scan(&[
        (
            "lib/types.odin",
            "package lib\n\nHandle :: distinct u32\nColor :: enum u8 { Red }\nPoint :: struct { x: int }\nWord :: u16\nAlias :: Handle\nBits :: bit_set[Color]\nbuild :: proc() {}\n",
        ),
        (
            "app/main.odin",
            "package main\n\nimport \"../lib\"\nimport lib2 \"../lib\"\n\nPair :: [2]int\nExt :: lib.Handle\n\nmain :: proc() {\n\tlib.Handle(1)\n\tlib2.Word(2)\n\tlib.Alias(3)\n\tlib.Bits({})\n\tPair(x)\n\tExt(4)\n\tOther(5)\n\tlib.Missing(6)\n\tlib.build()\n\tcall()\n}\ncall :: proc() {}\n",
        ),
        // A type of another package does not make the name a conversion here.
        ("other/o.odin", "package other\n\nOther :: struct{}\n"),
    ]);
    let main = find_node(&graph, "app/main.odin", "main");
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    assert_eq!(
        edges_from(&graph, main),
        [
            ("ext::Other", Confidence::External),
            ("ext::.Missing", Confidence::External),
            (id("lib/types.odin", "build"), Confidence::Exact),
            (id("app/main.odin", "call"), Confidence::Exact),
        ]
    );
}

#[test]
fn private_names_procedure_types_and_value_receivers_stay_out_of_packages() {
    let (_dir, graph) = scan(&[
        (
            "util/util.odin",
            "package util\n\nrun :: proc() {}\nCallback :: proc(x: int)\n\n@(private)\nhidden :: proc() {}\n@(private)\nalias_priv :: run\nalias_pub :: run\n",
        ),
        ("util/tagged.odin", "#+private\npackage util\n\nfile_private :: proc() {}\n\n@(private)\nforeign lib {\n\tfa :: proc() ---\n}\n"),
        // A tag only hides what follows it.
        ("util/late.odin", "package util\n\nearly :: proc() {}\n#+private\nlate :: proc() {}\n"),
        // An unclosed procedure at the end of a file still counts as one.
        ("util/open.odin", "package util\n\nunclosed :: proc() {\n\trun()\n"),
        (
            "app/main.odin",
            "package main\n\nimport \"../util\"\n@(extra_linker_flags=\"x\") foreign import lib \"../util\"\n\nmain :: proc() {\n\tutil.alias_priv()\n\tutil.alias_pub()\n\tutil.file_private()\n\tutil.Callback(p)\n\tlib.run()\n\tutil->run()\n\tutil.fa()\n\tutil.unclosed()\n\tutil.early()\n\tutil.late()\n\treg(proc() { main :: proc() {} })\n}\n",
        ),
    ]);
    let main = find_node(&graph, "app/main.odin", "main");
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    assert_eq!(
        edges_from(&graph, main),
        [
            ("ext::.alias_priv", Confidence::External),
            (id("util/util.odin", "run"), Confidence::Exact),
            ("ext::.file_private", Confidence::External),
            ("ext::.run", Confidence::External),
            ("ext::.run", Confidence::External),
            ("ext::.fa", Confidence::External),
            (id("util/open.odin", "unclosed"), Confidence::Exact),
            (id("util/late.odin", "early"), Confidence::Exact),
            ("ext::.late", Confidence::External),
            ("ext::reg", Confidence::External),
        ]
    );
    // `Callback` is a type, not a procedure: only the real `main` is an entry point.
    assert_eq!(
        graph.entry_points.first().map(String::as_str),
        Some(main.id.as_str())
    );
    assert!(graph.nodes.iter().all(|n| n.name != "Callback"));
}

#[test]
fn duplicate_and_cyclic_aliases_stay_cheap() {
    let dup = "x :: x\n".repeat(300);
    let source = format!("package a\n\n{dup}y :: z\nz :: y\nf :: proc() {{ x(); y() }}\n");
    let files: Vec<(String, String)> = (0..60)
        .map(|i| {
            (
                format!("a/f{i}.odin"),
                format!("package a\n\np{i} :: q\nq :: p{i}\nr :: proc() {{ q() }}\n"),
            )
        })
        .collect();
    let mut all: Vec<(&str, &str)> = files
        .iter()
        .map(|(p, s)| (p.as_str(), s.as_str()))
        .collect();
    all.push(("b/b.odin", &source));
    let (_dir, graph) = scan(&all);
    let f = find_node(&graph, "b/b.odin", "f");
    assert_eq!(
        edges_from(&graph, f),
        [
            ("ext::x", Confidence::External),
            ("ext::y", Confidence::External)
        ]
    );
}

#[test]
fn constant_aliases_of_values_and_compiler_stubs() {
    let (_dir, graph) = scan(&[
        (
            "base/builtin/builtin.odin",
            "package builtin\n\nraw_data :: proc(t: $T) -> rawptr\nlen :: proc(a: A) -> int ---\n",
        ),
        ("lib/l.odin", "package lib\n\nstart :: proc() {}\n"),
        (
            "app/main.odin",
            "package main\n\nimport \"../lib\"\n\nops :: default_ops\ndefault_ops :: Ops{run = impl}\nOps :: struct { run: proc() }\napi :: lib.table\nimpl :: proc() {}\nrun :: proc() {}\n\nmain :: proc() {\n\tops.run()\n\tapi.start()\n\traw_data(x)\n}\n",
        ),
    ]);
    let main = find_node(&graph, "app/main.odin", "main");
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    assert_eq!(
        edges_from(&graph, main),
        [
            // Calls through the value behind an alias are not calls of a package member.
            (id("app/main.odin", "impl"), Confidence::Heuristic),
            ("ext::.start", Confidence::External),
            // The compiler's procedures are declared without a body or `---`.
            (
                id("base/builtin/builtin.odin", "raw_data"),
                Confidence::Exact
            ),
        ]
    );
}

#[test]
fn alias_chains_are_followed_shortest_first_and_file_private_stays_in_its_file() {
    let (_dir, graph) = scan(&[
        (
            "a/main.odin",
            "package main\n\nwhen A { f :: t } else { f :: a1 }\na1 :: a2\na2 :: t\nt :: u\nu :: real\nreal :: proc() {}\nmain :: proc() { f(); len(x); shown() }\n",
        ),
        (
            "a/priv.odin",
            "package main\n\n@(private=\"file\")\nlen :: proc(x: int) -> int { return x }\n\n@(private=\"file\")\nshown :: proc() { len(1) }\n",
        ),
        ("a/tag.odin", "#+private file\npackage main\n\nhelper :: proc() {}\n"),
        ("a/pkg.odin", "#+private file\npackage main\n\n@(private=\"package\")\nshared :: proc() {}\n"),
        ("a/use.odin", "package main\n\nuse :: proc() { helper(); shared() }\n"),
    ]);
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    let main = find_node(&graph, "a/main.odin", "main");
    assert_eq!(
        edges_from(&graph, main),
        [
            (id("a/main.odin", "real"), Confidence::Exact),
            ("ext::len", Confidence::External),
            ("ext::shown", Confidence::External),
        ]
    );
    // Inside its own file the private procedure is still visible.
    let shown = find_node(&graph, "a/priv.odin", "shown");
    assert_eq!(
        edges_from(&graph, shown),
        [(id("a/priv.odin", "len"), Confidence::Exact)]
    );
    let user = find_node(&graph, "a/use.odin", "use");
    assert_eq!(
        edges_from(&graph, user),
        [
            ("ext::helper", Confidence::External),
            (id("a/pkg.odin", "shared"), Confidence::Exact)
        ]
    );
}

#[test]
fn file_private_names_stay_out_of_alias_walks_and_foreign_blocks() {
    let (_dir, graph) = scan(&[
        ("p/a.odin", "package p\n\n@(private=\"file\")\nopen :: proc() {}\n\n@(private=`file`)\nown :: proc() {}\nown_alias :: own\nuse_a :: proc() { open(); own_alias() }\n"),
        ("p/b.odin", "package p\n\nopen :: other\nother :: proc() {}\n\nforeign import env \"env\"\n@(private=\"file\")\nforeign env {\n\twrite :: proc(x: int) ---\n\tonly_b :: proc() ---\n}\n"),
        ("p/w.odin", "package p\n\nwrite :: proc(x: int) {}\n"),
        ("p/c.odin", "#+private file // only here\npackage p\n\ntagged :: proc() {}\nstart :: open\nuse_c :: proc() { start(); open(); write(1); only_b(); tagged() }\n"),
        ("p/d.odin", "package p\n\nuse_d :: proc() { tagged() }\n"),
    ]);
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    let user = find_node(&graph, "p/c.odin", "use_c");
    assert_eq!(
        edges_from(&graph, user),
        [
            (id("p/b.odin", "other"), Confidence::Exact),
            (id("p/b.odin", "other"), Confidence::Exact),
            (id("p/w.odin", "write"), Confidence::Exact),
            ("ext::only_b", Confidence::External),
            (id("p/c.odin", "tagged"), Confidence::Exact),
        ]
    );
    // An alias may name a private procedure of its own file.
    let use_a = find_node(&graph, "p/a.odin", "use_a");
    assert_eq!(
        edges_from(&graph, use_a),
        [
            (id("p/a.odin", "open"), Confidence::Exact),
            (id("p/a.odin", "own"), Confidence::Exact)
        ]
    );
    let use_d = find_node(&graph, "p/d.odin", "use_d");
    assert_eq!(
        edges_from(&graph, use_d),
        [("ext::tagged", Confidence::External)]
    );
}

#[test]
fn curried_package_calls_local_aliases_and_runtime_procedures_keep_their_scope() {
    let (_dir, graph) = scan(&[
        (
            "lib/lib.odin",
            "package lib\n\nmaker :: proc(n: int) -> proc(int) { return nil }\none :: proc() {}\n",
        ),
        (
            "base/runtime/core.odin",
            "package runtime\n\n@builtin\nabs :: proc() {}\n\n@(builtin, require_results)\nmin :: proc() {}\n\nprint_string :: proc(s: string) {}\n",
        ),
        (
            "app/main.odin",
            "package main\n\nimport \"../lib\"\n\nmaker :: proc() {}\nabs :: lib.one\n\n\
             curried :: proc() {\n\tlib.maker(1)(2)\n}\n\n\
             aliased :: proc() {\n\tabs()\n\tmin()\n}\n\n\
             visit :: proc(print_string: proc(s: string)) {\n\tprint_string(\"x\")\n}\n",
        ),
    ]);
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    let from = |name| edges_from(&graph, find_node(&graph, "app/main.odin", name));
    // `lib.maker(1)(2)`: the member of `lib` is the inner call, not this package's `maker`.
    assert_eq!(
        from("curried"),
        [(id("lib/lib.odin", "maker"), Confidence::Exact)]
    );
    // The package's own `abs` alias hides the builtin; `min` is a builtin of `base:runtime`.
    assert_eq!(
        from("aliased"),
        [
            (id("lib/lib.odin", "one"), Confidence::Exact),
            (id("base/runtime/core.odin", "min"), Confidence::Exact),
        ]
    );
    // `print_string` is exported by `base:runtime` but not `@(builtin)`, so it is not in scope.
    assert_eq!(from("visit"), [("ext::print_string", Confidence::External)]);
}

#[test]
fn calls_through_struct_fields_lead_to_the_procedures_stored_in_them() {
    let (_dir, graph) = scan(&[
        (
            "main.odin",
            r#"package main

import "cmds"

BUILTINS :: []Command{{"echo", echo}, {"exit", cmds.exit}, {name = "type", run = type}}
other := Other{"x", unrelated}

main :: proc() {
	command, found := find("echo")
	command.run()
	BUILTINS[0].run()
	(command.run)()
	run := command.run
	run()
}

find :: proc(name: string) -> (Command, bool) {
	return BUILTINS[0], true
}

echo :: proc() {}
type :: proc() {}
unrelated :: proc() {}
name :: proc() {}
"#,
        ),
        (
            "command.odin",
            "package main\n\nCommand :: struct {\n\tname: string,\n\trun: proc(),\n}\nOther :: struct { run, walk: proc() }\n",
        ),
        ("cmds/cmds.odin", "package cmds\n\nexit :: proc() {}\n"),
    ]);
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    let run = [
        (id("cmds/cmds.odin", "exit"), Confidence::Heuristic),
        (id("main.odin", "echo"), Confidence::Heuristic),
        (id("main.odin", "type"), Confidence::Heuristic),
    ];
    let mut expected = vec![(id("main.odin", "find"), Confidence::Exact)];
    expected.extend(run.repeat(4));
    assert_eq!(
        edges_from(&graph, find_node(&graph, "main.odin", "main")),
        expected
    );
    assert!(!find_node(&graph, "main.odin", "echo").is_entry_point);
    assert!(find_node(&graph, "main.odin", "unrelated").is_entry_point);
}

#[test]
fn calls_through_tables_and_assigned_fields_lead_to_the_procedures_stored_in_them() {
    let (_dir, graph) = scan(&[(
        "main.odin",
        r#"package main

Handler :: proc(x: int)
Hooks :: struct { on_start, on_stop: Handler, data: int }
TABLE := map[string]Handler{"a" = a, "b" = b}
LIST : []Handler = {b, c}

main :: proc() {
	TABLE["a"](1)
	if f, ok := TABLE["b"]; ok {
		f(1)
	}
	for g in LIST {
		g(1)
	}
	hooks: Hooks
	hooks.on_start = c
	hooks->on_start(1)
	start, data := hooks.on_start, hooks.data
	start(1)
	hooks.on_stop(1)
	(int)(1)
	g(1)
}

a :: proc(x: int) {}
b :: proc(x: int) {}
c :: proc(x: int) {}
"#,
    )]);
    let guess = |name| {
        (
            find_node(&graph, "main.odin", name).id.as_str(),
            Confidence::Heuristic,
        )
    };
    assert_eq!(
        edges_from(&graph, find_node(&graph, "main.odin", "main")),
        [
            guess("a"),
            guess("b"),
            guess("a"),
            guess("b"),
            guess("b"),
            guess("c"),
            guess("c"),
            guess("c"),
            // Nothing is stored there, and `g` only means the element inside the loop.
            ("ext::.on_stop", Confidence::External),
            ("ext::g", Confidence::External),
        ]
    );
}

#[test]
fn stored_procedures_survive_comments_scopes_and_uneven_assignments() {
    let (_dir, graph) = scan(&[
        (
            "main.odin",
            r#"package main

import "lib"

Handler :: proc()
TABLE := map[string]Handler{
	// first
	"a" = a, // last
}
LIST :: []Ops{{"b", b}}
f : Handler : lib.run
X :: (lib.long)(0)

main :: proc() {
	Ops :: struct { x: int }
	if g, ok := TABLE["a"]; ok {
		g()
	}
	g()
	ops: Ops
	ops.run, x, unrelated = lib.three()
	ops.run()
	start, n, ok := ops.run, lib.two()
	start()
	ops.Handler = /* why */ a
	(ops.Handler)()
	lib.run()
	for g := TABLE["a"]; g != nil; g = nil {
	}
	g()
	for h in TABLE // all
	{
		h()
	}
}

a :: proc() {}
b :: proc() {}
g :: proc() {}
unrelated :: proc() {}
"#,
        ),
        (
            "ops.odin",
            "package main\n\nOps :: struct { name: string, run: Handler, Handler: Handler }\n",
        ),
        ("lib/linux.odin", "package lib\n\nrun :: proc() {}\n"),
        ("lib/windows.odin", "package lib\n\nrun :: proc() {}\n"),
    ]);
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    let guess = |name| (id("main.odin", name), Confidence::Heuristic);
    let edges = edges_from(&graph, find_node(&graph, "main.odin", "main"));
    let project: Vec<_> = (edges.into_iter())
        .filter(|(_, confidence)| *confidence != Confidence::External)
        .collect();
    assert_eq!(
        project,
        [
            guess("a"),
            // Outside the `if`, `g` is the procedure again.
            (id("main.odin", "g"), Confidence::Exact),
            guess("b"),
            guess("a"),
            (id("lib/linux.odin", "run"), Confidence::Heuristic),
            (id("lib/windows.odin", "run"), Confidence::Heuristic),
            (id("main.odin", "g"), Confidence::Exact),
            guess("a"),
        ]
    );
    assert!(graph.nodes.iter().all(|node| node.name != "<module>"));
}

#[test]
fn only_procedures_are_stored_and_only_in_fields() {
    let (_dir, graph) = scan(&[
        (
            "main.odin",
            r#"package main

import "lib"

Cmd :: struct { run: Handler, stop: Handler }
Box :: struct($T: typeid) { load: Handler, save: Handler }
BOX := Box(Cmd){a, /* why */ lib./* not */b}

main :: proc() {
	c: Cmd
	c.run()
	c.stop()
	BOX.save()
	(/* here */ BOX.load)()
	(lib.load)(0)
	run := OPS.run
	run()
	echo := Cmd{stop = echo}
}

OPS :: lib.TABLE

wrap :: proc(c: ^Cmd, f: proc(d: Handler)) {
	c.run = d
}

set :: proc(c: ^Cmd, a: Handler, b := 1) {
	c.run = a
	for main in list() {
		c.run = main
	}
	set := 1
	c.stop = set
}

a :: proc() {}
d :: proc() {}
echo :: proc() {}
"#,
        ),
        ("lib/lib.odin", "package lib\n\nb :: proc() {}\n"),
    ]);
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    assert_eq!(
        edges_from(&graph, find_node(&graph, "main.odin", "main")),
        [
            (id("main.odin", "d"), Confidence::Heuristic),
            (id("main.odin", "echo"), Confidence::Heuristic),
            (id("lib/lib.odin", "b"), Confidence::Heuristic),
            (id("main.odin", "a"), Confidence::Heuristic),
            (id("main.odin", "d"), Confidence::Heuristic),
        ]
    );
}

#[test]
fn deeply_nested_parentheses_do_not_overflow_the_stack() {
    let (open, close) = ("(".repeat(50_000), ")".repeat(50_000));
    let source = format!("package main\n\nmain :: proc() {{\n\tx := {open}1{close}\n}}\n");
    let (_dir, graph) = scan(&[("main.odin", &source)]);
    assert_eq!(graph.nodes.len(), 1);
}

#[test]
fn a_procedure_replaced_by_a_stored_one_may_still_be_called() {
    let (_dir, graph) = scan(&[(
        "main.odin",
        r#"package main

Options :: struct {
	log: proc(),
}

log := proc() {}
other :: proc() {}

configure :: proc(options: Options) {
	log = options.log
	log()
}

shadow :: proc(options: Options) {
	log := options.log
	log()
}

main :: proc() {
	configure(Options{log = other})
}
"#,
    )]);
    let id = |name| find_node(&graph, "main.odin", name).id.as_str();
    let edges = |name| edges_from(&graph, find_node(&graph, "main.odin", name));
    let other = (id("other"), Confidence::Heuristic);
    assert_eq!(edges("configure"), [(id("log"), Confidence::Exact), other]);
    assert_eq!(edges("shadow"), [other]);
}
