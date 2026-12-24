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
