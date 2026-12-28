use std::fs;
use tempfile::TempDir;
use viz::schema::{Confidence, Graph, SymbolKind};
use viz::{scan_project, ScanOptions};

fn scan_no_cache(dir: &TempDir) -> Graph {
    scan_project(
        dir.path(),
        &ScanOptions {
            use_cache: false,
            cache_dir: None,
        },
    )
    .expect("scan project")
}

fn find_node<'a>(graph: &'a Graph, file: &str, qualified: &str) -> &'a viz::schema::Node {
    graph
        .nodes
        .iter()
        .find(|n| n.file.as_deref() == Some(file) && n.qualified_name == qualified)
        .unwrap_or_else(|| {
            panic!(
                "missing node {file}::{qualified}; nodes were: {:?}",
                graph
                    .nodes
                    .iter()
                    .map(|n| (&n.file, &n.qualified_name))
                    .collect::<Vec<_>>()
            )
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

fn has_edge(graph: &Graph, caller_id: &str, callee_id: &str, confidence: Confidence) -> bool {
    graph
        .edges
        .iter()
        .any(|e| e.caller_id == caller_id && e.callee_id == callee_id && e.confidence == confidence)
}

#[test]
fn analyzes_rust_cross_file_calls_methods_generics_and_externals() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src")).expect("create src");

    fs::write(
        dir.path().join("src/math.rs"),
        r#"
pub fn add(a: i32, b: i32) -> i32 {
    a + b
}

pub fn multiply(a: i32, b: i32) -> i32 {
    a * b
}

pub fn sub(a: i32, b: i32) -> i32 {
    a - b
}
"#,
    )
    .expect("write math.rs");

    fs::write(
        dir.path().join("src/main.rs"),
        r#"
use crate::math::{add, multiply as mul};

struct Engine;

impl Engine {
    fn new() -> Self {
        Self
    }

    fn run(&self) {
        self.step();
    }

    fn step(&self) {
        let _ = std::fs::read_to_string("x");
    }
}

fn convert<T>(v: T) -> T {
    v
}

fn main() {
    let e = Engine::new();
    e.run();
    let x = add(1, 2);
    let y = mul(x, 3);
    let _ = crate::math::sub(y, convert::<i32>(1));
}
"#,
    )
    .expect("write main.rs");

    let graph = scan_no_cache(&dir);

    let main_node = find_node(&graph, "src/main.rs", "main");
    let engine_new = find_node(&graph, "src/main.rs", "Engine::new");
    let engine_run = find_node(&graph, "src/main.rs", "Engine::run");
    let engine_step = find_node(&graph, "src/main.rs", "Engine::step");
    let convert_node = find_node(&graph, "src/main.rs", "convert");
    let add_node = find_node(&graph, "src/math.rs", "add");
    let mul_node = find_node(&graph, "src/math.rs", "multiply");
    let sub_node = find_node(&graph, "src/math.rs", "sub");

    assert_eq!(engine_new.kind, SymbolKind::Method);
    assert_eq!(engine_run.kind, SymbolKind::Method);
    assert_eq!(graph.entry_points, vec![main_node.id.clone()]);

    assert!(has_edge(
        &graph,
        &main_node.id,
        &engine_new.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &main_node.id,
        &engine_run.id,
        Confidence::Heuristic
    ));
    assert!(has_edge(
        &graph,
        &engine_run.id,
        &engine_step.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &main_node.id,
        &add_node.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &main_node.id,
        &mul_node.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &main_node.id,
        &sub_node.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &main_node.id,
        &convert_node.id,
        Confidence::Exact
    ));

    let ext_read = graph
        .nodes
        .iter()
        .find(|n| n.external && n.qualified_name == "std::fs::read_to_string")
        .expect("external std::fs::read_to_string node");
    assert!(has_edge(
        &graph,
        &engine_step.id,
        &ext_read.id,
        Confidence::External
    ));
}

#[test]
fn analyzes_python_imports_classes_constructors_async_and_module_entry() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("helpers.py"),
        r#"
def compute(n):
    return n * 2

def format_msg(val):
    return str(val)
"#,
    )
    .expect("write helpers.py");

    fs::write(
        dir.path().join("app.py"),
        r#"
import helpers
from helpers import compute as calc

class Worker:
    def __init__(self, opts={}):
        self.opts = opts

    def validate(self, x):
        return calc(x)

    async def execute(self, x):
        res = self.validate(x)
        return helpers.format_msg(res)

def main():
    w = Worker()
    out = w.execute(5)
    print(out)

if __name__ == "__main__":
    main()
"#,
    )
    .expect("write app.py");

    let graph = scan_no_cache(&dir);

    let module_node = find_node(&graph, "app.py", "app.py::<module>");
    let main_node = find_node(&graph, "app.py", "main");
    let init_node = find_node(&graph, "app.py", "Worker.__init__");
    let validate_node = find_node(&graph, "app.py", "Worker.validate");
    let execute_node = find_node(&graph, "app.py", "Worker.execute");
    let compute_node = find_node(&graph, "helpers.py", "compute");
    let format_node = find_node(&graph, "helpers.py", "format_msg");

    // N4: Python signature with default dict `{}` must not truncate at `{`.
    assert!(
        init_node.signature.contains("opts={}"),
        "signature was: {}",
        init_node.signature
    );

    assert_eq!(
        graph.entry_points,
        vec![module_node.id.clone(), main_node.id.clone()]
    );
    assert!(has_edge(
        &graph,
        &module_node.id,
        &main_node.id,
        Confidence::Exact
    ));
    // B5: Worker() resolves to Worker.__init__, not External.
    assert!(has_edge(
        &graph,
        &main_node.id,
        &init_node.id,
        Confidence::Exact
    ));
    assert!(
        !graph.nodes.iter().any(|n| n.external && n.name == "Worker"),
        "Worker() should not produce an external node"
    );
    assert!(has_edge(
        &graph,
        &main_node.id,
        &execute_node.id,
        Confidence::Heuristic
    ));
    assert!(has_edge(
        &graph,
        &execute_node.id,
        &validate_node.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &validate_node.id,
        &compute_node.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &execute_node.id,
        &format_node.id,
        Confidence::Exact
    ));
}

#[test]
fn b1_deeply_nested_expressions_do_not_overflow_stack() {
    let dir = TempDir::new().expect("temp dir");
    let py_expr = std::iter::repeat_n("\"a\"", 4000)
        .collect::<Vec<_>>()
        .join(" + ");
    for i in 0..4 {
        fs::write(
            dir.path().join(format!("deep_{i}.py")),
            format!("def f_{i}():\n    x = {py_expr}\n    return x\n"),
        )
        .expect("write deep py");
    }

    let rs_expr = std::iter::repeat_n("1", 4000)
        .collect::<Vec<_>>()
        .join(" + ");
    fs::write(
        dir.path().join("deep.rs"),
        format!("pub fn deep() -> i32 {{ {rs_expr} }}\n"),
    )
    .expect("write deep rs");

    let graph = scan_no_cache(&dir);
    assert!(graph.nodes.iter().any(|n| n.name == "deep"));
    assert!(graph.nodes.iter().any(|n| n.name == "f_0"));
}

#[test]
fn b2_rust_macros_and_calls_inside_macros_are_recorded() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("main.rs"),
        r#"
fn in_macro() -> i32 {
    42
}

fn main() {
    println!("{}", in_macro());
}
"#,
    )
    .expect("write main.rs");

    let graph = scan_no_cache(&dir);
    let main_node = find_node(&graph, "main.rs", "main");
    let in_macro = find_node(&graph, "main.rs", "in_macro");

    assert!(has_edge(
        &graph,
        &main_node.id,
        &in_macro.id,
        Confidence::Exact
    ));
    assert!(graph
        .nodes
        .iter()
        .any(|n| n.external && n.id == "ext::println!"));
    assert_eq!(graph.entry_points, vec![main_node.id.clone()]);
}

#[test]
fn b3_rust_module_generic_and_trait_qualified_paths_resolve() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src")).expect("create src");

    fs::write(
        dir.path().join("src/main.rs"),
        r#"
fn root_helper() {}

struct G<T>(T);
impl<T> G<T> {
    fn make(v: T) -> Self {
        Self(v)
    }
}

trait Tr {
    fn req(&self);
}

struct S;
impl Tr for S {
    fn req(&self) {}
}

mod inner {
    pub fn run() {
        super::root_helper();
        crate::root_helper();
        let _ = super::G::<i32>::make(1);
        let s = super::S;
        <super::S as super::Tr>::req(&s);
    }
}

fn main() {
    self::root_helper();
    inner::run();
}
"#,
    )
    .expect("write main.rs");

    let graph = scan_no_cache(&dir);
    let main_node = find_node(&graph, "src/main.rs", "main");
    let helper = find_node(&graph, "src/main.rs", "root_helper");
    let inner_run = find_node(&graph, "src/main.rs", "inner::run");
    let g_make = find_node(&graph, "src/main.rs", "G::make");
    let s_req = find_node(&graph, "src/main.rs", "S::req");

    assert!(has_edge(
        &graph,
        &main_node.id,
        &helper.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &inner_run.id,
        &helper.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &inner_run.id,
        &g_make.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &inner_run.id,
        &s_req.id,
        Confidence::Exact
    ));
    assert!(
        !graph
            .nodes
            .iter()
            .any(|n| n.external && matches!(n.name.as_str(), "root_helper" | "make" | "req")),
        "qualified project calls should not become external"
    );
}

#[test]
fn b4_and_b5_self_inheritance_nested_callbacks_split_impl_and_super() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("base.py"),
        r#"
class Base:
    def __init__(self):
        self.setup()

    def setup(self):
        pass

class Unrelated:
    def __init__(self):
        pass

class Child(Base):
    def __init__(self):
        super().__init__()
        self.setup()

    def run(self):
        def cb():
            self.step()
        cb()

    def step(self):
        pass
"#,
    )
    .expect("write base.py");

    fs::write(
        dir.path().join("part_a.rs"),
        r#"
pub trait Runner {
    fn req(&self);
    fn dflt(&self) {
        self.req();
    }
}

pub struct Job;

impl Job {
    pub fn start(&self) {
        self.split();
        self.dflt();
    }
}
"#,
    )
    .expect("write part_a.rs");

    fs::write(
        dir.path().join("part_b.rs"),
        r#"
impl Job {
    pub fn split(&self) {}
}
"#,
    )
    .expect("write part_b.rs");

    let graph = scan_no_cache(&dir);

    let base_init = find_node(&graph, "base.py", "Base.__init__");
    let base_setup = find_node(&graph, "base.py", "Base.setup");
    let unrelated_init = find_node(&graph, "base.py", "Unrelated.__init__");
    let child_init = find_node(&graph, "base.py", "Child.__init__");
    let child_cb = find_node(&graph, "base.py", "Child.run.cb");
    let child_step = find_node(&graph, "base.py", "Child.step");

    // super().__init__() resolves ONLY to Base.__init__, not Child.__init__ or Unrelated.__init__.
    assert!(has_edge(
        &graph,
        &child_init.id,
        &base_init.id,
        Confidence::Exact
    ));
    assert!(
        !graph
            .edges
            .iter()
            .any(|e| e.caller_id == child_init.id && e.callee_id == child_init.id),
        "super().__init__() must not link to Child.__init__"
    );
    assert!(
        !graph
            .edges
            .iter()
            .any(|e| e.caller_id == child_init.id && e.callee_id == unrelated_init.id),
        "super().__init__() must not link to Unrelated.__init__"
    );
    assert!(has_edge(
        &graph,
        &child_init.id,
        &base_setup.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &child_cb.id,
        &child_step.id,
        Confidence::Exact
    ));

    // Rust split impl + trait default + required trait method.
    let job_start = find_node(&graph, "part_a.rs", "Job::start");
    let job_split = find_node(&graph, "part_b.rs", "Job::split");
    let runner_dflt = find_node(&graph, "part_a.rs", "Runner::dflt");
    let runner_req = find_node(&graph, "part_a.rs", "Runner::req");

    assert!(has_edge(
        &graph,
        &job_start.id,
        &job_split.id,
        Confidence::Heuristic
    ));
    assert!(has_edge(
        &graph,
        &job_start.id,
        &runner_dflt.id,
        Confidence::Heuristic
    ));
    assert!(has_edge(
        &graph,
        &runner_dflt.id,
        &runner_req.id,
        Confidence::Exact
    ));
}

#[test]
fn b6_imports_target_exact_type_and_relative_python_package() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src")).expect("create src");
    fs::write(
        dir.path().join("src/engine.rs"),
        r#"
pub struct Engine;
impl Engine {
    pub fn new() -> Self { Self }
}

pub struct Config;
impl Config {
    pub fn new() -> Self { Self }
}
"#,
    )
    .expect("write engine.rs");
    fs::write(
        dir.path().join("src/other.rs"),
        r#"
pub struct Engine;
impl Engine {
    pub fn new() -> Self { Self }
}
"#,
    )
    .expect("write other.rs");
    fs::write(
        dir.path().join("src/main.rs"),
        r#"
use crate::engine::Engine;

fn main() {
    let _ = Engine::new();
}
"#,
    )
    .expect("write main.rs");

    fs::create_dir_all(dir.path().join("pkg_a")).expect("create pkg_a");
    fs::create_dir_all(dir.path().join("pkg_b")).expect("create pkg_b");
    fs::write(
        dir.path().join("pkg_a/helpers.py"),
        "def compute():\n    return 1\n",
    )
    .expect("write pkg_a/helpers.py");
    fs::write(
        dir.path().join("pkg_b/helpers.py"),
        "def compute():\n    return 2\n",
    )
    .expect("write pkg_b/helpers.py");
    fs::write(
        dir.path().join("pkg_a/app.py"),
        r#"
from .helpers import compute
from . import helpers as h

def run():
    compute()
    h.compute()
"#,
    )
    .expect("write pkg_a/app.py");

    let graph = scan_no_cache(&dir);

    let main_node = find_node(&graph, "src/main.rs", "main");
    let engine_new = find_node(&graph, "src/engine.rs", "Engine::new");
    let main_edges = edges_from(&graph, &main_node.id);
    assert_eq!(
        main_edges,
        vec![(engine_new.id.as_str(), Confidence::Exact)]
    );

    let py_run = find_node(&graph, "pkg_a/app.py", "run");
    let pkg_a_compute = find_node(&graph, "pkg_a/helpers.py", "compute");
    let py_edges = edges_from(&graph, &py_run.id);
    assert_eq!(
        py_edges,
        vec![
            (pkg_a_compute.id.as_str(), Confidence::Exact),
            (pkg_a_compute.id.as_str(), Confidence::Exact),
        ]
    );
}

#[test]
fn b7_blocks_cross_language_external_import_and_lexical_scope_false_edges() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src")).expect("create src");

    fs::write(
        dir.path().join("src/math.rs"),
        "pub fn floor(x: f64) -> f64 { x }\n",
    )
    .expect("write math.rs");
    fs::write(
        dir.path().join("src/fs.rs"),
        "pub fn read_to_string(_p: &str) {}\n",
    )
    .expect("write fs.rs");
    fs::write(
        dir.path().join("src/cache.rs"),
        "pub fn insert(_k: i32, _v: i32) {}\n",
    )
    .expect("write cache.rs");
    fs::write(
        dir.path().join("src/main.rs"),
        r#"
use std::fs;
use std::collections::HashMap;

fn main() {
    let _ = fs::read_to_string("a");
    let mut cache = HashMap::new();
    cache.insert(1, 2);
}
"#,
    )
    .expect("write main.rs");

    fs::write(dir.path().join("lib.py"), "def run():\n    return 1\n").expect("write lib.py");
    fs::write(
        dir.path().join("store.py"),
        "class Store:\n    def get(self, url):\n        return url\n\ndef dumps(x):\n    return x\n",
    )
    .expect("write store.py");
    fs::write(
        dir.path().join("script.py"),
        r#"
import math
import requests
from json import dumps
from lib import run

def wrapper():
    def run():
        return 0
    return run()

def other():
    math.floor(1.5)
    requests.get("https://example.com")
    dumps({})
    return run()
"#,
    )
    .expect("write script.py");

    let graph = scan_no_cache(&dir);

    // Rust: std::fs::read_to_string and HashMap cache.insert must NOT link to src/fs.rs or src/cache.rs.
    let rs_main = find_node(&graph, "src/main.rs", "main");
    for (callee, conf) in edges_from(&graph, &rs_main.id) {
        assert_eq!(
            conf,
            Confidence::External,
            "unexpected non-external Rust edge from main to {callee}"
        );
    }

    // Python: other() links ONLY to lib.py::run as Exact, and external calls for math/requests/dumps.
    let py_other = find_node(&graph, "script.py", "other");
    let lib_run = find_node(&graph, "lib.py", "run");
    let other_edges = edges_from(&graph, &py_other.id);
    assert!(other_edges.contains(&(lib_run.id.as_str(), Confidence::Exact)));
    for (callee, conf) in &other_edges {
        if *callee != lib_run.id {
            assert_eq!(
                *conf,
                Confidence::External,
                "unexpected project edge from script.py::other to {callee}"
            );
        }
    }
}

#[test]
fn handles_chained_call_positions_deduped_externals_determinism_and_non_ascii() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("chain.rs"),
        r#"
pub fn café(b: i32) {
    let _ = b
        .set()
        .set()
        .other();
    let _ = b.clone();
    let c = b;
    let _ = c.clone();
}
"#,
    )
    .expect("write chain.rs");

    let g1 = scan_no_cache(&dir);
    let g2 = scan_no_cache(&dir);
    assert_eq!(g1.nodes, g2.nodes);
    assert_eq!(g1.edges, g2.edges);
    assert_eq!(g1.entry_points, g2.entry_points);

    let cafe = find_node(&g1, "chain.rs", "café");
    // N3: Both chained .set() calls have distinct lines (lines 4 and 5).
    let set_lines: Vec<usize> = g1
        .edges
        .iter()
        .filter(|e| e.caller_id == cafe.id && e.callee_id == "ext::.set")
        .map(|e| e.line)
        .collect();
    assert_eq!(set_lines, vec![4, 5]);

    // N5: b.clone() and c.clone() share one external node `ext::.clone`.
    let clone_nodes: Vec<_> = g1
        .nodes
        .iter()
        .filter(|n| n.external && n.name == "clone")
        .collect();
    assert_eq!(clone_nodes.len(), 1);
    assert_eq!(clone_nodes[0].id, "ext::.clone");
}

#[test]
fn handles_mutual_recursion_cycle_with_nonempty_entry_points() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("cycle.rs"),
        r#"
pub fn ping(n: u32) {
    if n > 0 {
        pong(n - 1);
    }
}

fn pong(n: u32) {
    if n > 0 {
        ping(n - 1);
    }
}
"#,
    )
    .expect("write cycle.rs");

    let graph = scan_no_cache(&dir);
    let ping = find_node(&graph, "cycle.rs", "ping");
    let pong = find_node(&graph, "cycle.rs", "pong");

    assert!(has_edge(&graph, &ping.id, &pong.id, Confidence::Exact));
    assert!(has_edge(&graph, &pong.id, &ping.id, Confidence::Exact));
    assert_eq!(graph.entry_points, vec![ping.id.clone()]);
}

#[test]
fn recheck_probes_rust_methods_stdlib_and_paths() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src/foo")).expect("create src/foo");
    fs::create_dir_all(dir.path().join("crates/x/src/a/b")).expect("create workspace crate");

    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"demo-app\"\n",
    )
    .expect("write Cargo.toml");

    fs::write(
        dir.path().join("src/fs.rs"),
        "pub fn read_to_string(_p: &str) {}\n",
    )
    .expect("write src/fs.rs");
    fs::write(
        dir.path().join("src/cache.rs"),
        "pub fn insert(_k: i32, _v: i32) {}\n",
    )
    .expect("write src/cache.rs");
    fs::write(dir.path().join("src/p.rs"), "pub fn parse() {}\n").expect("write src/p.rs");
    fs::write(
        dir.path().join("src/engine.rs"),
        "pub struct Engine;\nimpl Engine {\n    pub fn new() -> Self { Self }\n}\n",
    )
    .expect("write src/engine.rs");
    fs::write(dir.path().join("src/job.rs"), "pub struct Job;\n").expect("write src/job.rs");
    fs::write(
        dir.path().join("src/job_impl.rs"),
        "use crate::job::Job;\nimpl Job {\n    pub fn split() {}\n}\n",
    )
    .expect("write src/job_impl.rs");
    fs::write(
        dir.path().join("src/foo/mod.rs"),
        "pub fn mod_helper() {}\n",
    )
    .expect("write src/foo/mod.rs");
    fs::write(
        dir.path().join("src/foo/bar.rs"),
        "use super::mod_helper;\npub fn call_super() {\n    mod_helper();\n}\n",
    )
    .expect("write src/foo/bar.rs");
    fs::write(
        dir.path().join("src/b.rs"),
        "pub fn call_root_super() {\n    super::root_fn();\n}\n",
    )
    .expect("write src/b.rs");
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
pub use crate::engine::Engine;

pub fn root_fn() {}

pub mod inner {
    pub fn run() {}
    pub fn root_fn() {}
}

fn conv<T>(v: T) -> T { v }

pub fn probe_all() {
    let _ = std::fs::read_to_string("a");
    println!("{:?}", conv::<i32>(1));
    struct Local;
    impl Local {
        fn zed(&self) {}
    }
    let l = Local;
    l.zed();
}

#[cfg(test)]
mod tests {
    use super::*;
    fn test_glob() {
        root_fn();
    }
}
"#,
    )
    .expect("write src/lib.rs");

    fs::write(
        dir.path().join("src/main.rs"),
        r#"
use crate::cache;
use crate::engine;
use crate::job::Job;
use crate::p::parse;
use demo_app::Engine;
use demo_app::root_fn;

fn get() -> String { String::new() }

struct Holder {
    cache: std::collections::HashMap<i32, i32>,
}

impl Holder {
    fn mutate(&mut self) {
        self.cache.insert(1, 2);
    }
}

fn main() {
    let _ = get().parse::<i32>();
    let _ = engine::Engine::new();
    let _ = Engine::new();
    Job::split();
    root_fn();
    demo_app::inner::run();
    demo_app::root_fn();
}
"#,
    )
    .expect("write src/main.rs");

    fs::write(
        dir.path().join("crates/x/Cargo.toml"),
        "[package]\nname = \"subx\"\n",
    )
    .expect("write workspace Cargo.toml");
    fs::write(
        dir.path().join("crates/x/src/lib.rs"),
        "pub fn ws_helper() {}\npub mod inner { pub fn ws_helper() {} }\n",
    )
    .expect("write workspace lib.rs");
    fs::write(
        dir.path().join("crates/x/src/a/deep.rs"),
        "pub fn go() {\n    super::super::ws_helper();\n    crate::ws_helper();\n}\n",
    )
    .expect("write deep.rs");

    let graph = scan_no_cache(&dir);

    // 1. Chained get().parse() must NOT link to src/p.rs::parse.
    let rs_main = find_node(&graph, "src/main.rs", "main");
    let p_parse = find_node(&graph, "src/p.rs", "parse");
    assert!(
        !graph
            .edges
            .iter()
            .any(|e| e.caller_id == rs_main.id && e.callee_id == p_parse.id),
        "chained .parse() must not link to free fn parse"
    );

    // 2. self.cache.insert() must NOT link to src/cache.rs::insert.
    let mutate = find_node(&graph, "src/main.rs", "Holder::mutate");
    let cache_insert = find_node(&graph, "src/cache.rs", "insert");
    assert!(
        !graph
            .edges
            .iter()
            .any(|e| e.caller_id == mutate.id && e.callee_id == cache_insert.id),
        "self.cache.insert must not link to src/cache.rs::insert"
    );

    // 3. std::fs::read_to_string must NOT link to src/fs.rs::read_to_string.
    let probe = find_node(&graph, "src/lib.rs", "probe_all");
    let proj_fs = find_node(&graph, "src/fs.rs", "read_to_string");
    let conv = find_node(&graph, "src/lib.rs", "conv");
    let zed = find_node(&graph, "src/lib.rs", "probe_all::Local::zed");
    assert!(
        !graph
            .edges
            .iter()
            .any(|e| e.caller_id == probe.id && e.callee_id == proj_fs.id),
        "std::fs must not link to src/fs.rs"
    );
    // N-c: turbofish inside macro resolves to conv.
    assert!(has_edge(&graph, &probe.id, &conv.id, Confidence::Exact));
    // N-d: method in local impl inside fn gets Method kind and resolves.
    assert_eq!(zed.kind, SymbolKind::Method);
    assert!(has_edge(&graph, &probe.id, &zed.id, Confidence::Heuristic));

    // 7 & 10. Local crate import, re-export, engine::Engine::new, split impl Job::split,
    // crate::inner::run, use super::mod_helper, use super::*, super::super::ws_helper, workspace crate::ws_helper.
    let engine_new = find_node(&graph, "src/engine.rs", "Engine::new");
    let job_split = find_node(&graph, "src/job_impl.rs", "Job::split");
    let root_fn = find_node(&graph, "src/lib.rs", "root_fn");
    let inner_root_fn = find_node(&graph, "src/lib.rs", "inner::root_fn");
    let inner_run = find_node(&graph, "src/lib.rs", "inner::run");
    assert!(has_edge(
        &graph,
        &rs_main.id,
        &engine_new.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &rs_main.id,
        &job_split.id,
        Confidence::Heuristic
    ));
    assert!(has_edge(
        &graph,
        &rs_main.id,
        &root_fn.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &rs_main.id,
        &inner_run.id,
        Confidence::Exact
    ));
    assert!(
        !graph
            .edges
            .iter()
            .any(|e| e.caller_id == rs_main.id && e.callee_id == inner_root_fn.id),
        "crate::root_fn() must not match inner::root_fn"
    );

    let call_super = find_node(&graph, "src/foo/bar.rs", "call_super");
    let mod_helper = find_node(&graph, "src/foo/mod.rs", "mod_helper");
    assert!(has_edge(
        &graph,
        &call_super.id,
        &mod_helper.id,
        Confidence::Exact
    ));

    let call_root_super = find_node(&graph, "src/b.rs", "call_root_super");
    assert!(has_edge(
        &graph,
        &call_root_super.id,
        &root_fn.id,
        Confidence::Exact
    ));

    let test_glob = find_node(&graph, "src/lib.rs", "tests::test_glob");
    assert!(has_edge(
        &graph,
        &test_glob.id,
        &root_fn.id,
        Confidence::Exact
    ));

    let ws_go = find_node(&graph, "crates/x/src/a/deep.rs", "go");
    let ws_helper = find_node(&graph, "crates/x/src/lib.rs", "ws_helper");
    let ws_inner_helper = find_node(&graph, "crates/x/src/lib.rs", "inner::ws_helper");
    let ws_edges = edges_from(&graph, &ws_go.id);
    assert_eq!(
        ws_edges,
        vec![
            (ws_helper.id.as_str(), Confidence::Exact),
            (ws_helper.id.as_str(), Confidence::Exact),
        ]
    );
    assert!(!ws_edges.iter().any(|(c, _)| *c == ws_inner_helper.id));
}

#[test]
fn recheck_probes_python_bases_reexports_dotted_imports_and_lib_module() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("pkg")).expect("create pkg");
    fs::create_dir_all(dir.path().join("app/utils")).expect("create app/utils");

    // N-f: nested app/utils/math.py must not hijack `import math; math.floor()`.
    fs::write(
        dir.path().join("app/utils/math.py"),
        "def floor(x):\n    return x\n",
    )
    .expect("write app/utils/math.py");

    // 4. External base `httpx.Client` must NOT self-loop; same-named Config in a.py vs b.py must not leak.
    fs::write(
        dir.path().join("ext_client.py"),
        r#"
import httpx

class Client(httpx.Client):
    def __init__(self):
        super().__init__()
"#,
    )
    .expect("write ext_client.py");

    fs::write(
        dir.path().join("a.py"),
        r#"
class BaseA:
    def setup(self):
        pass

class Child(BaseA):
    def run(self):
        def step():
            pass
        self.setup()
        self.step()

    def step(self):
        pass
"#,
    )
    .expect("write a.py");
    fs::write(
        dir.path().join("b.py"),
        r#"
class Child:
    def setup(self):
        pass
"#,
    )
    .expect("write b.py");

    // 6, 7, 8, 9: pkg/__init__.py re-exports, pkg/helpers.py, pkg/lib.py, worker instance, inherited Child.create().
    fs::write(
        dir.path().join("pkg/__init__.py"),
        "from .helpers import Worker, run\n",
    )
    .expect("write pkg/__init__.py");
    fs::write(
        dir.path().join("pkg/helpers.py"),
        r#"
NAME = "demo"

def format():
    pass

def compute():
    return 1

def run():
    return compute()

class BaseW:
    def __init__(self):
        pass

    @classmethod
    def create(cls):
        return cls()

class Worker(BaseW):
    def execute(self):
        return 1

worker = Worker()
"#,
    )
    .expect("write pkg/helpers.py");
    fs::write(
        dir.path().join("pkg/lib.py"),
        "def lib_fn():\n    return 2\n",
    )
    .expect("write pkg/lib.py");

    fs::write(
        dir.path().join("main.py"),
        r#"
import math
import pkg.helpers
from pkg import Worker, run
from pkg import helpers
from pkg.helpers import worker
from pkg.lib import lib_fn

def entry():
    math.floor(1.5)
    pkg.helpers.compute()
    helpers.NAME.format()
    helpers.Worker.create()
    Worker()
    Worker.create()
    run()
    worker.execute()
    lib_fn()
"#,
    )
    .expect("write main.py");

    let graph = scan_no_cache(&dir);

    // 4. Client(httpx.Client) super().__init__() must be External, NOT self-loop.
    let client_init = find_node(&graph, "ext_client.py", "Client.__init__");
    assert!(
        !graph
            .edges
            .iter()
            .any(|e| e.caller_id == client_init.id && e.callee_id == client_init.id),
        "Client.__init__ must not link to itself"
    );

    // 5 & N-e. a.py Child.run calls BaseA.setup (NOT b.py Child.setup) and Child.step (NOT nested def step).
    let child_run = find_node(&graph, "a.py", "Child.run");
    let base_a_setup = find_node(&graph, "a.py", "BaseA.setup");
    let b_child_setup = find_node(&graph, "b.py", "Child.setup");
    let child_step = find_node(&graph, "a.py", "Child.step");
    let nested_step = find_node(&graph, "a.py", "Child.run.step");
    assert!(has_edge(
        &graph,
        &child_run.id,
        &base_a_setup.id,
        Confidence::Exact
    ));
    assert!(!graph
        .edges
        .iter()
        .any(|e| e.caller_id == child_run.id && e.callee_id == b_child_setup.id));
    assert!(has_edge(
        &graph,
        &child_run.id,
        &child_step.id,
        Confidence::Exact
    ));
    assert!(!graph
        .edges
        .iter()
        .any(|e| e.caller_id == child_run.id && e.callee_id == nested_step.id));

    // 6, 7, 8, 9, N-f in main.py::entry
    let entry = find_node(&graph, "main.py", "entry");
    let utils_floor = find_node(&graph, "app/utils/math.py", "floor");
    let pkg_compute = find_node(&graph, "pkg/helpers.py", "compute");
    let pkg_format = find_node(&graph, "pkg/helpers.py", "format");
    let base_init = find_node(&graph, "pkg/helpers.py", "BaseW.__init__");
    let base_create = find_node(&graph, "pkg/helpers.py", "BaseW.create");
    let pkg_run = find_node(&graph, "pkg/helpers.py", "run");
    let worker_exec = find_node(&graph, "pkg/helpers.py", "Worker.execute");
    let pkg_lib_fn = find_node(&graph, "pkg/lib.py", "lib_fn");

    assert!(!graph
        .edges
        .iter()
        .any(|e| e.caller_id == entry.id && e.callee_id == utils_floor.id));
    assert!(!graph
        .edges
        .iter()
        .any(|e| e.caller_id == entry.id && e.callee_id == pkg_format.id));
    assert!(has_edge(
        &graph,
        &entry.id,
        &pkg_compute.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &entry.id,
        &base_init.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &entry.id,
        &base_create.id,
        Confidence::Exact
    ));
    assert!(has_edge(&graph, &entry.id, &pkg_run.id, Confidence::Exact));
    assert!(has_edge(
        &graph,
        &entry.id,
        &worker_exec.id,
        Confidence::Heuristic
    ));
    assert!(has_edge(
        &graph,
        &entry.id,
        &pkg_lib_fn.id,
        Confidence::Exact
    ));
}

#[test]
fn recheck2_probes_b1_b2_b4_b5_i1_i4_rust() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src")).expect("create src");
    fs::create_dir_all(dir.path().join("tests")).expect("create tests");
    fs::create_dir_all(dir.path().join("crates/parser/src")).expect("create crates/parser");
    fs::create_dir_all(dir.path().join("crates/app/src")).expect("create crates/app");

    // B1: build.rs sorts before src/, must not break crate discovery for myapp.
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"myapp\"\n",
    )
    .expect("write Cargo.toml");
    fs::write(dir.path().join("build.rs"), "fn main() {}\n").expect("write build.rs");

    fs::write(
        dir.path().join("src/engine.rs"),
        "pub struct Engine;\nimpl Engine { pub fn new() -> Self { Self } }\n",
    )
    .expect("write src/engine.rs");
    fs::write(
        dir.path().join("src/math.rs"),
        "pub fn add() {}\npub mod inner { pub fn run() {} }\n",
    )
    .expect("write src/math.rs");
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
pub mod engine;
pub mod math;
pub use math::add;

pub fn via_super_child() {}
"#,
    )
    .expect("write src/lib.rs");
    fs::write(
        dir.path().join("src/sub.rs"),
        "pub fn call_reexport() { super::add(); crate::add(); }\n",
    )
    .expect("write src/sub.rs");
    fs::write(
        dir.path().join("src/main.rs"),
        r#"
mod engine;
mod math;
use engine::Engine;
use math::add;

fn main() {
    let _ = Engine::new();
    let _ = engine::Engine::new();
    add();
    crate::math::inner::run();
    math::inner::run();
}
"#,
    )
    .expect("write src/main.rs");
    fs::write(
        dir.path().join("tests/it.rs"),
        "fn t() { myapp::math::add(); myapp::engine::Engine::new(); }\n",
    )
    .expect("write tests/it.rs");

    // I4: local `mod parser` inside crates/app must not be shadowed by workspace crate `parser`.
    fs::write(
        dir.path().join("crates/parser/Cargo.toml"),
        "[package]\nname = \"parser\"\n",
    )
    .expect("write parser Cargo.toml");
    fs::write(
        dir.path().join("crates/parser/src/lib.rs"),
        "pub fn parse() {}\n",
    )
    .expect("write parser lib.rs");

    fs::write(
        dir.path().join("crates/app/Cargo.toml"),
        "[package]\nname = \"app\"\n",
    )
    .expect("write app Cargo.toml");
    fs::write(
        dir.path().join("crates/app/src/parser.rs"),
        "pub fn parse() {}\n",
    )
    .expect("write app parser.rs");
    fs::write(
        dir.path().join("crates/app/src/main.rs"),
        "mod parser;\nfn main() { parser::parse(); }\n",
    )
    .expect("write app main.rs");

    let graph = scan_no_cache(&dir);

    let main_node = find_node(&graph, "src/main.rs", "main");
    let engine_new = find_node(&graph, "src/engine.rs", "Engine::new");
    let math_add = find_node(&graph, "src/math.rs", "add");
    let math_inner_run = find_node(&graph, "src/math.rs", "inner::run");

    // B2, B4, B5
    assert!(has_edge(
        &graph,
        &main_node.id,
        &engine_new.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &main_node.id,
        &math_add.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &main_node.id,
        &math_inner_run.id,
        Confidence::Exact
    ));
    let main_edges = edges_from(&graph, &main_node.id);
    assert_eq!(main_edges.len(), 5);
    assert!(main_edges.iter().all(|(_, c)| *c == Confidence::Exact));

    // B1
    let it_t = find_node(&graph, "tests/it.rs", "t");
    assert!(has_edge(&graph, &it_t.id, &math_add.id, Confidence::Exact));
    assert!(has_edge(
        &graph,
        &it_t.id,
        &engine_new.id,
        Confidence::Exact
    ));

    // I1
    let call_reexport = find_node(&graph, "src/sub.rs", "call_reexport");
    assert_eq!(
        edges_from(&graph, &call_reexport.id),
        vec![
            (math_add.id.as_str(), Confidence::Exact),
            (math_add.id.as_str(), Confidence::Exact),
        ]
    );

    // I4
    let app_main = find_node(&graph, "crates/app/src/main.rs", "main");
    let local_parse = find_node(&graph, "crates/app/src/parser.rs", "parse");
    assert_eq!(
        edges_from(&graph, &app_main.id),
        vec![(local_parse.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn recheck2_probes_b3_i1_i2_python() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("backend/app")).expect("create backend/app");
    fs::create_dir_all(dir.path().join("scripts")).expect("create scripts");
    fs::create_dir_all(dir.path().join("pkg")).expect("create pkg");

    // B3: nested Python root `backend/app/main.py` and sibling `scripts/run.py`.
    fs::write(
        dir.path().join("backend/app/db.py"),
        "def connect():\n    pass\n",
    )
    .expect("write db.py");
    fs::write(
        dir.path().join("backend/app/main.py"),
        "from app.db import connect\nfrom app import db\n\ndef start():\n    connect()\n    db.connect()\n",
    )
    .expect("write backend/app/main.py");

    fs::write(
        dir.path().join("scripts/helpers.py"),
        "def go():\n    pass\n",
    )
    .expect("write scripts/helpers.py");
    fs::write(
        dir.path().join("scripts/run.py"),
        "import helpers\n\ndef entry():\n    helpers.go()\n",
    )
    .expect("write scripts/run.py");

    // I1 & I2: pkg/__init__.py re-exports run, Worker, Base.
    fs::write(
        dir.path().join("pkg/__init__.py"),
        "from .core import run, Worker, Base\n",
    )
    .expect("write pkg/__init__.py");
    fs::write(
        dir.path().join("pkg/core.py"),
        r#"
def run():
    pass

class Worker:
    def __init__(self):
        pass

class Base:
    def go(self):
        pass
"#,
    )
    .expect("write pkg/core.py");
    fs::write(
        dir.path().join("use_pkg.py"),
        r#"
import pkg
from pkg import Base

class C(Base):
    def trigger(self):
        super().go()
        self.go()

class D:
    def go(self):
        pass

def main():
    pkg.run()
    pkg.Worker()
"#,
    )
    .expect("write use_pkg.py");

    let graph = scan_no_cache(&dir);

    let start = find_node(&graph, "backend/app/main.py", "start");
    let db_connect = find_node(&graph, "backend/app/db.py", "connect");
    assert_eq!(
        edges_from(&graph, &start.id),
        vec![
            (db_connect.id.as_str(), Confidence::Exact),
            (db_connect.id.as_str(), Confidence::Exact),
        ]
    );

    let script_entry = find_node(&graph, "scripts/run.py", "entry");
    let helpers_go = find_node(&graph, "scripts/helpers.py", "go");
    assert_eq!(
        edges_from(&graph, &script_entry.id),
        vec![(helpers_go.id.as_str(), Confidence::Exact)]
    );

    let use_main = find_node(&graph, "use_pkg.py", "main");
    let core_run = find_node(&graph, "pkg/core.py", "run");
    let worker_init = find_node(&graph, "pkg/core.py", "Worker.__init__");
    assert_eq!(
        edges_from(&graph, &use_main.id),
        vec![
            (core_run.id.as_str(), Confidence::Exact),
            (worker_init.id.as_str(), Confidence::Exact),
        ]
    );

    let c_trigger = find_node(&graph, "use_pkg.py", "C.trigger");
    let base_go = find_node(&graph, "pkg/core.py", "Base.go");
    let d_go = find_node(&graph, "use_pkg.py", "D.go");
    assert_eq!(
        edges_from(&graph, &c_trigger.id),
        vec![
            (base_go.id.as_str(), Confidence::Exact),
            (base_go.id.as_str(), Confidence::Exact),
        ]
    );
    assert!(!edges_from(&graph, &c_trigger.id)
        .iter()
        .any(|(c, _)| *c == d_go.id));
}

#[test]
fn recheck3_probes_python_self_shadowing_init_reexports_and_dotted_import() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("app")).expect("create app");
    fs::create_dir_all(dir.path().join("pkg/deep")).expect("create pkg/deep");
    fs::create_dir_all(dir.path().join("packages/foo/src/foo")).expect("create nested src");
    fs::create_dir_all(dir.path().join("packages/foo/tests")).expect("create nested tests");

    // 1. app/__init__.py + app/json.py must not shadow stdlib `import json`.
    fs::write(dir.path().join("app/__init__.py"), "").expect("write app/__init__.py");
    fs::write(
        dir.path().join("app/json.py"),
        "import json\ndef dumps(o):\n    return json.dumps(o)\n",
    )
    .expect("write app/json.py");
    fs::write(
        dir.path().join("app/main.py"),
        "import json\ndef main():\n    return json.dumps({})\n",
    )
    .expect("write app/main.py");

    // 3 & 5. pkg/__init__.py aliased, selective, and external re-exports + unaliased dotted import.
    fs::write(
        dir.path().join("pkg/__init__.py"),
        r#"
from .impl import run_impl as run, Base as Root
from .a import pick
from requests import get

def pkg_only():
    pass
"#,
    )
    .expect("write pkg/__init__.py");
    fs::write(
        dir.path().join("pkg/impl.py"),
        "def run_impl():\n    return 1\n\nclass Base:\n    def hi(self):\n        pass\n",
    )
    .expect("write pkg/impl.py");
    fs::write(dir.path().join("pkg/a.py"), "def pick():\n    return 'a'\n")
        .expect("write pkg/a.py");
    fs::write(dir.path().join("pkg/b.py"), "def pick():\n    return 'b'\n")
        .expect("write pkg/b.py");
    fs::write(
        dir.path().join("pkg/deep/x.py"),
        "def get():\n    return 'wrong'\n",
    )
    .expect("write pkg/deep/x.py");
    fs::write(
        dir.path().join("pkg/helpers.py"),
        "def pkg_only():\n    pass\n\ndef helper_fn():\n    pass\n",
    )
    .expect("write pkg/helpers.py");

    fs::write(
        dir.path().join("driver.py"),
        r#"
import pkg.helpers
from pkg import run, pick, get, Root

class Child(Root):
    def greet(self):
        self.hi()

def main():
    run()
    pkg.run()
    pick()
    get()
    pkg.pkg_only()
    pkg.helpers.helper_fn()
"#,
    )
    .expect("write driver.py");

    // Minor: nested `packages/foo/src/foo/x.py` imported from `packages/foo/tests/test_x.py`.
    fs::write(dir.path().join("packages/foo/src/foo/__init__.py"), "").expect("write foo __init__");
    fs::write(
        dir.path().join("packages/foo/src/foo/x.py"),
        "def work():\n    pass\n",
    )
    .expect("write foo x.py");
    fs::write(
        dir.path().join("packages/foo/tests/test_x.py"),
        "from foo.x import work\ndef test_it():\n    work()\n",
    )
    .expect("write test_x.py");

    let graph = scan_no_cache(&dir);

    // 1. Neither app/json.py::dumps nor app/main.py::main should resolve to app/json.py::dumps.
    let app_json_dumps = find_node(&graph, "app/json.py", "dumps");
    let app_main = find_node(&graph, "app/main.py", "main");
    assert_eq!(
        edges_from(&graph, &app_json_dumps.id),
        vec![("ext::json.dumps", Confidence::External)]
    );
    assert_eq!(
        edges_from(&graph, &app_main.id),
        vec![("ext::json.dumps", Confidence::External)]
    );

    // 3 & 5.
    let driver_main = find_node(&graph, "driver.py", "main");
    let impl_run = find_node(&graph, "pkg/impl.py", "run_impl");
    let a_pick = find_node(&graph, "pkg/a.py", "pick");
    let b_pick = find_node(&graph, "pkg/b.py", "pick");
    let deep_get = find_node(&graph, "pkg/deep/x.py", "get");
    let init_pkg_only = find_node(&graph, "pkg/__init__.py", "pkg_only");
    let helpers_pkg_only = find_node(&graph, "pkg/helpers.py", "pkg_only");
    let helpers_fn = find_node(&graph, "pkg/helpers.py", "helper_fn");

    let main_edges = edges_from(&graph, &driver_main.id);
    assert!(has_edge(
        &graph,
        &driver_main.id,
        &impl_run.id,
        Confidence::Exact
    ));
    assert!(has_edge(
        &graph,
        &driver_main.id,
        &a_pick.id,
        Confidence::Exact
    ));
    assert!(!main_edges.iter().any(|(c, _)| *c == b_pick.id));
    assert!(!main_edges.iter().any(|(c, _)| *c == deep_get.id));
    assert!(has_edge(
        &graph,
        &driver_main.id,
        &init_pkg_only.id,
        Confidence::Exact
    ));
    assert!(!main_edges.iter().any(|(c, _)| *c == helpers_pkg_only.id));
    assert!(has_edge(
        &graph,
        &driver_main.id,
        &helpers_fn.id,
        Confidence::Exact
    ));

    // Aliased base class `from .impl import Base as Root` -> exact Base.hi.
    let child_greet = find_node(&graph, "driver.py", "Child.greet");
    let base_hi = find_node(&graph, "pkg/impl.py", "Base.hi");
    assert_eq!(
        edges_from(&graph, &child_greet.id),
        vec![(base_hi.id.as_str(), Confidence::Exact)]
    );

    // Nested src/ layout.
    let test_it = find_node(&graph, "packages/foo/tests/test_x.py", "test_it");
    let foo_work = find_node(&graph, "packages/foo/src/foo/x.py", "work");
    assert_eq!(
        edges_from(&graph, &test_it.id),
        vec![(foo_work.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn recheck3_probes_rust_bin_tests_private_use_nested_inline_and_lib_name() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src/bin/tool")).expect("create src/bin/tool");
    fs::create_dir_all(dir.path().join("tests/common")).expect("create tests/common");

    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"my-pkg\"\n\n[lib]\nname = \"core_app\"\n",
    )
    .expect("write Cargo.toml");

    fs::write(
        dir.path().join("src/config.rs"),
        "pub struct Config;\nimpl Config { pub fn builder() {} }\n",
    )
    .expect("write src/config.rs");
    fs::write(dir.path().join("src/engine.rs"), "pub fn go() {}\n").expect("write src/engine.rs");
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
mod config;
pub mod engine;
use engine::go;
pub use engine::*;
pub use engine::go as go_dup;

pub fn helper() {}

pub mod outer {
    pub mod inner {
        pub fn nested() {}
    }
    use inner::nested;
    pub fn call_nested() {
        nested();
    }
}

pub mod a {
    pub use crate::engine::go;
    pub mod b {
        pub fn call_super_reexport() {
            super::go();
        }
    }
}
"#,
    )
    .expect("write src/lib.rs");

    fs::write(
        dir.path().join("src/user.rs"),
        r#"
use config::Config;

pub fn use_private_and_external() {
    crate::go();
    super::go();
    Config::builder();
}
"#,
    )
    .expect("write src/user.rs");

    // Single-file bin `src/bin/one.rs` with own `helper`, `other`, and sibling `h.rs`.
    fs::write(dir.path().join("src/bin/h.rs"), "pub fn x() {}\n").expect("write src/bin/h.rs");
    fs::write(
        dir.path().join("src/bin/one.rs"),
        r#"
mod h;
use h::x;
use core_app::helper as lib_helper;

fn helper() {}
fn other() {}

fn main() {
    x();
    crate::helper();
    crate::other();
    lib_helper();
}
"#,
    )
    .expect("write src/bin/one.rs");

    // Multi-file bin `src/bin/tool/main.rs` + `src/bin/tool/cli.rs`.
    fs::write(
        dir.path().join("src/bin/tool/cli.rs"),
        "pub fn parse() {}\n",
    )
    .expect("write tool/cli.rs");
    fs::write(
        dir.path().join("src/bin/tool/main.rs"),
        "mod cli;\nfn main() { crate::cli::parse(); }\n",
    )
    .expect("write tool/main.rs");

    // Integration test `tests/it.rs` with `tests/common/mod.rs`.
    fs::write(
        dir.path().join("tests/common/mod.rs"),
        "pub fn setup() {}\npub struct Ctx;\nimpl Ctx { pub fn start() {} }\n",
    )
    .expect("write tests/common/mod.rs");
    fs::write(
        dir.path().join("tests/it.rs"),
        "mod common;\nuse common::{setup, Ctx};\nfn it() { setup(); Ctx::start(); }\n",
    )
    .expect("write tests/it.rs");

    let graph = scan_no_cache(&dir);

    // 2. tests/it.rs -> tests/common/mod.rs
    let it_fn = find_node(&graph, "tests/it.rs", "it");
    let setup = find_node(&graph, "tests/common/mod.rs", "setup");
    let ctx_start = find_node(&graph, "tests/common/mod.rs", "Ctx::start");
    assert_eq!(
        edges_from(&graph, &it_fn.id),
        vec![
            (setup.id.as_str(), Confidence::Exact),
            (ctx_start.id.as_str(), Confidence::Exact),
        ]
    );

    // 2 & [lib] name: src/bin/one.rs -> src/bin/h.rs, own helper/other, and core_app::helper.
    let bin_main = find_node(&graph, "src/bin/one.rs", "main");
    let h_x = find_node(&graph, "src/bin/h.rs", "x");
    let bin_helper = find_node(&graph, "src/bin/one.rs", "helper");
    let bin_other = find_node(&graph, "src/bin/one.rs", "other");
    let lib_helper = find_node(&graph, "src/lib.rs", "helper");
    assert_eq!(
        edges_from(&graph, &bin_main.id),
        vec![
            (h_x.id.as_str(), Confidence::Exact),
            (bin_helper.id.as_str(), Confidence::Exact),
            (bin_other.id.as_str(), Confidence::Exact),
            (lib_helper.id.as_str(), Confidence::Exact),
        ]
    );

    // 2. Multi-file bin src/bin/tool/main.rs -> crate::cli::parse().
    let tool_main = find_node(&graph, "src/bin/tool/main.rs", "main");
    let cli_parse = find_node(&graph, "src/bin/tool/cli.rs", "parse");
    assert_eq!(
        edges_from(&graph, &tool_main.id),
        vec![(cli_parse.id.as_str(), Confidence::Exact)]
    );

    // 6 & 8. src/user.rs -> private `use engine::go` via crate:: and super:: (deduped exact),
    // and `use config::Config` does NOT bind to `src/config.rs::Config::builder`.
    let user_fn = find_node(&graph, "src/user.rs", "use_private_and_external");
    let engine_go = find_node(&graph, "src/engine.rs", "go");
    let local_cfg_builder = find_node(&graph, "src/config.rs", "Config::builder");
    assert_eq!(
        edges_from(&graph, &user_fn.id),
        vec![
            (engine_go.id.as_str(), Confidence::Exact),
            (engine_go.id.as_str(), Confidence::Exact),
            ("ext::Config::builder", Confidence::External),
        ]
    );
    assert!(!edges_from(&graph, &user_fn.id)
        .iter()
        .any(|(c, _)| *c == local_cfg_builder.id));

    // 7. Nested inline mod `use inner::nested` and `super::go()` re-export through inline mod.
    let call_nested = find_node(&graph, "src/lib.rs", "outer::call_nested");
    let inner_nested = find_node(&graph, "src/lib.rs", "outer::inner::nested");
    assert_eq!(
        edges_from(&graph, &call_nested.id),
        vec![(inner_nested.id.as_str(), Confidence::Exact)]
    );
    let call_super_re = find_node(&graph, "src/lib.rs", "a::b::call_super_reexport");
    assert_eq!(
        edges_from(&graph, &call_super_re.id),
        vec![(engine_go.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn recheck4_probes_rust_target_layouts_main_lib_separation_and_scope() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src/tests")).expect("create src/tests");
    fs::create_dir_all(dir.path().join("src/cmd")).expect("create src/cmd");
    fs::create_dir_all(dir.path().join("tests/it")).expect("create tests/it");
    fs::create_dir_all(dir.path().join("examples/demo/src")).expect("create examples/demo/src");
    fs::create_dir_all(dir.path().join("crates/examples/src")).expect("create crates/examples/src");

    fs::write(dir.path().join("Cargo.toml"), "[package]\nname = \"app\"\n")
        .expect("write root Cargo.toml");

    // 1. Ordinary unit-test module `src/tests/mod.rs` & `src/tests/deep.rs`, plus `src/cmd/build.rs`,
    // plus `src/toml.rs`, `src/engine.rs`, `src/a.rs`, `src/b.rs`, `src/lib.rs`, `src/main.rs`.
    fs::write(dir.path().join("src/parser.rs"), "pub fn parse() {}\n").expect("write parser.rs");
    fs::write(dir.path().join("src/util.rs"), "pub fn log_it() {}\n").expect("write util.rs");
    fs::write(
        dir.path().join("src/toml.rs"),
        "pub fn from_str(_s: &str) {}\n",
    )
    .expect("write toml.rs");
    fs::write(
        dir.path().join("src/engine.rs"),
        "pub struct E;\nimpl E { pub fn new() -> Self { Self } }\n",
    )
    .expect("write engine.rs");
    fs::write(
        dir.path().join("src/a.rs"),
        "pub struct G;\nimpl G { pub fn new() -> Self { Self } }\n",
    )
    .expect("write a.rs");
    fs::write(
        dir.path().join("src/b.rs"),
        "pub struct G;\nimpl G { pub fn new() -> Self { Self } }\n",
    )
    .expect("write b.rs");

    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
pub mod parser;
pub mod util;
pub mod toml;
pub mod engine;
pub mod a;
pub mod b;
pub mod cmd;
pub mod tests;
pub use a::*;

pub fn root_fn() {}
pub fn run() {}
pub fn only_lib() {}
"#,
    )
    .expect("write lib.rs");

    fs::write(
        dir.path().join("src/main.rs"),
        r#"
fn run() {
    app::run();
}

fn main() {
    crate::run();
    app::run();
    crate::only_lib();
    let _ = app::G::new();
}
"#,
    )
    .expect("write main.rs");

    fs::write(
        dir.path().join("src/tests/mod.rs"),
        "pub mod deep;\npub fn t_mod() { crate::parser::parse(); crate::root_fn(); super::root_fn(); }\n",
    )
    .expect("write src/tests/mod.rs");
    fs::write(
        dir.path().join("src/tests/deep.rs"),
        "pub fn t_deep() { crate::parser::parse(); crate::root_fn(); }\n",
    )
    .expect("write src/tests/deep.rs");

    // 2. `src/cmd/build.rs` is a normal module, NOT a Cargo build script.
    fs::write(
        dir.path().join("src/cmd/build.rs"),
        "pub fn build_cmd() { crate::util::log_it(); crate::root_fn(); }\n",
    )
    .expect("write src/cmd/build.rs");

    // 4 & 5. Mock `E` in `mod tests` must not hijack `E::new()`, and unimported `toml::from_str` / `::toml::from_str` must be external.
    fs::write(
        dir.path().join("src/cmd/mod.rs"),
        r#"
pub mod build;
use crate::engine::E;

pub fn prod() {
    let _ = E::new();
    let _ = toml::from_str("x");
    let _ = ::toml::from_str("x");
}

#[cfg(test)]
mod tests {
    struct E;
    impl E {
        fn new() -> Self { Self }
    }
    fn test_mock() {
        let _ = E::new();
    }
}
"#,
    )
    .expect("write src/cmd/mod.rs");

    // 1b. Multi-file integration test `tests/it/main.rs` + `tests/it/helper.rs` + `tests/it/other.rs`.
    fs::write(dir.path().join("tests/it/other.rs"), "pub fn o() {}\n")
        .expect("write tests/it/other.rs");
    fs::write(
        dir.path().join("tests/it/main.rs"),
        "mod helper;\nmod other;\npub fn setup() {}\nfn main() { helper::h(); }\n",
    )
    .expect("write tests/it/main.rs");
    fs::write(
        dir.path().join("tests/it/helper.rs"),
        "pub fn h() { crate::setup(); crate::other::o(); }\n",
    )
    .expect("write tests/it/helper.rs");

    // 1c. Standalone example crate `examples/demo/Cargo.toml` + `examples/demo/src/{main,util}.rs`.
    fs::write(
        dir.path().join("examples/demo/Cargo.toml"),
        "[package]\nname = \"demo\"\n",
    )
    .expect("write examples/demo Cargo.toml");
    fs::write(
        dir.path().join("examples/demo/src/util.rs"),
        "pub fn go() {}\n",
    )
    .expect("write demo util.rs");
    fs::write(
        dir.path().join("examples/demo/src/main.rs"),
        "mod util;\nfn helper() {}\nfn main() { crate::helper(); crate::util::go(); }\n",
    )
    .expect("write demo main.rs");

    // 1d. Workspace member named `examples`: `crates/examples/src/{lib,util}.rs`.
    fs::write(
        dir.path().join("crates/examples/Cargo.toml"),
        "[package]\nname = \"examples\"\n",
    )
    .expect("write crates/examples Cargo.toml");
    fs::write(
        dir.path().join("crates/examples/src/util.rs"),
        "pub fn go() {}\n",
    )
    .expect("write crates/examples util.rs");
    fs::write(
        dir.path().join("crates/examples/src/lib.rs"),
        "pub mod util;\npub fn helper() {}\npub fn run() { crate::helper(); crate::util::go(); }\n",
    )
    .expect("write crates/examples lib.rs");

    let graph = scan_no_cache(&dir);

    // 1a. src/tests/{mod,deep}.rs
    let parser_parse = find_node(&graph, "src/parser.rs", "parse");
    let root_fn = find_node(&graph, "src/lib.rs", "root_fn");
    let t_mod = find_node(&graph, "src/tests/mod.rs", "t_mod");
    let t_deep = find_node(&graph, "src/tests/deep.rs", "t_deep");
    assert_eq!(
        edges_from(&graph, &t_mod.id),
        vec![
            (parser_parse.id.as_str(), Confidence::Exact),
            (root_fn.id.as_str(), Confidence::Exact),
            (root_fn.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&graph, &t_deep.id),
        vec![
            (parser_parse.id.as_str(), Confidence::Exact),
            (root_fn.id.as_str(), Confidence::Exact),
        ]
    );

    // 1b. tests/it/helper.rs -> tests/it/main.rs::setup & tests/it/other.rs::o
    let it_h = find_node(&graph, "tests/it/helper.rs", "h");
    let it_setup = find_node(&graph, "tests/it/main.rs", "setup");
    let it_o = find_node(&graph, "tests/it/other.rs", "o");
    assert_eq!(
        edges_from(&graph, &it_h.id),
        vec![
            (it_setup.id.as_str(), Confidence::Exact),
            (it_o.id.as_str(), Confidence::Exact),
        ]
    );

    // 1c. examples/demo/src/main.rs
    let demo_main = find_node(&graph, "examples/demo/src/main.rs", "main");
    let demo_helper = find_node(&graph, "examples/demo/src/main.rs", "helper");
    let demo_go = find_node(&graph, "examples/demo/src/util.rs", "go");
    assert_eq!(
        edges_from(&graph, &demo_main.id),
        vec![
            (demo_helper.id.as_str(), Confidence::Exact),
            (demo_go.id.as_str(), Confidence::Exact),
        ]
    );

    // 1d. crates/examples/src/lib.rs
    let ex_run = find_node(&graph, "crates/examples/src/lib.rs", "run");
    let ex_helper = find_node(&graph, "crates/examples/src/lib.rs", "helper");
    let ex_go = find_node(&graph, "crates/examples/src/util.rs", "go");
    assert_eq!(
        edges_from(&graph, &ex_run.id),
        vec![
            (ex_helper.id.as_str(), Confidence::Exact),
            (ex_go.id.as_str(), Confidence::Exact),
        ]
    );

    // 2. src/cmd/build.rs
    let build_cmd = find_node(&graph, "src/cmd/build.rs", "build_cmd");
    let log_it = find_node(&graph, "src/util.rs", "log_it");
    assert_eq!(
        edges_from(&graph, &build_cmd.id),
        vec![
            (log_it.id.as_str(), Confidence::Exact),
            (root_fn.id.as_str(), Confidence::Exact),
        ]
    );

    // 3 & 7. src/main.rs vs src/lib.rs separation + glob type re-export `app::G::new()`.
    let main_run = find_node(&graph, "src/main.rs", "run");
    let lib_run = find_node(&graph, "src/lib.rs", "run");
    let main_fn = find_node(&graph, "src/main.rs", "main");
    let a_g_new = find_node(&graph, "src/a.rs", "G::new");
    assert_eq!(
        edges_from(&graph, &main_run.id),
        vec![(lib_run.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &main_fn.id),
        vec![
            (main_run.id.as_str(), Confidence::Exact),
            (lib_run.id.as_str(), Confidence::Exact),
            ("ext::crate::only_lib", Confidence::External),
            (a_g_new.id.as_str(), Confidence::Exact),
        ]
    );

    // 4 & 5. prod() calls real engine::E::new (not tests::E::new), and both toml calls are External.
    let prod = find_node(&graph, "src/cmd/mod.rs", "prod");
    let real_e_new = find_node(&graph, "src/engine.rs", "E::new");
    let test_mock = find_node(&graph, "src/cmd/mod.rs", "tests::test_mock");
    let mock_e_new = find_node(&graph, "src/cmd/mod.rs", "tests::E::new");
    assert_eq!(
        edges_from(&graph, &prod.id),
        vec![
            (real_e_new.id.as_str(), Confidence::Exact),
            ("ext::toml::from_str", Confidence::External),
            ("ext::::toml::from_str", Confidence::External),
        ]
    );
    assert_eq!(
        edges_from(&graph, &test_mock.id),
        vec![(mock_e_new.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn recheck5_probes_sibling_test_mods_self_scope_derives_and_inner_imports() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("tests")).expect("create tests");
    fs::create_dir_all(dir.path().join("src/bin/common")).expect("create src/bin/common");
    fs::create_dir_all(dir.path().join("src/inner")).expect("create src/inner");
    fs::create_dir_all(dir.path().join("crates/x/src")).expect("create crates/x/src");
    fs::create_dir_all(dir.path().join("crates/y/src")).expect("create crates/y/src");

    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"dapp\"\n",
    )
    .expect("write Cargo.toml");

    // 1. Sibling helper file under `tests/` (`tests/helper.rs` used by `tests/it.rs`).
    fs::write(dir.path().join("tests/helper.rs"), "pub fn setup() {}\n")
        .expect("write tests/helper.rs");
    fs::write(
        dir.path().join("tests/it.rs"),
        r#"
mod helper;
use crate::helper::setup;

fn t() {
    setup();
    crate::helper::setup();
    helper::setup();
}
"#,
    )
    .expect("write tests/it.rs");

    // 2. Mock `S` in `mod tests` must NOT hijack `self.go()` / `Self::mk()` in production `S`.
    fs::write(
        dir.path().join("src/split_impl.rs"),
        "impl S {\n    pub fn go(&self) {}\n    pub fn mk() -> Self { Self }\n}\n",
    )
    .expect("write split_impl.rs");
    fs::write(
        dir.path().join("src/split.rs"),
        r#"
pub struct S;
impl S {
    pub fn run(&self) {
        self.go();
        let _ = Self::mk();
    }
}

#[cfg(test)]
mod tests {
    struct S;
    impl S {
        fn go(&self) {}
        fn mk() -> Self { Self }
    }
}
"#,
    )
    .expect("write split.rs");

    // 3. Derived `Default` / `Clone` on `crates/x`'s `Config` must NOT bind to `crates/y`'s `Config` as Exact.
    fs::write(
        dir.path().join("crates/x/Cargo.toml"),
        "[package]\nname = \"crate_x\"\n",
    )
    .expect("write crate_x Cargo.toml");
    fs::write(
        dir.path().join("crates/x/src/lib.rs"),
        r#"
#[derive(Default, Clone)]
pub struct Config;
impl Config {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn dup(&self) -> Self {
        self.clone()
    }
}
"#,
    )
    .expect("write crate_x lib.rs");

    fs::write(
        dir.path().join("crates/y/Cargo.toml"),
        "[package]\nname = \"crate_y\"\n",
    )
    .expect("write crate_y Cargo.toml");
    fs::write(
        dir.path().join("crates/y/src/lib.rs"),
        r#"
pub struct Config;
impl Config {
    pub fn default() -> Self { Self }
    pub fn clone(&self) -> Self { Self }
}
"#,
    )
    .expect("write crate_y lib.rs");

    // 4. Inner `mod tests` import overrides outer file import (both project mock and external crate).
    fs::write(dir.path().join("src/eng.rs"), "pub fn go() {}\n").expect("write eng.rs");
    fs::write(dir.path().join("src/mock.rs"), "pub fn go() {}\n").expect("write mock.rs");
    fs::write(
        dir.path().join("src/shadow.rs"),
        r#"
use crate::eng::go;

pub fn prod() {
    go();
}

#[cfg(test)]
mod tests {
    use crate::mock::go;
    fn t_mock() {
        go();
    }
}

#[cfg(test)]
mod ext_tests {
    use some_ext::go;
    fn t_ext() {
        go();
    }
}
"#,
    )
    .expect("write shadow.rs");

    // 5. Shared helper dir under `src/bin/common/` without `main.rs`.
    fs::write(dir.path().join("src/bin/common/mod.rs"), "pub mod b;\n")
        .expect("write bin/common/mod.rs");
    fs::write(dir.path().join("src/bin/common/b.rs"), "pub fn fb() {}\n")
        .expect("write bin/common/b.rs");
    fs::write(
        dir.path().join("src/bin/one.rs"),
        "mod common;\nuse ::dapp::shared;\nfn main() { crate::common::b::fb(); shared(); }\n",
    )
    .expect("write bin/one.rs");

    // 6. Leading `::` in `use ::dapp::shared` and type behind re-exported module `pub use inner::api; crate::api::Client::new()`.
    fs::write(
        dir.path().join("src/inner/api.rs"),
        "pub struct Client;\nimpl Client { pub fn new() -> Self { Self } }\n",
    )
    .expect("write inner/api.rs");
    fs::write(dir.path().join("src/inner/mod.rs"), "pub mod api;\n").expect("write inner/mod.rs");
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
pub mod inner;
pub mod eng;
pub mod mock;
pub mod split;
pub mod split_impl;
pub mod shadow;
pub use inner::api;

pub fn shared() {
    let _ = crate::api::Client::new();
}
"#,
    )
    .expect("write src/lib.rs");

    let graph = scan_no_cache(&dir);

    // 1. tests/it.rs -> tests/helper.rs::setup (all 3 Exact!).
    let it_t = find_node(&graph, "tests/it.rs", "t");
    let helper_setup = find_node(&graph, "tests/helper.rs", "setup");
    assert_eq!(
        edges_from(&graph, &it_t.id),
        vec![
            (helper_setup.id.as_str(), Confidence::Exact),
            (helper_setup.id.as_str(), Confidence::Exact),
            (helper_setup.id.as_str(), Confidence::Exact),
        ]
    );

    // 2. split.rs S::run calls split_impl.rs S::go & S::mk (Heuristic), NOT tests::S::go / tests::S::mk.
    let s_run = find_node(&graph, "src/split.rs", "S::run");
    let real_go = find_node(&graph, "src/split_impl.rs", "S::go");
    let real_mk = find_node(&graph, "src/split_impl.rs", "S::mk");
    let mock_go = find_node(&graph, "src/split.rs", "tests::S::go");
    let mock_mk = find_node(&graph, "src/split.rs", "tests::S::mk");
    assert_eq!(
        edges_from(&graph, &s_run.id),
        vec![
            (real_go.id.as_str(), Confidence::Heuristic),
            (real_mk.id.as_str(), Confidence::Heuristic),
        ]
    );
    assert!(!edges_from(&graph, &s_run.id)
        .iter()
        .any(|(c, _)| *c == mock_go.id || *c == mock_mk.id));

    // 3. crates/x Config::new & Config::dup must NOT get Exact edges to crates/y Config.
    let x_new = find_node(&graph, "crates/x/src/lib.rs", "Config::new");
    let x_dup = find_node(&graph, "crates/x/src/lib.rs", "Config::dup");
    assert!(edges_from(&graph, &x_new.id)
        .iter()
        .all(|(_, c)| *c != Confidence::Exact));
    assert!(edges_from(&graph, &x_dup.id)
        .iter()
        .all(|(_, c)| *c != Confidence::Exact));

    // 4. Inner `mod tests` and `mod ext_tests` imports shadow outer `use crate::eng::go`.
    let shadow_prod = find_node(&graph, "src/shadow.rs", "prod");
    let t_mock = find_node(&graph, "src/shadow.rs", "tests::t_mock");
    let t_ext = find_node(&graph, "src/shadow.rs", "ext_tests::t_ext");
    let eng_go = find_node(&graph, "src/eng.rs", "go");
    let mock_go_fn = find_node(&graph, "src/mock.rs", "go");
    assert_eq!(
        edges_from(&graph, &shadow_prod.id),
        vec![(eng_go.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &t_mock.id),
        vec![(mock_go_fn.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &t_ext.id),
        vec![("ext::go", Confidence::External)]
    );

    // 5 & 6. src/bin/one.rs calls `crate::common::b::fb()` and `::dapp::shared`, and `shared()` calls `crate::api::Client::new()`.
    let bin_one = find_node(&graph, "src/bin/one.rs", "main");
    let common_fb = find_node(&graph, "src/bin/common/b.rs", "fb");
    let lib_shared = find_node(&graph, "src/lib.rs", "shared");
    let api_client_new = find_node(&graph, "src/inner/api.rs", "Client::new");
    assert_eq!(
        edges_from(&graph, &bin_one.id),
        vec![
            (common_fb.id.as_str(), Confidence::Exact),
            (lib_shared.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&graph, &lib_shared.id),
        vec![(api_client_new.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn recheck6_probes_inline_split_impl_inner_globs_reexports_and_chained_use() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src/inner")).expect("create src/inner");
    fs::create_dir_all(dir.path().join("crates/cx/src")).expect("create crates/cx/src");
    fs::create_dir_all(dir.path().join("crates/cy/src")).expect("create crates/cy/src");

    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"r6app\"\n",
    )
    .expect("write Cargo.toml");

    // 1. Same-file split impl inside inline `mod imp` (no own `struct Sock`), with rival `Sock` in `src/other.rs`.
    fs::write(
        dir.path().join("src/other.rs"),
        "pub struct Sock;\nimpl Sock { pub fn raw_open(&self) {} pub fn mk() -> Self { Self } }\n",
    )
    .expect("write src/other.rs");
    fs::write(
        dir.path().join("src/c.rs"),
        r#"
pub struct Sock;
impl Sock {
    pub fn open(&self) {
        self.raw_open();
        let _ = Self::mk();
    }
}

mod imp {
    use super::Sock;
    impl Sock {
        pub fn raw_open(&self) {}
        pub fn mk() -> Self { Self }
    }
}
"#,
    )
    .expect("write src/c.rs");

    // 2. Outer named imports (`use crate::eng::{go, Client}`) vs inner glob (`mod tests { use crate::mock::*; }`)
    // plus nested `mod tests { fn go(){} mod deep { use super::*; fn tg() { go(); } } }`
    // plus outer external `use tokio::go;` vs inner `use crate::mock::*;`.
    fs::write(
        dir.path().join("src/eng.rs"),
        "pub fn go() {}\npub struct Client;\nimpl Client { pub fn new() -> Self { Self } }\n",
    )
    .expect("write src/eng.rs");
    fs::write(
        dir.path().join("src/mock.rs"),
        "pub fn go() {}\npub struct Client;\nimpl Client { pub fn new() -> Self { Self } }\n",
    )
    .expect("write src/mock.rs");
    fs::write(
        dir.path().join("src/globs.rs"),
        r#"
use crate::eng::{go, Client};

pub fn prod() {
    go();
    let _ = Client::new();
}

mod tests {
    use crate::mock::*;
    fn t_fn() {
        go();
    }
    fn t_ty() {
        let _ = Client::new();
    }
}

mod nested_mod {
    fn go() {}
    mod deep {
        use super::*;
        fn tg() {
            go();
        }
    }
}
"#,
    )
    .expect("write src/globs.rs");

    fs::write(
        dir.path().join("src/ext_outer.rs"),
        r#"
use tokio::go;

mod tests {
    use crate::mock::*;
    fn t_mock_over_ext() {
        go();
    }
}
"#,
    )
    .expect("write src/ext_outer.rs");

    // 3, 4, 6: glob intermediate re-export (`pub use inner::*;`), inline mod re-export (`pub mod inl`),
    // `src/srcmap.rs` split impl (`crate_prefix_of_mod_path` must not match `src/src`),
    // and chained `use crate::eng; use eng::Client; Client::new()`.
    fs::write(
        dir.path().join("src/inner/api.rs"),
        "pub struct Client;\nimpl Client { pub fn new() -> Self { Self } }\n",
    )
    .expect("write src/inner/api.rs");
    fs::write(dir.path().join("src/inner/mod.rs"), "pub mod api;\n")
        .expect("write src/inner/mod.rs");
    fs::write(dir.path().join("src/srcmap.rs"), "pub struct M;\n").expect("write src/srcmap.rs");
    fs::write(
        dir.path().join("src/srcmap_impl.rs"),
        "use crate::srcmap::M;\nimpl M { pub fn build() {} }\n",
    )
    .expect("write src/srcmap_impl.rs");
    fs::write(
        dir.path().join("src/chained.rs"),
        "use crate::eng;\nuse eng::Client;\npub fn call_chained() { let _ = Client::new(); }\n",
    )
    .expect("write src/chained.rs");
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
pub mod c;
pub mod other;
pub mod eng;
pub mod mock;
pub mod globs;
pub mod ext_outer;
pub mod inner;
pub mod srcmap;
pub mod srcmap_impl;
pub mod chained;
pub use inner::*;

pub mod inl {
    pub use crate::inner::api;
}

pub fn check_reexports() {
    let _ = crate::api::Client::new();
    let _ = crate::inl::api::Client::new();
    crate::srcmap::M::build();
}
"#,
    )
    .expect("write src/lib.rs");

    // 5. Cross-crate `Self::default()` / `self.clone()` stays crate-scoped (does NOT link crate_cx to crate_cy).
    fs::write(
        dir.path().join("crates/cx/Cargo.toml"),
        "[package]\nname = \"cx\"\n",
    )
    .expect("write cx Cargo.toml");
    fs::write(
        dir.path().join("crates/cx/src/lib.rs"),
        "#[derive(Default, Clone)]\npub struct Cfg;\nimpl Cfg { pub fn mk() -> Self { Self::default() } pub fn dup(&self) -> Self { self.clone() } }\n",
    )
    .expect("write cx lib.rs");
    fs::write(
        dir.path().join("crates/cy/Cargo.toml"),
        "[package]\nname = \"cy\"\n",
    )
    .expect("write cy Cargo.toml");
    fs::write(
        dir.path().join("crates/cy/src/lib.rs"),
        "pub struct Cfg;\nimpl Cfg { pub fn default() -> Self { Self } pub fn clone(&self) -> Self { Self } }\n",
    )
    .expect("write cy lib.rs");

    let graph = scan_no_cache(&dir);

    // 1. c.rs Sock::open links to c.rs imp::Sock::{raw_open, mk}, NOT src/other.rs::Sock.
    let sock_open = find_node(&graph, "src/c.rs", "Sock::open");
    let imp_raw_open = find_node(&graph, "src/c.rs", "imp::Sock::raw_open");
    let imp_mk = find_node(&graph, "src/c.rs", "imp::Sock::mk");
    let other_raw = find_node(&graph, "src/other.rs", "Sock::raw_open");
    assert_eq!(
        edges_from(&graph, &sock_open.id),
        vec![
            (imp_raw_open.id.as_str(), Confidence::Heuristic),
            (imp_mk.id.as_str(), Confidence::Heuristic),
        ]
    );
    assert!(!edges_from(&graph, &sock_open.id)
        .iter()
        .any(|(c, _)| *c == other_raw.id));

    // 2. Inner globs override outer named/external imports for both functions and types.
    let t_fn = find_node(&graph, "src/globs.rs", "tests::t_fn");
    let t_ty = find_node(&graph, "src/globs.rs", "tests::t_ty");
    let mock_go = find_node(&graph, "src/mock.rs", "go");
    let mock_client_new = find_node(&graph, "src/mock.rs", "Client::new");
    assert_eq!(
        edges_from(&graph, &t_fn.id),
        vec![(mock_go.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &t_ty.id),
        vec![(mock_client_new.id.as_str(), Confidence::Exact)]
    );

    let tg = find_node(&graph, "src/globs.rs", "nested_mod::deep::tg");
    let nested_go = find_node(&graph, "src/globs.rs", "nested_mod::go");
    assert_eq!(
        edges_from(&graph, &tg.id),
        vec![(nested_go.id.as_str(), Confidence::Exact)]
    );

    let t_mock_over_ext = find_node(&graph, "src/ext_outer.rs", "tests::t_mock_over_ext");
    assert_eq!(
        edges_from(&graph, &t_mock_over_ext.id),
        vec![(mock_go.id.as_str(), Confidence::Exact)]
    );

    // 3 & 4. Glob intermediate re-export, inline mod re-export, and src/srcmap.rs split impl.
    let check_re = find_node(&graph, "src/lib.rs", "check_reexports");
    let api_client_new = find_node(&graph, "src/inner/api.rs", "Client::new");
    let srcmap_build = find_node(&graph, "src/srcmap_impl.rs", "M::build");
    assert_eq!(
        edges_from(&graph, &check_re.id),
        vec![
            (api_client_new.id.as_str(), Confidence::Exact),
            (api_client_new.id.as_str(), Confidence::Exact),
            (srcmap_build.id.as_str(), Confidence::Heuristic),
        ]
    );

    // 5. cx Cfg::{mk, dup} do NOT link to cy Cfg::{default, clone}.
    let cx_mk = find_node(&graph, "crates/cx/src/lib.rs", "Cfg::mk");
    let cx_dup = find_node(&graph, "crates/cx/src/lib.rs", "Cfg::dup");
    let cy_def = find_node(&graph, "crates/cy/src/lib.rs", "Cfg::default");
    let cy_clone = find_node(&graph, "crates/cy/src/lib.rs", "Cfg::clone");
    assert!(!edges_from(&graph, &cx_mk.id)
        .iter()
        .any(|(c, _)| *c == cy_def.id));
    assert!(!edges_from(&graph, &cx_dup.id)
        .iter()
        .any(|(c, _)| *c == cy_clone.id));

    // 6. Chained `use crate::eng; use eng::Client; Client::new()`.
    let call_chained = find_node(&graph, "src/chained.rs", "call_chained");
    let eng_client_new = find_node(&graph, "src/eng.rs", "Client::new");
    assert_eq!(
        edges_from(&graph, &call_chained.id),
        vec![(eng_client_new.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn recheck7_probes_glob_perf_super_externals_chained_externals_and_child_to_parent_impl() {
    use std::time::Instant;

    // 1. Performance regression: 24 modules mutually glob-importing `crate::*` and calling unresolved paths.
    let perf_dir = TempDir::new().expect("perf temp dir");
    fs::create_dir_all(perf_dir.path().join("src")).expect("create perf src");
    let mut lib_rs = String::new();
    for i in 0..24 {
        lib_rs.push_str(&format!("pub mod m{i};\npub use m{i}::*;\n"));
        fs::write(
            perf_dir.path().join(format!("src/m{i}.rs")),
            format!(
                "use crate::*;\npub fn f{i}() {{ Missing::a::b(); let _: Vec<u8> = Vec::<u8>::new(); }}\n"
            ),
        )
        .expect("write m{i}.rs");
    }
    fs::write(perf_dir.path().join("src/lib.rs"), lib_rs).expect("write perf lib.rs");

    let start = Instant::now();
    let perf_graph = scan_no_cache(&perf_dir);
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs_f64() < 2.0,
        "24 mutual glob modules took {:.2}s (expected < 2.0s)",
        elapsed.as_secs_f64()
    );
    assert!(perf_graph.nodes.iter().any(|n| n.name == "f0"));

    // 2, 3, 4, 5: functional probes
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src")).expect("create src");
    fs::create_dir_all(dir.path().join("tests")).expect("create tests");
    fs::write(dir.path().join("Cargo.toml"), "[package]\nname = \"r7\"\n")
        .expect("write Cargo.toml");

    // Rival project functions/types that share external names.
    fs::write(
        dir.path().join("src/own.rs"),
        r#"
pub fn spawn() {}
pub struct Command;
impl Command { pub fn new() {} }
pub struct Regex;
impl Regex { pub fn new() {} }
pub struct Mutex;
impl Mutex { pub fn new() {} }
pub struct Ctx;
impl Ctx { pub fn default() -> Self { Self } }
"#,
    )
    .expect("write src/own.rs");

    // 2 & 3: `use super::*` preserving outer external imports, and external chained `use`.
    fs::write(
        dir.path().join("src/ext_cases.rs"),
        r#"
use std::process::Command;
use tokio::spawn;
use regex::{self, Regex};
use tokio::sync;
use sync::Mutex;

pub fn outer_calls() {
    Command::new();
    spawn();
    Regex::new();
    Mutex::new();
}

#[cfg(test)]
mod tests {
    use super::*;
    fn t_super_ext() {
        Command::new();
        spawn();
    }
}
"#,
    )
    .expect("write src/ext_cases.rs");

    // 4: Child-to-parent split impl `mod imp { impl super::Sock { fn go() { self.flush_it(); } } }`
    // with a rival `Pipe::flush_it` in the same crate.
    fs::write(
        dir.path().join("src/pipe.rs"),
        "pub struct Pipe;\nimpl Pipe { pub fn flush_it(&self) {} }\n",
    )
    .expect("write src/pipe.rs");
    fs::write(
        dir.path().join("src/sock.rs"),
        r#"
pub struct Sock;
impl Sock {
    pub fn flush_it(&self) {}
}

mod imp {
    impl super::Sock {
        pub fn go(&self) {
            self.flush_it();
        }
    }
}
"#,
    )
    .expect("write src/sock.rs");

    fs::write(
        dir.path().join("src/lib.rs"),
        "pub mod own;\npub mod ext_cases;\npub mod pipe;\npub mod sock;\n",
    )
    .expect("write src/lib.rs");

    // 5: `tests/common.rs` derived `Ctx::default()` must NOT match `src/own.rs::Ctx::default`.
    fs::write(
        dir.path().join("tests/common.rs"),
        "#[derive(Default)]\npub struct Ctx;\n",
    )
    .expect("write tests/common.rs");
    fs::write(
        dir.path().join("tests/it.rs"),
        "mod common;\nfn it() { let _ = common::Ctx::default(); }\n",
    )
    .expect("write tests/it.rs");

    let graph = scan_no_cache(&dir);

    // 2. `tests::t_super_ext` must be External, NOT linked to `src/own.rs`.
    let t_super_ext = find_node(&graph, "src/ext_cases.rs", "tests::t_super_ext");
    assert_eq!(
        edges_from(&graph, &t_super_ext.id),
        vec![
            ("ext::Command::new", Confidence::External),
            ("ext::spawn", Confidence::External),
        ]
    );

    // 3. `outer_calls` must have all External edges (regex::{self, Regex} & tokio::sync -> sync::Mutex).
    let outer_calls = find_node(&graph, "src/ext_cases.rs", "outer_calls");
    assert!(
        edges_from(&graph, &outer_calls.id)
            .iter()
            .all(|(_, c)| *c == Confidence::External),
        "outer_calls had non-external edges: {:?}",
        edges_from(&graph, &outer_calls.id)
    );

    // 4. `imp::Sock::go` links ONLY to `Sock::flush_it` (NOT `Pipe::flush_it`).
    let imp_go = find_node(&graph, "src/sock.rs", "imp::Sock::go");
    let sock_flush = find_node(&graph, "src/sock.rs", "Sock::flush_it");
    let pipe_flush = find_node(&graph, "src/pipe.rs", "Pipe::flush_it");
    assert_eq!(
        edges_from(&graph, &imp_go.id),
        vec![(sock_flush.id.as_str(), Confidence::Heuristic)]
    );
    assert!(!edges_from(&graph, &imp_go.id)
        .iter()
        .any(|(c, _)| *c == pipe_flush.id));

    // 5. `tests/it.rs::it` calling `common::Ctx::default()` must NOT link to `src/own.rs::Ctx::default`.
    let tests_it = find_node(&graph, "tests/it.rs", "it");
    let own_ctx_default = find_node(&graph, "src/own.rs", "Ctx::default");
    assert!(!edges_from(&graph, &tests_it.id)
        .iter()
        .any(|(c, _)| *c == own_ctx_default.id));
}

#[test]
fn recheck8_probes_bare_glob_perf_env_namespace_multihop_ext_and_inline_self() {
    use std::time::Instant;

    // 1. Bare unresolved calls + macros (`Ok`, `Some`, `Err`, `println!`) across 50 mutual-glob modules.
    let perf_dir = TempDir::new().expect("perf temp dir");
    fs::create_dir_all(perf_dir.path().join("src")).expect("create perf src");
    let mut lib_rs = String::new();
    for i in 0..50 {
        lib_rs.push_str(&format!("pub mod m{i};\npub use m{i}::*;\n"));
        let mut body = String::from("use crate::*;\n");
        for j in 0..10 {
            body.push_str(&format!(
                "pub fn f{i}_{j}(x: i32) -> Result<Option<i32>, i32> {{ println!(\"{{}}\", x); if x == 0 {{ Err(x) }} else {{ Ok(Some(x)) }} }}\n"
            ));
        }
        fs::write(perf_dir.path().join(format!("src/m{i}.rs")), body).expect("write m{i}.rs");
    }
    fs::write(perf_dir.path().join("src/lib.rs"), lib_rs).expect("write perf lib.rs");

    let start = Instant::now();
    let perf_graph = scan_no_cache(&perf_dir);
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs_f64() < 2.0,
        "50 mutual glob modules with bare calls took {:.2}s (expected < 2.0s)",
        elapsed.as_secs_f64()
    );
    assert!(perf_graph.nodes.iter().any(|n| n.name == "f0_0"));

    // 2, 3, 5: local fn sharing name with imported module (`use std::env; fn env()`),
    // multi-hop glob external imports (`prelude` + nested `mod unix`), and inline `self::` isolation.
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src/net")).expect("create src/net");
    fs::write(dir.path().join("Cargo.toml"), "[package]\nname = \"r8\"\n")
        .expect("write Cargo.toml");

    fs::write(
        dir.path().join("src/own.rs"),
        "pub fn spawn() {}\npub struct Command;\nimpl Command { pub fn new() {} }\n",
    )
    .expect("write src/own.rs");
    fs::write(
        dir.path().join("src/prelude.rs"),
        "pub use std::process::Command;\npub use tokio::spawn;\n",
    )
    .expect("write src/prelude.rs");
    fs::write(
        dir.path().join("src/net/api.rs"),
        "pub struct C;\nimpl C { pub fn new() {} }\n",
    )
    .expect("write src/net/api.rs");
    fs::write(
        dir.path().join("src/cases.rs"),
        r#"
use std::env;
use crate::prelude::*;

fn env() {}

#[cfg(test)]
mod tests {
    use super::*;
    fn t_local_env() {
        env();
    }
    fn t_prelude_ext() {
        Command::new();
        spawn();
    }
    mod unix {
        use super::*;
        fn t_nested_ext() {
            Command::new();
            spawn();
        }
    }
}
"#,
    )
    .expect("write src/cases.rs");
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
pub mod own;
pub mod prelude;
pub mod net;
pub mod cases;

pub mod inl {
    pub use self::net::*;
    pub mod net {
        pub mod api {
            pub struct C;
            impl C {
                pub fn new() {}
            }
        }
    }
}

pub fn call_inl() {
    crate::inl::api::C::new();
}
"#,
    )
    .expect("write src/lib.rs");

    let graph = scan_no_cache(&dir);

    // 2. `tests::t_local_env` resolves Exact to `src/cases.rs::env` despite `use std::env;`.
    let t_local_env = find_node(&graph, "src/cases.rs", "tests::t_local_env");
    let local_env = find_node(&graph, "src/cases.rs", "env");
    assert_eq!(
        edges_from(&graph, &t_local_env.id),
        vec![(local_env.id.as_str(), Confidence::Exact)]
    );

    // 3. Multi-hop glob external imports (`prelude` + nested `unix`) stay External, NOT `src/own.rs`.
    let t_prelude_ext = find_node(&graph, "src/cases.rs", "tests::t_prelude_ext");
    let t_nested_ext = find_node(&graph, "src/cases.rs", "tests::unix::t_nested_ext");
    assert_eq!(
        edges_from(&graph, &t_prelude_ext.id),
        vec![
            ("ext::Command::new", Confidence::External),
            ("ext::spawn", Confidence::External),
        ]
    );
    assert_eq!(
        edges_from(&graph, &t_nested_ext.id),
        vec![
            ("ext::Command::new", Confidence::External),
            ("ext::spawn", Confidence::External),
        ]
    );

    // 5. `call_inl` must NOT wrongly resolve `Exact` to `src/net/api.rs::C::new`.
    let call_inl = find_node(&graph, "src/lib.rs", "call_inl");
    let wrong_net_c = find_node(&graph, "src/net/api.rs", "C::new");
    assert!(!edges_from(&graph, &call_inl.id)
        .iter()
        .any(|(c, conf)| *c == wrong_net_c.id && *conf == Confidence::Exact));
}

#[test]
fn recheck9_probes_two_glob_modules_external_shadowing_and_real_glob_perf() {
    use std::time::Instant;

    // 1. Performance test: 50 modules mutually glob-reexported from lib.rs, each with 100 functions
    // making 2 real cross-module calls (10,000 resolved cross-module calls via globs).
    let perf_dir = TempDir::new().expect("perf dir");
    fs::create_dir_all(perf_dir.path().join("src")).expect("create perf src");
    let mut lib_rs = String::new();
    for i in 0..50 {
        lib_rs.push_str(&format!("pub mod m{i};\npub use m{i}::*;\n"));
        let next1 = (i + 1) % 50;
        let next2 = (i + 7) % 50;
        let mut body = String::from("use crate::*;\n");
        for j in 0..100 {
            body.push_str(&format!(
                "pub fn f{i}_{j}() {{ f{next1}_{j}(); f{next2}_{j}(); }}\n"
            ));
        }
        fs::write(perf_dir.path().join(format!("src/m{i}.rs")), body).expect("write m{i}.rs");
    }
    fs::write(perf_dir.path().join("src/lib.rs"), lib_rs).expect("write perf lib.rs");

    let start = Instant::now();
    let perf_graph = scan_no_cache(&perf_dir);
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs_f64() < 3.0,
        "50x100 mutual-glob real calls took {:.2}s (expected < 3.0s)",
        elapsed.as_secs_f64()
    );
    let f0_0 = find_node(&perf_graph, "src/m0.rs", "f0_0");
    let f1_0 = find_node(&perf_graph, "src/m1.rs", "f1_0");
    let f7_0 = find_node(&perf_graph, "src/m7.rs", "f7_0");
    assert_eq!(
        edges_from(&perf_graph, &f0_0.id),
        vec![
            (f1_0.id.as_str(), Confidence::Exact),
            (f7_0.id.as_str(), Confidence::Exact),
        ]
    );

    // 2. Functional probes for Case A, Case B, Fix #2 (external shadowing sibling glob), and inline prelude.
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src/support")).expect("create src/support");
    fs::write(dir.path().join("Cargo.toml"), "[package]\nname = \"r9\"\n")
        .expect("write Cargo.toml");

    // Case A: `use crate::support::*; mod tests { use super::*; fn t() { helpers::go(); } }`
    fs::write(dir.path().join("src/support/mod.rs"), "pub mod helpers;\n")
        .expect("write support/mod.rs");
    fs::write(
        dir.path().join("src/support/helpers.rs"),
        "pub fn go() {}\n",
    )
    .expect("write support/helpers.rs");

    // Case B: chained prelude `prelude -> base -> net; net::connect()`
    fs::write(dir.path().join("src/net.rs"), "pub fn connect() {}\n").expect("write src/net.rs");
    fs::write(dir.path().join("src/base.rs"), "pub use crate::net;\n").expect("write src/base.rs");
    fs::write(
        dir.path().join("src/prelude.rs"),
        "pub use crate::base::*;\n",
    )
    .expect("write src/prelude.rs");

    // Fix #2: named external imports shadowing sibling globs `use crate::cli::*; use crate::util::*;`.
    fs::write(
        dir.path().join("src/cli.rs"),
        "pub struct Command;\nimpl Command { pub fn new() -> Self { Self } }\n",
    )
    .expect("write src/cli.rs");
    fs::write(dir.path().join("src/util.rs"), "pub fn spawn() {}\n").expect("write src/util.rs");

    fs::write(
        dir.path().join("src/app.rs"),
        r#"
use crate::support::*;
use crate::prelude::*;
use std::process::Command;
use tokio::spawn;
use crate::cli::*;
use crate::util::*;

pub fn direct() {
    helpers::go();
    net::connect();
    Command::new();
    spawn();
}

#[cfg(test)]
mod tests {
    use super::*;
    fn t_two_glob_and_shadow() {
        helpers::go();
        net::connect();
        Command::new();
        spawn();
    }
}

mod inline_case {
    mod prelude {
        pub use tokio::spawn;
    }
    use prelude::*;
    fn t_inline_prelude() {
        spawn();
    }
}
"#,
    )
    .expect("write src/app.rs");

    fs::write(
        dir.path().join("src/lib.rs"),
        "pub mod support;\npub mod net;\npub mod base;\npub mod prelude;\npub mod cli;\npub mod util;\npub mod app;\n",
    )
    .expect("write src/lib.rs");

    let graph = scan_no_cache(&dir);

    let helpers_go = find_node(&graph, "src/support/helpers.rs", "go");
    let net_connect = find_node(&graph, "src/net.rs", "connect");

    let direct = find_node(&graph, "src/app.rs", "direct");
    assert_eq!(
        edges_from(&graph, &direct.id),
        vec![
            (helpers_go.id.as_str(), Confidence::Exact),
            (net_connect.id.as_str(), Confidence::Exact),
            ("ext::Command::new", Confidence::External),
            ("ext::spawn", Confidence::External),
        ]
    );

    let t_fn = find_node(&graph, "src/app.rs", "tests::t_two_glob_and_shadow");
    assert_eq!(
        edges_from(&graph, &t_fn.id),
        vec![
            (helpers_go.id.as_str(), Confidence::Exact),
            (net_connect.id.as_str(), Confidence::Exact),
            ("ext::Command::new", Confidence::External),
            ("ext::spawn", Confidence::External),
        ]
    );

    let t_inline = find_node(&graph, "src/app.rs", "inline_case::t_inline_prelude");
    assert_eq!(
        edges_from(&graph, &t_inline.id),
        vec![("ext::spawn", Confidence::External)]
    );
}

#[test]
fn recheck10_probes_glob_crate_root_filter_type_perf_named_ext_reexports_and_inline_paths() {
    use std::time::Instant;

    // 1. Glob fast-path must filter `lib.rs` vs `main.rs` via `skip_other_crate_root`,
    //    3. Named imports of external re-exports (`use crate::prelude::{Command, spawn}` and `prelude::Command::new()`),
    //    4. Inline prelude via `use self::prelude::*` and `use crate::app::prelude::*`.
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src")).expect("create src");
    fs::create_dir_all(dir.path().join("tests")).expect("create tests");
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"probe\"\n",
    )
    .expect("write Cargo.toml");

    fs::write(
        dir.path().join("src/cli.rs"),
        "pub struct Command;\nimpl Command { pub fn new() -> Self { Self } }\n",
    )
    .expect("write src/cli.rs");
    fs::write(dir.path().join("src/util.rs"), "pub fn spawn() {}\n").expect("write src/util.rs");
    fs::write(
        dir.path().join("src/prelude.rs"),
        "pub use clap::Command;\npub use tokio::spawn;\n",
    )
    .expect("write src/prelude.rs");
    fs::write(
        dir.path().join("src/app.rs"),
        r#"
pub mod prelude {
    pub use tokio::spawn;
}

mod named_reexport {
    use crate::prelude::{Command, spawn};
    pub fn call_named() {
        Command::new();
        spawn();
    }
}

mod qual_reexport {
    use crate::prelude;
    pub fn call_qual() {
        prelude::Command::new();
        prelude::spawn();
    }
}

mod self_inline {
    mod prelude {
        pub use tokio::spawn;
    }
    use self::prelude::*;
    pub fn call_self_prelude() {
        spawn();
    }
}

mod crate_inline {
    use crate::app::prelude::*;
    pub fn call_crate_prelude() {
        spawn();
    }
}
"#,
    )
    .expect("write src/app.rs");
    fs::write(
        dir.path().join("src/lib.rs"),
        "pub mod cli;\npub mod util;\npub mod prelude;\npub mod app;\npub fn run() {}\n",
    )
    .expect("write src/lib.rs");
    fs::write(
        dir.path().join("src/main.rs"),
        "fn run() {}\nfn main() { run(); }\n",
    )
    .expect("write src/main.rs");
    fs::write(
        dir.path().join("tests/it.rs"),
        r#"
use probe::*;
fn t() {
    run();
}
mod m {
    use super::*;
    fn t2() {
        run();
    }
}
"#,
    )
    .expect("write tests/it.rs");

    let graph = scan_no_cache(&dir);

    // 1. Both `t` and `m::t2` resolve Exact ONLY to `src/lib.rs::run` (NOT `src/main.rs::run`).
    let lib_run = find_node(&graph, "src/lib.rs", "run");
    let it_t = find_node(&graph, "tests/it.rs", "t");
    let it_t2 = find_node(&graph, "tests/it.rs", "m::t2");
    assert_eq!(
        edges_from(&graph, &it_t.id),
        vec![(lib_run.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &it_t2.id),
        vec![(lib_run.id.as_str(), Confidence::Exact)]
    );

    // 3. Named and qualified imports of external re-exports stay External (no Heuristic to cli/util).
    let call_named = find_node(&graph, "src/app.rs", "named_reexport::call_named");
    let call_qual = find_node(&graph, "src/app.rs", "qual_reexport::call_qual");
    assert_eq!(
        edges_from(&graph, &call_named.id),
        vec![
            ("ext::Command::new", Confidence::External),
            ("ext::spawn", Confidence::External),
        ]
    );
    assert_eq!(
        edges_from(&graph, &call_qual.id),
        vec![
            ("ext::prelude::Command::new", Confidence::External),
            ("ext::prelude::spawn", Confidence::External),
        ]
    );

    // 4. `use self::prelude::*` and `use crate::app::prelude::*` stay External.
    let call_self_pre = find_node(&graph, "src/app.rs", "self_inline::call_self_prelude");
    let call_crate_pre = find_node(&graph, "src/app.rs", "crate_inline::call_crate_prelude");
    assert_eq!(
        edges_from(&graph, &call_self_pre.id),
        vec![("ext::spawn", Confidence::External)]
    );
    assert_eq!(
        edges_from(&graph, &call_crate_pre.id),
        vec![("ext::spawn", Confidence::External)]
    );

    // 2. Perf regression: 50 mutual-glob modules calling `S{n}::new()` AND bare external `spawn()`
    // while a project struct defines method `fn spawn(&self)`.
    let perf_dir = TempDir::new().expect("perf dir");
    fs::create_dir_all(perf_dir.path().join("src")).expect("create perf src");
    let mut lib_rs = String::from("pub struct Runner;\nimpl Runner { pub fn spawn(&self) {} }\n");
    for i in 0..50 {
        lib_rs.push_str(&format!("pub mod m{i};\npub use m{i}::*;\n"));
        let next1 = (i + 1) % 50;
        let mut body = format!(
            "use crate::*;\npub struct S{i};\nimpl S{i} {{ pub fn new() -> Self {{ Self }} }}\n"
        );
        for j in 0..50 {
            body.push_str(&format!(
                "pub fn f{i}_{j}() {{ let _ = S{next1}::new(); spawn(); }}\n"
            ));
        }
        fs::write(perf_dir.path().join(format!("src/m{i}.rs")), body).expect("write m{i}.rs");
    }
    fs::write(perf_dir.path().join("src/lib.rs"), lib_rs).expect("write perf lib.rs");

    let start = Instant::now();
    let perf_graph = scan_no_cache(&perf_dir);
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs_f64() < 3.0,
        "50x50 mutual-glob type + bare-ext-with-method-name took {:.2}s (expected < 3.0s)",
        elapsed.as_secs_f64()
    );
    let f0_0 = find_node(&perf_graph, "src/m0.rs", "f0_0");
    let s1_new = find_node(&perf_graph, "src/m1.rs", "S1::new");
    assert_eq!(
        edges_from(&perf_graph, &f0_0.id),
        vec![
            (s1_new.id.as_str(), Confidence::Exact),
            ("ext::spawn", Confidence::External),
        ]
    );
}

#[test]
fn recheck11_probes_inline_file_child_path_attr_and_derive_trait_coexistence() {
    // 1. File module inside an inline module (`pub mod server { mod conn; pub use conn::{Conn, start}; }`).
    let dir1 = TempDir::new().expect("temp dir 1");
    fs::create_dir_all(dir1.path().join("src/server")).expect("create src/server");
    fs::create_dir_all(dir1.path().join("tests")).expect("create tests");
    fs::write(
        dir1.path().join("Cargo.toml"),
        "[package]\nname = \"probe\"\n",
    )
    .expect("write Cargo.toml");
    fs::write(
        dir1.path().join("src/server/conn.rs"),
        "pub struct Conn;\nimpl Conn { pub fn new() -> Self { Conn } }\npub fn start() {}\n",
    )
    .expect("write conn.rs");
    fs::write(
        dir1.path().join("src/lib.rs"),
        "pub mod server {\n    mod conn;\n    pub use conn::{Conn, start};\n}\npub use server::{Conn, start};\n",
    )
    .expect("write lib.rs");
    fs::write(
        dir1.path().join("tests/t.rs"),
        "use probe::{Conn, start};\nfn t() { Conn::new(); start(); }\n",
    )
    .expect("write tests/t.rs");
    fs::write(
        dir1.path().join("tests/u.rs"),
        "use probe::server::{Conn, start};\nfn u() { Conn::new(); start(); }\n",
    )
    .expect("write tests/u.rs");
    fs::write(
        dir1.path().join("tests/v.rs"),
        "use probe::*;\nfn v() { Conn::new(); start(); }\n",
    )
    .expect("write tests/v.rs");

    let g1 = scan_no_cache(&dir1);
    let conn_new = find_node(&g1, "src/server/conn.rs", "Conn::new");
    let conn_start = find_node(&g1, "src/server/conn.rs", "start");
    for (file, func) in [
        ("tests/t.rs", "t"),
        ("tests/u.rs", "u"),
        ("tests/v.rs", "v"),
    ] {
        let caller = find_node(&g1, file, func);
        assert_eq!(
            edges_from(&g1, &caller.id),
            vec![
                (conn_new.id.as_str(), Confidence::Exact),
                (conn_start.id.as_str(), Confidence::Exact),
            ],
            "failed for {file}::{func}"
        );
    }

    // 2. `#[path = "linux.rs"] mod internal; pub use internal::It;`
    let dir2 = TempDir::new().expect("temp dir 2");
    fs::create_dir_all(dir2.path().join("src/iter")).expect("create src/iter");
    fs::create_dir_all(dir2.path().join("tests")).expect("create tests");
    fs::write(
        dir2.path().join("Cargo.toml"),
        "[package]\nname = \"probe\"\n",
    )
    .expect("write Cargo.toml");
    fs::write(
        dir2.path().join("src/iter/linux.rs"),
        "pub struct It;\nimpl It { pub fn new() -> Self { It } }\n",
    )
    .expect("write linux.rs");
    fs::write(
        dir2.path().join("src/iter/mod.rs"),
        "#[path = \"linux.rs\"]\nmod internal;\npub use internal::It;\n",
    )
    .expect("write iter/mod.rs");
    fs::write(
        dir2.path().join("src/lib.rs"),
        "mod iter;\npub use iter::It;\n",
    )
    .expect("write lib.rs");
    fs::write(
        dir2.path().join("tests/t.rs"),
        "use probe::It;\nfn t() { It::new(); }\n",
    )
    .expect("write tests/t.rs");

    let g2 = scan_no_cache(&dir2);
    let it_new = find_node(&g2, "src/iter/linux.rs", "It::new");
    let t2 = find_node(&g2, "tests/t.rs", "t");
    assert_eq!(
        edges_from(&g2, &t2.id),
        vec![(it_new.id.as_str(), Confidence::Exact)]
    );

    // 3. Trait + derive macro coexistence (both glob `pub use zeroable::*;` and named `pub use zeroable::Zeroable;`).
    for use_line in ["pub use zeroable::*;", "pub use zeroable::Zeroable;"] {
        let dir3 = TempDir::new().expect("temp dir 3");
        fs::create_dir_all(dir3.path().join("src")).expect("create src");
        fs::create_dir_all(dir3.path().join("tests")).expect("create tests");
        fs::write(
            dir3.path().join("Cargo.toml"),
            "[package]\nname = \"probe\"\n",
        )
        .expect("write Cargo.toml");
        fs::write(
            dir3.path().join("src/zeroable.rs"),
            "pub trait Zeroable: Sized { fn zeroed() -> Self { todo!() } }\n",
        )
        .expect("write zeroable.rs");
        fs::write(
            dir3.path().join("src/lib.rs"),
            format!("mod zeroable;\n{use_line}\npub use probe_derive::Zeroable;\n"),
        )
        .expect("write lib.rs");
        fs::write(
            dir3.path().join("tests/t.rs"),
            "use probe::Zeroable;\nfn t() { let _: u8 = Zeroable::zeroed(); }\n",
        )
        .expect("write tests/t.rs");

        let g3 = scan_no_cache(&dir3);
        let z_zeroed = find_node(&g3, "src/zeroable.rs", "Zeroable::zeroed");
        let t3 = find_node(&g3, "tests/t.rs", "t");
        assert_eq!(
            edges_from(&g3, &t3.id),
            vec![(z_zeroed.id.as_str(), Confidence::Exact)],
            "failed for {use_line}"
        );
    }
}

#[test]
fn recheck12_probes_cfg_attr_multi_path_inline_self_super_and_fn_local_types() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src/sys")).expect("create src/sys");
    fs::create_dir_all(dir.path().join("src/server")).expect("create src/server");
    fs::write(dir.path().join("Cargo.toml"), "[package]\nname = \"r12\"\n")
        .expect("write Cargo.toml");

    // 1. Stacked `#[cfg_attr(..., path = "...")]` with shared symbol `go` and variant-only `win_only`.
    fs::write(dir.path().join("src/sys/unix.rs"), "pub fn go() {}\n").expect("write unix.rs");
    fs::write(
        dir.path().join("src/sys/windows.rs"),
        "pub fn go() {}\npub fn win_only() {}\n",
    )
    .expect("write windows.rs");

    // 2. `#[cfg_attr(..., path = "hermit.rs")] mod os;` alongside default `src/os.rs`.
    fs::write(dir.path().join("src/os.rs"), "pub fn pid() {}\n").expect("write os.rs");
    fs::write(dir.path().join("src/hermit.rs"), "pub fn pid() {}\n").expect("write hermit.rs");

    // 3. Inline file child `src/server/conn.rs` called via `self::`, `super::`, and `use super::*`.
    fs::write(dir.path().join("src/server/conn.rs"), "pub fn go() {}\n").expect("write conn.rs");

    // 4. Same-file derive + trait (`pub use zeroable::*; pub use probe_derive::Zeroable;`).
    fs::write(
        dir.path().join("src/zeroable.rs"),
        "pub trait Zeroable: Sized { fn zeroed() -> Self { todo!() } }\n",
    )
    .expect("write zeroable.rs");

    // 5. Function-local struct must NOT cancel `pub use clap::Command` shadowing `crate::cli::*`.
    fs::write(
        dir.path().join("src/cli.rs"),
        "pub struct Command;\nimpl Command { pub fn new() -> Self { Self } }\n",
    )
    .expect("write cli.rs");
    fs::write(
        dir.path().join("src/fn_local.rs"),
        r#"
pub use clap::Command;
use crate::cli::*;

fn z() {
    struct Command;
}

mod tests {
    use super::*;
    fn t_cmd() {
        Command::new();
    }
}
"#,
    )
    .expect("write fn_local.rs");

    fs::write(
        dir.path().join("src/socket.rs"),
        r#"
use crate::sys;

pub fn call_variants() {
    sys::go();
    crate::sys::go();
    super::sys::go();
    crate::sys::win_only();
}
"#,
    )
    .expect("write socket.rs");

    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
#[cfg_attr(unix, path = "sys/unix.rs")]
#[cfg_attr(windows, path = "sys/windows.rs")]
pub mod sys;

#[cfg_attr(target_os = "hermit", path = "hermit.rs")]
pub mod os;

pub mod socket;
pub mod zeroable;
pub mod cli;
pub mod fn_local;

pub use zeroable::*;
pub use probe_derive::Zeroable;

pub fn lib_calls() {
    sys::go();
    os::pid();
    let _: u8 = Zeroable::zeroed();
}

pub mod server {
    mod conn;
    pub fn via_self() {
        self::conn::go();
    }
    pub mod nested {
        pub fn via_super() {
            super::conn::go();
        }
        pub fn via_super_glob() {
            use super::*;
            conn::go();
        }
    }
}
"#,
    )
    .expect("write lib.rs");

    let graph = scan_no_cache(&dir);

    let unix_go = find_node(&graph, "src/sys/unix.rs", "go");
    let win_go = find_node(&graph, "src/sys/windows.rs", "go");
    let win_only = find_node(&graph, "src/sys/windows.rs", "win_only");
    let os_pid = find_node(&graph, "src/os.rs", "pid");
    let hermit_pid = find_node(&graph, "src/hermit.rs", "pid");
    let zeroed = find_node(&graph, "src/zeroable.rs", "Zeroable::zeroed");

    // 1, 2, 4: `lib_calls` -> both sys::{unix, windows}::go (Heuristic), both os/hermit::pid (Heuristic), Zeroable::zeroed (Exact).
    let lib_calls = find_node(&graph, "src/lib.rs", "lib_calls");
    let lib_edges = edges_from(&graph, &lib_calls.id);
    assert!(lib_edges.contains(&(unix_go.id.as_str(), Confidence::Heuristic)));
    assert!(lib_edges.contains(&(win_go.id.as_str(), Confidence::Heuristic)));
    assert!(lib_edges.contains(&(os_pid.id.as_str(), Confidence::Heuristic)));
    assert!(lib_edges.contains(&(hermit_pid.id.as_str(), Confidence::Heuristic)));
    assert!(lib_edges.contains(&(zeroed.id.as_str(), Confidence::Exact)));

    // 1: `socket::call_variants` -> sys::go, crate::sys::go, super::sys::go all hit BOTH unix and windows (Heuristic),
    // and crate::sys::win_only hits windows::win_only as Heuristic (not Exact, not External).
    let sock_calls = find_node(&graph, "src/socket.rs", "call_variants");
    let sock_edges = edges_from(&graph, &sock_calls.id);
    let unix_count = sock_edges
        .iter()
        .filter(|&&(id, conf)| id == unix_go.id && conf == Confidence::Heuristic)
        .count();
    let win_count = sock_edges
        .iter()
        .filter(|&&(id, conf)| id == win_go.id && conf == Confidence::Heuristic)
        .count();
    assert_eq!(unix_count, 3, "sock_edges: {sock_edges:?}");
    assert_eq!(win_count, 3, "sock_edges: {sock_edges:?}");
    assert!(
        sock_edges.contains(&(win_only.id.as_str(), Confidence::Heuristic)),
        "sock_edges: {sock_edges:?}"
    );

    // 3: Inline file children via `self::`, `super::`, and `use super::*`.
    let conn_go = find_node(&graph, "src/server/conn.rs", "go");
    for qname in [
        "server::via_self",
        "server::nested::via_super",
        "server::nested::via_super_glob",
    ] {
        let caller = find_node(&graph, "src/lib.rs", qname);
        assert_eq!(
            edges_from(&graph, &caller.id),
            vec![(conn_go.id.as_str(), Confidence::Exact)],
            "failed for {qname}"
        );
    }

    // 5: Function-local `struct Command` inside `fn z()` does NOT cancel `pub use clap::Command`.
    let t_cmd = find_node(&graph, "src/fn_local.rs", "tests::t_cmd");
    assert_eq!(
        edges_from(&graph, &t_cmd.id),
        vec![("ext::Command::new", Confidence::External)]
    );
}

#[test]
fn recheck13_probes_variant_external_coexistence_and_cfg_attr_default_crate_paths() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src/plat")).expect("create src/plat");
    fs::create_dir_all(dir.path().join("src/event")).expect("create src/event");
    fs::write(dir.path().join("Cargo.toml"), "[package]\nname = \"r13\"\n")
        .expect("write Cargo.toml");

    // Blocking 1: external import in one variant (`unix.rs`) must NOT discard real def in `windows.rs`.
    fs::write(
        dir.path().join("src/plat/unix.rs"),
        "pub use libc::close;\nuse windows_sys::{go, T};\n",
    )
    .expect("write plat/unix.rs");
    fs::write(
        dir.path().join("src/plat/windows.rs"),
        "pub fn close() {}\npub fn go() {}\npub struct T;\nimpl T { pub fn new() -> Self { Self } }\n",
    )
    .expect("write plat/windows.rs");
    fs::write(
        dir.path().join("src/plat/mod.rs"),
        r#"
#[cfg_attr(unix, path = "unix.rs")]
#[cfg_attr(windows, path = "windows.rs")]
mod platform;
pub use platform::*;
pub use self::platform::close;
"#,
    )
    .expect("write plat/mod.rs");

    // Blocking 2a: `#[cfg_attr(windows, path = "win.rs")] pub mod sys;` next to default `src/sys.rs`.
    fs::write(
        dir.path().join("src/sys.rs"),
        "pub fn go() {}\npub struct S;\nimpl S { pub fn new() -> Self { Self } }\n",
    )
    .expect("write src/sys.rs");
    fs::write(
        dir.path().join("src/win.rs"),
        "pub fn go() {}\npub struct S;\nimpl S { pub fn new() -> Self { Self } }\n",
    )
    .expect("write src/win.rs");

    // Blocking 2b: nested `src/event/mod.rs` with `cfg_attr` + default `syscalls.rs` (rustix pattern).
    fs::write(
        dir.path().join("src/event/syscalls.rs"),
        "pub fn poll() {}\n",
    )
    .expect("write event/syscalls.rs");
    fs::write(
        dir.path().join("src/event/windows_syscalls.rs"),
        "pub fn poll() {}\n",
    )
    .expect("write event/windows_syscalls.rs");
    fs::write(
        dir.path().join("src/event/mod.rs"),
        "#[cfg_attr(windows, path = \"windows_syscalls.rs\")]\npub mod syscalls;\n",
    )
    .expect("write event/mod.rs");

    // Blocking 2c: unconditional `#[path = r"real.rs"] pub mod realmod;` with an unrelated `src/realmod.rs`.
    fs::write(dir.path().join("src/real.rs"), "pub fn run() {}\n").expect("write real.rs");
    fs::write(dir.path().join("src/realmod.rs"), "pub fn run() {}\n").expect("write realmod.rs");

    fs::write(
        dir.path().join("src/caller.rs"),
        r#"
use crate::plat::{self, close as c2, go as pgo, T};
use crate::sys::{self, go as g2, S};

pub fn call_plat_named() {
    plat::close();
    c2();
    pgo();
    let _ = T::new();
}

pub mod plat_glob_mod {
    use crate::plat::*;
    pub fn call_plat_glob() {
        close();
        go();
        let _ = T::new();
    }
}

pub fn call_sys_all_forms() {
    crate::sys::go();
    super::sys::go();
    sys::go();
    g2();
    let _ = S::new();
    let _ = crate::sys::S::new();
}

pub mod sys_glob_mod {
    use crate::sys::*;
    pub fn call_sys_glob() {
        go();
        let _ = S::new();
    }
}

pub fn call_nested_and_uncond() {
    crate::event::syscalls::poll();
    crate::realmod::run();
}
"#,
    )
    .expect("write src/caller.rs");

    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
pub mod plat;
#[cfg_attr(windows, path = "win.rs")]
pub mod sys;
pub mod event;
#[path = r"real.rs"]
pub mod realmod;
pub mod caller;

pub fn lib_crate_sys() {
    crate::sys::go();
}
"#,
    )
    .expect("write src/lib.rs");

    let graph = scan_no_cache(&dir);

    // Blocking 1: all plat calls resolve to `src/plat/windows.rs` (Heuristic), NONE External.
    let win_close = find_node(&graph, "src/plat/windows.rs", "close");
    let win_go = find_node(&graph, "src/plat/windows.rs", "go");
    let win_t_new = find_node(&graph, "src/plat/windows.rs", "T::new");

    let call_plat_named = find_node(&graph, "src/caller.rs", "call_plat_named");
    assert_eq!(
        edges_from(&graph, &call_plat_named.id),
        vec![
            (win_close.id.as_str(), Confidence::Heuristic),
            (win_close.id.as_str(), Confidence::Heuristic),
            (win_go.id.as_str(), Confidence::Heuristic),
            (win_t_new.id.as_str(), Confidence::Heuristic),
        ]
    );

    let call_plat_glob = find_node(&graph, "src/caller.rs", "plat_glob_mod::call_plat_glob");
    assert_eq!(
        edges_from(&graph, &call_plat_glob.id),
        vec![
            (win_close.id.as_str(), Confidence::Heuristic),
            (win_go.id.as_str(), Confidence::Heuristic),
            (win_t_new.id.as_str(), Confidence::Heuristic),
        ]
    );

    // Blocking 2a: `lib_crate_sys`, `call_sys_all_forms`, and `call_sys_glob` ALL hit BOTH `src/sys.rs` and `src/win.rs` as Heuristic.
    let sys_go = find_node(&graph, "src/sys.rs", "go");
    let w_go = find_node(&graph, "src/win.rs", "go");
    let sys_s_new = find_node(&graph, "src/sys.rs", "S::new");
    let w_s_new = find_node(&graph, "src/win.rs", "S::new");

    let lib_crate_sys = find_node(&graph, "src/lib.rs", "lib_crate_sys");
    let lib_sys_edges = edges_from(&graph, &lib_crate_sys.id);
    assert!(lib_sys_edges.contains(&(sys_go.id.as_str(), Confidence::Heuristic)));
    assert!(lib_sys_edges.contains(&(w_go.id.as_str(), Confidence::Heuristic)));
    assert_eq!(lib_sys_edges.len(), 2);

    let all_forms = find_node(&graph, "src/caller.rs", "call_sys_all_forms");
    let af_edges = edges_from(&graph, &all_forms.id);
    assert_eq!(
        af_edges
            .iter()
            .filter(|&&(id, c)| id == sys_go.id && c == Confidence::Heuristic)
            .count(),
        4,
        "af_edges: {af_edges:?}"
    );
    assert_eq!(
        af_edges
            .iter()
            .filter(|&&(id, c)| id == w_go.id && c == Confidence::Heuristic)
            .count(),
        4,
        "af_edges: {af_edges:?}"
    );
    assert_eq!(
        af_edges
            .iter()
            .filter(|&&(id, c)| id == sys_s_new.id && c == Confidence::Heuristic)
            .count(),
        2,
        "af_edges: {af_edges:?}"
    );
    assert_eq!(
        af_edges
            .iter()
            .filter(|&&(id, c)| id == w_s_new.id && c == Confidence::Heuristic)
            .count(),
        2,
        "af_edges: {af_edges:?}"
    );

    let sys_glob = find_node(&graph, "src/caller.rs", "sys_glob_mod::call_sys_glob");
    let sg_edges = edges_from(&graph, &sys_glob.id);
    assert!(sg_edges.contains(&(sys_go.id.as_str(), Confidence::Heuristic)));
    assert!(sg_edges.contains(&(w_go.id.as_str(), Confidence::Heuristic)));
    assert!(sg_edges.contains(&(sys_s_new.id.as_str(), Confidence::Heuristic)));
    assert!(sg_edges.contains(&(w_s_new.id.as_str(), Confidence::Heuristic)));

    // Blocking 2b & 2c: nested `event::syscalls::poll()` hits both as Heuristic; unconditional `#[path = r"real.rs"]` hits ONLY `real.rs` as Exact.
    let nested_fn = find_node(&graph, "src/caller.rs", "call_nested_and_uncond");
    let ev_poll = find_node(&graph, "src/event/syscalls.rs", "poll");
    let ev_win_poll = find_node(&graph, "src/event/windows_syscalls.rs", "poll");
    let real_run = find_node(&graph, "src/real.rs", "run");
    let wrong_run = find_node(&graph, "src/realmod.rs", "run");
    let nu_edges = edges_from(&graph, &nested_fn.id);
    assert!(nu_edges.contains(&(ev_poll.id.as_str(), Confidence::Heuristic)));
    assert!(nu_edges.contains(&(ev_win_poll.id.as_str(), Confidence::Heuristic)));
    assert!(nu_edges.contains(&(real_run.id.as_str(), Confidence::Exact)));
    assert!(!nu_edges.iter().any(|&(id, _)| id == wrong_run.id));
}

#[test]
fn recheck14_probes_no_reexpansion_main_lib_isolation_inline_cfg_alt_bin_tests_and_perf() {
    use std::time::Instant;

    // 1. Perf test: 60 mutual-glob modules making `Vec::new()` and `nope()` misses (no `#[path]`).
    let perf_dir = TempDir::new().expect("perf dir");
    fs::create_dir_all(perf_dir.path().join("src")).expect("create perf src");
    let mut perf_lib = String::new();
    for i in 0..60 {
        perf_lib.push_str(&format!("pub mod m{i};\npub use m{i}::*;\n"));
        let mut body = String::from("use crate::*;\n");
        for j in 0..15 {
            body.push_str(&format!(
                "pub fn f{i}_{j}() {{ let _: Vec<u8> = Vec::new(); nope(); }}\n"
            ));
        }
        fs::write(perf_dir.path().join(format!("src/m{i}.rs")), body).expect("write m{i}.rs");
    }
    fs::write(perf_dir.path().join("src/lib.rs"), perf_lib).expect("write perf lib.rs");
    let start = Instant::now();
    let _ = scan_no_cache(&perf_dir);
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs_f64() < 3.0,
        "60 mutual-glob Vec::new/nope misses took {:.2}s (expected < 3.0s)",
        elapsed.as_secs_f64()
    );

    // 2. Expanded file path must NOT be re-expanded through a sibling `#[path]` mod.
    let dir2 = TempDir::new().expect("dir2");
    fs::create_dir_all(dir2.path().join("src")).expect("create src");
    fs::write(
        dir2.path().join("Cargo.toml"),
        "[package]\nname = \"r14a\"\n",
    )
    .expect("Cargo.toml");
    fs::write(
        dir2.path().join("src/sys_linux.rs"),
        "pub fn go() {}\npub struct T;\nimpl T { pub fn new() -> Self { Self } }\n",
    )
    .expect("write sys_linux.rs");
    fs::write(
        dir2.path().join("src/sys.rs"),
        "pub fn go() {}\npub struct T;\nimpl T { pub fn new() -> Self { Self } }\n",
    )
    .expect("write sys.rs");
    fs::write(
        dir2.path().join("src/user.rs"),
        r#"
use crate::sys_common::{go as g2, T};

pub fn direct_and_named() {
    crate::sys_common::go();
    g2();
    let _ = T::new();
    let _ = crate::sys_common::T::new();
}

pub mod via_glob {
    use crate::sys_common::*;
    pub fn glob_calls() {
        go();
        let _ = T::new();
    }
}
"#,
    )
    .expect("write user.rs");
    fs::write(
        dir2.path().join("src/lib.rs"),
        "#[path = \"sys_linux.rs\"]\npub mod sys;\n#[path = \"sys.rs\"]\npub mod sys_common;\npub mod user;\n",
    )
    .expect("write lib.rs");

    let g2 = scan_no_cache(&dir2);
    let sys_go = find_node(&g2, "src/sys.rs", "go");
    let sys_t_new = find_node(&g2, "src/sys.rs", "T::new");
    let direct_and_named = find_node(&g2, "src/user.rs", "direct_and_named");
    assert_eq!(
        edges_from(&g2, &direct_and_named.id),
        vec![
            (sys_go.id.as_str(), Confidence::Exact),
            (sys_go.id.as_str(), Confidence::Exact),
            (sys_t_new.id.as_str(), Confidence::Exact),
            (sys_t_new.id.as_str(), Confidence::Exact),
        ]
    );
    let glob_calls = find_node(&g2, "src/user.rs", "via_glob::glob_calls");
    assert_eq!(
        edges_from(&g2, &glob_calls.id),
        vec![
            (sys_go.id.as_str(), Confidence::Exact),
            (sys_t_new.id.as_str(), Confidence::Exact),
        ]
    );

    // 3. `main.rs` `#[path]` does NOT leak into `lib.rs` modules (`src/o.rs`).
    let dir3 = TempDir::new().expect("dir3");
    fs::create_dir_all(dir3.path().join("src")).expect("create src");
    fs::write(
        dir3.path().join("Cargo.toml"),
        "[package]\nname = \"r14b\"\n",
    )
    .expect("Cargo.toml");
    fs::write(dir3.path().join("src/cli.rs"), "pub fn go() {}\n").expect("write cli.rs");
    fs::write(dir3.path().join("src/cli_real.rs"), "pub fn go() {}\n").expect("write cli_real.rs");
    fs::write(
        dir3.path().join("src/o.rs"),
        "pub fn f() { crate::cli::go(); }\n",
    )
    .expect("write o.rs");
    fs::write(dir3.path().join("src/lib.rs"), "pub mod cli;\npub mod o;\n").expect("write lib.rs");
    fs::write(
        dir3.path().join("src/main.rs"),
        "#[path = \"cli_real.rs\"]\nmod cli;\nfn main() { crate::cli::go(); }\n",
    )
    .expect("write main.rs");

    let g3 = scan_no_cache(&dir3);
    let cli_go = find_node(&g3, "src/cli.rs", "go");
    let cli_real_go = find_node(&g3, "src/cli_real.rs", "go");
    let o_f = find_node(&g3, "src/o.rs", "f");
    let main_fn = find_node(&g3, "src/main.rs", "main");
    assert_eq!(
        edges_from(&g3, &o_f.id),
        vec![(cli_go.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&g3, &main_fn.id),
        vec![(cli_real_go.id.as_str(), Confidence::Exact)]
    );

    // 4. Hybrid inline + `#[path]` cfg alternative (both root and nested module `src/p.rs`).
    let dir4 = TempDir::new().expect("dir4");
    fs::create_dir_all(dir4.path().join("src/p")).expect("create src/p");
    fs::write(
        dir4.path().join("Cargo.toml"),
        "[package]\nname = \"r14c\"\n",
    )
    .expect("Cargo.toml");
    fs::write(dir4.path().join("src/u1.rs"), "pub fn go() {}\n").expect("write u1.rs");
    fs::write(dir4.path().join("src/p/u2.rs"), "pub fn go() {}\n").expect("write p/u2.rs");
    fs::write(
        dir4.path().join("src/p/mod.rs"),
        r#"
#[cfg(unix)]
#[path = "u2.rs"]
pub mod sys;
#[cfg(not(unix))]
pub mod sys {
    pub fn go() {}
    pub fn only() {}
}
"#,
    )
    .expect("write p/mod.rs");
    fs::write(
        dir4.path().join("src/other.rs"),
        r#"
pub fn call_hybrid() {
    crate::sys::go();
    crate::sys::only();
    crate::p::sys::go();
    crate::p::sys::only();
}
"#,
    )
    .expect("write other.rs");
    fs::write(
        dir4.path().join("src/lib.rs"),
        r#"
#[cfg(unix)]
#[path = "u1.rs"]
pub mod sys;
#[cfg(not(unix))]
pub mod sys {
    pub fn go() {}
    pub fn only() {}
}
pub mod p;
pub mod other;
"#,
    )
    .expect("write lib.rs");

    let g4 = scan_no_cache(&dir4);
    let u1_go = find_node(&g4, "src/u1.rs", "go");
    let lib_inline_go = find_node(&g4, "src/lib.rs", "sys::go");
    let lib_inline_only = find_node(&g4, "src/lib.rs", "sys::only");
    let u2_go = find_node(&g4, "src/p/u2.rs", "go");
    let p_inline_go = find_node(&g4, "src/p/mod.rs", "sys::go");
    let p_inline_only = find_node(&g4, "src/p/mod.rs", "sys::only");
    let call_hybrid = find_node(&g4, "src/other.rs", "call_hybrid");
    let hyb_edges = edges_from(&g4, &call_hybrid.id);
    assert_eq!(hyb_edges.len(), 6, "hyb_edges: {hyb_edges:?}");
    assert!(hyb_edges.contains(&(u1_go.id.as_str(), Confidence::Heuristic)));
    assert!(hyb_edges.contains(&(lib_inline_go.id.as_str(), Confidence::Heuristic)));
    assert!(hyb_edges.contains(&(lib_inline_only.id.as_str(), Confidence::Heuristic)));
    assert!(hyb_edges.contains(&(u2_go.id.as_str(), Confidence::Heuristic)));
    assert!(hyb_edges.contains(&(p_inline_go.id.as_str(), Confidence::Heuristic)));
    assert!(hyb_edges.contains(&(p_inline_only.id.as_str(), Confidence::Heuristic)));

    // 5. `src/bin/tool.rs` and `tests/it.rs` roots with `#[cfg_attr]` and unconditional `#[path]`.
    let dir5 = TempDir::new().expect("dir5");
    fs::create_dir_all(dir5.path().join("src/bin")).expect("create src/bin");
    fs::create_dir_all(dir5.path().join("tests/support")).expect("create tests/support");
    fs::write(
        dir5.path().join("Cargo.toml"),
        "[package]\nname = \"r14d\"\n",
    )
    .expect("Cargo.toml");
    fs::write(dir5.path().join("src/bin/sys.rs"), "pub fn go() {}\n").expect("write bin/sys.rs");
    fs::write(dir5.path().join("src/bin/sysw.rs"), "pub fn go() {}\n").expect("write bin/sysw.rs");
    fs::write(
        dir5.path().join("src/bin/tool.rs"),
        r#"
#[cfg_attr(windows, path = "sysw.rs")]
mod sys;

fn main() {
    crate::sys::go();
}

mod g {
    use crate::sys::*;
    pub fn via_glob() {
        go();
    }
}
"#,
    )
    .expect("write bin/tool.rs");

    fs::write(
        dir5.path().join("tests/support/real.rs"),
        "pub fn go() {}\n",
    )
    .expect("write support/real.rs");
    fs::write(dir5.path().join("tests/helper.rs"), "pub fn go() {}\n").expect("write helper.rs");
    fs::write(
        dir5.path().join("tests/it.rs"),
        "#[path = \"support/real.rs\"]\nmod helper;\nfn t() { crate::helper::go(); }\n",
    )
    .expect("write tests/it.rs");

    let g5 = scan_no_cache(&dir5);
    let bin_sys_go = find_node(&g5, "src/bin/sys.rs", "go");
    let bin_sysw_go = find_node(&g5, "src/bin/sysw.rs", "go");
    let tool_main = find_node(&g5, "src/bin/tool.rs", "main");
    let tool_glob = find_node(&g5, "src/bin/tool.rs", "g::via_glob");
    let tm_edges = edges_from(&g5, &tool_main.id);
    assert_eq!(tm_edges.len(), 2, "tm_edges: {tm_edges:?}");
    assert!(tm_edges.contains(&(bin_sys_go.id.as_str(), Confidence::Heuristic)));
    assert!(tm_edges.contains(&(bin_sysw_go.id.as_str(), Confidence::Heuristic)));
    let tg_edges = edges_from(&g5, &tool_glob.id);
    assert_eq!(tg_edges.len(), 2, "tg_edges: {tg_edges:?}");
    assert!(tg_edges.contains(&(bin_sys_go.id.as_str(), Confidence::Heuristic)));
    assert!(tg_edges.contains(&(bin_sysw_go.id.as_str(), Confidence::Heuristic)));

    let real_go = find_node(&g5, "tests/support/real.rs", "go");
    let it_t = find_node(&g5, "tests/it.rs", "t");
    assert_eq!(
        edges_from(&g5, &it_t.id),
        vec![(real_go.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn recheck15_probes_super_in_path_dir_step2b_lib_local_hybrid_glob_and_cmd_perf() {
    use std::time::Instant;

    // 1. `super::` inside a `#[path]`-selected directory (`backend/{libc,raw}`).
    let dir1 = TempDir::new().expect("dir1");
    fs::create_dir_all(dir1.path().join("src/backend/libc")).expect("create libc");
    fs::create_dir_all(dir1.path().join("src/backend/raw")).expect("create raw");
    fs::write(
        dir1.path().join("Cargo.toml"),
        "[package]\nname = \"r15a\"\n",
    )
    .expect("Cargo.toml");
    for b in ["libc", "raw"] {
        fs::write(
            dir1.path().join(format!("src/backend/{b}/mod.rs")),
            "pub mod conv;\npub mod t;\n",
        )
        .expect("write mod.rs");
        fs::write(
            dir1.path().join(format!("src/backend/{b}/conv.rs")),
            "pub fn ret() {}\n",
        )
        .expect("write conv.rs");
        fs::write(
            dir1.path().join(format!("src/backend/{b}/t.rs")),
            "pub fn run() { super::conv::ret(); }\n",
        )
        .expect("write t.rs");
    }
    fs::write(
        dir1.path().join("src/lib.rs"),
        "#[cfg_attr(libc, path = \"backend/libc/mod.rs\")]\n#[cfg_attr(raw, path = \"backend/raw/mod.rs\")]\npub mod backend;\n",
    )
    .expect("write lib.rs");

    let g1 = scan_no_cache(&dir1);
    let libc_run = find_node(&g1, "src/backend/libc/t.rs", "run");
    let libc_ret = find_node(&g1, "src/backend/libc/conv.rs", "ret");
    let raw_run = find_node(&g1, "src/backend/raw/t.rs", "run");
    let raw_ret = find_node(&g1, "src/backend/raw/conv.rs", "ret");
    assert_eq!(
        edges_from(&g1, &libc_run.id),
        vec![(libc_ret.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&g1, &raw_run.id),
        vec![(raw_ret.id.as_str(), Confidence::Exact)]
    );

    // 2. Step 2b + child module re-expansion (`#[path="sys_linux.rs"] mod sys; #[path="sys/mod.rs"] mod sys_common;`).
    let dir2 = TempDir::new().expect("dir2");
    fs::create_dir_all(dir2.path().join("src/sys")).expect("create src/sys");
    fs::write(
        dir2.path().join("Cargo.toml"),
        "[package]\nname = \"r15b\"\n",
    )
    .expect("Cargo.toml");
    fs::write(
        dir2.path().join("src/sys_linux.rs"),
        "pub fn go() {}\npub struct T;\nimpl T { pub fn new() -> Self { Self } }\n",
    )
    .expect("write sys_linux.rs");
    fs::write(
        dir2.path().join("src/sys/inn.rs"),
        "pub fn k() { super::go(); }\n",
    )
    .expect("write sys/inn.rs");
    fs::write(
        dir2.path().join("src/sys/mod.rs"),
        "pub mod inn;\npub fn go() { inn::k(); }\npub struct T;\nimpl T { pub fn new() -> Self { Self } }\n",
    )
    .expect("write sys/mod.rs");
    fs::write(
        dir2.path().join("src/prelude.rs"),
        "pub use crate::sys_common;\n",
    )
    .expect("write prelude.rs");
    fs::write(
        dir2.path().join("src/user.rs"),
        "use crate::prelude;\npub fn call() { let _ = prelude::sys_common::T::new(); prelude::sys_common::inn::k(); }\n",
    )
    .expect("write user.rs");
    fs::write(
        dir2.path().join("src/lib.rs"),
        "#[path = \"sys_linux.rs\"]\npub mod sys;\n#[path = \"sys/mod.rs\"]\npub mod sys_common;\npub mod prelude;\npub mod user;\n",
    )
    .expect("write lib.rs");

    let g2 = scan_no_cache(&dir2);
    let sys_t_new = find_node(&g2, "src/sys/mod.rs", "T::new");
    let sys_go = find_node(&g2, "src/sys/mod.rs", "go");
    let inn_k = find_node(&g2, "src/sys/inn.rs", "k");
    let user_call = find_node(&g2, "src/user.rs", "call");
    assert_eq!(
        edges_from(&g2, &user_call.id),
        vec![
            (sys_t_new.id.as_str(), Confidence::Exact),
            (inn_k.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&g2, &sys_go.id),
        vec![(inn_k.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&g2, &inn_k.id),
        vec![(sys_go.id.as_str(), Confidence::Exact)]
    );

    // 3. `lib.rs` vs `main.rs` isolation for local `cli::go()`, `self::cli::go()`, `pub use cli::*`, and `src/cli/sub.rs`.
    let dir3 = TempDir::new().expect("dir3");
    fs::create_dir_all(dir3.path().join("src/cli")).expect("create src/cli");
    fs::write(
        dir3.path().join("Cargo.toml"),
        "[package]\nname = \"r15c\"\n",
    )
    .expect("Cargo.toml");
    fs::write(
        dir3.path().join("src/cli/mod.rs"),
        "pub mod sub;\npub fn go() {}\n",
    )
    .expect("write cli/mod.rs");
    fs::write(
        dir3.path().join("src/cli/sub.rs"),
        "pub fn from_sub() { crate::cli::go(); super::go(); }\n",
    )
    .expect("write cli/sub.rs");
    fs::write(dir3.path().join("src/cli_real.rs"), "pub fn go() {}\n").expect("write cli_real.rs");
    fs::write(
        dir3.path().join("src/lib.rs"),
        "pub mod cli;\npub use cli::*;\npub fn from_lib() { cli::go(); self::cli::go(); go(); }\n",
    )
    .expect("write lib.rs");
    fs::write(
        dir3.path().join("src/main.rs"),
        "#[path = \"cli_real.rs\"]\nmod cli;\nfn main() { cli::go(); self::cli::go(); }\n",
    )
    .expect("write main.rs");

    let g3 = scan_no_cache(&dir3);
    let cli_go = find_node(&g3, "src/cli/mod.rs", "go");
    let cli_real_go = find_node(&g3, "src/cli_real.rs", "go");
    let from_lib = find_node(&g3, "src/lib.rs", "from_lib");
    let from_sub = find_node(&g3, "src/cli/sub.rs", "from_sub");
    let main_fn = find_node(&g3, "src/main.rs", "main");
    assert_eq!(
        edges_from(&g3, &from_lib.id),
        vec![
            (cli_go.id.as_str(), Confidence::Exact),
            (cli_go.id.as_str(), Confidence::Exact),
            (cli_go.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&g3, &from_sub.id),
        vec![
            (cli_go.id.as_str(), Confidence::Exact),
            (cli_go.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&g3, &main_fn.id),
        vec![
            (cli_real_go.id.as_str(), Confidence::Exact),
            (cli_real_go.id.as_str(), Confidence::Exact),
        ]
    );

    // 4. Hybrid inline + `#[path]` behind `pub use imp::*;` and `prelude` (`pub use crate::imp;`).
    let dir4 = TempDir::new().expect("dir4");
    fs::create_dir_all(dir4.path().join("src")).expect("create src");
    fs::write(
        dir4.path().join("Cargo.toml"),
        "[package]\nname = \"r15d\"\n",
    )
    .expect("Cargo.toml");
    fs::write(
        dir4.path().join("src/unix.rs"),
        "pub fn go() {}\npub struct T;\nimpl T { pub fn new() -> Self { Self } }\n",
    )
    .expect("write unix.rs");
    fs::write(dir4.path().join("src/prelude.rs"), "pub use crate::imp;\n")
        .expect("write prelude.rs");
    fs::write(
        dir4.path().join("src/caller.rs"),
        r#"
use crate::go as g_named;
use crate::prelude;

pub fn call_reexports() {
    crate::go();
    g_named();
    let _ = crate::T::new();
    let _ = prelude::imp::T::new();
}

pub mod via_glob {
    use crate::*;
    pub fn call_glob() {
        go();
    }
}
"#,
    )
    .expect("write caller.rs");
    fs::write(
        dir4.path().join("src/lib.rs"),
        r#"
#[cfg(unix)]
#[path = "unix.rs"]
pub mod imp;
#[cfg(not(unix))]
pub mod imp {
    pub fn go() {}
    pub struct T;
    impl T {
        pub fn new() -> Self { Self }
    }
}
pub use imp::*;
pub mod prelude;
pub mod caller;
"#,
    )
    .expect("write lib.rs");

    let g4 = scan_no_cache(&dir4);
    let unix_go = find_node(&g4, "src/unix.rs", "go");
    let inline_go = find_node(&g4, "src/lib.rs", "imp::go");
    let unix_t = find_node(&g4, "src/unix.rs", "T::new");
    let inline_t = find_node(&g4, "src/lib.rs", "imp::T::new");
    let call_re = find_node(&g4, "src/caller.rs", "call_reexports");
    let re_edges = edges_from(&g4, &call_re.id);
    assert_eq!(re_edges.len(), 8, "re_edges: {re_edges:?}");
    assert_eq!(
        re_edges
            .iter()
            .filter(|&&(id, c)| id == unix_go.id && c == Confidence::Heuristic)
            .count(),
        2
    );
    assert_eq!(
        re_edges
            .iter()
            .filter(|&&(id, c)| id == inline_go.id && c == Confidence::Heuristic)
            .count(),
        2
    );
    assert_eq!(
        re_edges
            .iter()
            .filter(|&&(id, c)| id == unix_t.id && c == Confidence::Heuristic)
            .count(),
        2
    );
    assert_eq!(
        re_edges
            .iter()
            .filter(|&&(id, c)| id == inline_t.id && c == Confidence::Heuristic)
            .count(),
        2
    );
    let call_glob = find_node(&g4, "src/caller.rs", "via_glob::call_glob");
    let glob_edges = edges_from(&g4, &call_glob.id);
    assert_eq!(glob_edges.len(), 2, "glob_edges: {glob_edges:?}");
    assert!(glob_edges.contains(&(unix_go.id.as_str(), Confidence::Heuristic)));
    assert!(glob_edges.contains(&(inline_go.id.as_str(), Confidence::Heuristic)));

    // 5. Perf test: 60 mutual-glob modules calling `Cmd::new()` when an unreachable `Cmd::new`
    // exists in the same crate (triggers Step 2c `scope_has_external_named_import` caching).
    let perf_dir = TempDir::new().expect("perf dir");
    fs::create_dir_all(perf_dir.path().join("src")).expect("create perf src");
    let mut perf_lib = String::from("mod hidden;\n");
    fs::write(
        perf_dir.path().join("src/hidden.rs"),
        "pub struct Cmd;\nimpl Cmd { pub fn new() -> Self { Self } }\n",
    )
    .expect("write hidden.rs");
    for i in 0..60 {
        perf_lib.push_str(&format!("pub mod m{i};\npub use m{i}::*;\n"));
        let mut body = String::from("use crate::*;\n");
        for j in 0..10 {
            body.push_str(&format!("pub fn f{i}_{j}() {{ let _ = Cmd::new(); }}\n"));
        }
        fs::write(perf_dir.path().join(format!("src/m{i}.rs")), body).expect("write m{i}.rs");
    }
    fs::write(perf_dir.path().join("src/lib.rs"), perf_lib).expect("write perf lib.rs");

    let start = Instant::now();
    let _ = scan_no_cache(&perf_dir);
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs_f64() < 2.0,
        "60 mutual-glob modules with same-crate Cmd::new took {:.2}s (expected < 2.0s)",
        elapsed.as_secs_f64()
    );
}

#[test]
fn recheck16_probes_hybrid_nested_mods_external_reexports_non_mod_rs_root_and_fastpath_perf() {
    use std::time::Instant;

    // 1. Nested modules inside a hybrid `#[path]` + inline module through `pub use imp::*;`.
    let dir1 = TempDir::new().expect("dir1");
    fs::create_dir_all(dir1.path().join("src/unix")).expect("create src/unix");
    fs::write(
        dir1.path().join("Cargo.toml"),
        "[package]\nname = \"r16a\"\n",
    )
    .expect("Cargo.toml");
    fs::write(dir1.path().join("src/unix/mod.rs"), "pub mod fs;\n").expect("write unix/mod.rs");
    fs::write(
        dir1.path().join("src/unix/fs.rs"),
        "pub fn open() {}\npub struct F;\nimpl F { pub fn new() -> Self { Self } }\n",
    )
    .expect("write unix/fs.rs");
    fs::write(
        dir1.path().join("src/caller.rs"),
        r#"
use crate::fs;
use crate::fs::open as o2;

pub fn call_forms() {
    crate::fs::open();
    fs::open();
    o2();
    let _ = crate::fs::F::new();
}

pub mod via_glob {
    use crate::*;
    pub fn call_glob() {
        fs::open();
    }
}
"#,
    )
    .expect("write caller.rs");
    fs::write(
        dir1.path().join("src/lib.rs"),
        r#"
#[cfg(unix)]
#[path = "unix/mod.rs"]
pub mod imp;
#[cfg(not(unix))]
pub mod imp {
    pub mod fs {
        pub fn open() {}
        pub struct F;
        impl F {
            pub fn new() -> Self { Self }
        }
    }
}
pub use imp::*;
pub mod caller;
"#,
    )
    .expect("write lib.rs");

    let g1 = scan_no_cache(&dir1);
    let unix_open = find_node(&g1, "src/unix/fs.rs", "open");
    let inline_open = find_node(&g1, "src/lib.rs", "imp::fs::open");
    let unix_f_new = find_node(&g1, "src/unix/fs.rs", "F::new");
    let inline_f_new = find_node(&g1, "src/lib.rs", "imp::fs::F::new");

    let call_forms = find_node(&g1, "src/caller.rs", "call_forms");
    let cf_edges = edges_from(&g1, &call_forms.id);
    assert_eq!(cf_edges.len(), 8, "cf_edges: {cf_edges:?}");
    assert_eq!(
        cf_edges
            .iter()
            .filter(|&&(id, c)| id == unix_open.id && c == Confidence::Heuristic)
            .count(),
        3
    );
    assert_eq!(
        cf_edges
            .iter()
            .filter(|&&(id, c)| id == inline_open.id && c == Confidence::Heuristic)
            .count(),
        3
    );
    assert!(cf_edges.contains(&(unix_f_new.id.as_str(), Confidence::Heuristic)));
    assert!(cf_edges.contains(&(inline_f_new.id.as_str(), Confidence::Heuristic)));

    let call_glob = find_node(&g1, "src/caller.rs", "via_glob::call_glob");
    let cg_edges = edges_from(&g1, &call_glob.id);
    assert_eq!(cg_edges.len(), 2, "cg_edges: {cg_edges:?}");
    assert!(cg_edges.contains(&(unix_open.id.as_str(), Confidence::Heuristic)));
    assert!(cg_edges.contains(&(inline_open.id.as_str(), Confidence::Heuristic)));

    // 2. External re-export inside a hybrid's file variant must stay External (NOT match `src/o.rs::Command::new`).
    let dir2 = TempDir::new().expect("dir2");
    fs::create_dir_all(dir2.path().join("src")).expect("create src");
    fs::write(
        dir2.path().join("Cargo.toml"),
        "[package]\nname = \"r16b\"\n",
    )
    .expect("Cargo.toml");
    fs::write(
        dir2.path().join("src/unix.rs"),
        "pub use std::process::Command;\n",
    )
    .expect("write unix.rs");
    fs::write(
        dir2.path().join("src/o.rs"),
        "pub struct Command;\nimpl Command { pub fn new(_s: &str) -> Self { Self } }\n",
    )
    .expect("write o.rs");
    fs::write(
        dir2.path().join("src/caller.rs"),
        r#"
pub fn call_direct() {
    let _ = crate::Command::new("ls");
}

pub mod via_named {
    use crate::Command;
    pub fn call_named() {
        let _ = Command::new("ls");
    }
}

pub mod via_glob {
    use crate::*;
    pub fn call_glob() {
        let _ = Command::new("ls");
    }
}
"#,
    )
    .expect("write caller.rs");
    fs::write(
        dir2.path().join("src/lib.rs"),
        r#"
#[cfg(unix)]
#[path = "unix.rs"]
pub mod imp;
#[cfg(not(unix))]
pub mod imp {
    pub fn other() {}
}
pub use imp::*;
pub mod o;
pub mod caller;
"#,
    )
    .expect("write lib.rs");

    let g2 = scan_no_cache(&dir2);
    for qname in [
        "call_direct",
        "via_named::call_named",
        "via_glob::call_glob",
    ] {
        let caller = find_node(&g2, "src/caller.rs", qname);
        let edges = edges_from(&g2, &caller.id);
        assert!(
            edges.iter().all(|&(_, c)| c == Confidence::External),
            "expected External for {qname}, got {edges:?}"
        );
    }

    // 3. `main.rs` with `#[path = "cli/entry.rs"] mod cli;` owns sibling `src/cli/args.rs`.
    let dir3 = TempDir::new().expect("dir3");
    fs::create_dir_all(dir3.path().join("src/cli")).expect("create src/cli");
    fs::write(
        dir3.path().join("Cargo.toml"),
        "[package]\nname = \"r16c\"\n",
    )
    .expect("Cargo.toml");
    fs::write(dir3.path().join("src/cli/entry.rs"), "mod args;\n").expect("write entry.rs");
    fs::write(
        dir3.path().join("src/cli/args.rs"),
        "pub fn parse() { crate::run(); }\n",
    )
    .expect("write args.rs");
    fs::write(dir3.path().join("src/lib.rs"), "pub fn run() {}\n").expect("write lib.rs");
    fs::write(
        dir3.path().join("src/main.rs"),
        "#[path = \"cli/entry.rs\"]\nmod cli;\nfn run() {}\nfn main() { run(); }\n",
    )
    .expect("write main.rs");

    let g3 = scan_no_cache(&dir3);
    let main_run = find_node(&g3, "src/main.rs", "run");
    let args_parse = find_node(&g3, "src/cli/args.rs", "parse");
    assert_eq!(
        edges_from(&g3, &args_parse.id),
        vec![(main_run.id.as_str(), Confidence::Exact)]
    );

    // 4. Member crate inside `sys/` while repo-root `lib.rs` declares `#[path = "shim.rs"] mod sys;`.
    let dir4 = TempDir::new().expect("dir4");
    fs::create_dir_all(dir4.path().join("sys/src")).expect("create sys/src");
    fs::write(
        dir4.path().join("Cargo.toml"),
        "[package]\nname = \"root\"\n[lib]\npath = \"lib.rs\"\n",
    )
    .expect("write root Cargo.toml");
    fs::write(dir4.path().join("shim.rs"), "pub fn wrong() {}\n").expect("write shim.rs");
    fs::write(
        dir4.path().join("lib.rs"),
        "#[path = \"shim.rs\"]\npub mod sys;\n",
    )
    .expect("write lib.rs");
    fs::write(
        dir4.path().join("sys/Cargo.toml"),
        "[package]\nname = \"sys_member\"\n",
    )
    .expect("write sys/Cargo.toml");
    fs::write(dir4.path().join("sys/src/a.rs"), "pub fn go() {}\n").expect("write sys/src/a.rs");
    fs::write(
        dir4.path().join("sys/src/lib.rs"),
        "pub mod a;\npub fn start() { crate::a::go(); }\n",
    )
    .expect("write sys/src/lib.rs");

    let g4 = scan_no_cache(&dir4);
    let sys_start = find_node(&g4, "sys/src/lib.rs", "start");
    let sys_a_go = find_node(&g4, "sys/src/a.rs", "go");
    assert_eq!(
        edges_from(&g4, &sys_start.id),
        vec![(sys_a_go.id.as_str(), Confidence::Exact)]
    );

    // 5. Perf: 120 mutual-glob modules PLUS one hybrid glob must still hit the fast path for the 120 normal globs.
    let perf_dir = TempDir::new().expect("perf dir");
    fs::create_dir_all(perf_dir.path().join("src")).expect("create perf src");
    fs::write(perf_dir.path().join("src/hyb_u.rs"), "pub fn h() {}\n").expect("write hyb_u.rs");
    let mut perf_lib = String::from(
        "#[cfg(unix)]\n#[path = \"hyb_u.rs\"]\npub mod hyb;\n#[cfg(not(unix))]\npub mod hyb { pub fn h() {} }\npub use hyb::*;\n",
    );
    for i in 0..120 {
        perf_lib.push_str(&format!("pub mod m{i};\npub use m{i}::*;\n"));
        let next = (i + 1) % 120;
        fs::write(
            perf_dir.path().join(format!("src/m{i}.rs")),
            format!("use crate::*;\npub fn f{i}() {{ f{next}(); }}\n"),
        )
        .expect("write m{i}.rs");
    }
    fs::write(perf_dir.path().join("src/lib.rs"), perf_lib).expect("write perf lib.rs");

    let start = Instant::now();
    let pg = scan_no_cache(&perf_dir);
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs_f64() < 2.0,
        "120 mutual-glob modules + 1 hybrid took {:.2}s (expected < 2.0s)",
        elapsed.as_secs_f64()
    );
    let f0 = find_node(&pg, "src/m0.rs", "f0");
    let f1 = find_node(&pg, "src/m1.rs", "f1");
    assert_eq!(
        edges_from(&pg, &f0.id),
        vec![(f1.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn recheck17_probes_path_dir_ownership_precision_and_hybrid_reexported_mod() {
    // 1. `main.rs` having `#[path = "net/tls.rs"] mod tls;` must NOT claim sibling `src/net/http.rs`
    //    (whose `tls.rs` does NOT declare `mod http;`).
    let dir1 = TempDir::new().expect("dir1");
    fs::create_dir_all(dir1.path().join("src/net")).expect("create src/net");
    fs::write(
        dir1.path().join("Cargo.toml"),
        "[package]\nname = \"r17a\"\n",
    )
    .expect("Cargo.toml");
    fs::write(
        dir1.path().join("src/net/mod.rs"),
        "pub mod http;\npub mod tls;\n",
    )
    .expect("write net/mod.rs");
    fs::write(
        dir1.path().join("src/net/http.rs"),
        "pub fn get() { crate::run(); }\n",
    )
    .expect("write net/http.rs");
    fs::write(dir1.path().join("src/net/tls.rs"), "pub fn t() {}\n").expect("write net/tls.rs");
    fs::write(
        dir1.path().join("src/lib.rs"),
        "pub mod net;\npub fn run() {}\n",
    )
    .expect("write lib.rs");
    fs::write(
        dir1.path().join("src/main.rs"),
        "#[path = \"net/tls.rs\"]\nmod tls;\nfn run() {}\nfn main() { run(); tls::t(); }\n",
    )
    .expect("write main.rs");

    let g1 = scan_no_cache(&dir1);
    let lib_run = find_node(&g1, "src/lib.rs", "run");
    let http_get = find_node(&g1, "src/net/http.rs", "get");
    assert_eq!(
        edges_from(&g1, &http_get.id),
        vec![(lib_run.id.as_str(), Confidence::Exact)]
    );

    // 2. When `lib.rs` declares `net` inside a macro (`cfg_if!`) and `main.rs` has
    //    `#[path = "net/tls.rs"] mod tls;`, `net/http.rs` must NOT bind exclusively to `main.rs`
    //    (it stays Heuristic across both `lib.rs` and `main.rs`).
    let dir2 = TempDir::new().expect("dir2");
    fs::create_dir_all(dir2.path().join("src/net")).expect("create src/net");
    fs::write(
        dir2.path().join("Cargo.toml"),
        "[package]\nname = \"r17b\"\n",
    )
    .expect("Cargo.toml");
    fs::write(
        dir2.path().join("src/net/mod.rs"),
        "pub mod http;\npub mod tls;\n",
    )
    .expect("write net/mod.rs");
    fs::write(
        dir2.path().join("src/net/http.rs"),
        "pub fn get() { crate::run(); }\n",
    )
    .expect("write net/http.rs");
    fs::write(dir2.path().join("src/net/tls.rs"), "pub fn t() {}\n").expect("write net/tls.rs");
    fs::write(
        dir2.path().join("src/lib.rs"),
        "cfg_if::cfg_if! { if #[cfg(feature = \"net\")] { pub mod net; } }\npub fn run() {}\n",
    )
    .expect("write lib.rs");
    fs::write(
        dir2.path().join("src/main.rs"),
        "#[path = \"net/tls.rs\"]\nmod tls;\nfn run() {}\nfn main() { run(); tls::t(); }\n",
    )
    .expect("write main.rs");

    let g2 = scan_no_cache(&dir2);
    let lib_run2 = find_node(&g2, "src/lib.rs", "run");
    let main_run2 = find_node(&g2, "src/main.rs", "run");
    let http_get2 = find_node(&g2, "src/net/http.rs", "get");
    let edges2 = edges_from(&g2, &http_get2.id);
    assert_eq!(edges2.len(), 2, "edges2: {edges2:?}");
    assert!(edges2.contains(&(lib_run2.id.as_str(), Confidence::Heuristic)));
    assert!(edges2.contains(&(main_run2.id.as_str(), Confidence::Heuristic)));

    // 3. Pass 2 hybrid re-export: file variant re-exports `pub use crate::net::fs;` while inline
    //    variant defines its own `pub mod fs { pub fn open() {} }` behind `pub use imp::*;`.
    let dir3 = TempDir::new().expect("dir3");
    fs::create_dir_all(dir3.path().join("src/net")).expect("create src/net");
    fs::write(
        dir3.path().join("Cargo.toml"),
        "[package]\nname = \"r17c\"\n",
    )
    .expect("Cargo.toml");
    fs::write(dir3.path().join("src/net/mod.rs"), "pub mod fs;\n").expect("write net/mod.rs");
    fs::write(dir3.path().join("src/net/fs.rs"), "pub fn open() {}\n").expect("write net/fs.rs");
    fs::write(dir3.path().join("src/unix.rs"), "pub use crate::net::fs;\n").expect("write unix.rs");
    fs::write(
        dir3.path().join("src/caller.rs"),
        "pub fn call() { crate::fs::open(); }\n",
    )
    .expect("write caller.rs");
    fs::write(
        dir3.path().join("src/lib.rs"),
        r#"
pub mod net;
#[cfg(unix)]
#[path = "unix.rs"]
pub mod imp;
#[cfg(not(unix))]
pub mod imp {
    pub mod fs {
        pub fn open() {}
    }
}
pub use imp::*;
pub mod caller;
"#,
    )
    .expect("write lib.rs");

    let g3 = scan_no_cache(&dir3);
    let net_open = find_node(&g3, "src/net/fs.rs", "open");
    let inline_open = find_node(&g3, "src/lib.rs", "imp::fs::open");
    let caller_call = find_node(&g3, "src/caller.rs", "call");
    let edges3 = edges_from(&g3, &caller_call.id);
    assert_eq!(edges3.len(), 2, "edges3: {edges3:?}");
    assert!(edges3.contains(&(net_open.id.as_str(), Confidence::Heuristic)));
    assert!(edges3.contains(&(inline_open.id.as_str(), Confidence::Heuristic)));
}

fn extract(language: viz::schema::Language, source: &str) -> viz::analyze::ExtractedFile {
    let extractor = viz::analyze::extractor_for(language);
    let mut parser = tree_sitter::Parser::new();
    parser
        .set_language(&extractor.ts_language())
        .expect("set language");
    let tree = parser.parse(source, None).expect("parse");
    extractor.extract("a", source, &tree)
}

fn call_text_len(file: &viz::analyze::ExtractedFile) -> usize {
    let qualifier = |c: &viz::analyze::RawCall| c.qualifier.as_ref().map_or(0, String::len);
    file.calls
        .iter()
        .map(|c| c.raw_target.len() + qualifier(c))
        .sum()
}

#[test]
fn long_method_chains_do_not_copy_the_receiver_into_every_call() {
    use viz::schema::Language;
    let links = 2000;
    let py = format!(
        "(q{})\nos.path.join(x).strip()\na.b.c()\n",
        (0..links).fold(String::new(), |s, i| s + &format!("\n  .add('k{i}', {i})"))
    );
    let py = extract(Language::Python, &py);
    assert!(
        call_text_len(&py) <= py.calls.len() * 512,
        "{}",
        call_text_len(&py)
    );
    let find = |name: &str| py.calls.iter().find(|c| c.callee_name == name).unwrap();
    assert_eq!(find("strip").qualifier.as_deref(), Some("os.path.join(x)"));
    assert_eq!(find("c").qualifier.as_deref(), Some("a.b"));
    assert_eq!(find("c").raw_target, "a.b.c");

    let rs = format!(
        "fn f() {{ q{}; self.x.y(); foo().bar(); }}",
        (0..links).fold(String::new(), |s, i| s + &format!(".add(\"k{i}\", {i})"))
    );
    let rs = extract(Language::Rust, &rs);
    assert!(
        call_text_len(&rs) <= rs.calls.len() * 512,
        "{}",
        call_text_len(&rs)
    );
    let find = |name: &str| rs.calls.iter().find(|c| c.callee_name == name).unwrap();
    assert_eq!(find("y").raw_target, "self.x.y");
    assert_eq!(find("bar").raw_target, "foo().bar");
}

#[test]
fn deeply_nested_functions_cap_the_qualified_name() {
    let depth = 300;
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.rs"),
        format!("{}g(){}", "fn f(){".repeat(depth), "}".repeat(depth)),
    )
    .expect("write a.rs");
    let py: String = (0..depth)
        .map(|i| format!("{}def f():\n", " ".repeat(i)))
        .collect();
    fs::write(
        dir.path().join("a.py"),
        format!("{py}{}pass\n", " ".repeat(depth)),
    )
    .expect("write a.py");

    let graph = scan_no_cache(&dir);
    let local: Vec<_> = graph.nodes.iter().filter(|n| !n.external).collect();
    assert_eq!(local.len(), 2 * depth);
    let longest = local.iter().map(|n| n.qualified_name.len()).max().unwrap();
    assert!(longest < 100, "qualified name of {longest} bytes");
    let ids: std::collections::HashSet<_> = graph.nodes.iter().map(|n| &n.id).collect();
    assert_eq!(ids.len(), graph.nodes.len(), "node ids must stay unique");
}

#[test]
fn python_long_receiver_keeps_its_import_root_for_resolution() {
    let dir = TempDir::new().expect("temp dir");
    let args = (0..20).fold(String::new(), |s, i| s + &format!("'column_{i}': [{i}], "));
    fs::write(
        dir.path().join("a.py"),
        format!(
            "import pandas as pd\n\nclass Exporter:\n    def to_csv(self): pass\n\n\
             def long():\n    pd.DataFrame({{{args}}}).to_csv()\n    pd.DataFrame({{}}).to_csv()\n"
        ),
    )
    .expect("write a.py");

    let graph = scan_no_cache(&dir);
    let long = find_node(&graph, "a.py", "long");
    let method = find_node(&graph, "a.py", "Exporter.to_csv");
    assert!(
        !edges_from(&graph, &long.id)
            .iter()
            .any(|(id, _)| *id == method.id),
        "calls on an external import must not resolve to a project method"
    );
}

#[test]
fn python_calls_inside_a_broken_operator_are_kept() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(dir.path().join("a.py"), "x is f())\n~not").expect("write a.py");

    let graph = scan_no_cache(&dir);
    let module = find_node(&graph, "a.py", "a.py::<module>");
    assert_eq!(
        edges_from(&graph, &module.id),
        [("ext::f", Confidence::External)]
    );
}

#[test]
fn rust_external_import_is_not_shadowed_by_memoized_deep_query() {
    // `x` re-exports `clap::Thing` through a glob chain, and crate `b` has its own `Thing`.
    // The deep query for `crate::x::Thing::go()` must not leak a memoized answer into the
    // top-level query for `Thing::other()`, which has to stay external (not `b::Thing::other`).
    let dir = TempDir::new().expect("temp dir");
    let files = [
        ("Cargo.toml", "[workspace]\nmembers = [\"a\", \"b\"]\n"),
        ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
        ("b/Cargo.toml", "[package]\nname = \"b\"\n"),
        ("b/src/lib.rs", "pub struct Thing;\nimpl Thing { pub fn other() {} }\n"),
        ("a/src/lib.rs", "pub mod x;\npub mod a1;\npub mod a2;\npub mod a3;\npub mod b1;\npub mod n;\npub mod m;\npub mod imp;\npub mod f;\n"),
        ("a/src/x.rs", "pub use crate::a1::*;\npub use crate::b1::*;\n"),
        ("a/src/a1.rs", "pub use crate::a2::*;\n"),
        ("a/src/a2.rs", "pub use crate::a3::*;\n"),
        ("a/src/a3.rs", "pub use crate::n::*;\n"),
        ("a/src/b1.rs", "pub use crate::n::*;\n"),
        ("a/src/n.rs", "pub use crate::m::*;\n"),
        ("a/src/m.rs", "pub use clap::Thing;\n"),
        ("a/src/imp.rs", "use crate::x::*;\nimpl Thing { pub fn go() {} }\n"),
        ("a/src/f.rs", "use crate::x::*;\npub fn f() { crate::x::Thing::go(); Thing::other(); }\n"),
    ];
    for (path, text) in files {
        let path = dir.path().join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create dir");
        fs::write(path, text).expect("write file");
    }

    let graph = scan_no_cache(&dir);
    let f = find_node(&graph, "a/src/f.rs", "f");
    let callees: Vec<_> = edges_from(&graph, &f.id)
        .into_iter()
        .map(|(id, _)| id)
        .collect();
    assert!(callees.contains(&"ext::Thing::other"), "{callees:?}");
    assert!(
        !callees.iter().any(|id| id.starts_with("b/")),
        "{callees:?}"
    );
}

#[test]
fn rust_static_and_const_initializer_calls_belong_to_module_caller() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("main.rs"),
        r#"static CONFIG: Lazy<Config> = Lazy::new(|| load_config());
const N: usize = compute();
thread_local! { static X: T = T { #[cfg(a)] f: make() }; }
lazy_static! { static ref Y: T = build(); }
criterion_main!(benches);
impl_trait!(Foo);
wrap! { #[cfg(b)] fn wrapped() { let v = inner(); } pub const fn w2() -> u8 { inner() } }
wrap! { const fn w3<T>() where T: X<Y = u8> { inner() } fn z<T, const N: usize>() where T: 'static + X<Y = u8> { inner() } static W: T = make(); fn z2() { inner() } }
static V: T = m!(a());
wrap! { pub fn check<const N: usize>() { const { assert!(N > 0) } let v = inner(); } }
#[doc = include_str!("x.md")]
struct D;
struct S;
impl S { const K: usize = assoc(); }
mod m { static Q: u8 = modded(); }

fn load_config() {}
fn compute() {}
fn make() {}
fn build() {}
fn assoc() {}
fn modded() {}
fn inner() {}
fn a() {}
fn main() { static Z: u8 = inner(); }
"#,
    )
    .expect("write main.rs");
    // A stray `}` or a half-typed `const` spills function code to file level: not initializer calls.
    fs::write(
        dir.path().join("spill.rs"),
        "fn t() { if x { a(); }}\n    a();\n}\nconst A: u8 =\nfn f(x: u8) { a(); }\n",
    )
    .expect("write spill.rs");

    let graph = scan_no_cache(&dir);
    let module = find_node(&graph, "main.rs", "main.rs::<module>");
    let edges = edges_from(&graph, &module.id);
    for callee in ["load_config", "compute", "make", "build", "a"] {
        let node = find_node(&graph, "main.rs", callee);
        assert!(!node.is_entry_point, "{callee} has a caller");
        assert!(edges.iter().any(|(id, _)| *id == node.id), "{callee} edge");
    }
    // Initializers inside an impl or inline mod would resolve against the wrong scope: dropped.
    for callee in ["assoc", "modded"] {
        assert!(
            find_node(&graph, "main.rs", callee).is_entry_point,
            "{callee}"
        );
    }
    // `Lazy::new`, `m!` and the second `make` are the only other real calls: item-level macro invocations, attributes and
    // calls in macro-wrapped fn bodies are not initializer calls.
    assert_eq!(edges.len(), 8, "{edges:?}");
    assert!(!graph
        .nodes
        .iter()
        .any(|n| n.file.as_deref() == Some("spill.rs") && n.name == "<module>"));
    let main = find_node(&graph, "main.rs", "main");
    let inner = find_node(&graph, "main.rs", "inner");
    assert_eq!(
        edges_from(&graph, &main.id),
        [(inner.id.as_str(), Confidence::Exact)]
    );
    let entries: Vec<_> = graph.entry_points.iter().map(String::as_str).collect();
    assert_eq!(&entries[..2], [main.id.as_str(), module.id.as_str()]);
}

#[test]
fn rust_calls_through_struct_fields_lead_to_the_functions_stored_in_them() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("main.rs"),
        r#"mod cmds;
mod command;
use command::Command;

const BUILTINS: &[Command] = &[
    Command { name: "echo", run: echo },
    Command { name: "exit", /* why */ run: cmds::exit as fn() },
];
static OPS: Ops = Ops { open, close: close::<u8> };
static LATE: fn() = { let mut hook = echo; hook = OPS.open; hook };

fn main() {
    let more = vec![Command { name: "type", run: self::typ }];
    for command in BUILTINS.iter().chain(&more) {
        (command.run)();
    }
    let run = /* why */ BUILTINS[0].run;
    run();
    let Command { run: go, .. } = find("echo");
    go();
}

fn assigned(command: &mut Command) {
    command.hook = Some(Box::new(Command::hooked));
    if let Some(hook) = &command.hook {
        hook();
    }
    hook();
    command.hook.as_ref().map(|f| f());
    command.run();
    (command.name)();
    (OPS.open)();
    (OPS.close)();
    let echo = OPS.open;
    fn nested() { echo(); }
    echo();
}

fn set(command: &mut Command, name: fn(), close: fn()) {
    command.name = name;
    command.open = close;
}

fn find(name: &str) -> &Command { &BUILTINS[0] }
fn echo() {}
fn typ() {}
fn hook() {}
fn name() {}
fn open() {}
fn close<T>() {}
"#,
    )
    .expect("write main.rs");
    fs::write(
        dir.path().join("command.rs"),
        "pub struct Command { pub name: &'static str, pub run: fn(), pub hook: Option<Box<dyn Fn()>> }\nimpl Command {\n    pub fn hooked() {}\n    fn new(name: &'static str, run: fn()) -> Self { Self { name, run, hook: None } }\n}\nfn run() {}\n",
    )
    .expect("write command.rs");
    fs::write(dir.path().join("cmds.rs"), "pub fn exit() {}\n").expect("write cmds.rs");

    let graph = scan_no_cache(&dir);
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    let from = |name| {
        let mut edges = edges_from(&graph, id("main.rs", name));
        edges.retain(|(_, confidence)| *confidence != Confidence::External);
        edges
    };
    let run = [
        (id("cmds.rs", "exit"), Confidence::Heuristic),
        (id("main.rs", "echo"), Confidence::Heuristic),
        (id("main.rs", "typ"), Confidence::Heuristic),
    ];
    let mut expected = run.repeat(2);
    expected.push((id("main.rs", "find"), Confidence::Exact));
    expected.extend(run);
    assert_eq!(from("main"), expected);
    let hooked = (id("command.rs", "Command::hooked"), Confidence::Heuristic);
    // Outside the `if`, `hook` is the function again, and `command.run()` only calls methods.
    let hook = (id("main.rs", "hook"), Confidence::Exact);
    let open = (id("main.rs", "open"), Confidence::Heuristic);
    let close = (id("main.rs", "close"), Confidence::Heuristic);
    // The parameters of `set` are not the functions of the same names.
    assert_eq!(from("assigned"), [hooked, hook, hooked, open, close, open]);
    let echo = (id("main.rs", "echo"), Confidence::Exact);
    assert_eq!(from("assigned::nested"), [echo]);
}

#[test]
fn rust_calls_through_tables_and_variables_lead_to_the_functions_stored_in_them() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("main.rs"),
        r#"mod other;
static TABLE: &[(&str, fn(i32))] = &[("a", a), /* why */ ("b", b)];
static MAP: LazyLock<HashMap<&str, fn(i32)>> = LazyLock::new(|| HashMap::from([("c", c as fn(i32))]));

fn indexed() {
    TABLE[0].1(1);
    (TABLE[0].1)(1);
    MAP["c"](1);
    let run;
    run = TABLE[0].1;
    run(1);
}

fn looked_up(key: &str) {
    for (_, run) in TABLE { run(1) }
    if let Some(&run) = MAP.get(key) { Some(run(1)); } else { run(1) }
    match MAP.get(key) { Some(run) if ready(1) => run(1), _ => {} }
    let Some(run) = MAP.get(key) else { return };
    run(1);
}

fn local() {
    let mut table = HashMap::new();
    table.insert("a", a);
    table["a"](1);
    {
        let run = other::d;
        run(1);
        let run = |x| x;
        run(1);
    }
    if let Some(run) = table.get(run(1)) {}
    run(1);
}

fn unrelated(table: &[fn(i32)], x: i32) {
    table[0](1);
    (x)(1);
}

fn a(x: i32) {}
fn b(x: i32) {}
fn c(x: i32) {}
fn run(x: i32) {}
fn ready(x: i32) -> bool { true }
"#,
    )
    .expect("write main.rs");
    fs::write(
        dir.path().join("other.rs"),
        "pub fn d(x: i32) {}\npub fn elsewhere() { crate::MAP[\"c\"](1); }\n",
    )
    .expect("write other.rs");

    let graph = scan_no_cache(&dir);
    let from = |file, name| {
        let edges = edges_from(&graph, &find_node(&graph, file, name).id);
        let edges = edges.into_iter().filter(|e| e.1 != Confidence::External);
        let name = |id| &*graph.nodes.iter().find(|n| n.id == id).unwrap().name;
        edges.map(|(id, c)| (name(id), c)).collect::<Vec<_>>()
    };
    let guess = |name| (name, Confidence::Heuristic);
    let exact = |name| (name, Confidence::Exact);
    let tables = ["a", "b", "a", "b", "c", "a", "b"].map(guess);
    assert_eq!(from("main.rs", "indexed"), tables);
    assert_eq!(
        from("main.rs", "looked_up"),
        [
            guess("a"),
            guess("b"),
            guess("c"),
            exact("run"),
            exact("ready"),
            guess("c"),
            guess("c"),
        ]
    );
    assert_eq!(
        from("main.rs", "local"),
        // The closure is not `other::d`, and a variable means nothing in its own initializer.
        [
            guess("a"),
            guess("d"),
            exact("run"),
            exact("run"),
            exact("run"),
        ]
    );
    assert_eq!(from("main.rs", "unrelated"), []);
    assert_eq!(from("other.rs", "elsewhere"), [guess("c")]);
    assert!(graph.nodes.iter().all(|n| n.qualified_name != "x"));
}

/// Each line of the Python function `caller` in `main.py` that calls functions of the project as
/// best guesses, and their names.
fn python_guesses(files: &[(&str, &str)], caller: &str) -> Vec<(String, String)> {
    let dir = TempDir::new().expect("temp dir");
    for (path, source) in files {
        fs::write(dir.path().join(path), source).expect("write file");
    }
    let graph = scan_no_cache(&dir);
    let caller = find_node(&graph, "main.py", caller);
    let source: Vec<&str> = files[0].1.lines().collect();
    let mut guesses: Vec<(String, String)> = Vec::new();
    for edge in graph.edges.iter().filter(|e| e.caller_id == caller.id) {
        if edge.confidence == Confidence::Heuristic {
            let line = source[edge.line - 1].trim();
            let callee = graph.nodes.iter().find(|n| n.id == edge.callee_id);
            let name = &callee.expect("callee").name;
            match guesses.last_mut() {
                Some((last, names)) if last == line => *names += &format!(" {name}"),
                _ => guesses.push((line.to_string(), name.to_string())),
            }
        }
    }
    guesses
}

#[test]
fn python_calls_through_fields_lead_to_the_functions_stored_in_them() {
    let main = r#"from command import Command, Other
import cmds

COMMANDS = [Command("echo", echo), Command(  # why
    "exit", cmds.leave), Command(name="type", run=type_of)]
other = Other(unrelated, name)
sorted([], key=unrelated)

class Shell:
    on_exit = leave_shell

    def __init__(self, name, parser):
        self.hook, self.other = self.on_hook, 1
        self.name = name
        self.missing = self.nowhere
        self.text = self.full_url
        parser.set_defaults(func=self.on_func)

    def on_hook(self): pass
    def on_func(self): pass
    @cached_property(ttl=3)  # why
    def full_url(self): pass

def main(args, shell):
    class Command:
        run: int
        name: str
    for command in COMMANDS:
        command.run(args)
    (command.run)(1)
    run = command.run
    run(2)
    shell.hook()
    shell.on_exit()
    args.func(args)
    shell.name()
    shell.missing()
    shell.text()
    args.get("x")
    args.key()

def echo(args): pass
def type_of(args): pass
def leave_shell(): pass
def unrelated(): pass
def name(): pass
"#;
    let command = r#"from dataclasses import dataclass

@dataclass
class Command:
    count: ClassVar[int] = 0
    name: str
    # what it does
    run: object = None

class Other:
    def __init__(self, get, title: str = "", *rest): pass
"#;
    let files = [
        ("main.py", main),
        ("command.py", command),
        ("cmds.py", "def leave(args): pass\n"),
        ("far.py", "class Far:\n    def nowhere(self): pass\n"),
    ];
    let expected = [
        ("command.run(args)", "leave echo type_of"),
        ("(command.run)(1)", "leave echo type_of"),
        ("run(2)", "leave echo type_of"),
        ("shell.hook()", "on_hook"),
        ("shell.on_exit()", "leave_shell"),
        ("args.func(args)", "on_func"),
    ];
    let expected = expected.map(|(line, names)| (line.to_string(), names.to_string()));
    assert_eq!(python_guesses(&files, "main"), expected);
}

#[test]
fn python_calls_through_tables_lead_to_the_functions_stored_in_them() {
    let main = r#"COMMANDS = {
    # first
    "a": a,  # last
    "b": (b, "help"),
}
COMMANDS["c"] = c
ENTRIES = [{"name": "a", "run": a}]
HOOKS = []
HOOKS.append(hook)

def main(name, entries, steps, c):
    COMMANDS[name](1)
    COMMANDS["a"](2)
    COMMANDS.get(name, b)(3)
    if run := COMMANDS.get("b"):
        run(4)
    handler, _ = COMMANDS[name] or None
    handler(5)
    for key, g in COMMANDS.items():
        g(6)
    x = [h(7) for h in reversed(HOOKS)]
    for entry in ENTRIES:
        entry["run"](8)
    for step in (a, b):
        step(9)
    table = {"a": a, "c": c}
    table[name](10)
    # No function was put in `steps` here, and the others are not in scope.
    for step in steps:
        step(11)
    h(12)
    g, *others = COMMANDS, a, b
    run = 1
    int(a)

def a(x): pass
def b(x): pass
def c(x): pass
def h(x): pass
def hook(x): pass
"#;
    let other = "steps = COMMANDS = {'q': far}\nsteps = [far]\ndef far(): pass\n";
    let expected = [
        ("COMMANDS[name](1)", "a b c"),
        ("COMMANDS[\"a\"](2)", "a"),
        ("COMMANDS.get(name, b)(3)", "a b c"),
        ("run(4)", "b"),
        ("handler(5)", "a b c"),
        ("g(6)", "a b c"),
        ("x = [h(7) for h in reversed(HOOKS)]", "hook"),
        ("entry[\"run\"](8)", "a"),
        ("step(9)", "a b"),
        ("table[name](10)", "a"),
    ];
    let expected = expected.map(|(line, names)| (line.to_string(), names.to_string()));
    let files = [("main.py", main), ("other.py", other)];
    assert_eq!(python_guesses(&files, "main"), expected);
}

#[test]
fn python_module_attributes_and_generic_types_are_not_stored_functions() {
    let main = r#"import helpers
import pkg.tools

run = helpers.run
walk = pkg.tools.walk
boxes = Box[int](1)

def main(c):
    run()
    walk()
    helpers.Box[int](1)

def other(): pass

class Box:
    def __init__(self, x):
        self.run = other
        self.walk = other
        self.items = {"Box": other}
"#;
    let files = [
        ("main.py", main),
        ("helpers.py", "def run(): pass\ndef walk(): pass\n"),
    ];
    let expected = [("run()", "run"), ("walk()", "walk")];
    let expected = expected.map(|(line, names)| (line.to_string(), names.to_string()));
    assert_eq!(python_guesses(&files, "main"), expected);
}

#[test]
fn python_variables_hold_functions_only_in_their_scope() {
    let main = r#"COMMANDS = {"a": a, "b": b}
run = COMMANDS["a"]

def setup():
    steps = [a]
    return {"entry": (b, "help")}

class Shell:
    def __init__(self, *hooks: int):
        self.first, self.second = (
            a,  # why
            b,
        )

def main(c, steps, items, *hooks, **others):
    run(1)
    for step in steps:
        step(2)
    for hook in hooks:
        hook(3)
    x = [echo for echo in items]
    c.echo = echo
    c.echo(4)
    for key in COMMANDS[key()]:
        key(5)
    c.first(6)
    c.second(7)
    handler, _ = c["entry"]
    handler(8)
    def inner(run):
        run(9)
    def run(): pass
    run(10)
    for step in (a, echo): step(11)
    for i, (name, fn) in enumerate(COMMANDS): fn(12)
    *others, c.last = a, b, echo
    c.last(13)

def helper(run):
    run(14)
    for step in [b, int]: step(15)

def a(x): pass
def b(x): pass
def echo(x): pass
def key(): pass
"#;
    let far = "def far(): pass\nhooks = [far]\n";
    let files = [("main.py", main), ("far.py", far)];
    let expected = [
        ("run(1)", "a"),
        ("c.echo(4)", "echo"),
        ("key(5)", "a b"),
        ("c.first(6)", "a"),
        ("c.second(7)", "b"),
        ("handler(8)", "b"),
        ("for step in (a, echo): step(11)", "a echo"),
        ("for i, (name, fn) in enumerate(COMMANDS): fn(12)", "a b"),
    ];
    let expected = expected.map(|(line, names)| (line.to_string(), names.to_string()));
    assert_eq!(python_guesses(&files, "main"), expected);
    assert_eq!(python_guesses(&files, "main.inner"), []);
    let own = ("for step in [b, int]: step(15)", "b");
    let own = (own.0.to_string(), own.1.to_string());
    assert_eq!(python_guesses(&files, "helper"), [own]);
}

#[test]
fn a_python_function_replaced_by_a_stored_one_may_still_be_called() {
    let dir = TempDir::new().expect("temp dir");
    let write = |name: &str, text: &str| fs::write(dir.path().join(name), text).expect("write");
    write("lib.py", "def send(): pass\n");
    write("more.py", "def fetch(): pass\n");
    write(
        "main.py",
        r#"
from lib import send
from more import *

def log(): pass
def other(): pass

class Client:
    def __init__(self): pass

if settings.log:
    Client = settings.log
    fetch = settings.log

def make():
    Client()
    fetch()

def configure(opts):
    global log, send
    log, send = opts.log, opts.log
    log()
    send()

def shadow(opts):
    log = opts.log
    log()

configure(Options(log=other))
"#,
    );
    let graph = scan_no_cache(&dir);
    let id = |file, name| find_node(&graph, file, name).id.as_str();
    let other = (id("main.py", "other"), Confidence::Heuristic);
    let log = (id("main.py", "log"), Confidence::Exact);
    let send = (id("lib.py", "send"), Confidence::Exact);
    let configure = edges_from(&graph, id("main.py", "configure"));
    assert_eq!(configure, [log, other, send, other]);
    assert_eq!(edges_from(&graph, id("main.py", "shadow")), [other]);
    let client = (id("main.py", "Client.__init__"), Confidence::Exact);
    let fetch = (id("more.py", "fetch"), Confidence::Exact);
    let make = edges_from(&graph, id("main.py", "make"));
    assert_eq!(make, [client, other, other, fetch]);
}
