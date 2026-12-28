use std::fs;
use tempfile::TempDir;
use viz::schema::{Confidence, Graph, Node};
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

fn find_node<'a>(graph: &'a Graph, file: &str, qname: &str) -> &'a Node {
    graph
        .nodes
        .iter()
        .find(|n| n.file.as_deref() == Some(file) && n.qualified_name == qname)
        .unwrap_or_else(|| {
            let names: Vec<_> = graph
                .nodes
                .iter()
                .filter(|n| n.file.as_deref() == Some(file))
                .map(|n| n.qualified_name.as_str())
                .collect();
            panic!("node {file}::{qname} not found; available: {names:?}")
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
fn analyzes_ts_esm_imports_barrels_aliases_and_nodenext_js_extensions() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src/utils")).expect("create src/utils");
    fs::create_dir_all(dir.path().join("src/net")).expect("create src/net");

    fs::write(
        dir.path().join("src/utils/math.ts"),
        r#"
export function add(a: number, b: number): number {
    return a + b;
}

export const double = (x: number): number => add(x, x);

export default function compute(x: number): number {
    return double(x);
}
"#,
    )
    .expect("write math.ts");

    fs::write(
        dir.path().join("src/net/http.ts"),
        r#"
export function fetchJson(url: string): void {
    fetch(url);
}
"#,
    )
    .expect("write http.ts");

    // Barrel index.ts using `export *`, named alias re-export, and `export * as`.
    fs::write(
        dir.path().join("src/utils/index.ts"),
        r#"
export * from "./math.js";
export { default as runCompute } from "./math.js";
export * as http from "../net/http.js";
"#,
    )
    .expect("write utils/index.ts");

    fs::write(
        dir.path().join("src/app.ts"),
        r#"
import type { Something } from "./utils/math";
import compute, { add as sum, type Ignored } from "./utils/math.js";
import { runCompute, double, http } from "@/utils";
import * as utilsNs from "./utils";

export function main(): void {
    sum(1, 2);
    compute(3);
    runCompute(4);
    double(5);
    http.fetchJson("/api");
    utilsNs.http.fetchJson("/api2");
    utilsNs.add(6, 7);
}
"#,
    )
    .expect("write app.ts");

    let graph = scan_no_cache(&dir);

    let math_add = find_node(&graph, "src/utils/math.ts", "add");
    let math_double = find_node(&graph, "src/utils/math.ts", "double");
    let math_compute = find_node(&graph, "src/utils/math.ts", "compute");
    let http_fetch = find_node(&graph, "src/net/http.ts", "fetchJson");
    let app_main = find_node(&graph, "src/app.ts", "main");

    assert_eq!(
        edges_from(&graph, &math_double.id),
        vec![(math_add.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &math_compute.id),
        vec![(math_double.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &app_main.id),
        vec![
            (math_add.id.as_str(), Confidence::Exact),
            (math_compute.id.as_str(), Confidence::Exact),
            (math_compute.id.as_str(), Confidence::Exact),
            (math_double.id.as_str(), Confidence::Exact),
            (http_fetch.id.as_str(), Confidence::Exact),
            (http_fetch.id.as_str(), Confidence::Exact),
            (math_add.id.as_str(), Confidence::Exact),
        ]
    );
    assert!(app_main.is_entry_point);
}

#[test]
fn analyzes_ts_classes_inheritance_constructors_this_super_and_field_arrows() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src")).expect("create src");

    fs::write(
        dir.path().join("src/base.ts"),
        r#"
export class Base {
    constructor(name: string) {
        this.init(name);
    }

    init(_name: string): void {}

    static createDefault(): Base {
        return new Base("default");
    }
}
"#,
    )
    .expect("write base.ts");

    fs::write(
        dir.path().join("src/worker.ts"),
        r#"
import { Base } from "./base";

export class Worker extends Base {
    constructor(name: string) {
        super(name);
    }

    onClick = (): void => {
        this.init("clicked");
        super.init("super");
    };
}

export class EmptyChild extends Base {}
export class PlainEmpty {}
"#,
    )
    .expect("write worker.ts");

    // Unrelated class sharing the name `PlainEmpty` with a constructor — must NOT be linked.
    fs::write(
        dir.path().join("src/other.ts"),
        r#"
export class PlainEmpty {
    constructor() {}
}
"#,
    )
    .expect("write other.ts");

    fs::write(
        dir.path().join("src/run.ts"),
        r#"
import { Worker, EmptyChild, PlainEmpty } from "./worker";
import * as wmod from "./worker";

export function start(): void {
    const w = new Worker("a");
    w.onClick();
    new EmptyChild("b");
    new PlainEmpty();
    new wmod.Worker("c");
    Worker.createDefault();
    wmod.Worker.createDefault();
}
"#,
    )
    .expect("write run.ts");

    let graph = scan_no_cache(&dir);

    let base_ctor = find_node(&graph, "src/base.ts", "Base.constructor");
    let base_init = find_node(&graph, "src/base.ts", "Base.init");
    let base_create = find_node(&graph, "src/base.ts", "Base.createDefault");
    let worker_ctor = find_node(&graph, "src/worker.ts", "Worker.constructor");
    let worker_click = find_node(&graph, "src/worker.ts", "Worker.onClick");
    let other_empty_ctor = find_node(&graph, "src/other.ts", "PlainEmpty.constructor");
    let run_start = find_node(&graph, "src/run.ts", "start");

    assert_eq!(
        edges_from(&graph, &base_ctor.id),
        vec![(base_init.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &worker_ctor.id),
        vec![(base_ctor.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &worker_click.id),
        vec![
            (base_init.id.as_str(), Confidence::Exact),
            (base_init.id.as_str(), Confidence::Exact),
        ]
    );
    let start_edges = edges_from(&graph, &run_start.id);
    assert_eq!(
        start_edges,
        vec![
            (worker_ctor.id.as_str(), Confidence::Exact),
            (worker_click.id.as_str(), Confidence::Heuristic),
            (base_ctor.id.as_str(), Confidence::Exact),
            ("ext::PlainEmpty", Confidence::External),
            (worker_ctor.id.as_str(), Confidence::Exact),
            (base_create.id.as_str(), Confidence::Exact),
            (base_create.id.as_str(), Confidence::Exact),
        ]
    );
    assert!(!start_edges.iter().any(|(id, _)| *id == other_empty_ctor.id));
}

#[test]
fn analyzes_commonjs_require_module_exports_object_methods_and_module_entry() {
    let dir = TempDir::new().expect("temp dir");

    fs::write(
        dir.path().join("helpers.js"),
        r#"
function helperImpl(x) {
    return x + 1;
}

const api = {
    fetch() {
        return helperImpl(1);
    },
    run: () => helperImpl(2),
};

module.exports = {
    helper: helperImpl,
    api,
};
"#,
    )
    .expect("write helpers.js");

    fs::write(
        dir.path().join("default_fn.js"),
        r#"
function boot() {
    return 42;
}
module.exports = boot;
"#,
    )
    .expect("write default_fn.js");

    fs::write(
        dir.path().join("index.js"),
        r#"
const { helper, api } = require("./helpers");
const hmod = require("./helpers");
const boot = require("./default_fn");

helper(1);
api.fetch();
api.run();
hmod.helper(2);
boot();
"#,
    )
    .expect("write index.js");

    let graph = scan_no_cache(&dir);

    let helper_impl = find_node(&graph, "helpers.js", "helperImpl");
    let api_fetch = find_node(&graph, "helpers.js", "api.fetch");
    let api_run = find_node(&graph, "helpers.js", "api.run");
    let boot = find_node(&graph, "default_fn.js", "boot");
    let index_mod = find_node(&graph, "index.js", "index.js::<module>");

    assert_eq!(
        edges_from(&graph, &index_mod.id),
        vec![
            (helper_impl.id.as_str(), Confidence::Exact),
            (api_fetch.id.as_str(), Confidence::Exact),
            (api_run.id.as_str(), Confidence::Exact),
            (helper_impl.id.as_str(), Confidence::Exact),
            (boot.id.as_str(), Confidence::Exact),
        ]
    );
    assert!(index_mod.is_entry_point);
    // `require` itself must not appear as a noisy external call.
    assert!(!graph.nodes.iter().any(|n| n.id == "ext::require"));
}

#[test]
fn analyzes_tsx_and_jsx_components_ignoring_html_tags() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src/components")).expect("create components");

    fs::write(
        dir.path().join("src/components/Button.tsx"),
        r#"
export default function Button({ onClick }: { onClick: () => void }) {
    return <button onClick={onClick}>Click</button>;
}
"#,
    )
    .expect("write Button.tsx");

    fs::write(
        dir.path().join("src/components/ui.jsx"),
        r#"
export const Card = ({ children }) => <section>{children}</section>;
"#,
    )
    .expect("write ui.jsx");

    fs::write(
        dir.path().join("src/App.tsx"),
        r#"
import Button from "./components/Button";
import * as Ui from "./components/ui";

function handleSave(): void {}

export function App() {
    return (
        <div className="root">
            <Ui.Card>
                <span>Hello</span>
                <Button onClick={() => handleSave()} />
            </Ui.Card>
        </div>
    );
}
"#,
    )
    .expect("write App.tsx");

    let graph = scan_no_cache(&dir);

    let button = find_node(&graph, "src/components/Button.tsx", "Button");
    let card = find_node(&graph, "src/components/ui.jsx", "Card");
    let handle_save = find_node(&graph, "src/App.tsx", "handleSave");
    let app = find_node(&graph, "src/App.tsx", "App");

    assert_eq!(
        edges_from(&graph, &app.id),
        vec![
            (card.id.as_str(), Confidence::Exact),
            (button.id.as_str(), Confidence::Exact),
            (handle_save.id.as_str(), Confidence::Exact),
        ]
    );
    // Lowercase HTML tags (`div`, `span`, `button`, `section`) must NOT produce call nodes.
    assert!(!graph
        .nodes
        .iter()
        .any(|n| matches!(n.name.as_str(), "div" | "span" | "button" | "section")));
}

#[test]
fn isolates_external_npm_packages_chained_calls_and_deep_expressions() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("src")).expect("create src");

    // Local project files with same names as stdlib/npm modules and functions.
    fs::write(
        dir.path().join("src/fs.ts"),
        "export function readFileSync(_p: string): string { return ''; }\n",
    )
    .expect("write fs.ts");
    fs::write(
        dir.path().join("src/pg.ts"),
        "export class Client { constructor() {} }\n",
    )
    .expect("write pg.ts");
    fs::write(
        dir.path().join("src/app.ts"),
        r#"
import fs from "node:fs";
import { useState } from "react";
import { Client } from "@scope/pg";

function parse(): number {
    return 1;
}

function getObj(): { parse: () => number } {
    return { parse };
}

export function run(): void {
    fs.readFileSync("a.txt");
    useState(0);
    new Client();
    getObj().parse();
}
"#,
    )
    .expect("write app.ts");

    // Deeply nested binary expression (5,000 terms) must not overflow the stack.
    let mut deep = String::from("export function deep(): string {\n    return \"a\"");
    for _ in 0..5000 {
        deep.push_str(" + \"a\"");
    }
    deep.push_str(";\n}\n");
    fs::write(dir.path().join("src/deep.ts"), deep).expect("write deep.ts");

    let graph = scan_no_cache(&dir);

    let run = find_node(&graph, "src/app.ts", "run");
    let get_obj = find_node(&graph, "src/app.ts", "getObj");
    let free_parse = find_node(&graph, "src/app.ts", "parse");
    let local_fs = find_node(&graph, "src/fs.ts", "readFileSync");
    let local_pg = find_node(&graph, "src/pg.ts", "Client.constructor");

    let run_edges = edges_from(&graph, &run.id);
    assert_eq!(
        run_edges,
        vec![
            ("ext::fs.readFileSync", Confidence::External),
            ("ext::useState", Confidence::External),
            ("ext::Client", Confidence::External),
            (get_obj.id.as_str(), Confidence::Exact),
            // `getObj` returns `{ parse }`.
            (free_parse.id.as_str(), Confidence::Heuristic),
        ]
    );
    assert!(!run_edges
        .iter()
        .any(|(id, _)| *id == local_fs.id || *id == local_pg.id));
    assert!(graph.nodes.iter().any(|n| n.name == "deep"));
}

#[test]
fn review1_commonjs_object_exports_scopes_and_non_fn_properties() {
    let dir = TempDir::new().expect("temp dir");

    fs::write(
        dir.path().join("mod_fns.js"),
        r#"
function one() {}
function two() {}
function three() {}
function four() {}

module.exports = {
    foo: () => one(),
    bar: () => two(),
    baz: function () { return three(); },
    qux() { return four(); },
};
"#,
    )
    .expect("write mod_fns.js");

    fs::write(
        dir.path().join("mod_mixed.js"),
        r#"
function build() {}
function mk() { return {}; }

module.exports = {
    x: build(),
    ...mk(),
    nested: {
        run: () => build(),
    },
    C: class {
        m() { return build(); }
    },
};
"#,
    )
    .expect("write mod_mixed.js");

    fs::write(
        dir.path().join("consumer.js"),
        r#"
const m = require("./mod_fns");
const { bar, baz } = require("./mod_fns");

function go() {
    m.foo();
    m.bar();
    m.baz();
    m.qux();
    bar();
    baz();
}
"#,
    )
    .expect("write consumer.js");

    let graph = scan_no_cache(&dir);

    let foo = find_node(&graph, "mod_fns.js", "foo");
    let bar = find_node(&graph, "mod_fns.js", "bar");
    let baz = find_node(&graph, "mod_fns.js", "baz");
    let qux = find_node(&graph, "mod_fns.js", "qux");
    let one = find_node(&graph, "mod_fns.js", "one");
    let two = find_node(&graph, "mod_fns.js", "two");
    let three = find_node(&graph, "mod_fns.js", "three");
    let four = find_node(&graph, "mod_fns.js", "four");

    assert_eq!(
        edges_from(&graph, &foo.id),
        vec![(one.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &bar.id),
        vec![(two.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &baz.id),
        vec![(three.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &qux.id),
        vec![(four.id.as_str(), Confidence::Exact)]
    );

    let go = find_node(&graph, "consumer.js", "go");
    assert_eq!(
        edges_from(&graph, &go.id),
        vec![
            (foo.id.as_str(), Confidence::Exact),
            (bar.id.as_str(), Confidence::Exact),
            (baz.id.as_str(), Confidence::Exact),
            (qux.id.as_str(), Confidence::Exact),
            (bar.id.as_str(), Confidence::Exact),
            (baz.id.as_str(), Confidence::Exact),
        ]
    );

    let build = find_node(&graph, "mod_mixed.js", "build");
    let mk = find_node(&graph, "mod_mixed.js", "mk");
    let mixed_mod = find_node(&graph, "mod_mixed.js", "mod_mixed.js::<module>");
    let nested_run = find_node(&graph, "mod_mixed.js", "nested.run");
    let class_m = find_node(&graph, "mod_mixed.js", "C.m");

    assert_eq!(
        edges_from(&graph, &mixed_mod.id),
        vec![
            (build.id.as_str(), Confidence::Exact),
            (mk.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&graph, &nested_run.id),
        vec![(build.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &class_m.id),
        vec![(build.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn review1_object_methods_class_isolation_nested_objects_and_arrow_this() {
    let dir = TempDir::new().expect("temp dir");

    fs::write(
        dir.path().join("b.ts"),
        "export function save(): void {}\nexport function load(): void {}\n",
    )
    .expect("write b.ts");

    fs::write(
        dir.path().join("obj.ts"),
        r#"
import { save, load } from "./b";

export function mk() {
    return {
        save() {
            save();
        },
    };
}

register({ load() { load(); } });

export function callLoad() {
    load();
}

export class Service {
    save(): void {}
    go(): void {
        const h = { attach: () => {} };
        const cb = () => this.save();
        cb();
    }
    run(): void {
        this.save();
        this.attach();
    }
}

export const api = {
    users: {
        list() { return 1; },
    },
    posts: {
        del() { return 2; },
    },
};

export function useApi() {
    api.users.list();
    api.posts.del();
}
"#,
    )
    .expect("write obj.ts");

    let graph = scan_no_cache(&dir);

    let b_save = find_node(&graph, "b.ts", "save");
    let b_load = find_node(&graph, "b.ts", "load");
    let mk_save = find_node(&graph, "obj.ts", "mk.save");
    let call_load = find_node(&graph, "obj.ts", "callLoad");
    let svc_save = find_node(&graph, "obj.ts", "Service.save");
    let svc_cb = find_node(&graph, "obj.ts", "Service.go.cb");
    let svc_run = find_node(&graph, "obj.ts", "Service.run");
    let api_users_list = find_node(&graph, "obj.ts", "api.users.list");
    let api_posts_del = find_node(&graph, "obj.ts", "api.posts.del");
    let use_api = find_node(&graph, "obj.ts", "useApi");

    // Shorthand object method `save()` must NOT shadow imported `save` with a self-loop.
    assert_eq!(
        edges_from(&graph, &mk_save.id),
        vec![(b_save.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &call_load.id),
        vec![(b_load.id.as_str(), Confidence::Exact)]
    );

    // Arrow function `cb` inherits `this` from `Service`, while object literal `{ load }` inside
    // `Service.go()` must NOT attach `load` to `Service`.
    assert_eq!(
        edges_from(&graph, &svc_cb.id),
        vec![(svc_save.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &svc_run.id),
        vec![
            (svc_save.id.as_str(), Confidence::Exact),
            ("ext::.attach", Confidence::External),
        ]
    );

    // Nested object methods resolve with their full container path (`api.users`, `api.posts`).
    assert_eq!(
        edges_from(&graph, &use_api.id),
        vec![
            (api_users_list.id.as_str(), Confidence::Exact),
            (api_posts_del.id.as_str(), Confidence::Exact),
        ]
    );
}

#[test]
fn review1_import_then_export_barrels_and_external_reexport_isolation() {
    let dir = TempDir::new().expect("temp dir");

    fs::write(
        dir.path().join("real.ts"),
        "export function foo(): void {}\n",
    )
    .expect("write real.ts");
    fs::write(
        dir.path().join("other.ts"),
        r#"
export function foo(): void {}
export function debounce(): void {}
export class Fake {
    string(): void {}
    connect(): void {}
}
export class Client {
    constructor() {}
}
"#,
    )
    .expect("write other.ts");

    fs::write(
        dir.path().join("barrel.ts"),
        r#"
import { foo } from "./real";
import { debounce } from "lodash";
export { foo, debounce };
export { z } from "zod";
export { Client } from "pg";
"#,
    )
    .expect("write barrel.ts");

    fs::write(
        dir.path().join("app.ts"),
        r#"
import { foo, debounce, z, Client } from "./barrel";

export function go(): void {
    foo();
    debounce();
    z.string();
    Client.connect();
    new Client();
}
"#,
    )
    .expect("write app.ts");

    let graph = scan_no_cache(&dir);
    let real_foo = find_node(&graph, "real.ts", "foo");
    let go = find_node(&graph, "app.ts", "go");

    assert_eq!(
        edges_from(&graph, &go.id),
        vec![
            (real_foo.id.as_str(), Confidence::Exact),
            ("ext::debounce", Confidence::External),
            ("ext::z.string", Confidence::External),
            ("ext::Client.connect", Confidence::External),
            ("ext::Client", Confidence::External),
        ]
    );
}

#[test]
fn review1_cjs_default_class_anon_defaults_react_hocs_globals_and_monorepo() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("apps/web/src")).expect("create monorepo web");
    fs::create_dir_all(dir.path().join("src")).expect("create root src");

    fs::write(
        dir.path().join("base.js"),
        r#"
module.exports = class RealBase {
    constructor() {}
    hi() {}
    static make() {}
};
"#,
    )
    .expect("write base.js");

    fs::write(
        dir.path().join("child.js"),
        r#"
const Base = require("./base");
class Child extends Base {
    constructor() {
        super();
        this.hi();
    }
}
function runCjs() {
    Base.make();
    new Child();
}
"#,
    )
    .expect("write child.js");

    fs::write(
        dir.path().join("anon_class.ts"),
        r#"
export default class {
    constructor() {}
    static ping() {}
}
"#,
    )
    .expect("write anon_class.ts");

    fs::write(
        dir.path().join("anon_obj.ts"),
        r#"
export default {
    get() {},
    post() {},
};
"#,
    )
    .expect("write anon_obj.ts");

    fs::write(
        dir.path().join("ui.tsx"),
        r#"
import { memo, forwardRef } from "react";
import AnonClass from "./anon_class";
import anonObj from "./anon_obj";

function help() {}

export const MemoBtn = memo(() => {
    help();
    return <button />;
});

export const RefInput = forwardRef((_p, _r) => {
    help();
    return <input />;
});

export class AppErrorBoundary {
    render() {
        return <MemoBtn />;
    }
}

export function Page() {
    new AnonClass();
    AnonClass.ping();
    anonObj.get();
    return (
        <div>
            <MemoBtn />
            <RefInput />
            <AppErrorBoundary />
        </div>
    );
}
"#,
    )
    .expect("write ui.tsx");

    // Project methods/functions in another file colliding with JS built-ins must NOT hijack
    // console/JSON/Object/localStorage/Array/fetch.
    fs::write(
        dir.path().join("collide_defs.ts"),
        r#"
export class Collide {
    log() {}
    parse() {}
    keys() {}
    map() {}
    getItem() {}
}
export function fetch() {}
"#,
    )
    .expect("write collide_defs.ts");
    fs::write(
        dir.path().join("collide.ts"),
        r#"
export function useGlobals() {
    console.log("x");
    JSON.parse("{}");
    Object.keys({});
    localStorage.getItem("k");
    [1, 2].map((x) => x);
    fetch("/api");
}
"#,
    )
    .expect("write collide.ts");

    // Monorepo `@/` prefers nearest `apps/web/src/utils.ts` over root `src/utils.ts`.
    fs::write(
        dir.path().join("src/utils.ts"),
        "export function helper(): void {}\n",
    )
    .expect("write root utils.ts");
    fs::write(
        dir.path().join("apps/web/src/utils.ts"),
        "export function helper(): void {}\n",
    )
    .expect("write web utils.ts");
    fs::write(
        dir.path().join("apps/web/src/main.ts"),
        "import { helper } from \"@/utils\";\nexport function boot(): void { helper(); }\n",
    )
    .expect("write web main.ts");

    let graph = scan_no_cache(&dir);

    let base_ctor = find_node(&graph, "base.js", "RealBase.constructor");
    let base_hi = find_node(&graph, "base.js", "RealBase.hi");
    let base_make = find_node(&graph, "base.js", "RealBase.make");
    let child_ctor = find_node(&graph, "child.js", "Child.constructor");
    let run_cjs = find_node(&graph, "child.js", "runCjs");
    assert_eq!(
        edges_from(&graph, &child_ctor.id),
        vec![
            (base_ctor.id.as_str(), Confidence::Exact),
            (base_hi.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&graph, &run_cjs.id),
        vec![
            (base_make.id.as_str(), Confidence::Exact),
            (child_ctor.id.as_str(), Confidence::Exact),
        ]
    );

    let anon_ctor = find_node(&graph, "anon_class.ts", "default.constructor");
    let anon_ping = find_node(&graph, "anon_class.ts", "default.ping");
    let anon_get = find_node(&graph, "anon_obj.ts", "default.get");
    let help = find_node(&graph, "ui.tsx", "help");
    let memo_btn = find_node(&graph, "ui.tsx", "MemoBtn");
    let ref_input = find_node(&graph, "ui.tsx", "RefInput");
    let err_render = find_node(&graph, "ui.tsx", "AppErrorBoundary.render");
    let page = find_node(&graph, "ui.tsx", "Page");
    assert_eq!(
        edges_from(&graph, &memo_btn.id),
        vec![(help.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &ref_input.id),
        vec![(help.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &page.id),
        vec![
            (anon_ctor.id.as_str(), Confidence::Exact),
            (anon_ping.id.as_str(), Confidence::Exact),
            (anon_get.id.as_str(), Confidence::Exact),
            (memo_btn.id.as_str(), Confidence::Exact),
            (ref_input.id.as_str(), Confidence::Exact),
            (err_render.id.as_str(), Confidence::Exact),
        ]
    );

    let use_globals = find_node(&graph, "collide.ts", "useGlobals");
    assert_eq!(
        edges_from(&graph, &use_globals.id),
        vec![
            ("ext::console.log", Confidence::External),
            ("ext::JSON.parse", Confidence::External),
            ("ext::Object.keys", Confidence::External),
            ("ext::localStorage.getItem", Confidence::External),
            ("ext::Array.map", Confidence::External),
            ("ext::fetch", Confidence::External),
        ]
    );

    let web_helper = find_node(&graph, "apps/web/src/utils.ts", "helper");
    let web_boot = find_node(&graph, "apps/web/src/main.ts", "boot");
    assert_eq!(
        edges_from(&graph, &web_boot.id),
        vec![(web_helper.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn review2_commonjs_export_only_chains_forwarders_and_self_calls() {
    let dir = TempDir::new().expect("temp dir");
    fs::create_dir_all(dir.path().join("services")).expect("create services");
    fs::create_dir_all(dir.path().join("controllers")).expect("create controllers");
    fs::create_dir_all(dir.path().join("lib")).expect("create lib");

    // Blocking 1: Express controller/service pattern must NOT self-loop on CJS export properties.
    fs::write(
        dir.path().join("services/user.js"),
        r#"
async function createUser(d) { return d; }
async function listUsers() { return []; }
module.exports = { createUser, listUsers };
"#,
    )
    .expect("write services/user.js");

    fs::write(
        dir.path().join("controllers/user.js"),
        r#"
const { createUser, listUsers } = require("../services/user");
module.exports = {
    async createUser(req, res) { return await createUser(req.body); },
    listUsers: async (_req, _res) => await listUsers(),
    selfRec: function selfRec() { return selfRec(); },
};
"#,
    )
    .expect("write controllers/user.js");

    fs::write(
        dir.path().join("timers.js"),
        r#"
exports.setTimeout = function () { return setTimeout(() => {}, 10); };
exports.helper = () => exports.setTimeout();
"#,
    )
    .expect("write timers.js");

    // Blocking 3: Chained `module.exports = exports = { ... }` and `exports.a = exports.b = fn`.
    fs::write(
        dir.path().join("utils.js"),
        r#"
function isObject() { return true; }
module.exports = exports = {
    isObject,
    two() { return isObject(); },
    three: () => isObject(),
};
"#,
    )
    .expect("write utils.js");

    fs::write(
        dir.path().join("alias_chain.js"),
        r#"
exports.a = exports.b = () => 1;
"#,
    )
    .expect("write alias_chain.js");

    // Important 5: CommonJS forwarders (`module.exports = require(...)`, `{ users: require(...) }`, `{ ...require(...) }`).
    fs::write(
        dir.path().join("lib/app.js"),
        r#"
function createServer() {}
createServer.boot = function () {};
module.exports = createServer;
"#,
    )
    .expect("write lib/app.js");
    fs::write(
        dir.path().join("fwd_index.js"),
        "module.exports = require(\"./lib/app\");\n",
    )
    .expect("write fwd_index.js");

    fs::write(dir.path().join("users.js"), "exports.get = () => {};\n").expect("write users.js");
    fs::write(dir.path().join("extra.js"), "exports.extraFn = () => {};\n")
        .expect("write extra.js");
    fs::write(
        dir.path().join("barrel_cjs.js"),
        r#"
module.exports = {
    users: require("./users"),
    ...require("./extra"),
};
"#,
    )
    .expect("write barrel_cjs.js");

    fs::write(
        dir.path().join("main.js"),
        r#"
const utils = require("./utils");
const ac = require("./alias_chain");
const app = require("./fwd_index");
const b = require("./barrel_cjs");
const { users, extraFn } = require("./barrel_cjs");

function run() {
    utils.isObject();
    utils.two();
    utils.three();
    ac.a();
    ac.b();
    app();
    b.users.get();
    users.get();
    extraFn();
}
"#,
    )
    .expect("write main.js");

    let graph = scan_no_cache(&dir);

    let svc_create = find_node(&graph, "services/user.js", "createUser");
    let svc_list = find_node(&graph, "services/user.js", "listUsers");
    let ctrl_create = find_node(&graph, "controllers/user.js", "createUser");
    let ctrl_list = find_node(&graph, "controllers/user.js", "listUsers");
    let ctrl_self = find_node(&graph, "controllers/user.js", "selfRec");
    assert_eq!(
        edges_from(&graph, &ctrl_create.id),
        vec![(svc_create.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &ctrl_list.id),
        vec![(svc_list.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &ctrl_self.id),
        vec![(ctrl_self.id.as_str(), Confidence::Exact)]
    );

    let timers_st = find_node(&graph, "timers.js", "setTimeout");
    let timers_helper = find_node(&graph, "timers.js", "helper");
    assert_eq!(
        edges_from(&graph, &timers_st.id),
        vec![("ext::setTimeout", Confidence::External)]
    );
    assert_eq!(
        edges_from(&graph, &timers_helper.id),
        vec![(timers_st.id.as_str(), Confidence::Exact)]
    );

    let is_obj = find_node(&graph, "utils.js", "isObject");
    let two = find_node(&graph, "utils.js", "two");
    let three = find_node(&graph, "utils.js", "three");
    let ac_a = find_node(&graph, "alias_chain.js", "a");
    let create_server = find_node(&graph, "lib/app.js", "createServer");
    let users_get = find_node(&graph, "users.js", "get");
    let extra_fn = find_node(&graph, "extra.js", "extraFn");
    let run = find_node(&graph, "main.js", "run");
    assert_eq!(
        edges_from(&graph, &run.id),
        vec![
            (is_obj.id.as_str(), Confidence::Exact),
            (two.id.as_str(), Confidence::Exact),
            (three.id.as_str(), Confidence::Exact),
            (ac_a.id.as_str(), Confidence::Exact),
            (ac_a.id.as_str(), Confidence::Exact),
            (create_server.id.as_str(), Confidence::Exact),
            (users_get.id.as_str(), Confidence::Exact),
            (users_get.id.as_str(), Confidence::Exact),
            (extra_fn.id.as_str(), Confidence::Exact),
        ]
    );
}

#[test]
fn review2_await_generic_unary_this_isolation_memo_ident_and_callback_scope() {
    let dir = TempDir::new().expect("temp dir");

    // Blocking 2: `await f<T>()`, `void f<T>()`, `!f<T>()`, `!f!(x)`, `a && f!(x)` must not be dropped,
    // while `(await f)<T>()` must not falsely resolve to `f`.
    fs::write(
        dir.path().join("ts_calls.ts"),
        r#"
export async function api<T>(_p: string): Promise<T> { return null as any; }
export class K {
    static async s<T>(): Promise<T> { return null as any; }
}
export async function runOps(flag: boolean) {
    await api<string>("x");
    await K.s<number>();
    void api<void>("y");
    !api<boolean>("z");
    !api!<boolean>("w");
    flag && api!<boolean>("q");
}
"#,
    )
    .expect("write ts_calls.ts");

    // Important 4 & Minor 2/3: `this` isolation across object methods, non-arrow functions,
    // unnamed classes; owned object arrows; `const E = class Named`; decorators on arrow fields.
    fs::write(
        dir.path().join("this_iso.ts"),
        r#"
function dec(_n: number): any { return () => {}; }

export class A {
    save() {}
    mk() {
        return class {
            secret() {}
        };
    }
    iter() {
        return {
            next() {
                const step = () => this.save();
                step();
            },
        };
    }
    @dec(1)
    arrowField = () => this.save();
    run() {
        this.save();
        this.secret();
    }
}

export const store = {
    save() {},
    run() {
        const cb = () => this.save();
        cb();
    },
};

const E = class Named {
    constructor() {}
    static ping() {}
};

export function useNamedExpr() {
    new E();
    E.ping();
}
"#,
    )
    .expect("write this_iso.ts");

    // Important 6 & 7: `memo(Foo)` identifier wrapper + callback-scoped declarations not leaking.
    fs::write(dir.path().join("api.ts"), "export function load() {}\n").expect("write api.ts");

    fs::write(
        dir.path().join("comp.tsx"),
        r#"
import { memo, useEffect } from "react";
import { load } from "./api";

function Foo() { return <div />; }
export const Bar = memo(Foo);
export default memo(Foo);

export function Page() {
    useEffect(() => {
        const load = () => {};
        load();
    });
    load();
    return <Bar />;
}
"#,
    )
    .expect("write comp.tsx");

    fs::write(
        dir.path().join("use_comp.tsx"),
        r#"
import DefFoo, { Bar } from "./comp";
export function Root() {
    return (
        <div>
            <Bar />
            <DefFoo />
        </div>
    );
}
"#,
    )
    .expect("write use_comp.tsx");

    let graph = scan_no_cache(&dir);

    let api_fn = find_node(&graph, "ts_calls.ts", "api");
    let k_s = find_node(&graph, "ts_calls.ts", "K.s");
    let run_ops = find_node(&graph, "ts_calls.ts", "runOps");
    assert_eq!(
        edges_from(&graph, &run_ops.id),
        vec![
            (api_fn.id.as_str(), Confidence::Exact),
            (k_s.id.as_str(), Confidence::Exact),
            (api_fn.id.as_str(), Confidence::Exact),
            (api_fn.id.as_str(), Confidence::Exact),
            (api_fn.id.as_str(), Confidence::Exact),
            (api_fn.id.as_str(), Confidence::Exact),
        ]
    );

    let a_save = find_node(&graph, "this_iso.ts", "A.save");
    let a_run = find_node(&graph, "this_iso.ts", "A.run");
    let a_step = find_node(&graph, "this_iso.ts", "A.iter.next.step");
    let store_save = find_node(&graph, "this_iso.ts", "store.save");
    let store_cb = find_node(&graph, "this_iso.ts", "store.run.cb");
    let named_ctor = find_node(&graph, "this_iso.ts", "Named.constructor");
    let named_ping = find_node(&graph, "this_iso.ts", "Named.ping");
    let use_named = find_node(&graph, "this_iso.ts", "useNamedExpr");
    let dec = find_node(&graph, "this_iso.ts", "dec");
    let this_mod = find_node(&graph, "this_iso.ts", "this_iso.ts::<module>");

    // `A.run` must NOT link Exact to unnamed class's `secret`.
    assert!(!edges_from(&graph, &a_run.id)
        .iter()
        .any(|(id, conf)| id.contains("secret") && *conf == Confidence::Exact));
    // `A.iter.next.step` must NOT link Exact to `A.save`.
    assert!(!edges_from(&graph, &a_step.id)
        .iter()
        .any(|(id, conf)| *id == a_save.id && *conf == Confidence::Exact));
    // Named arrow inside owned object `store` links Exact to `store.save`.
    assert_eq!(
        edges_from(&graph, &store_cb.id),
        vec![(store_save.id.as_str(), Confidence::Exact)]
    );
    // `const E = class Named` resolves both `new E()` and `E.ping()` Exact.
    assert_eq!(
        edges_from(&graph, &use_named.id),
        vec![
            (named_ctor.id.as_str(), Confidence::Exact),
            (named_ping.id.as_str(), Confidence::Exact),
        ]
    );
    // Decorator `@dec(1)` on arrow class field is visited.
    assert!(edges_from(&graph, &this_mod.id)
        .iter()
        .any(|(id, conf)| *id == dec.id && *conf == Confidence::Exact));

    let foo = find_node(&graph, "comp.tsx", "Foo");
    let api_load = find_node(&graph, "api.ts", "load");
    let inner_load = find_node(&graph, "comp.tsx", "Page.load");
    let page = find_node(&graph, "comp.tsx", "Page");
    assert_eq!(
        edges_from(&graph, &page.id),
        vec![
            ("ext::useEffect", Confidence::External),
            (inner_load.id.as_str(), Confidence::Exact),
            (api_load.id.as_str(), Confidence::Exact),
            (foo.id.as_str(), Confidence::Exact),
        ]
    );

    let root = find_node(&graph, "use_comp.tsx", "Root");
    assert_eq!(
        edges_from(&graph, &root.id),
        vec![
            (foo.id.as_str(), Confidence::Exact),
            (foo.id.as_str(), Confidence::Exact),
        ]
    );
}

#[test]
fn review3_iife_wrappers_describe_objects_memo_calls_module_this_and_named_fn_rec() {
    let dir = TempDir::new().expect("temp dir");

    // Blocking (a): IIFE/UMD-wrapped CommonJS exports resolve Exact across files.
    fs::write(
        dir.path().join("code.js"),
        r#"
(function () {
    'use strict';
    function isWs(ch) { return ch === 32; }
    exports.extra = () => isWs(32);
    module.exports = {
        isWs: isWs,
        shorthand() { return isWs(9); },
    };
}());
"#,
    )
    .expect("write code.js");

    fs::write(
        dir.path().join("keyword.js"),
        r#"
(function () {
    var code = require("./code");
    function isId(ch) {
        code.shorthand();
        return code.isWs(ch);
    }
    module.exports = { isId: isId };
}());
"#,
    )
    .expect("write keyword.js");

    // Blocking (b): Object literals inside IIFE and `describe()` keep owners and Exact calls.
    fs::write(
        dir.path().join("lz.js"),
        r#"
(function () {
    function h() {}
    const LZ = {
        compress() { return LZ._compress(); },
        _compress() { return h(); },
    };
    module.exports = LZ;
}());
"#,
    )
    .expect("write lz.js");

    fs::write(
        dir.path().join("spec.test.js"),
        r#"
describe("svc", () => {
    const svc = {
        get() { return svc.load(); },
        load() {},
    };
    it("x", () => { svc.get(); });
});
class Other {
    get() {}
    load() {}
}
"#,
    )
    .expect("write spec.test.js");

    // Important 1 & 2: User `memo(compute)` and `memo(Foo, mkCmp())` preserve calls;
    // function-local `memo`/`class` aliases do not leak to sibling functions.
    fs::write(
        dir.path().join("my_memo.ts"),
        "export function memo<T>(fn: T, _cmp?: unknown): T { return fn; }\n",
    )
    .expect("write my_memo.ts");

    fs::write(
        dir.path().join("memo_user.tsx"),
        r#"
import { memo } from "./my_memo";

function compute() {}
function mkCmp() { return true; }
function A() { return <div />; }

export const fast = memo(compute, mkCmp());

export function X() {
    const Row = memo(A);
    const K = class Q { constructor() {} };
    return { Row, K };
}

export function Y({ Row }: { Row: any }) {
    new K();
    return <Row />;
}
"#,
    )
    .expect("write memo_user.tsx");

    // Important 3: `this.query()` inside `module.exports = { ... }` resolves Exact to sibling.
    fs::write(dir.path().join("repo.js"), "class Repo { query() {} }\n").expect("write repo.js");
    fs::write(
        dir.path().join("svc.js"),
        r#"
module.exports = {
    async list() { return this.query(); },
    query() {},
};
"#,
    )
    .expect("write svc.js");

    // Important 4: Self-recursion in named function expression with different export name.
    fs::write(
        dir.path().join("walk.js"),
        r#"
module.exports = function walk(n) {
    if (n) walk(n.l);
};
"#,
    )
    .expect("write walk.js");
    fs::write(
        dir.path().join("walk_use.js"),
        r#"
const runWalk = require("./walk");
runWalk(null);
"#,
    )
    .expect("write walk_use.js");

    let graph = scan_no_cache(&dir);

    let is_ws = find_node(&graph, "code.js", "isWs");
    let shorthand = find_node(&graph, "code.js", "shorthand");
    let is_id = find_node(&graph, "keyword.js", "isId");
    assert_eq!(
        edges_from(&graph, &is_id.id),
        vec![
            (shorthand.id.as_str(), Confidence::Exact),
            (is_ws.id.as_str(), Confidence::Exact),
        ]
    );

    let lz_compress = find_node(&graph, "lz.js", "LZ.compress");
    let lz_inner = find_node(&graph, "lz.js", "LZ._compress");
    let lz_h = find_node(&graph, "lz.js", "h");
    assert_eq!(
        edges_from(&graph, &lz_compress.id),
        vec![(lz_inner.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &lz_inner.id),
        vec![(lz_h.id.as_str(), Confidence::Exact)]
    );

    let svc_get = find_node(&graph, "spec.test.js", "svc.get");
    let svc_load = find_node(&graph, "spec.test.js", "svc.load");
    assert_eq!(
        edges_from(&graph, &svc_get.id),
        vec![(svc_load.id.as_str(), Confidence::Exact)]
    );

    let my_memo = find_node(&graph, "my_memo.ts", "memo");
    let mk_cmp = find_node(&graph, "memo_user.tsx", "mkCmp");
    let memo_mod = find_node(&graph, "memo_user.tsx", "memo_user.tsx::<module>");
    let y_fn = find_node(&graph, "memo_user.tsx", "Y");
    assert_eq!(
        edges_from(&graph, &memo_mod.id),
        vec![
            (my_memo.id.as_str(), Confidence::Exact),
            (mk_cmp.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&graph, &y_fn.id),
        vec![
            ("ext::K", Confidence::External),
            ("ext::Row", Confidence::External),
        ]
    );

    let svc_list = find_node(&graph, "svc.js", "list");
    let svc_query = find_node(&graph, "svc.js", "query");
    assert_eq!(
        edges_from(&graph, &svc_list.id),
        vec![(svc_query.id.as_str(), Confidence::Exact)]
    );

    let walk = find_node(&graph, "walk.js", "walk");
    let walk_use = find_node(&graph, "walk_use.js", "walk_use.js::<module>");
    assert_eq!(
        edges_from(&graph, &walk.id),
        vec![(walk.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &walk_use.id),
        vec![(walk.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn js_and_jsx_class_field_functions_are_methods() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.jsx"),
        r#"
class Btn extends React.Component {
  handleClick = () => {
    this.save();
  };
  save() {}
  render() { return <button onClick={() => this.handleClick()} />; }
}
"#,
    )
    .expect("write a.jsx");
    fs::write(
        dir.path().join("b.js"),
        "class Q { go = function () { this.stop(); }; static make = async () => {}; #hid = () => {}; stop() {} }\n",
    )
    .expect("write b.js");

    let graph = scan_no_cache(&dir);

    let handle = find_node(&graph, "a.jsx", "Btn.handleClick");
    let save = find_node(&graph, "a.jsx", "Btn.save");
    let render = find_node(&graph, "a.jsx", "Btn.render");
    assert_eq!(
        edges_from(&graph, &handle.id),
        vec![(save.id.as_str(), Confidence::Exact)]
    );
    assert_eq!(
        edges_from(&graph, &render.id),
        vec![(handle.id.as_str(), Confidence::Exact)]
    );
    find_node(&graph, "b.js", "Q.make");
    find_node(&graph, "b.js", "Q.#hid");
    let go = find_node(&graph, "b.js", "Q.go");
    let stop = find_node(&graph, "b.js", "Q.stop");
    assert_eq!(
        edges_from(&graph, &go.id),
        vec![(stop.id.as_str(), Confidence::Exact)]
    );
}

#[test]
fn plain_function_assignments_define_functions() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.js"),
        r#"
let helper, arrow;
helper = function () { inner(); };
arrow = () => { inner(); };
function inner() {}
helper();
arrow();
"#,
    )
    .expect("write a.js");

    let graph = scan_no_cache(&dir);

    let helper = find_node(&graph, "a.js", "helper");
    let arrow = find_node(&graph, "a.js", "arrow");
    let inner = find_node(&graph, "a.js", "inner");
    let module = find_node(&graph, "a.js", "a.js::<module>");
    for caller in [helper, arrow] {
        assert_eq!(
            edges_from(&graph, &caller.id),
            vec![(inner.id.as_str(), Confidence::Exact)]
        );
    }
    assert_eq!(
        edges_from(&graph, &module.id),
        vec![
            (helper.id.as_str(), Confidence::Exact),
            (arrow.id.as_str(), Confidence::Exact),
        ]
    );
}

#[test]
fn bare_function_assignments_keep_imports_and_outer_variables() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.js"),
        r#"
let log = require('./log');
if (process.env.QUIET) log = () => {};
function work() { log(); }
let late;
function setup() { late = () => { x(); }; }
exports = function () {};
var h = function () {};
h = function () {};
function callsH() { h(); }
"#,
    )
    .expect("write a.js");
    fs::write(
        dir.path().join("log.js"),
        "module.exports = function log() {};\n",
    )
    .expect("write log.js");

    let graph = scan_no_cache(&dir);

    // An assigned name that is imported stays the import's, so `work` still reaches log.js.
    let work = find_node(&graph, "a.js", "work");
    let log = find_node(&graph, "log.js", "log");
    assert_eq!(
        edges_from(&graph, &work.id),
        vec![(log.id.as_str(), Confidence::Exact)]
    );
    // Reassigning a defined function does not define it a second time.
    let h = find_node(&graph, "a.js", "h");
    let calls_h = find_node(&graph, "a.js", "callsH");
    assert_eq!(
        edges_from(&graph, &calls_h.id),
        vec![(h.id.as_str(), Confidence::Exact)]
    );
    // Assignments inside a function (the variable lives elsewhere) and `exports = ...` define nothing.
    let names: Vec<_> = graph
        .nodes
        .iter()
        .map(|n| n.qualified_name.as_str())
        .collect();
    for name in ["late", "setup.late", "exports", "setup.exports"] {
        assert!(!names.contains(&name), "unexpected node {name}: {names:?}");
    }
}

#[test]
fn member_function_assignments_define_methods() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.js"),
        r#"
export function Ctor() {}
Ctor.prototype.run = function () { this.stop(); };
Ctor.prototype.stop = function () {};
Ctor.make = function () { return new Ctor(); };
function use() { new Ctor(); Ctor.make(); }
window.w = function () {};
function Other() { this.g = function () {}; }
"#,
    )
    .expect("write a.js");
    fs::write(
        dir.path().join("b.js"),
        "import { Ctor } from './a'; export function t() { Ctor.make(); new Ctor(); }\n",
    )
    .expect("write b.js");

    let graph = scan_no_cache(&dir);

    let ctor = find_node(&graph, "a.js", "Ctor");
    let run = find_node(&graph, "a.js", "Ctor.run");
    let stop = find_node(&graph, "a.js", "Ctor.stop");
    let make = find_node(&graph, "a.js", "Ctor.make");
    fn exact(n: &Node) -> (&str, Confidence) {
        (n.id.as_str(), Confidence::Exact)
    }
    assert_eq!(edges_from(&graph, &run.id), vec![exact(stop)]);
    assert_eq!(edges_from(&graph, &make.id), vec![exact(ctor)]);
    // `new Ctor()` still reaches the function although `Ctor` now also has methods.
    let user = find_node(&graph, "a.js", "use");
    assert_eq!(edges_from(&graph, &user.id), vec![exact(ctor), exact(make)]);
    let t = find_node(&graph, "b.js", "t");
    assert_eq!(edges_from(&graph, &t.id), vec![exact(make), exact(ctor)]);
    let names: Vec<_> = graph
        .nodes
        .iter()
        .map(|n| n.qualified_name.as_str())
        .collect();
    for name in ["w", "g", "window.w", "this.g", "Other.g"] {
        assert!(!names.contains(&name), "unexpected node {name}: {names:?}");
    }
}

#[test]
fn member_function_assignments_leave_imported_and_defined_owners_alone() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("foo.js"),
        "export class Foo { constructor() {} }\nexport function Old() {}\n",
    )
    .expect("write foo.js");
    fs::write(
        dir.path().join("a.js"),
        r#"
import { Foo, Old } from './foo';
Foo.extra = () => {};
Old.prototype.x = function () {};
export function mk() { new Foo(); new Old(); }
const api = { get() {} };
if (process.env.DEV) api.get = () => {};
process.on("x", () => { api.get = () => {}; });
function u() { api.get(); }
class K { run() {} go() { this.run(); } }
K.prototype.run = function () {};
"#,
    )
    .expect("write a.js");

    let graph = scan_no_cache(&dir);

    let exact = |file: &str, caller: &str, callees: &[(&str, &str)]| {
        let want: Vec<_> = callees
            .iter()
            .map(|(f, q)| (find_node(&graph, f, q).id.as_str(), Confidence::Exact))
            .collect();
        assert_eq!(
            edges_from(&graph, &find_node(&graph, file, caller).id),
            want
        );
    };
    // The imported class and function keep their constructor edges.
    exact(
        "a.js",
        "mk",
        &[("foo.js", "Foo.constructor"), ("foo.js", "Old")],
    );
    // An already defined method is not defined again.
    exact("a.js", "u", &[("a.js", "api.get")]);
    exact("a.js", "K.go", &[("a.js", "K.run")]);
}

#[test]
fn member_function_assignments_in_wrappers_and_global_scripts() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.js"),
        r#"
(function () {
  const api = { get() {} };
  if (dev) api.get = () => {};
  function u() { api.get(); }
  class K { run() {} go() { this.run(); } }
  K.prototype.run = function () {};
})();
"#,
    )
    .expect("write a.js");
    fs::write(
        dir.path().join("g1.js"),
        "class App { constructor() {} init() {} }\n",
    )
    .expect("write g1.js");
    fs::write(
        dir.path().join("g2.js"),
        "App.boot = function () {};\nfunction run() { new App(); }\nclass Sub extends App { start() { super.init(); } }\n",
    )
    .expect("write g2.js");
    fs::write(
        dir.path().join("logs.js"),
        "export const logger = { info() {} };\n",
    )
    .expect("write logs.js");
    fs::write(
        dir.path().join("shadow.js"),
        "import { logger } from './logs';\nexport function go() { logger.info(); }\nit('x', () => { const logger = {}; logger.info = () => {}; });\n",
    )
    .expect("write shadow.js");
    fs::write(
        dir.path().join("svc.js"),
        "export class UserService { load() {} }\nexport function handle(s) { return s.load(); }\n",
    )
    .expect("write svc.js");
    fs::write(
        dir.path().join("svc.test.js"),
        "it('x', () => { const service = new UserService(); service.load = async () => {}; });\n",
    )
    .expect("write svc.test.js");

    let graph = scan_no_cache(&dir);

    let one = |file: &str, caller: &str, callee: (&str, &str)| {
        let want = vec![(
            find_node(&graph, callee.0, callee.1).id.as_str(),
            Confidence::Exact,
        )];
        assert_eq!(
            edges_from(&graph, &find_node(&graph, file, caller).id),
            want
        );
    };
    // A duplicate definition inside a wrapper is skipped like one at module level.
    one("a.js", "u", ("a.js", "api.get"));
    one("a.js", "K.go", ("a.js", "K.run"));
    // Members assigned to a class of another script do not hide the class.
    let ctor = find_node(&graph, "g1.js", "App.constructor");
    let run = find_node(&graph, "g2.js", "run");
    assert!(edges_from(&graph, &run.id)
        .iter()
        .any(|&(callee, _)| callee == ctor.id));
    one("g2.js", "Sub.start", ("g1.js", "App.init"));
    // A shadowing local object does not take over an imported one.
    one("shadow.js", "go", ("logs.js", "logger.info"));
    // A stub assigned to a local object defines nothing and does not take over its callers.
    let load = find_node(&graph, "svc.js", "UserService.load");
    let handle = find_node(&graph, "svc.js", "handle");
    assert_eq!(
        edges_from(&graph, &handle.id),
        vec![(load.id.as_str(), Confidence::Heuristic)]
    );
}

#[test]
fn ts_namespaces_scope_their_functions() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.ts"),
        r#"
namespace Util {
  export function fmt() {}
  export function run() { fmt(); helper(); }
  function helper() {}
}
const other = { fmt() {} };
namespace A.B { export function deep() {} }
namespace C { export namespace D { export function inner() {} } }
declare module M { export function m1(): void; }
module N { export function n1() {} }
Util.fmt();
A.B.deep();
C.D.inner();
N.n1();
"#,
    )
    .expect("write a.ts");

    let graph = scan_no_cache(&dir);

    let fmt = find_node(&graph, "a.ts", "Util.fmt");
    let run = find_node(&graph, "a.ts", "Util.run");
    let helper = find_node(&graph, "a.ts", "Util.helper");
    let deep = find_node(&graph, "a.ts", "A.B.deep");
    let inner = find_node(&graph, "a.ts", "C.D.inner");
    let n1 = find_node(&graph, "a.ts", "N.n1");
    let module = find_node(&graph, "a.ts", "a.ts::<module>");
    assert_eq!(
        edges_from(&graph, &run.id),
        vec![
            (fmt.id.as_str(), Confidence::Exact),
            (helper.id.as_str(), Confidence::Exact),
        ]
    );
    assert_eq!(
        edges_from(&graph, &module.id),
        vec![
            (fmt.id.as_str(), Confidence::Exact),
            (deep.id.as_str(), Confidence::Exact),
            (inner.id.as_str(), Confidence::Exact),
            (n1.id.as_str(), Confidence::Exact),
        ]
    );
}

#[test]
fn ts_namespace_members_resolve_through_imports() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("other.ts"),
        "export const o = { fmt() {} };\n",
    )
    .expect("write");
    fs::write(
        dir.path().join("a.ts"),
        r#"
export namespace Util { export function fmt() {} }
export namespace A.B { export function f() {} }
export namespace Outer /* c */ . Inner { export function g() {} }
export function fn() {}
export namespace fn { export const x = 1; }
"#,
    )
    .expect("write a.ts");
    fs::write(
        dir.path().join("b.ts"),
        "export namespace Util { export function fmt() {} }\n",
    )
    .expect("write b.ts");
    fs::write(
        dir.path().join("use.ts"),
        r#"
import { Util, A, Outer, fn } from './a';
import { Util as U } from './a';
import * as ns from './a';
export function t1() { Util.fmt(); }
export function t2() { U.fmt(); }
export function t3() { ns.Util.fmt(); }
export function t4() { A.B.f(); }
export function t5() { Outer.Inner.g(); }
export function t6() { new fn(); }
"#,
    )
    .expect("write use.ts");

    let graph = scan_no_cache(&dir);

    let target = |t: &str, q: &str| {
        let callee = find_node(&graph, "a.ts", q);
        let caller = find_node(&graph, "use.ts", t);
        assert_eq!(
            edges_from(&graph, &caller.id),
            vec![(callee.id.as_str(), Confidence::Exact)],
            "{t}"
        );
    };
    target("t1", "Util.fmt");
    target("t2", "Util.fmt");
    target("t3", "Util.fmt");
    target("t4", "A.B.f");
    target("t5", "Outer.Inner.g");
    target("t6", "fn");
}

#[test]
fn bare_assignments_in_namespaces_use_the_scoped_name() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.ts"),
        r#"
function q() {}
namespace N {
  let f = () => {};
  if (1) f = () => {};
  export function g() { f(); }
}
namespace P {
  let q: any;
  q = () => {};
  export function r() { q(); }
}
"#,
    )
    .expect("write a.ts");

    let graph = scan_no_cache(&dir);

    let f = find_node(&graph, "a.ts", "N.f");
    let g = find_node(&graph, "a.ts", "N.g");
    assert_eq!(
        edges_from(&graph, &g.id),
        vec![(f.id.as_str(), Confidence::Exact)]
    );
    // Not skipped because of the unrelated top-level `q`.
    find_node(&graph, "a.ts", "P.q");
}

#[test]
fn class_without_constructor_is_not_a_namespace_function() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("b.ts"),
        r#"
namespace A { export function X() {} }
class X {}
function v() { new X(); }
"#,
    )
    .expect("write b.ts");

    let graph = scan_no_cache(&dir);

    let v = find_node(&graph, "b.ts", "v");
    assert!(edges_from(&graph, &v.id)
        .iter()
        .all(|&(_, confidence)| confidence != Confidence::Exact));
}

#[test]
fn namespaced_constructors_and_module_augmentations() {
    let dir = TempDir::new().expect("temp dir");
    fs::write(
        dir.path().join("a.ts"),
        r#"
namespace A {
  export function Ctor(this: any) {}
  Ctor.prototype.m = function () {};
  export function u() { new Ctor(); }
}
"#,
    )
    .expect("write a.ts");
    fs::write(
        dir.path().join("foo.ts"),
        "export class Foo { constructor() {} }\n",
    )
    .expect("write foo.ts");
    fs::write(
        dir.path().join("b.ts"),
        r#"
import { Foo } from './foo';
declare module './foo' { namespace Foo { let q: number; } }
export function t() { new Foo(); }
"#,
    )
    .expect("write b.ts");

    let graph = scan_no_cache(&dir);

    let u = find_node(&graph, "a.ts", "A.u");
    let ctor = find_node(&graph, "a.ts", "A.Ctor");
    assert_eq!(
        edges_from(&graph, &u.id),
        vec![(ctor.id.as_str(), Confidence::Exact)]
    );
    let t = find_node(&graph, "b.ts", "t");
    let foo = find_node(&graph, "foo.ts", "Foo.constructor");
    assert_eq!(
        edges_from(&graph, &t.id),
        vec![(foo.id.as_str(), Confidence::Exact)]
    );
}

fn scan_files(files: &[(&str, &str)]) -> Graph {
    let dir = TempDir::new().expect("temp dir");
    for (path, source) in files {
        fs::write(dir.path().join(path), source).expect("write file");
    }
    scan_no_cache(&dir)
}

/// The names of the project functions that `caller` calls, best guesses only.
fn guesses<'a>(graph: &'a Graph, file: &str, caller: &str) -> Vec<&'a str> {
    let edges = edges_from(graph, &find_node(graph, file, caller).id);
    let guesses = edges.iter().filter(|e| e.1 == Confidence::Heuristic);
    let nodes = guesses.map(|&(id, _)| graph.nodes.iter().find(|n| n.id == id));
    nodes.map(|n| &*n.expect("node").qualified_name).collect()
}

#[test]
fn calls_through_fields_lead_to_the_functions_stored_in_them() {
    let graph = scan_files(&[
        (
            "main.tsx",
            r#"
import { echo, exit } from './fns';
import * as fns from './fns';
import { Command, Job } from './command';

const commands = [
  { name: "exit", run: exit },
  // A comment is no command.
  { name: "help", run: fns.help },
];
function loop() { for (const command of commands) command.run(1); }
function destructured() { for (const { run } of commands) run(1); }
function positional() { new Command("echo", /* the function */ echo).start(); }
function untyped() { new Job("echo", echo).callback(); }
function assigned(job) { job.done = exit; job.done(); }

function Page() {
  const close = () => {};
  return <Dialog onClose={close} />;
}
function Dialog({ onClose }) { onClose(); }
"#,
        ),
        (
            "command.ts",
            r#"
export class Command { constructor(public name: string, public start: () => void) {} }
export class Job {
  constructor(name: string, callback = () => {}) { this.callback = callback; }
}
function local() { class Command { constructor(public other: string, public wrong: string) {} } }
"#,
        ),
        (
            "fns.js",
            "function exit() {}\nfunction echo() {}\nfunction help() {}\nmodule.exports = { exit, echo, help };\n",
        ),
    ]);
    let from = |caller| guesses(&graph, "main.tsx", caller);
    assert_eq!(from("loop"), ["exit", "help"]);
    assert_eq!(from("destructured"), ["exit", "help"]);
    let constructors = ["Command.constructor", "local.Command.constructor"];
    assert_eq!(from("positional")[..2], constructors);
    assert_eq!(from("positional")[2..], ["echo"]);
    assert_eq!(from("untyped"), ["echo"]);
    assert_eq!(from("assigned"), ["exit"]);
    assert_eq!(from("Dialog"), ["Page.close"]);
}

#[test]
fn calls_through_tables_lead_to_the_functions_stored_in_them() {
    let graph = scan_files(&[(
        "main.js",
        r#"
function a() {}
function b() {}
function c() {}
const TABLE = { a, /* two */ bee: b, own() {}, arrow: () => {} };
const LIST = Object.freeze([b, c]);
const MAP = new Map([["a", a], ["b", b]]);
MAP.set("c", c);
const added = {};
added["a"] = a;
added["b"] = b;

function indexed(name) { TABLE[name]?.(1); }
function field() { TABLE.bee(); }
function checked(name) { const run = TABLE[name] || a; if (run) run(1); }
function mapped(name) { MAP.get(name)(1); }
function entries() { for (const [name, run] of Object.entries(added)) run(name); }
function each() { LIST.forEach((run) => run(1)); }
"#,
    )]);
    let from = |caller| guesses(&graph, "main.js", caller);
    let table = ["TABLE.arrow", "TABLE.own", "a", "b"];
    assert_eq!(from("indexed"), table);
    assert_eq!(from("field"), ["b"]);
    assert_eq!(from("checked"), table);
    assert_eq!(from("mapped"), ["a", "b", "c"]);
    assert_eq!(from("entries"), ["a", "b"]);
    assert_eq!(from("each"), ["b", "c"]);
}

#[test]
fn stored_functions_do_not_replace_real_ones_or_built_in_methods() {
    let graph = scan_files(&[(
        "main.js",
        r#"
function run() {}
function other() {}
function get() {}
function map() {}
export const api = { get, map };
export default { exported: other };
const config = { run: other };

function scoped(x) {
  if (x) { const run = config.run; run(); }
  for (const { run } of [config]) run();
  try {} catch ({ run }) {}
  run();
}
function hidden() {
  const run = config.run;
  return () => { const run = () => {}; run(); };
}
function builtin(cache) { cache.get("x"); cache.map((x) => x); }
class Shape { get other() {} toOptions() { return { size: this.other, length: this.length }; } }
class Text { length() {} }
function unrelated(x) { x.size(); x.exported(); x[0](1); }
"#,
    )]);
    let from = |caller| guesses(&graph, "main.js", caller);
    let scoped = find_node(&graph, "main.js", "scoped");
    let id = |name| find_node(&graph, "main.js", name).id.as_str();
    assert_eq!(
        edges_from(&graph, &scoped.id),
        [
            (id("other"), Confidence::Heuristic),
            (id("other"), Confidence::Heuristic),
            (id("run"), Confidence::Exact),
        ]
    );
    let hidden = find_node(&graph, "main.js", "hidden");
    assert_eq!(
        edges_from(&graph, &hidden.id),
        [(id("hidden.run"), Confidence::Exact)]
    );
    assert!(from("builtin").is_empty());
    assert!(from("unrelated").is_empty());
}

#[test]
fn destructured_names_of_types_and_modules_are_no_stored_functions() {
    let graph = scan_files(&[
        (
            "main.ts",
            r#"
import { format } from './lib';
function other() {}
export const helpers = { format: other, exportPdf: other };
interface Renderer {
  ({ format }: Options): string;
  new ({ format }: Options): Renderer;
  render({ format }: Options): void;
}
type Make = abstract new ({ format }: Options) => Renderer;
type Render = ({ format }: Options) => string;
abstract class Base { abstract render({ format }: Options): void; }
declare function render({ format }: Options): void;

function show(x: string) { format(x); }
async function load() { const { exportPdf } = await import('./lib'); exportPdf(); }
function chained() { import('./lib').then(({ exportPdf }) => exportPdf()); }
function fallback(key) { const run = helpers[key] || show || load; run(); }
"#,
        ),
        (
            "lib.ts",
            "export function format(x: string) {}\nexport function exportPdf() {}\n",
        ),
    ]);
    let show = find_node(&graph, "main.ts", "show");
    let format = find_node(&graph, "lib.ts", "format");
    assert_eq!(
        edges_from(&graph, &show.id),
        [(format.id.as_str(), Confidence::Exact)]
    );
    let from = |caller| guesses(&graph, "main.ts", caller);
    assert_eq!(from("load"), ["exportPdf"]);
    assert_eq!(from("chained"), ["exportPdf"]);
    assert_eq!(from("fallback"), ["other"]);
}

#[test]
fn long_chains_of_calls_through_tables_stay_small() {
    let chain = format!("x{};\n", ".t[1](2)".repeat(40_000));
    let graph = scan_files(&[("main.js", &chain)]);
    assert!(graph.edges.is_empty());
}

#[test]
fn a_local_function_replaced_by_a_stored_one_may_still_be_called() {
    let graph = scan_files(&[(
        "main.js",
        r#"
function trim(b) {}
function payload(opts) {
  let modify = (b) => b;
  if (opts.modify) modify = opts.modify;
  modify(1);
}
payload({ modify: trim });
"#,
    )]);
    let payload = find_node(&graph, "main.js", "payload");
    let id = |name| find_node(&graph, "main.js", name).id.as_str();
    assert_eq!(
        edges_from(&graph, &payload.id),
        [
            (id("payload.modify"), Confidence::Exact),
            (id("trim"), Confidence::Heuristic),
        ]
    );
}

#[test]
fn a_function_of_the_file_replaced_by_a_stored_one_may_still_be_called() {
    let graph = scan_files(&[(
        "main.js",
        r#"
let log = () => {};
function configure(opts) { if (opts.log) log = opts.log; log(); }
function unpack(opts) { ({ log } = opts); log(); }
function shadow(opts) { const { log } = opts; log(); }
function other() {}
configure({ log: other });
"#,
    )]);
    let id = |name| find_node(&graph, "main.js", name).id.as_str();
    let other = (id("other"), Confidence::Heuristic);
    let log = (id("log"), Confidence::Exact);
    assert_eq!(edges_from(&graph, id("configure")), [log, other]);
    assert_eq!(edges_from(&graph, id("unpack")), [log, other]);
    assert_eq!(edges_from(&graph, id("shadow")), [other]);
}
