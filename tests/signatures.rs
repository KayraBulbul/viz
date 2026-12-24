use std::fs;
use tempfile::TempDir;
use viz::{scan_project, ScanOptions};

/// Scans `files` and returns `(file, line)`-ordered `(name, signature)` pairs for every node.
fn signatures(files: &[(&str, &str)]) -> Vec<(String, String)> {
    let dir = TempDir::new().expect("temp dir");
    for (name, text) in files {
        fs::write(dir.path().join(name), text).expect("write source");
    }
    let opts = ScanOptions {
        use_cache: false,
        cache_dir: None,
    };
    let mut nodes = scan_project(dir.path(), &opts)
        .expect("scan succeeds")
        .nodes;
    nodes.retain(|n| n.file.is_some());
    nodes.sort_by_key(|n| (n.file.clone(), n.line));
    nodes.into_iter().map(|n| (n.name, n.signature)).collect()
}

fn check(files: &[(&str, &str)], expected: &[(&str, &str)]) {
    let want: Vec<(String, String)> = expected
        .iter()
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    assert_eq!(signatures(files), want);
}

#[test]
fn go_signatures_keep_braces_in_params_and_results() {
    check(
        &[(
            "a.go",
            "package a\n\n\
             func Handle(v interface{}, opts struct{ A int }) error {\n\treturn nil\n}\n\n\
             func Ret() struct{} {\n\treturn struct{}{}\n}\n\n\
             func Ext(s string) int\n",
        )],
        &[
            (
                "Handle",
                "func Handle(v interface{}, opts struct{ A int }) error",
            ),
            ("Ret", "func Ret() struct{}"),
            ("Ext", "func Ext(s string) int"),
        ],
    );
}

#[test]
fn js_ts_signatures_keep_destructuring_defaults_and_object_types() {
    check(
        &[(
            "a.js",
            "function render({ a, b }, cb) { return 1 }\n\
             const f = ({ x }) => { return x }\n\
             const h = (a = \"}{\", b = '{') => 1\n\
             class K { m({ a } = {}) { return a } }\n",
        )],
        &[
            ("render", "function render({ a, b }, cb)"),
            ("f", "f = ({ x }) =>"),
            ("h", "h = (a = \"}{\", b = '{') =>"),
            ("m", "m({ a } = {})"),
        ],
    );
    check(
        &[(
            "a.ts",
            "function t(a: { x: number }): { a: number } { return { a: 1 } }\n\
             function ov(a: any): void {}\n\
             const arrow = (o: { a: number }): { b: number } => ({ b: o.a })\n",
        )],
        &[
            ("t", "function t(a: { x: number }): { a: number }"),
            ("ov", "function ov(a: any): void"),
            ("arrow", "arrow = (o: { a: number }): { b: number } =>"),
        ],
    );
}

#[test]
fn c_cpp_signatures_keep_brace_defaults_and_initializers() {
    check(
        &[(
            "a.cpp",
            "void init(Options o = {}) { }\n\
             void str(const char* s = \"{\") { }\n\
             template <typename T> void tf(T t = T{}) { }\n\
             struct S { int f(std::vector<int> v = {1, 2}) const { return 0; } };\n",
        )],
        &[
            ("init", "void init(Options o = {})"),
            ("str", "void str(const char* s = \"{\")"),
            ("tf", "void tf(T t = T{})"),
            ("f", "int f(std::vector<int> v = {1, 2}) const"),
        ],
    );
    check(
        &[("a.c", "int c(struct { int a; } *p) { return 0; }\n")],
        &[("c", "int c(struct { int a; } *p)")],
    );
}

#[test]
fn c_cpp_signatures_stop_at_the_body_when_the_grammar_hides_it() {
    // Brace initializers belong to the signature; the constructor `try` body does not.
    check(
        &[(
            "a.cpp",
            "struct P { int a, b; P() : a{1}, b{2} {} };\n\
             struct W { int n; W(int n); };\n\
             W::W(int n) try : n(n) { check(n); } catch (...) { recover(); }\n",
        )],
        &[("P", "P() : a{1}, b{2}"), ("W", "W::W(int n) try : n(n)")],
    );
    check(
        &[(
            "b.cpp",
            "struct A {\n  A(O o = {}) = delete;\n  A(int a, O o = O{}) = default;\n};\n\
             struct V { int n; V(O o); };\n\
             V::V(O o = {}) try : n{o} { check(o); } catch (...) { recover(); }\n",
        )],
        &[
            ("A", "A(O o = {}) = delete"),
            ("A", "A(int a, O o = O{}) = default"),
            ("V", "V::V(O o = {}) try : n{o}"),
        ],
    );
    // Macro calls before a definition make the parser put the body's `{` in an ERROR node and
    // name the function after the macro; the signature must still end before the body.
    check(
        &[(
            "a.c",
            "IMPLEMENT_FUNCTIONS(NAME)\n\nIMPLEMENT_DUP_FUNCTION(NAME)\n\n\
             static int name_new(int **val) {\n  int ret = 0;\n  if (val) {\n    ret = 1;\n  }\n  return ret;\n}\n",
        )],
        &[(
            "IMPLEMENT_DUP_FUNCTION",
            "IMPLEMENT_FUNCTIONS(NAME) IMPLEMENT_DUP_FUNCTION(NAME) static int name_new(int **val)",
        )],
    );
}

#[test]
fn signatures_of_code_that_does_not_parse_stop_at_the_first_brace() {
    // Error recovery reports a later block (or none) as the body, so the header would run
    // into the real one.
    check(
        &[(
            "a.cpp",
            "extern template Tree* Tree::Add<kBack>(Tree* t, Rep* r);\n\n\
             inline Tree* Tree::Append(Tree* t, Rep* r) {\n  if (IS_DATA(IsEdge(r))) {\n    \
             return Tree::Add<kBack>(t, r);\n  }\n  return AppendSlow(t, r);\n}\n",
        )],
        &[("Append", "* Tree::Append(Tree* t, Rep* r)")],
    );
    check(
        &[(
            "a.ts",
            "function useIt(a: number): {\n  const x = go(a);\n  if (x) { b() }\n  return x;\n}\n",
        )],
        &[("useIt", "function useIt(a: number)")],
    );
    // A missing return type makes the body an object type closed by a MISSING `}`: no ERROR node.
    check(
        &[(
            "b.ts",
            "class A { list(q: Q): { const { id } = q; return go(id); } }\n\
             function save(user: User): { validate(user); if (user.ok) { store(user); } }\n",
        )],
        &[
            ("list", "list(q: Q)"),
            ("save", "function save(user: User)"),
        ],
    );
    // The recovered type can swallow later functions, whose braces then close the body's.
    check(
        &[(
            "c.ts",
            "function toIndex(token: string): {\n  if (!/^(0|[1-9]\\d*)$/.test(token)) {\n    return undefined\n  }\n  \
             return Number(token)\n}\n\
             function addAt(doc: Json, pointer: string, val: Json): Json {\n  if (pointer === \"\") return val\n  \
             if (isJsonObject(parent)) {\n    go(parent)\n  }\n\n  \
             throw new Error(`Cannot add at \"${pointer}\" (parent not found or not a container).`)\n}\n\n\
             function setAt(\n  doc: Json\n): Json {\n  if (pointer === \"\") {\n    return null\n  }\n  return doc\n}\n",
        )],
        &[("toIndex", "function toIndex(token: string)")], // the swallowed ones are not defined
    );
    check(
        &[(
            "a.go",
            "package a\n\nfunc From[K any](m map[K]V order []K) Map[K] {\n\tom := New[K, V]()\n\t\
             if x { om.y() }\n\treturn om\n}\n",
        )],
        &[
            ("<module>", "<module a.go>"), // the broken parse leaves the body's calls outside
            ("From", "func From[K any](m map[K]V order []K) Map[K]"),
        ],
    );
}

#[test]
fn an_unrelated_parse_error_does_not_truncate_a_signature() {
    check(
        &[(
            "a.cpp",
            "struct D {\n  D(D&& x, const A& a) : D(std::move(x), a, typename T::is_always_equal{}) { go(); }\n};\n\
             struct S {\n  S(const T& v ATTR, Sink&& sink = {}) : a(v) { go(); }\n  \
             void f(this S& self, O o = {}) { go(); }\n};\n",
        )],
        &[
            (
                "D",
                "D(D&& x, const A& a) : D(std::move(x), a, typename T::is_always_equal{})",
            ),
            ("S", "S(const T& v ATTR, Sink&& sink = {}) : a(v)"),
            ("f", "void f(this S& self, O o = {})"),
        ],
    );
    check(
        &[("a.rs", "fn f(a: impl const Tr<{ 1 }>, b: u8) -> u8 { b }\n")],
        &[("f", "fn f(a: impl const Tr<{ 1 }>, b: u8) -> u8")],
    );
}

#[test]
fn rust_signatures_keep_const_blocks_in_types() {
    check(
        &[(
            "a.rs",
            "fn f(x: [u8; { N }]) -> u8 { 0 }\n\
             fn w<T>(t: T) where T: Into<[u8; { 3 }]> { }\n\
             trait Tr { fn d(&self, x: [u8; { 2 }]); }\n",
        )],
        &[
            ("f", "fn f(x: [u8; { N }]) -> u8"),
            ("w", "fn w<T>(t: T) where T: Into<[u8; { 3 }]>"),
            ("d", "fn d(&self, x: [u8; { 2 }])"),
        ],
    );
}

#[test]
fn python_and_lua_signatures_are_unchanged() {
    check(
        &[("a.py", "def p(a={\"k\": 1}, b=\"{\"):\n    return a\n")],
        &[("p", "def p(a={\"k\": 1}, b=\"{\")")],
    );
    check(
        &[(
            "a.lua",
            "local function l(t, o) return t end\nfunction m(t) local x = {} return x end\n",
        )],
        &[("l", "local function l(t, o)"), ("m", "function m(t)")],
    );
}
