use crate::analyze::{
    format_signature, line_count, node_text, ExtractedFile, ImportKind, LanguageExtractor, RawCall,
    RawDef, RawImport,
};
use crate::schema::{Language, SymbolKind};
use std::collections::{HashMap, HashSet};
use tree_sitter::{Node, Tree};

pub struct CExtractor;
pub struct CppExtractor;

const MAX_QUALIFIED_SCOPES: usize = 12;

impl LanguageExtractor for CExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_c::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        extract_ccpp(path, source, tree, Language::C)
    }
}

impl LanguageExtractor for CppExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_cpp::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        extract_ccpp(path, source, tree, Language::Cpp)
    }
}

pub(crate) fn extract_ccpp(
    path: &str,
    source: &str,
    tree: &Tree,
    language: Language,
) -> ExtractedFile {
    let lower = path.to_ascii_lowercase();
    let mut ctx = ExtractCtx {
        source,
        is_header: [".h", ".hh", ".hpp", ".hxx"]
            .iter()
            .any(|ext| lower.ends_with(ext)),
        ..ExtractCtx::default()
    };
    ctx.walk_iterative(tree.root_node());
    ExtractedFile {
        path: path.to_string(),
        language,
        defs: ctx.defs,
        imports: ctx.imports,
        calls: ctx.calls,
        class_bases: ctx.class_bases,
        defined_types: ctx.defined_types,
        declared_mods: Vec::new(),
        package_name: None,
        // C initializers are constant expressions, so file-scope calls in C are macros
        // (parser tables of `SHIFT(5)`); only C++ initializers run code.
        allow_module_entry: language == Language::Cpp,
        line_count: line_count(source),
    }
}

/// Lengths of the scope stacks, restored once the walk leaves the node that grew them.
#[derive(PartialEq)]
struct ScopeMarks {
    ns_scopes: usize,
    scopes: usize,
    class_stack: usize,
    fn_ranges: usize,
    fn_defs: usize,
    def_start: usize,
    anon_ns_depth: usize,
}

enum WalkEvent<'a> {
    Enter(Node<'a>),
    Exit(ScopeMarks),
}

#[derive(Default)]
struct ExtractCtx<'a> {
    source: &'a str,
    is_header: bool,
    defs: Vec<RawDef>,
    imports: Vec<RawImport>,
    calls: Vec<RawCall>,
    class_bases: HashMap<String, Vec<String>>,
    defined_types: HashMap<String, HashSet<String>>,
    ns_scopes: Vec<String>,
    anon_ns_depth: usize,
    scopes: Vec<String>,
    class_stack: Vec<Option<String>>,
    fn_ranges: Vec<(usize, usize)>,
    /// Function definitions (not lambdas) the walk is inside, and where the innermost starts.
    fn_defs: usize,
    def_start: usize,
    /// End byte of the latest file-scope initializer (`static T x = f();`) the walk entered.
    init_end: usize,
}

impl<'a> ExtractCtx<'a> {
    fn marks(&self) -> ScopeMarks {
        ScopeMarks {
            ns_scopes: self.ns_scopes.len(),
            scopes: self.scopes.len(),
            class_stack: self.class_stack.len(),
            fn_ranges: self.fn_ranges.len(),
            fn_defs: self.fn_defs,
            def_start: self.def_start,
            anon_ns_depth: self.anon_ns_depth,
        }
    }

    /// Whether `node` lies in a recorded function definition. Error recovery can merge a
    /// preceding class into the `function_definition` before its declarator (not in the
    /// definition), but a definition nested in another one is always inside the outer.
    fn in_def(&self, node: Node<'_>) -> bool {
        self.fn_defs > 1 || (self.fn_defs > 0 && node.start_byte() >= self.def_start)
    }

    fn walk_iterative(&mut self, root: Node<'a>) {
        let mut cursor = root.walk();
        let mut stack = vec![WalkEvent::Enter(root)];
        let mut spilled = false;
        while let Some(event) = stack.pop() {
            let node = match event {
                WalkEvent::Enter(node) => node,
                WalkEvent::Exit(marks) => {
                    self.ns_scopes.truncate(marks.ns_scopes);
                    self.scopes.truncate(marks.scopes);
                    self.class_stack.truncate(marks.class_stack);
                    self.fn_ranges.truncate(marks.fn_ranges);
                    self.fn_defs = marks.fn_defs;
                    self.def_start = marks.def_start;
                    self.anon_ns_depth = marks.anon_ns_depth;
                    continue;
                }
            };
            let marks = self.marks();
            match node.kind() {
                "preproc_include" => {
                    self.record_include(node);
                    continue;
                }
                "using_declaration" => {
                    self.record_using_declaration(node);
                    continue;
                }
                "namespace_definition" => self.enter_namespace(node),
                "class_specifier" | "struct_specifier" | "union_specifier" => {
                    self.enter_class(node);
                }
                "function_definition" => self.enter_function(node),
                "lambda_expression" => self.fn_ranges.push((node.start_byte(), node.end_byte())),
                "init_declarator"
                    if self.fn_defs == 0
                        && !spilled
                        && self.ns_scopes.is_empty()
                        && is_plain_variable(node)
                        && !is_local_or_misparsed(node) =>
                {
                    self.init_end = node.end_byte();
                }
                // Outside functions, only global-namespace initializers run code the `<module>`
                // caller can resolve; other call-like nodes are macro invocations
                // (`MODULE_LICENSE("GPL");`) or bodies of macro-wrapped functions.
                "call_expression" | "new_expression"
                    if !self.in_def(node) && node.start_byte() >= self.init_end => {}
                "call_expression" => self.record_call_expression(node),
                "new_expression" => self.record_new_expression(node),
                "field_initializer" => self.record_base_initializer(node),
                _ => {}
            }
            if marks != self.marks() {
                stack.push(WalkEvent::Exit(marks));
            }
            // Anonymous tokens never match a kind above and have no children.
            // A stray `}` outside functions: recovery closed one early and its locals spilled out.
            spilled |= self.fn_defs == 0
                && !spilled
                && node
                    .named_children(&mut cursor)
                    .any(|n| n.is_error() && self.source[n.byte_range()].starts_with('}'));
            let first_child = stack.len();
            stack.extend(node.named_children(&mut cursor).map(WalkEvent::Enter));
            stack[first_child..].reverse();
        }
    }

    fn record_include(&mut self, node: Node<'a>) {
        // Only `"local.h"` (string_literal) is a project-local header; `<stdio.h>` (system_lib_string) is external.
        let Some(path_node) = node
            .child_by_field_name("path")
            .filter(|p| p.kind() == "string_literal")
        else {
            return;
        };
        let header = strip_c_quotes(node_text(path_node, self.source));
        if !header.is_empty() {
            self.imports.push(glob_import(header, 1, String::new()));
        }
    }

    /// Handles both `using namespace foo::bar;` and `using foo::bar;`.
    fn record_using_declaration(&mut self, node: Node<'a>) {
        let mut cursor = node.walk();
        let target = node.named_children(&mut cursor).find(|c| {
            matches!(
                c.kind(),
                "qualified_identifier" | "identifier" | "nested_namespace_specifier"
            )
        });
        let scope = self.ns_scopes.join("::");
        let Some(target) = target else {
            // Fallback parse for `using namespace a::b;` if tree-sitter wraps differently.
            let text = node_text(node, self.source).trim();
            if let Some(rest) = text.strip_prefix("using namespace") {
                let ns = rest.trim().trim_end_matches(';').trim();
                let ns = ns.trim_start_matches("::");
                if !ns.is_empty() {
                    self.imports.push(glob_import(ns, 0, scope));
                }
            }
            return;
        };

        let path = extract_ccpp_qualified_text(target, self.source);
        if path.is_empty() {
            return;
        }
        let path = path.trim_start_matches("::");
        let is_namespace = node
            .children(&mut cursor)
            .any(|c| !c.is_named() && c.kind() == "namespace");
        if is_namespace {
            self.imports.push(glob_import(path, 0, scope));
        } else if let Some((prefix, leaf)) = path.rsplit_once("::") {
            if !prefix.is_empty() && !leaf.is_empty() {
                self.imports.push(RawImport {
                    local_name: leaf.to_string(),
                    imported_name: Some(leaf.to_string()),
                    kind: ImportKind::Symbol,
                    ..glob_import(prefix, 0, scope)
                });
            }
        }
    }

    fn enter_namespace(&mut self, node: Node<'a>) {
        let name = node
            .child_by_field_name("name")
            .map(|n| extract_ccpp_qualified_text(n, self.source))
            .unwrap_or_default();
        let before = self.ns_scopes.len();
        for seg in name.split("::").filter(|s| !s.is_empty()) {
            self.ns_scopes.push(seg.to_string());
            self.scopes.push(seg.to_string());
            self.defined_types
                .entry("__ns__".to_string())
                .or_default()
                .insert(self.ns_scopes.join("::"));
        }
        // Anonymous namespace `namespace { ... }` gives internal linkage (translation-unit private).
        if self.ns_scopes.len() == before {
            self.anon_ns_depth += 1;
        }
    }

    fn enter_class(&mut self, node: Node<'a>) {
        // Ignore forward declarations (`class Foo;`) that have no `body`.
        if node.child_by_field_name("body").is_none() {
            return;
        }
        let name = node
            .child_by_field_name("name")
            .map(|n| last_segment(n, self.source))
            .filter(|s| !s.is_empty());
        self.class_stack.push(name.clone());
        let Some(name) = name else { return };

        self.defined_types
            .entry(self.ns_scopes.join("::"))
            .or_default()
            .insert(name.clone());

        // C++ base classes (`class Child : public Base, private Mixin { ... }`).
        let mut cursor = node.walk();
        for clause in node
            .named_children(&mut cursor)
            .filter(|c| c.kind() == "base_class_clause")
        {
            let mut inner = clause.walk();
            for base in clause.named_children(&mut inner).filter(|c| {
                matches!(
                    c.kind(),
                    "type_identifier" | "qualified_identifier" | "template_type"
                )
            }) {
                let base = last_segment(base, self.source).trim().to_string();
                if !base.is_empty() && base != name {
                    self.class_bases.entry(name.clone()).or_default().push(base);
                }
            }
        }
        self.scopes.push(name);
    }

    /// Records a function definition and enters its scopes; error-recovered nodes that are
    /// not real function definitions are left alone.
    fn enter_function(&mut self, node: Node<'a>) {
        let Some(decl) = node.child_by_field_name("declarator") else {
            return;
        };
        // A valid C/C++ function definition always has a `function_declarator` (`name(...)`);
        // error-recovered `class MY_API Widget : public Base { ... }` or `namespace foo { ... }`
        // nodes lack one and must not become phantom functions.
        let Some(name_node) = unwrap_c_declarator_name(decl) else {
            return;
        };
        let (name, prefix_segs) = match name_node.kind() {
            "qualified_identifier" => {
                let full = extract_ccpp_qualified_text(name_node, self.source);
                let mut segs: Vec<String> = full
                    .trim_start_matches("::")
                    .split("::")
                    .filter(|s| !s.is_empty())
                    .map(str::to_string)
                    .collect();
                let Some(name) = segs.pop() else { return };
                (name, segs)
            }
            // Operator and destructor names may legitimately contain `::` or comments.
            "field_identifier" | "destructor_name" | "operator_name" | "identifier" => (
                node_text(name_node, self.source).trim().to_string(),
                Vec::new(),
            ),
            _ => return,
        };
        if name.is_empty() {
            return;
        }
        let container = prefix_segs
            .last()
            .cloned()
            .or_else(|| self.class_stack.last().cloned().flatten());

        // If tree-sitter error-recovery merged a preceding `class`/`namespace` block (e.g. Qt
        // `Q_OBJECT`) into this `function_definition` via a direct `ERROR` child before `declarator`,
        // anchor the definition's span and signature at `decl` instead of `class View`.
        let mut cursor = node.walk();
        let has_error_before_decl = node
            .children(&mut cursor)
            .any(|ch| ch.is_error() && ch.end_byte() <= decl.start_byte());
        let span_node = if has_error_before_decl { decl } else { node };
        let is_static = node.named_children(&mut cursor).any(|child| {
            child.kind() == "storage_class_specifier"
                && node_text(child, self.source).trim() == "static"
        });

        // In C/C++, `static` free functions and definitions inside anonymous namespaces in `.c`/`.cpp`
        // files have internal linkage (private to that translation unit), whereas `static inline`
        // functions in headers are visible to includers.
        let is_exported =
            self.is_header || (self.anon_ns_depth == 0 && (container.is_some() || !is_static));
        let is_main = name == "main" && self.ns_scopes.is_empty() && container.is_none();

        // Out-of-line `void Foo::bar() { ... }` bodies run inside `Foo`.
        let is_out_of_line = !prefix_segs.is_empty();
        self.scopes.extend(prefix_segs);
        let scope_start = self.scopes.len().saturating_sub(MAX_QUALIFIED_SCOPES);
        let qualified_name = self.scopes[scope_start..]
            .iter()
            .map(String::as_str)
            .chain([name.as_str()])
            .collect::<Vec<_>>()
            .join("::");

        // A constructor `try` block keeps the body on its `try_statement` child.
        let body = node.child_by_field_name("body").or_else(|| {
            let try_block = node
                .children(&mut cursor)
                .find(|ch| ch.kind() == "try_statement");
            try_block.and_then(|ch| ch.child_by_field_name("body"))
        });
        let sig_end = body
            .map(|body| body.start_byte())
            .filter(|&body_start| body_start >= span_node.start_byte())
            .unwrap_or(span_node.end_byte());
        let mut sig_source = self
            .source
            .get(span_node.start_byte()..sig_end)
            .unwrap_or("");
        // Without a body, or with one that error recovery placed after the real `{`, the text
        // can run into the function body; the first brace is the best cut there.
        let error_after_decl = node
            .children(&mut cursor)
            .any(|ch| ch.is_error() && ch.start_byte() >= decl.end_byte());
        if body.is_none() || error_after_decl {
            sig_source = sig_source.split('{').next().unwrap_or(sig_source);
        }

        let start = span_node.start_position();
        let end = node.end_position();
        self.defs.push(RawDef {
            name: name.clone(),
            qualified_name,
            kind: if container.is_some() {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            },
            container: container.clone(),
            module_scope: self.ns_scopes.join("::"),
            lexical_parent_range: self.fn_ranges.last().copied(),
            line: start.row + 1,
            end_line: end.row + 1,
            col: start.column + 1,
            signature: format_signature(sig_source),
            is_exported,
            is_export_only: false,
            inner_self_name: None,
            in_anon_wrapper: false,
            is_main,
            start_byte: span_node.start_byte(),
            end_byte: node.end_byte(),
        });

        self.scopes.push(name);
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
        self.def_start = span_node.start_byte();
        self.fn_defs += 1;
        if is_out_of_line {
            self.class_stack.push(container);
        }
    }

    fn record_call_expression(&mut self, node: Node<'a>) {
        let Some(raw_func) = node.child_by_field_name("function") else {
            return;
        };
        let func = unwrap_c_callee(raw_func);
        let call = match func.kind() {
            "identifier" => {
                let name = node_text(func, self.source).trim().to_string();
                new_call(node, func, name.clone(), None, name)
            }
            "qualified_identifier" => {
                let (name, qualifier, raw_target) = scoped_target(func, self.source);
                new_call(node, func, name, qualifier, raw_target)
            }
            "field_expression" => {
                let Some(field) = func.child_by_field_name("field") else {
                    return;
                };
                let name = node_text(field, self.source).trim().to_string();
                let qualifier = func
                    .child_by_field_name("argument")
                    .and_then(|arg| extract_c_receiver(arg, self.source));
                let raw_target = format!("{}.{name}", qualifier.as_deref().unwrap_or_default());
                RawCall {
                    is_method_call: true,
                    ..new_call(node, field, name, qualifier, raw_target)
                }
            }
            _ => return,
        };
        if !call.callee_name.is_empty() {
            self.calls.push(call);
        }
    }

    fn record_new_expression(&mut self, node: Node<'a>) {
        if let Some(ty_node) = node.child_by_field_name("type") {
            self.record_constructor_call(node, ty_node);
        }
    }

    /// `Derived() : Base(x), member_(x)`: only the class itself (delegating constructor) and its
    /// bases known from this file are constructor calls; a member initializer never is.
    fn record_base_initializer(&mut self, node: Node<'a>) {
        let (Some(class), Some(ty_node)) = (
            self.class_stack.last().cloned().flatten(),
            node.named_child(0),
        ) else {
            return;
        };
        let name = last_segment(ty_node, self.source);
        if name == class
            || self
                .class_bases
                .get(&class)
                .is_some_and(|b| b.contains(&name))
        {
            self.record_constructor_call(node, ty_node);
        }
    }

    fn record_constructor_call(&mut self, node: Node<'a>, ty_node: Node<'a>) {
        let (name, qualifier, raw_target) = scoped_target(ty_node, self.source);
        // A type with a missing leaf (`Foo::`) is not a constructor call.
        if name.is_empty() || name.ends_with("::") {
            return;
        }
        self.calls.push(RawCall {
            is_constructor_call: true,
            ..new_call(node, ty_node, name, qualifier, raw_target)
        });
    }
}

/// A plain variable `T x = ...;`, not `T a::x = ...;` (names resolve inside `a`, unlike
/// from the module caller) nor a function `f(...) { body }` that parsed as an initializer.
fn is_plain_variable(init: Node<'_>) -> bool {
    let mut decl = init.child_by_field_name("declarator");
    while let Some(n) = decl {
        decl = match n.kind() {
            "qualified_identifier" => return false,
            "pointer_declarator"
            | "reference_declarator"
            | "array_declarator"
            | "parenthesized_declarator" => {
                n.child_by_field_name("declarator").or(n.named_child(0))
            }
            // `f(...)` names a function; `(*fp)(int)` is a function-pointer variable.
            "function_declarator" => match n.child_by_field_name("declarator") {
                Some(d) if d.kind() == "parenthesized_declarator" => Some(d),
                _ => return false,
            },
            _ => return true,
        };
    }
    true
}

/// Whether `node` is a local variable, or sits in code error recovery gave up on (a macro-split
/// constructor or `#ifdef`-split body), rather than a real file-scope initializer.
fn is_local_or_misparsed(node: Node<'_>) -> bool {
    std::iter::successors(node.parent(), |n| n.parent()).any(|n| match n.kind() {
        "compound_statement" | "ERROR" => true,
        "declaration" => n.has_error(),
        _ => false,
    })
}

/// Returns the function's name node, provided the declarator chain contains a `function_declarator`.
fn unwrap_c_declarator_name(mut node: Node<'_>) -> Option<Node<'_>> {
    let mut saw_fn_decl = false;
    for _ in 0..24 {
        match node.kind() {
            "identifier"
            | "field_identifier"
            | "qualified_identifier"
            | "destructor_name"
            | "operator_name" => return saw_fn_decl.then_some(node),
            "function_declarator"
            | "pointer_declarator"
            | "reference_declarator"
            | "attributed_declarator"
            | "init_declarator" => {
                saw_fn_decl |= node.kind() == "function_declarator";
                let mut cursor = node.walk();
                node = node.child_by_field_name("declarator").or_else(|| {
                    node.named_children(&mut cursor).find(|ch| {
                        !matches!(
                            ch.kind(),
                            "parameter_list" | "type_qualifier" | "attribute_declaration"
                        )
                    })
                })?;
            }
            "parenthesized_declarator" => node = node.named_child(0)?,
            _ => return None,
        }
    }
    None
}

fn unwrap_c_callee(mut node: Node<'_>) -> Node<'_> {
    for _ in 0..16 {
        let inner = match node.kind() {
            "parenthesized_expression" => node.named_child(0),
            "template_function" => template_name(node),
            _ => None,
        };
        let Some(inner) = inner else { break };
        node = inner;
    }
    node
}

fn template_name(node: Node<'_>) -> Option<Node<'_>> {
    node.child_by_field_name("name")
        .or_else(|| node.named_child(0))
}

/// Builds a plain call; `at` supplies the reported line/column.
fn new_call(
    node: Node<'_>,
    at: Node<'_>,
    callee_name: String,
    qualifier: Option<String>,
    raw_target: String,
) -> RawCall {
    let pos = at.start_position();
    RawCall {
        callee_name,
        qualifier,
        raw_target,
        line: pos.row + 1,
        col: pos.column + 1,
        byte: node.start_byte(),
        is_method_call: false,
        is_constructor_call: false,
    }
}

/// Splits a possibly `::`-qualified name into `(callee_name, qualifier, raw_target)`,
/// keeping a leading global `::` on the qualifier and raw target.
fn scoped_target(node: Node<'_>, source: &str) -> (String, Option<String>, String) {
    let full = extract_ccpp_qualified_text(node, source);
    let clean = full.trim_start_matches("::");
    let is_global = node_text(node, source).trim().starts_with("::");
    let prefix = if is_global { "::" } else { "" };
    let raw_target = format!("{prefix}{clean}");
    match clean.rsplit_once("::") {
        Some((qual, leaf)) if !leaf.is_empty() => (
            leaf.to_string(),
            Some(format!("{prefix}{qual}")),
            raw_target,
        ),
        _ => (
            clean.to_string(),
            is_global.then(|| "::".to_string()),
            raw_target,
        ),
    }
}

fn extract_c_receiver(mut node: Node<'_>, source: &str) -> Option<String> {
    for _ in 0..16 {
        match node.kind() {
            "parenthesized_expression" => {
                node = node.named_child(0)?;
            }
            "this" => return Some("this".to_string()),
            "identifier" => {
                let text = node_text(node, source).trim();
                return (!text.is_empty()).then(|| text.to_string());
            }
            _ => return None,
        }
    }
    None
}

fn extract_ccpp_qualified_text(node: Node<'_>, source: &str) -> String {
    // Strip template arguments (`ns::Foo<int>` -> `ns::Foo`) iteratively.
    let mut parts: Vec<String> = Vec::new();
    let mut curr = Some(node);
    for _ in 0..32 {
        let Some(n) = curr else { break };
        match n.kind() {
            "qualified_identifier" => {
                if let Some(name) = n.child_by_field_name("name") {
                    parts.push(extract_ccpp_leaf_text(name, source));
                }
                curr = n.child_by_field_name("scope");
            }
            "template_type" | "template_function" | "template_method" => curr = template_name(n),
            "nested_namespace_specifier" => {
                let raw = node_text(n, source)
                    .split("::")
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .collect::<Vec<_>>()
                    .join("::");
                if !raw.is_empty() {
                    parts.push(raw);
                }
                break;
            }
            _ => {
                let leaf = extract_ccpp_leaf_text(n, source);
                if !leaf.is_empty() {
                    parts.push(leaf);
                }
                break;
            }
        }
    }
    parts.reverse();
    parts.join("::")
}

fn extract_ccpp_leaf_text(node: Node<'_>, source: &str) -> String {
    let named = match node.kind() {
        "template_type" | "template_function" | "template_method" => template_name(node),
        _ => Some(node),
    };
    named.map_or_else(String::new, |n| {
        let text = node_text(n, source).trim();
        // The `name` of `a::b::c` is the nested `b::c`: drop spaces around its `::`.
        match n.kind() {
            "qualified_identifier" => text
                .split("::")
                .map(str::trim)
                .collect::<Vec<_>>()
                .join("::"),
            _ => text.to_string(),
        }
    })
}

/// The last `::` segment of a (possibly qualified or templated) name.
fn last_segment(node: Node<'_>, source: &str) -> String {
    let full = extract_ccpp_qualified_text(node, source);
    full.rsplit("::").next().unwrap_or_default().to_string()
}

fn glob_import(source_hint: &str, relative_dots: usize, module_scope: String) -> RawImport {
    RawImport {
        local_name: "*".to_string(),
        imported_name: None,
        source_hint: source_hint.to_string(),
        kind: ImportKind::Glob,
        relative_dots,
        module_scope,
        is_reexport: false,
        is_aliased: false,
    }
}

fn strip_c_quotes(raw: &str) -> &str {
    let trimmed = raw.trim();
    trimmed
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(trimmed)
}
