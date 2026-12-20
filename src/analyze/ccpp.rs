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
    let mut ctx = ExtractCtx {
        source,
        is_header: is_ccpp_header_path(path),
        defs: Vec::new(),
        imports: Vec::new(),
        calls: Vec::new(),
        class_bases: HashMap::new(),
        defined_types: HashMap::new(),
        ns_scopes: Vec::new(),
        anon_ns_depth: 0,
        scopes: Vec::new(),
        class_stack: Vec::new(),
        fn_ranges: Vec::new(),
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
        allow_module_entry: false,
        line_count: line_count(source),
    }
}

enum WalkEvent<'a> {
    Enter(Node<'a>),
    PopNs(usize),
    PopAnonNs,
    PopScope(usize),
    PopClass,
    PopFnRange,
}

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
}

impl<'a> ExtractCtx<'a> {
    fn current_class(&self) -> Option<String> {
        self.class_stack.last().and_then(|c| c.clone())
    }

    fn walk_iterative(&mut self, root: Node<'a>) {
        let mut stack = vec![WalkEvent::Enter(root)];
        while let Some(event) = stack.pop() {
            match event {
                WalkEvent::PopNs(count) => {
                    let new_len = self.ns_scopes.len().saturating_sub(count);
                    self.ns_scopes.truncate(new_len);
                }
                WalkEvent::PopAnonNs => {
                    self.anon_ns_depth = self.anon_ns_depth.saturating_sub(1);
                }
                WalkEvent::PopScope(count) => {
                    let new_len = self.scopes.len().saturating_sub(count);
                    self.scopes.truncate(new_len);
                }
                WalkEvent::PopClass => {
                    self.class_stack.pop();
                }
                WalkEvent::PopFnRange => {
                    self.fn_ranges.pop();
                }
                WalkEvent::Enter(node) => self.handle_node(node, &mut stack),
            }
        }
    }

    fn push_children(&self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        let mut cursor = node.walk();
        let children: Vec<Node<'a>> = node.children(&mut cursor).collect();
        for child in children.into_iter().rev() {
            stack.push(WalkEvent::Enter(child));
        }
    }

    fn handle_node(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        match node.kind() {
            "preproc_include" => {
                self.record_include(node);
            }
            "using_declaration" => {
                self.record_using_declaration(node);
            }
            "namespace_definition" => {
                self.handle_namespace(node, stack);
            }
            "class_specifier" | "struct_specifier" | "union_specifier" => {
                self.handle_class_or_struct(node, stack);
            }
            "function_definition" => {
                self.handle_function_def(node, stack);
            }
            "lambda_expression" => {
                self.fn_ranges.push((node.start_byte(), node.end_byte()));
                stack.push(WalkEvent::PopFnRange);
                self.push_children(node, stack);
            }
            "call_expression" => {
                self.record_call_expression(node);
                self.push_children(node, stack);
            }
            "new_expression" => {
                self.record_new_expression(node);
                self.push_children(node, stack);
            }
            _ => self.push_children(node, stack),
        }
    }

    fn record_include(&mut self, node: Node<'a>) {
        let Some(path_node) = node.child_by_field_name("path") else {
            return;
        };
        // Only `"local.h"` (string_literal) is a project-local header; `<stdio.h>` (system_lib_string) is external.
        if path_node.kind() != "string_literal" {
            return;
        }
        let header = strip_c_quotes(node_text(path_node, self.source));
        if header.is_empty() {
            return;
        }
        self.imports.push(RawImport {
            local_name: "*".to_string(),
            imported_name: None,
            source_hint: header,
            kind: ImportKind::Glob,
            relative_dots: 1,
            module_scope: String::new(),
            is_reexport: false,
            is_aliased: false,
        });
    }

    fn record_using_declaration(&mut self, node: Node<'a>) {
        // Handles both `using namespace foo::bar;` and `using foo::bar;`.
        let text = node_text(node, self.source);
        let is_namespace = {
            let mut cursor = node.walk();
            let found = node
                .children(&mut cursor)
                .any(|c| !c.is_named() && node_text(c, self.source).trim() == "namespace");
            found
        };

        let mut cursor = node.walk();
        let target_node = node.named_children(&mut cursor).find(|c| {
            matches!(
                c.kind(),
                "qualified_identifier" | "identifier" | "nested_namespace_specifier"
            )
        });
        let Some(target) = target_node else {
            // Fallback parse for `using namespace a::b;` if tree-sitter wraps differently.
            if let Some(rest) = text.trim().strip_prefix("using namespace") {
                let ns = rest
                    .trim()
                    .trim_end_matches(';')
                    .trim()
                    .trim_start_matches("::");
                if !ns.is_empty() {
                    self.imports.push(RawImport {
                        local_name: "*".to_string(),
                        imported_name: None,
                        source_hint: ns.to_string(),
                        kind: ImportKind::Glob,
                        relative_dots: 0,
                        module_scope: self.ns_scopes.join("::"),
                        is_reexport: false,
                        is_aliased: false,
                    });
                }
            }
            return;
        };

        let path = extract_ccpp_qualified_text(target, self.source);
        if path.is_empty() {
            return;
        }
        let clean_path = path.trim_start_matches("::");

        if is_namespace {
            self.imports.push(RawImport {
                local_name: "*".to_string(),
                imported_name: None,
                source_hint: clean_path.to_string(),
                kind: ImportKind::Glob,
                relative_dots: 0,
                module_scope: self.ns_scopes.join("::"),
                is_reexport: false,
                is_aliased: false,
            });
        } else if let Some((prefix, leaf)) = clean_path.rsplit_once("::") {
            if !prefix.is_empty() && !leaf.is_empty() {
                self.imports.push(RawImport {
                    local_name: leaf.to_string(),
                    imported_name: Some(leaf.to_string()),
                    source_hint: prefix.to_string(),
                    kind: ImportKind::Symbol,
                    relative_dots: 0,
                    module_scope: self.ns_scopes.join("::"),
                    is_reexport: false,
                    is_aliased: false,
                });
            }
        }
    }

    fn handle_namespace(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        let mut pushed = 0usize;
        if let Some(name_node) = node.child_by_field_name("name") {
            let text = extract_ccpp_qualified_text(name_node, self.source);
            for seg in text.split("::").filter(|s| !s.is_empty()) {
                self.ns_scopes.push(seg.to_string());
                self.scopes.push(seg.to_string());
                self.defined_types
                    .entry("__ns__".to_string())
                    .or_default()
                    .insert(self.ns_scopes.join("::"));
                pushed += 1;
            }
        }
        if pushed > 0 {
            stack.push(WalkEvent::PopScope(pushed));
            stack.push(WalkEvent::PopNs(pushed));
        } else {
            // Anonymous namespace `namespace { ... }` gives internal linkage (translation-unit private).
            self.anon_ns_depth += 1;
            stack.push(WalkEvent::PopAnonNs);
        }
        self.push_children(node, stack);
    }

    fn handle_class_or_struct(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        // Ignore forward declarations (`class Foo;`) that have no `body`.
        if node.child_by_field_name("body").is_none() {
            self.push_children(node, stack);
            return;
        }
        let cls_name = node
            .child_by_field_name("name")
            .map(|n| extract_ccpp_qualified_text(n, self.source))
            .map(|s| s.rsplit("::").next().unwrap_or(&s).to_string())
            .filter(|s| !s.is_empty());

        if let Some(cls_name) = cls_name {
            let scope = self.ns_scopes.join("::");
            self.defined_types
                .entry(scope)
                .or_default()
                .insert(cls_name.clone());

            // Extract C++ base classes (`class Child : public Base, private Mixin { ... }`).
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if child.kind() == "base_class_clause" {
                    extract_cpp_bases(child, self.source, &cls_name, &mut self.class_bases);
                }
            }

            self.scopes.push(cls_name.clone());
            self.class_stack.push(Some(cls_name));
            stack.push(WalkEvent::PopClass);
            stack.push(WalkEvent::PopScope(1));
        } else {
            self.class_stack.push(None);
            stack.push(WalkEvent::PopClass);
        }
        self.push_children(node, stack);
    }

    fn handle_function_def(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        let Some(decl) = node.child_by_field_name("declarator") else {
            self.push_children(node, stack);
            return;
        };
        let Some((name_node, saw_fn_decl)) = unwrap_c_declarator_name(decl) else {
            self.push_children(node, stack);
            return;
        };
        // A valid C/C++ function definition always has a `function_declarator` (`name(...)`);
        // error-recovered `class MY_API Widget : public Base { ... }` or `namespace foo { ... }`
        // nodes lack one and must not become phantom functions.
        if !saw_fn_decl {
            self.push_children(node, stack);
            return;
        }
        // If tree-sitter error-recovery merged a preceding `class`/`namespace` block (e.g. Qt
        // `Q_OBJECT`) into this `function_definition` via a direct `ERROR` child before `declarator`,
        // anchor the definition's span and signature at `decl` instead of `class View`.
        let has_error_before_decl = {
            let mut c = node.walk();
            let found = node
                .children(&mut c)
                .any(|ch| ch.is_error() && ch.end_byte() <= decl.start_byte());
            found
        };
        let span_node = if has_error_before_decl { decl } else { node };

        let is_static = has_c_static_storage(node, self.source);
        let enclosing_class = self.current_class();

        let (name, container, kind, extra_scopes) = match name_node.kind() {
            "qualified_identifier" => {
                let full = extract_ccpp_qualified_text(name_node, self.source);
                let clean = full.trim_start_matches("::");
                let segs: Vec<&str> = clean.split("::").filter(|s| !s.is_empty()).collect();
                if segs.is_empty() {
                    self.push_children(node, stack);
                    return;
                }
                let leaf = segs.last().unwrap().to_string();
                let prefix_segs: Vec<String> = segs[..segs.len() - 1]
                    .iter()
                    .map(|s| (*s).to_string())
                    .collect();
                let cont = prefix_segs
                    .last()
                    .cloned()
                    .or_else(|| enclosing_class.clone());
                let kind = if cont.is_some() {
                    SymbolKind::Method
                } else {
                    SymbolKind::Function
                };
                (leaf, cont, kind, prefix_segs)
            }
            "field_identifier" | "destructor_name" | "operator_name" => {
                let leaf = node_text(name_node, self.source).trim().to_string();
                let kind = if enclosing_class.is_some() {
                    SymbolKind::Method
                } else {
                    SymbolKind::Function
                };
                (leaf, enclosing_class.clone(), kind, Vec::new())
            }
            "identifier" => {
                let leaf = node_text(name_node, self.source).trim().to_string();
                let kind = if enclosing_class.is_some() {
                    SymbolKind::Method
                } else {
                    SymbolKind::Function
                };
                (leaf, enclosing_class.clone(), kind, Vec::new())
            }
            _ => {
                self.push_children(node, stack);
                return;
            }
        };

        if name.is_empty() {
            self.push_children(node, stack);
            return;
        }

        // In C/C++, `static` free functions and definitions inside anonymous namespaces in `.c`/`.cpp`
        // files have internal linkage (private to that translation unit), whereas `static inline`
        // functions in headers are visible to includers.
        let is_exported = if self.anon_ns_depth > 0 && !self.is_header {
            false
        } else {
            container.is_some() || !is_static || self.is_header
        };
        let is_main = name == "main"
            && self.ns_scopes.is_empty()
            && container.is_none()
            && extra_scopes.is_empty();

        let pushed_extra = extra_scopes.len();
        for seg in &extra_scopes {
            self.scopes.push(seg.clone());
        }
        self.push_def(
            span_node,
            node,
            &name,
            kind,
            container.clone(),
            is_exported,
            is_main,
        );

        self.scopes.push(name);
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
        stack.push(WalkEvent::PopFnRange);
        if container.is_some() && pushed_extra > 0 {
            self.class_stack.push(container);
            stack.push(WalkEvent::PopClass);
        }
        stack.push(WalkEvent::PopScope(pushed_extra + 1));
        self.push_children(node, stack);
    }

    fn record_call_expression(&mut self, node: Node<'a>) {
        let Some(raw_func) = node.child_by_field_name("function") else {
            return;
        };
        let func = unwrap_c_callee(raw_func);

        let (callee_name, qualifier, raw_target, is_method_call, pos) = match func.kind() {
            "identifier" => {
                let name = node_text(func, self.source).trim().to_string();
                (name.clone(), None, name, false, func.start_position())
            }
            "qualified_identifier" => {
                let is_global = node_text(func, self.source).trim().starts_with("::");
                let full = extract_ccpp_qualified_text(func, self.source);
                let clean = full.trim_start_matches("::");
                match clean.rsplit_once("::") {
                    Some((qual, leaf)) if !leaf.is_empty() => {
                        let stored_qual = if is_global {
                            format!("::{qual}")
                        } else {
                            qual.to_string()
                        };
                        let raw = if is_global {
                            format!("::{clean}")
                        } else {
                            clean.to_string()
                        };
                        (
                            leaf.to_string(),
                            Some(stored_qual),
                            raw,
                            false,
                            func.start_position(),
                        )
                    }
                    _ => {
                        let stored_qual = if is_global {
                            Some("::".to_string())
                        } else {
                            None
                        };
                        let raw = if is_global {
                            format!("::{clean}")
                        } else {
                            clean.to_string()
                        };
                        (
                            clean.to_string(),
                            stored_qual,
                            raw,
                            false,
                            func.start_position(),
                        )
                    }
                }
            }
            "field_expression" => {
                let Some(field) = func.child_by_field_name("field") else {
                    return;
                };
                let name = node_text(field, self.source).trim().to_string();
                let qual = func
                    .child_by_field_name("argument")
                    .and_then(|arg| extract_c_receiver(arg, self.source));
                let raw = match &qual {
                    Some(q) => format!("{q}.{name}"),
                    None => format!(".{name}"),
                };
                (name, qual, raw, true, field.start_position())
            }
            _ => return,
        };

        if callee_name.is_empty() {
            return;
        }

        self.calls.push(RawCall {
            callee_name,
            qualifier,
            raw_target,
            line: pos.row + 1,
            col: pos.column + 1,
            byte: node.start_byte(),
            is_method_call,
            is_constructor_call: false,
        });
    }

    fn record_new_expression(&mut self, node: Node<'a>) {
        let Some(ty_node) = node.child_by_field_name("type") else {
            return;
        };
        let full = extract_ccpp_qualified_text(ty_node, self.source);
        let is_global = node_text(ty_node, self.source)
            .trim_start()
            .starts_with("::");
        let clean = full.trim_start_matches("::");
        if clean.is_empty() {
            return;
        }
        let (qual, name) = match clean.rsplit_once("::") {
            Some((q, n)) => (
                Some(if is_global {
                    format!("::{q}")
                } else {
                    q.to_string()
                }),
                n.to_string(),
            ),
            None => (
                if is_global {
                    Some("::".to_string())
                } else {
                    None
                },
                clean.to_string(),
            ),
        };
        if name.is_empty() {
            return;
        }
        let pos = ty_node.start_position();
        self.calls.push(RawCall {
            callee_name: name,
            qualifier: qual,
            raw_target: if is_global {
                format!("::{clean}")
            } else {
                clean.to_string()
            },
            line: pos.row + 1,
            col: pos.column + 1,
            byte: node.start_byte(),
            is_method_call: false,
            is_constructor_call: true,
        });
    }

    #[allow(clippy::too_many_arguments)]
    fn push_def(
        &mut self,
        span_node: Node<'a>,
        body_node: Node<'a>,
        name: &str,
        kind: SymbolKind,
        container: Option<String>,
        is_exported: bool,
        is_main: bool,
    ) {
        let qualified_name = if self.scopes.is_empty() {
            name.to_string()
        } else {
            let start = self.scopes.len().saturating_sub(MAX_QUALIFIED_SCOPES);
            format!("{}::{}", self.scopes[start..].join("::"), name)
        };

        let sig_source = match body_node.child_by_field_name("body") {
            Some(body) if body.start_byte() >= span_node.start_byte() => self
                .source
                .get(span_node.start_byte()..body.start_byte())
                .unwrap_or(""),
            _ => node_text(span_node, self.source),
        };

        let start = span_node.start_position();
        let end = body_node.end_position();
        self.defs.push(RawDef {
            name: name.to_string(),
            qualified_name,
            container,
            module_scope: self.ns_scopes.join("::"),
            lexical_parent_range: self.fn_ranges.last().copied(),
            kind,
            line: start.row + 1,
            end_line: end.row + 1,
            col: start.column + 1,
            signature: format_signature(sig_source, true),
            is_exported,
            is_export_only: false,
            inner_self_name: None,
            in_anon_wrapper: false,
            is_main,
            start_byte: span_node.start_byte(),
            end_byte: body_node.end_byte(),
        });
    }
}

fn unwrap_c_declarator_name(mut node: Node<'_>) -> Option<(Node<'_>, bool)> {
    let mut saw_fn_decl = false;
    for _ in 0..24 {
        match node.kind() {
            "identifier"
            | "field_identifier"
            | "qualified_identifier"
            | "destructor_name"
            | "operator_name" => return Some((node, saw_fn_decl)),
            "function_declarator" => {
                saw_fn_decl = true;
                node = node.child_by_field_name("declarator").or_else(|| {
                    let mut c = node.walk();
                    let found = node.named_children(&mut c).find(|ch| {
                        ch.kind() != "parameter_list"
                            && ch.kind() != "type_qualifier"
                            && ch.kind() != "attribute_declaration"
                    });
                    found
                })?;
            }
            "pointer_declarator"
            | "reference_declarator"
            | "attributed_declarator"
            | "init_declarator" => {
                node = node.child_by_field_name("declarator").or_else(|| {
                    let mut c = node.walk();
                    let found = node.named_children(&mut c).find(|ch| {
                        ch.kind() != "parameter_list"
                            && ch.kind() != "type_qualifier"
                            && ch.kind() != "attribute_declaration"
                    });
                    found
                })?;
            }
            "parenthesized_declarator" => {
                node = node.named_child(0)?;
            }
            _ => return None,
        }
    }
    None
}

fn unwrap_c_callee(mut node: Node<'_>) -> Node<'_> {
    for _ in 0..16 {
        match node.kind() {
            "parenthesized_expression" => {
                if let Some(inner) = node.named_child(0) {
                    node = inner;
                    continue;
                }
            }
            "template_function" => {
                if let Some(inner) = node
                    .child_by_field_name("name")
                    .or_else(|| node.named_child(0))
                {
                    node = inner;
                    continue;
                }
            }
            _ => {}
        }
        break;
    }
    node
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
            "template_type" | "template_function" => {
                curr = n.child_by_field_name("name").or_else(|| n.named_child(0));
            }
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
    match node.kind() {
        "template_type" | "template_function" => node
            .child_by_field_name("name")
            .or_else(|| node.named_child(0))
            .map(|n| node_text(n, source).trim().to_string())
            .unwrap_or_default(),
        _ => node_text(node, source).trim().to_string(),
    }
}

fn extract_cpp_bases(
    clause: Node<'_>,
    source: &str,
    cls_name: &str,
    class_bases: &mut HashMap<String, Vec<String>>,
) {
    let mut cursor = clause.walk();
    for child in clause.named_children(&mut cursor) {
        if matches!(
            child.kind(),
            "type_identifier" | "qualified_identifier" | "template_type"
        ) {
            let full = extract_ccpp_qualified_text(child, source);
            let base = full.rsplit("::").next().unwrap_or(&full).trim().to_string();
            if !base.is_empty() && base != cls_name {
                class_bases
                    .entry(cls_name.to_string())
                    .or_default()
                    .push(base);
            }
        }
    }
}

fn has_c_static_storage(func_node: Node<'_>, source: &str) -> bool {
    let mut cursor = func_node.walk();
    for child in func_node.named_children(&mut cursor) {
        if child.kind() == "storage_class_specifier" && node_text(child, source).trim() == "static"
        {
            return true;
        }
    }
    false
}

fn is_ccpp_header_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    lower.ends_with(".h")
        || lower.ends_with(".hh")
        || lower.ends_with(".hpp")
        || lower.ends_with(".hxx")
}

fn strip_c_quotes(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.len() >= 2 && trimmed.starts_with('"') && trimmed.ends_with('"') {
        return trimmed[1..trimmed.len() - 1].to_string();
    }
    trimmed.to_string()
}
