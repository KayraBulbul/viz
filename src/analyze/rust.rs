use crate::analyze::{
    format_signature, line_count, node_text, ExtractedFile, ImportKind, LanguageExtractor, RawCall,
    RawDeclaredMod, RawDef, RawImport,
};
use crate::schema::{Language, SymbolKind};
use std::collections::{HashMap, HashSet};
use tree_sitter::{Node, Tree};

pub struct RustExtractor;

/// Enclosing scopes kept in a qualified name, so deep nesting does not make output quadratic.
const MAX_QUALIFIED_SCOPES: usize = 12;

/// Call targets longer than this are labeled by the callee name (see `format_external_label`), so long method chains
/// do not copy their whole receiver into every call.
const MAX_TARGET_LEN: usize = 256;

const RUST_KEYWORDS: &[&str] = &[
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern",
    "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub",
    "ref", "return", "self", "Self", "static", "struct", "super", "trait", "true", "type",
    "unsafe", "use", "where", "while",
];

impl LanguageExtractor for RustExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_rust::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        let mut ctx = ExtractCtx {
            source,
            ..Default::default()
        };
        ctx.walk(tree.root_node());
        ExtractedFile {
            path: path.to_string(),
            language: Language::Rust,
            defs: ctx.defs,
            imports: ctx.imports,
            calls: ctx.calls,
            class_bases: HashMap::new(),
            defined_types: ctx.defined_types,
            declared_mods: ctx.declared_mods,
            package_name: None,
            allow_module_entry: true,
            line_count: line_count(source),
        }
    }
}

enum Walk<'a> {
    Enter(Node<'a>),
    Leave(Scope),
}

/// What a scope pushed besides its name onto `scopes`, so `Leave` knows what to pop.
#[derive(Clone, Copy)]
enum Scope {
    Mod,
    Container,
    Function,
}

#[derive(Default)]
struct ExtractCtx<'a> {
    source: &'a str,
    defs: Vec<RawDef>,
    imports: Vec<RawImport>,
    calls: Vec<RawCall>,
    defined_types: HashMap<String, HashSet<String>>,
    declared_mods: Vec<RawDeclaredMod>,
    /// Names of every enclosing mod, impl, trait and fn.
    scopes: Vec<String>,
    /// Full `a::b` path of every enclosing inline mod.
    mod_scopes: Vec<String>,
    /// Enclosing impl/trait names.
    containers: Vec<String>,
    fn_ranges: Vec<(usize, usize)>,
    /// Furthest end byte of the well-formed `const`/`static` items seen so far; anything
    /// starting before it is inside an initializer.
    init_end: usize,
}

impl<'a> ExtractCtx<'a> {
    fn walk(&mut self, root: Node<'a>) {
        let mut stack = vec![Walk::Enter(root)];
        while let Some(event) = stack.pop() {
            match event {
                Walk::Leave(scope) => {
                    self.scopes.pop();
                    match scope {
                        Scope::Mod => {
                            self.mod_scopes.pop();
                        }
                        Scope::Container => {
                            self.containers.pop();
                        }
                        Scope::Function => {
                            self.fn_ranges.pop();
                        }
                    }
                }
                Walk::Enter(node) => self.visit(node, &mut stack),
            }
        }
    }

    fn module_scope(&self) -> &str {
        self.mod_scopes.last().map_or("", String::as_str)
    }

    fn enter_scope(&mut self, name: &str, node: Node<'a>, scope: Scope, stack: &mut Vec<Walk<'a>>) {
        self.scopes.push(name.to_string());
        match scope {
            Scope::Mod => {
                let path = match self.mod_scopes.last() {
                    Some(parent) => format!("{parent}::{name}"),
                    None => name.to_string(),
                };
                self.mod_scopes.push(path);
            }
            Scope::Container => self.containers.push(name.to_string()),
            Scope::Function => self.fn_ranges.push((node.start_byte(), node.end_byte())),
        }
        stack.push(Walk::Leave(scope));
    }

    fn visit(&mut self, node: Node<'a>, stack: &mut Vec<Walk<'a>>) {
        let source = self.source;
        match node.kind() {
            "mod_item" => {
                let is_inline = node.child_by_field_name("body").is_some();
                if let Some(name) = name_of(node, source) {
                    let (path_attrs, has_unconditional_path_attr, is_cfg_gated) =
                        extract_mod_attributes(node, source);
                    self.declared_mods.push(RawDeclaredMod {
                        name: name.to_string(),
                        module_scope: self.module_scope().to_string(),
                        is_inline,
                        path_attrs,
                        has_unconditional_path_attr,
                        is_cfg_gated,
                    });
                    if is_inline {
                        self.enter_scope(name, node, Scope::Mod, stack);
                    }
                }
                if !is_inline {
                    return;
                }
            }
            "struct_item" | "enum_item" | "type_item" | "trait_item" => {
                if let Some(name) = name_of(node, source) {
                    if self.fn_ranges.is_empty() {
                        self.defined_types
                            .entry(self.module_scope().to_string())
                            .or_default()
                            .insert(name.to_string());
                    }
                    if node.kind() == "trait_item" {
                        self.enter_scope(name, node, Scope::Container, stack);
                    }
                }
            }
            "impl_item" => {
                if let Some(ty) = extract_impl_type(node, source) {
                    self.enter_scope(&ty, node, Scope::Container, stack);
                }
            }
            "function_item" => {
                if let Some(name) = self.record_function(node, false) {
                    self.enter_scope(name, node, Scope::Function, stack);
                }
            }
            "function_signature_item" => {
                if !self.containers.is_empty() {
                    self.record_function(node, true);
                }
                return;
            }
            "use_declaration" => {
                if let Some(arg) = node.child_by_field_name("argument") {
                    self.collect_use_tree(arg, has_pub_visibility(node, source));
                }
                return;
            }
            "const_item" | "static_item" if !node.has_error() => {
                self.init_end = self.init_end.max(node.end_byte())
            }
            "call_expression" => self.record_call(node),
            "macro_invocation" => return self.record_macro(node),
            _ => {}
        }
        let start = stack.len();
        let mut cursor = node.walk();
        stack.extend(node.children(&mut cursor).map(Walk::Enter));
        stack[start..].reverse();
    }

    fn record_function(&mut self, node: Node<'_>, signature_only: bool) -> Option<&'a str> {
        let name = name_of(node, self.source)?;
        let container = self.containers.last();
        // Direct child of an impl/trait is a method even if the impl lives inside a function.
        let is_direct_method = container.is_some_and(|c| self.scopes.last() == Some(c));
        let qualified_name = if self.scopes.is_empty() {
            name.to_string()
        } else {
            let start = self.scopes.len().saturating_sub(MAX_QUALIFIED_SCOPES);
            format!("{}::{name}", self.scopes[start..].join("::"))
        };
        let body_start = node
            .child_by_field_name("body")
            .map_or(node.end_byte(), |body| body.start_byte());
        let signature = self.source.get(node.start_byte()..body_start);
        let (start, end) = (node.start_position(), node.end_position());
        let module_scope = self.module_scope().to_string();

        self.defs.push(RawDef {
            name: name.to_string(),
            qualified_name,
            container: container.cloned(),
            module_scope,
            lexical_parent_range: self.fn_ranges.last().copied(),
            kind: if is_direct_method {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            },
            line: start.row + 1,
            end_line: end.row + 1,
            col: start.column + 1,
            signature: format_signature(signature.unwrap_or(""), true),
            is_exported: signature_only || has_pub_visibility(node, self.source),
            is_export_only: false,
            inner_self_name: None,
            in_anon_wrapper: false,
            is_main: name == "main" && self.scopes.is_empty(),
            start_byte: node.start_byte(),
            end_byte: node.end_byte(),
        });
        Some(name)
    }

    fn collect_use_tree(&mut self, root: Node<'a>, is_reexport: bool) {
        let source = self.source;
        let module_scope = self.module_scope().to_string();
        let mut stack = vec![(root, String::new())];
        while let Some((node, prefix)) = stack.pop() {
            let (local_name, imported_name, source_hint, kind, is_aliased) = match node.kind() {
                "identifier" | "crate" | "self" | "super" => {
                    let name = text(node, source);
                    if name == "self" {
                        let last = prefix.rsplit("::").next().unwrap_or_default().to_string();
                        (last, None, prefix, ImportKind::Module, false)
                    } else {
                        let hint = join_path(&prefix, name);
                        let name = name.to_string();
                        (name.clone(), Some(name), hint, ImportKind::Symbol, false)
                    }
                }
                "scoped_identifier" => {
                    let Some(name) = node.child_by_field_name("name") else {
                        continue;
                    };
                    let name = text(name, source).to_string();
                    let hint = join_path(&prefix, text(node, source));
                    (name.clone(), Some(name), hint, ImportKind::Symbol, false)
                }
                "use_as_clause" => {
                    let (Some(path), Some(alias)) = (
                        node.child_by_field_name("path"),
                        node.child_by_field_name("alias"),
                    ) else {
                        continue;
                    };
                    let hint = join_path(&prefix, text(path, source));
                    let orig = hint.rsplit("::").next().unwrap_or_default().to_string();
                    (
                        text(alias, source).to_string(),
                        Some(orig),
                        hint,
                        ImportKind::Symbol,
                        true,
                    )
                }
                "use_wildcard" => {
                    let hint = match node.named_child(0) {
                        Some(path) => join_path(&prefix, text(path, source)),
                        None => prefix,
                    };
                    if hint.is_empty() {
                        continue;
                    }
                    ("*".to_string(), None, hint, ImportKind::Glob, false)
                }
                "scoped_use_list" => {
                    if let Some(list) = node.child_by_field_name("list") {
                        let prefix = match node.child_by_field_name("path") {
                            Some(path) => join_path(&prefix, text(path, source)),
                            None => prefix,
                        };
                        stack.push((list, prefix));
                    }
                    continue;
                }
                "use_list" => {
                    let start = stack.len();
                    let mut cursor = node.walk();
                    stack.extend(
                        node.named_children(&mut cursor)
                            .map(|child| (child, prefix.clone())),
                    );
                    stack[start..].reverse();
                    continue;
                }
                _ => continue,
            };
            if local_name.is_empty() {
                continue;
            }
            self.imports.push(RawImport {
                local_name,
                imported_name,
                source_hint,
                kind,
                relative_dots: 0,
                module_scope: module_scope.clone(),
                is_reexport,
                is_aliased,
            });
        }
    }

    /// Whether a call here has no enclosing function and would need the caller's module or
    /// impl scope to resolve. Those stay dropped: the `<module>` caller only knows the file root.
    fn is_unattributed(&self) -> bool {
        self.fn_ranges.is_empty() && !(self.mod_scopes.is_empty() && self.containers.is_empty())
    }

    /// Whether `node` is outside any function and any `static`/`const` initializer, so it
    /// is no call (e.g. calls the parser spilled out of a function body after a syntax error).
    fn outside_initializer(&self, node: Node<'_>) -> bool {
        self.fn_ranges.is_empty() && node.start_byte() >= self.init_end
    }

    fn record_call(&mut self, node: Node<'a>) {
        let source = self.source;
        if self.is_unattributed() || self.outside_initializer(node) {
            return;
        }
        let Some(function) = node.child_by_field_name("function") else {
            return;
        };
        let target = match function.kind() {
            "generic_function" => function.child_by_field_name("function").unwrap_or(function),
            _ => function,
        };
        let (qualifier, name_node, is_method_call) = match target.kind() {
            "identifier" => (None, target, false),
            "scoped_identifier" => {
                let Some(name) = target.child_by_field_name("name") else {
                    return;
                };
                let path = target
                    .child_by_field_name("path")
                    .and_then(|p| normalize_rust_path(p, source));
                (path, name, false)
            }
            "field_expression" => {
                let Some(field) = target.child_by_field_name("field") else {
                    return;
                };
                let receiver = target
                    .child_by_field_name("value")
                    .and_then(|v| extract_receiver_name(v, source));
                (receiver, field, true)
            }
            _ => return,
        };
        let callee_name = text(name_node, source);
        if callee_name.is_empty() {
            return;
        }
        let raw_target = text(target, source);
        let raw_target = if raw_target.len() > MAX_TARGET_LEN {
            callee_name
        } else {
            raw_target
        };
        self.calls.push(new_call(
            name_node,
            node.start_byte(),
            callee_name.to_string(),
            raw_target.to_string(),
            qualifier,
            is_method_call,
        ));
    }

    fn record_macro(&mut self, node: Node<'a>) {
        if self.is_unattributed() {
            return;
        }
        // Outside any function only `static`/`const` initializers have calls; an item-level
        // `criterion_main!(..)` or a `#[doc = include_str!(..)]` is not one.
        let is_item = self.outside_initializer(node);
        if let Some(macro_node) = node.child_by_field_name("macro").filter(|_| !is_item) {
            let full = text(macro_node, self.source);
            if !full.is_empty() {
                let (qualifier, base_name) = full
                    .rsplit_once("::")
                    .map_or((None, full), |(q, n)| (Some(q.to_string()), n));
                self.calls.push(new_call(
                    macro_node,
                    node.start_byte(),
                    format!("{base_name}!"),
                    format!("{full}!"),
                    qualifier,
                    false,
                ));
            }
        }

        let mut cursor = node.walk();
        for child in node.children(&mut cursor) {
            if child.kind() == "token_tree" {
                self.scan_macro_token_tree(child, is_item);
            }
        }
    }

    /// Finds calls inside a macro's unparsed token tree: `f(..)`, `a::f(..)`, `x.f(..)`,
    /// `f::<T>(..)` and nested `m!(..)`. Inside an item-level macro (`thread_local! { .. }`) only
    /// `static`/`const` initializers count: the rest is declarations and attributes.
    fn scan_macro_token_tree(&mut self, root: Node<'a>, item_level: bool) {
        let source = self.source;
        let mut cursor = root.walk();
        let mut children = Vec::new();
        let mut stack = vec![(root, !item_level)];
        while let Some((tree_node, outer_init)) = stack.pop() {
            children.clear();
            children.extend(tree_node.children(&mut cursor));
            let (mut in_init, mut is_decl) = (outer_init, false);

            for (i, &curr) in children.iter().enumerate() {
                if curr.kind() == "token_tree" {
                    // The `[..]` of an item-level `#[cfg(..)]` attribute holds no calls.
                    let is_attr = item_level && i > 0 && node_text(children[i - 1], source) == "#";
                    if !is_attr {
                        stack.push((curr, in_init));
                    }
                    continue;
                }
                let token = |j: Option<usize>| {
                    j.and_then(|j| children.get(j))
                        .map_or("", |n| node_text(*n, source))
                };
                match token(Some(i)) {
                    // Not a declaration: `const fn`, `const { .. }`, a const generic or a `'static` lifetime.
                    "static" | "const"
                        if !matches!(token(Some(i + 1)), "fn" | "unsafe" | "async" | "extern")
                            && !token(Some(i + 1)).starts_with('{')
                            && !matches!(token(i.checked_sub(1)), "<" | "," | "'" | "*") =>
                    {
                        is_decl = true
                    }
                    "=" if is_decl => in_init = true,
                    ";" => (in_init, is_decl) = (outer_init, false),
                    _ => {}
                }
                if !in_init || curr.kind() != "identifier" {
                    continue;
                }
                let is_macro = children
                    .get(i + 1)
                    .is_some_and(|n| node_text(*n, source) == "!")
                    && children
                        .get(i + 2)
                        .is_some_and(|n| n.kind() == "token_tree");
                if !is_macro && !followed_by_call_parens(&children, i, source) {
                    continue;
                }
                let name = text(curr, source);
                if name.is_empty() || RUST_KEYWORDS.contains(&name) {
                    continue;
                }

                let is_method_call =
                    !is_macro && i >= 1 && node_text(children[i - 1], source) == ".";
                let (qualifier, raw_target) = if is_method_call {
                    let receiver = i.checked_sub(2).map(|j| children[j]).and_then(|prev| {
                        let prev_text = text(prev, source);
                        (prev.kind() == "identifier" || prev_text == "self")
                            .then(|| prev_text.to_string())
                    });
                    let target = format!("{}.{name}", receiver.as_deref().unwrap_or(""));
                    (receiver, target)
                } else {
                    let qualifier = preceding_path(&children, i, source);
                    let target = qualifier
                        .as_deref()
                        .map_or(name.to_string(), |q| format!("{q}::{name}"));
                    (qualifier, target)
                };
                let (callee_name, raw_target) = if is_macro {
                    (format!("{name}!"), format!("{raw_target}!"))
                } else {
                    (name.to_string(), raw_target)
                };
                self.calls.push(new_call(
                    curr,
                    curr.start_byte(),
                    callee_name,
                    raw_target,
                    qualifier,
                    is_method_call,
                ));
            }
        }
    }
}

fn text<'s>(node: Node<'_>, source: &'s str) -> &'s str {
    node_text(node, source).trim()
}

fn name_of<'s>(node: Node<'_>, source: &'s str) -> Option<&'s str> {
    let name = text(node.child_by_field_name("name")?, source);
    (!name.is_empty()).then_some(name)
}

/// A call positioned at `name_node`, attributed to the expression starting at `byte`.
fn new_call(
    name_node: Node<'_>,
    byte: usize,
    callee_name: String,
    raw_target: String,
    qualifier: Option<String>,
    is_method_call: bool,
) -> RawCall {
    let pos = name_node.start_position();
    RawCall {
        callee_name,
        qualifier,
        raw_target,
        line: pos.row + 1,
        col: pos.column + 1,
        byte,
        is_method_call,
        is_constructor_call: false,
    }
}

/// True if the identifier at `ident_idx` is followed by `(..)`, optionally after a turbofish.
/// Punctuation is compared untrimmed: odd Unicode whitespace becomes part of an ERROR node.
fn followed_by_call_parens(children: &[Node<'_>], ident_idx: usize, source: &str) -> bool {
    let token = |j: usize| children.get(j).map_or("", |n| node_text(*n, source));
    let is_paren_group = |j: usize| {
        children
            .get(j)
            .is_some_and(|n| n.kind() == "token_tree" && text(*n, source).starts_with('('))
    };
    if is_paren_group(ident_idx + 1) {
        return true;
    }
    if token(ident_idx + 1) != "::" || token(ident_idx + 2) != "<" {
        return false;
    }
    let mut depth = 0usize;
    for j in ident_idx + 2..children.len() {
        depth = match token(j) {
            "<" => depth + 1,
            ">" => depth.saturating_sub(1),
            ">>" => depth.saturating_sub(2),
            _ => continue,
        };
        if depth == 0 {
            return is_paren_group(j + 1);
        }
    }
    false
}

/// Joins the `a::b::` path segments written before the identifier at `ident_idx`.
fn preceding_path(children: &[Node<'_>], ident_idx: usize, source: &str) -> Option<String> {
    let mut segments: Vec<&str> = Vec::new();
    let mut cursor = ident_idx;
    while cursor >= 2 && node_text(children[cursor - 1], source) == "::" {
        let segment = children[cursor - 2];
        let segment_text = text(segment, source);
        let is_path_segment = matches!(
            segment.kind(),
            "identifier" | "self" | "super" | "crate" | "metavariable"
        ) || matches!(segment_text, "self" | "Self" | "super" | "crate");
        if !is_path_segment {
            break;
        }
        segments.push(segment_text);
        cursor -= 2;
    }
    segments.reverse();
    (!segments.is_empty()).then(|| segments.join("::"))
}

/// Iteratively normalizes a Rust path/type node without recursion (safe on arbitrarily deep paths).
fn normalize_rust_path(root: Node<'_>, source: &str) -> Option<String> {
    let mut segments: Vec<String> = Vec::new();
    let mut leading_colons = false;
    let mut curr = Some(root);

    while let Some(node) = curr {
        curr = match node.kind() {
            "identifier" | "self" | "super" | "crate" | "type_identifier" => {
                let name = text(node, source);
                if !name.is_empty() {
                    segments.push(name.to_string());
                }
                None
            }
            "generic_type" | "generic_type_with_turbofish" | "qualified_type" => {
                node.child_by_field_name("type")
            }
            "scoped_identifier" | "scoped_type_identifier" => {
                if let Some(name) = name_of(node, source) {
                    segments.push(name.to_string());
                }
                let path = node.child_by_field_name("path");
                if path.is_none() && text(node, source).starts_with("::") {
                    leading_colons = true;
                }
                path
            }
            "bracketed_type" => node.named_child(0),
            _ => {
                let cleaned = strip_rust_generics(text(node, source));
                if !cleaned.is_empty() {
                    segments.push(cleaned);
                }
                None
            }
        };
    }

    if segments.is_empty() {
        return None;
    }
    segments.reverse();
    let joined = segments.join("::");
    Some(if leading_colons {
        format!("::{joined}")
    } else {
        joined
    })
}

fn strip_rust_generics(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut depth = 0usize;
    for ch in raw.chars() {
        match ch {
            '<' => {
                if out.ends_with("::") {
                    out.truncate(out.len() - 2);
                }
                depth += 1;
            }
            '>' => depth = depth.saturating_sub(1),
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    out.trim().to_string()
}

fn extract_receiver_name(node: Node<'_>, source: &str) -> Option<String> {
    let name_node = match node.kind() {
        "self" | "identifier" => node,
        "field_expression" => node.child_by_field_name("field")?,
        _ => return None,
    };
    Some(text(name_node, source).to_string())
}

fn extract_impl_type(node: Node<'_>, source: &str) -> Option<String> {
    let normalized = normalize_rust_path(node.child_by_field_name("type")?, source)?;
    let simple = normalized.rsplit("::").next()?.trim();
    (!simple.is_empty()).then(|| simple.to_string())
}

fn has_pub_visibility(node: Node<'_>, source: &str) -> bool {
    let mut cursor = node.walk();
    let visibility = node
        .children(&mut cursor)
        .find(|child| child.kind() == "visibility_modifier");
    visibility.is_some_and(|v| node_text(v, source).starts_with("pub"))
}

fn join_path(prefix: &str, segment: &str) -> String {
    if prefix.is_empty() {
        segment.to_string()
    } else {
        format!("{prefix}::{segment}")
    }
}

/// Extracts all `#[path = "..."]` / `#[cfg_attr(..., path = "...")]` values and `#[cfg(...)]`
/// status attached to a `mod` item, preserving source order.
fn extract_mod_attributes(mod_node: Node<'_>, source: &str) -> (Vec<String>, bool, bool) {
    let mut path_attrs = Vec::new();
    let mut has_unconditional_path_attr = false;
    let mut is_cfg_gated = false;

    let mut prev = mod_node.prev_named_sibling();
    while let Some(sibling) = prev {
        prev = sibling.prev_named_sibling();
        match sibling.kind() {
            "line_comment" | "block_comment" => {}
            "attribute_item" => {
                let attr = node_text(sibling, source);
                let name = attr
                    .trim_start_matches("#[")
                    .trim_start_matches("#![")
                    .trim_start();
                let is_cfg_attr = is_attr_named(name, "cfg_attr");
                is_cfg_gated |= is_attr_named(name, "cfg");
                let found = parse_path_attr_values(attr);
                has_unconditional_path_attr |= !is_cfg_attr && !found.is_empty();
                // Attributes are visited bottom-up, so reverse once at the end.
                path_attrs.extend(found.into_iter().rev());
            }
            _ => break,
        }
    }
    path_attrs.reverse();
    (path_attrs, has_unconditional_path_attr, is_cfg_gated)
}

/// True if `attr` starts with the whole word `name` (so `cfg` does not match `cfg_attr`).
fn is_attr_named(attr: &str, name: &str) -> bool {
    attr.strip_prefix(name)
        .and_then(|rest| rest.bytes().next())
        .is_some_and(|b| !b.is_ascii_alphanumeric() && b != b'_')
}

fn skip_ws(s: &str) -> &str {
    s.trim_start_matches(|c: char| c.is_ascii_whitespace())
}

/// Finds every non-empty `path = "..."` / `path = r#"..."#` value in an attribute.
fn parse_path_attr_values(attr: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(offset) = attr[i..].find("path") {
        let at = i + offset;
        i = at + 1;
        let after_ident_byte = attr[..at]
            .bytes()
            .next_back()
            .is_some_and(|b| b.is_ascii_alphanumeric() || b == b'_');
        if after_ident_byte {
            continue;
        }
        let Some(rest) = skip_ws(&attr[at + 4..]).strip_prefix('=').map(skip_ws) else {
            continue;
        };
        // Raw strings: `r"win.rs"` or `r#"win.rs"#`.
        let (hashes, quoted) = match rest.strip_prefix('r') {
            Some(raw) => {
                let quoted = raw.trim_start_matches('#');
                (raw.len() - quoted.len(), quoted)
            }
            None => (0, rest),
        };
        let Some(body) = quoted.strip_prefix('"') else {
            continue;
        };
        let close = format!("\"{}", "#".repeat(hashes));
        let Some(len) = body.find(&close) else {
            continue;
        };
        if len > 0 {
            out.push(body[..len].to_string());
        }
        i = attr.len() - body.len() + len + close.len();
    }
    out
}
