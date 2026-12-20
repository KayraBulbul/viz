use crate::analyze::{
    format_signature, line_count, node_text, ExtractedFile, ImportKind, LanguageExtractor, RawCall,
    RawDeclaredMod, RawDef, RawImport,
};
use crate::schema::{Language, SymbolKind};
use std::collections::{HashMap, HashSet};
use tree_sitter::{Node, Tree};

pub struct RustExtractor;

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
            defs: Vec::new(),
            imports: Vec::new(),
            calls: Vec::new(),
            defined_types: HashMap::new(),
            declared_mods: Vec::new(),
            scopes: Vec::new(),
            mod_scopes: Vec::new(),
            container_stack: Vec::new(),
            fn_ranges: Vec::new(),
        };
        ctx.walk_iterative(tree.root_node());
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
            allow_module_entry: false,
            line_count: line_count(source),
        }
    }
}

enum WalkEvent<'a> {
    Enter(Node<'a>),
    PopScope,
    PopMod,
    PopContainer,
    PopFnRange,
}

struct ExtractCtx<'a> {
    source: &'a str,
    defs: Vec<RawDef>,
    imports: Vec<RawImport>,
    calls: Vec<RawCall>,
    defined_types: HashMap<String, HashSet<String>>,
    declared_mods: Vec<RawDeclaredMod>,
    scopes: Vec<String>,
    mod_scopes: Vec<String>,
    container_stack: Vec<String>,
    fn_ranges: Vec<(usize, usize)>,
}

impl<'a> ExtractCtx<'a> {
    fn walk_iterative(&mut self, root: Node<'a>) {
        let mut stack = vec![WalkEvent::Enter(root)];
        while let Some(event) = stack.pop() {
            match event {
                WalkEvent::PopScope => {
                    self.scopes.pop();
                }
                WalkEvent::PopMod => {
                    self.mod_scopes.pop();
                }
                WalkEvent::PopContainer => {
                    self.container_stack.pop();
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
            "mod_item" => {
                let name = node
                    .child_by_field_name("name")
                    .map(|n| node_text(n, self.source).trim().to_string())
                    .filter(|n| !n.is_empty());
                let is_inline = node.child_by_field_name("body").is_some();
                if let Some(name) = name {
                    let (path_attrs, has_unconditional_path_attr, is_cfg_gated) =
                        extract_mod_attributes(node, self.source);
                    self.declared_mods.push(RawDeclaredMod {
                        name: name.clone(),
                        module_scope: self.mod_scopes.join("::"),
                        is_inline,
                        path_attrs,
                        has_unconditional_path_attr,
                        is_cfg_gated,
                    });
                    if is_inline {
                        self.scopes.push(name.clone());
                        self.mod_scopes.push(name);
                        stack.push(WalkEvent::PopMod);
                        stack.push(WalkEvent::PopScope);
                    }
                }
                if is_inline {
                    self.push_children(node, stack);
                }
            }
            "struct_item" | "enum_item" | "type_item" => {
                if self.fn_ranges.is_empty() {
                    if let Some(name_node) = node.child_by_field_name("name") {
                        let name = node_text(name_node, self.source).trim();
                        if !name.is_empty() {
                            self.defined_types
                                .entry(self.mod_scopes.join("::"))
                                .or_default()
                                .insert(name.to_string());
                        }
                    }
                }
                self.push_children(node, stack);
            }
            "impl_item" => {
                if let Some(ty) = extract_impl_type(node, self.source) {
                    self.scopes.push(ty.clone());
                    self.container_stack.push(ty);
                    stack.push(WalkEvent::PopContainer);
                    stack.push(WalkEvent::PopScope);
                }
                self.push_children(node, stack);
            }
            "trait_item" => {
                if let Some(name) = node
                    .child_by_field_name("name")
                    .map(|n| node_text(n, self.source).trim().to_string())
                    .filter(|n| !n.is_empty())
                {
                    if self.fn_ranges.is_empty() {
                        self.defined_types
                            .entry(self.mod_scopes.join("::"))
                            .or_default()
                            .insert(name.clone());
                    }
                    self.scopes.push(name.clone());
                    self.container_stack.push(name);
                    stack.push(WalkEvent::PopContainer);
                    stack.push(WalkEvent::PopScope);
                }
                self.push_children(node, stack);
            }
            "function_item" => {
                let fn_name = self.record_function(node, false);
                if let Some(name) = fn_name {
                    self.scopes.push(name);
                    self.fn_ranges.push((node.start_byte(), node.end_byte()));
                    stack.push(WalkEvent::PopFnRange);
                    stack.push(WalkEvent::PopScope);
                }
                self.push_children(node, stack);
            }
            "function_signature_item" => {
                if !self.container_stack.is_empty() {
                    self.record_function(node, true);
                }
            }
            "use_declaration" => {
                let is_pub = has_pub_visibility(node, self.source);
                if let Some(arg) = node.child_by_field_name("argument") {
                    self.collect_use_tree(arg, "", is_pub);
                }
            }
            "call_expression" => {
                self.record_call(node);
                self.push_children(node, stack);
            }
            "macro_invocation" => {
                self.record_macro(node);
            }
            _ => self.push_children(node, stack),
        }
    }

    fn record_function(&mut self, node: Node<'_>, is_signature_only: bool) -> Option<String> {
        let name_node = node.child_by_field_name("name")?;
        let name = node_text(name_node, self.source).trim().to_string();
        if name.is_empty() {
            return None;
        }

        let current_container = self.container_stack.last().cloned();
        // Direct child of an impl/trait is a method even if the impl lives inside a function.
        let is_direct_method =
            current_container.is_some() && self.scopes.last() == current_container.as_ref();
        let kind = if is_direct_method {
            SymbolKind::Method
        } else {
            SymbolKind::Function
        };

        let qualified_name = if self.scopes.is_empty() {
            name.clone()
        } else {
            format!("{}::{}", self.scopes.join("::"), name)
        };

        let is_exported = has_pub_visibility(node, self.source) || is_signature_only;
        let is_main = !is_direct_method && name == "main" && self.scopes.is_empty();

        let sig_source = match node.child_by_field_name("body") {
            Some(body) if body.start_byte() >= node.start_byte() => self
                .source
                .get(node.start_byte()..body.start_byte())
                .unwrap_or(""),
            _ => node_text(node, self.source),
        };

        let start = node.start_position();
        let end = node.end_position();
        self.defs.push(RawDef {
            name: name.clone(),
            qualified_name,
            container: current_container,
            module_scope: self.mod_scopes.join("::"),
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
            start_byte: node.start_byte(),
            end_byte: node.end_byte(),
        });
        Some(name)
    }

    fn collect_use_tree(&mut self, root: Node<'a>, initial_prefix: &str, is_reexport: bool) {
        let scope = self.mod_scopes.join("::");
        let mut stack: Vec<(Node<'a>, String)> = vec![(root, initial_prefix.to_string())];
        while let Some((node, prefix)) = stack.pop() {
            match node.kind() {
                "identifier" | "crate" | "self" | "super" => {
                    let text = node_text(node, self.source).trim();
                    if text == "self" {
                        if let Some(last) = prefix.rsplit("::").next() {
                            if !last.is_empty() {
                                self.imports.push(RawImport {
                                    local_name: last.to_string(),
                                    imported_name: None,
                                    source_hint: prefix,
                                    kind: ImportKind::Module,
                                    relative_dots: 0,
                                    module_scope: scope.clone(),
                                    is_reexport,
                                    is_aliased: false,
                                });
                            }
                        }
                    } else if !text.is_empty() {
                        let full = join_rust_path(&prefix, text);
                        self.imports.push(RawImport {
                            local_name: text.to_string(),
                            imported_name: Some(text.to_string()),
                            source_hint: full,
                            kind: ImportKind::Symbol,
                            relative_dots: 0,
                            module_scope: scope.clone(),
                            is_reexport,
                            is_aliased: false,
                        });
                    }
                }
                "scoped_identifier" => {
                    let full_text = node_text(node, self.source).trim();
                    let full = join_rust_path(&prefix, full_text);
                    if let Some(name_node) = node.child_by_field_name("name") {
                        let name = node_text(name_node, self.source).trim();
                        if !name.is_empty() {
                            self.imports.push(RawImport {
                                local_name: name.to_string(),
                                imported_name: Some(name.to_string()),
                                source_hint: full,
                                kind: ImportKind::Symbol,
                                relative_dots: 0,
                                module_scope: scope.clone(),
                                is_reexport,
                                is_aliased: false,
                            });
                        }
                    }
                }
                "use_as_clause" => {
                    let path_node = node.child_by_field_name("path");
                    let alias_node = node.child_by_field_name("alias");
                    if let (Some(p), Some(a)) = (path_node, alias_node) {
                        let p_text = node_text(p, self.source).trim();
                        let alias = node_text(a, self.source).trim();
                        let full = join_rust_path(&prefix, p_text);
                        let orig = full.rsplit("::").next().unwrap_or(p_text).to_string();
                        if !alias.is_empty() {
                            self.imports.push(RawImport {
                                local_name: alias.to_string(),
                                imported_name: Some(orig),
                                source_hint: full,
                                kind: ImportKind::Symbol,
                                relative_dots: 0,
                                module_scope: scope.clone(),
                                is_reexport,
                                is_aliased: true,
                            });
                        }
                    }
                }
                "use_wildcard" => {
                    let wild_prefix = node
                        .named_child(0)
                        .map(|n| join_rust_path(&prefix, node_text(n, self.source).trim()))
                        .unwrap_or(prefix);
                    if !wild_prefix.is_empty() {
                        self.imports.push(RawImport {
                            local_name: "*".to_string(),
                            imported_name: None,
                            source_hint: wild_prefix,
                            kind: ImportKind::Glob,
                            relative_dots: 0,
                            module_scope: scope.clone(),
                            is_reexport,
                            is_aliased: false,
                        });
                    }
                }
                "scoped_use_list" => {
                    let next_prefix = match node.child_by_field_name("path") {
                        Some(p) => join_rust_path(&prefix, node_text(p, self.source).trim()),
                        None => prefix,
                    };
                    if let Some(list) = node.child_by_field_name("list") {
                        let mut cursor = list.walk();
                        let children: Vec<Node<'a>> = list.named_children(&mut cursor).collect();
                        for child in children.into_iter().rev() {
                            stack.push((child, next_prefix.clone()));
                        }
                    }
                }
                "use_list" => {
                    let mut cursor = node.walk();
                    let children: Vec<Node<'a>> = node.named_children(&mut cursor).collect();
                    for child in children.into_iter().rev() {
                        stack.push((child, prefix.clone()));
                    }
                }
                _ => {}
            }
        }
    }

    fn record_call(&mut self, node: Node<'_>) {
        let Some(func_node) = node.child_by_field_name("function") else {
            return;
        };
        let target = unwrap_generic(func_node);
        let raw_target = node_text(target, self.source).trim().to_string();
        if raw_target.is_empty() {
            return;
        }

        let (qualifier, callee_name, is_method_call, pos) = match target.kind() {
            "identifier" => (None, raw_target.clone(), false, target.start_position()),
            "scoped_identifier" => {
                let Some(name_node) = target.child_by_field_name("name") else {
                    return;
                };
                let name = node_text(name_node, self.source).trim().to_string();
                let path = target
                    .child_by_field_name("path")
                    .and_then(|p| normalize_rust_path(p, self.source));
                (path, name, false, name_node.start_position())
            }
            "field_expression" => {
                let Some(field_node) = target.child_by_field_name("field") else {
                    return;
                };
                let name = node_text(field_node, self.source).trim().to_string();
                let recv = target
                    .child_by_field_name("value")
                    .and_then(|v| extract_receiver_name(v, self.source));
                (recv, name, true, field_node.start_position())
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

    fn record_macro(&mut self, node: Node<'a>) {
        if let Some(macro_node) = node.child_by_field_name("macro") {
            let full = node_text(macro_node, self.source).trim();
            if !full.is_empty() {
                let (qualifier, base_name) = match full.rsplit_once("::") {
                    Some((q, n)) => (Some(q.to_string()), n),
                    None => (None, full),
                };
                let pos = macro_node.start_position();
                self.calls.push(RawCall {
                    callee_name: format!("{base_name}!"),
                    qualifier,
                    raw_target: format!("{full}!"),
                    line: pos.row + 1,
                    col: pos.column + 1,
                    byte: node.start_byte(),
                    is_method_call: false,
                    is_constructor_call: false,
                });
            }
        }

        let mut cursor = node.walk();
        for child in node.children(&mut cursor) {
            if child.kind() == "token_tree" {
                self.scan_macro_token_tree(child);
            }
        }
    }

    fn scan_macro_token_tree(&mut self, root_tree: Node<'a>) {
        let mut stack = vec![root_tree];
        while let Some(tree_node) = stack.pop() {
            let mut cursor = tree_node.walk();
            let children: Vec<Node<'a>> = tree_node.children(&mut cursor).collect();

            for i in 0..children.len() {
                let curr = children[i];
                if curr.kind() == "token_tree" {
                    stack.push(curr);
                    continue;
                }

                // Nested macro invocations like `foo!(...)`.
                if curr.kind() == "identifier"
                    && i + 2 < children.len()
                    && node_text(children[i + 1], self.source) == "!"
                    && children[i + 2].kind() == "token_tree"
                {
                    let name = node_text(curr, self.source).trim();
                    if !name.is_empty() && !RUST_KEYWORDS.contains(&name) {
                        let (qualifier, full_path) =
                            collect_preceding_rust_path(&children, i, self.source);
                        let raw_target = match full_path {
                            Some(p) => format!("{p}!"),
                            None => format!("{name}!"),
                        };
                        let pos = curr.start_position();
                        self.calls.push(RawCall {
                            callee_name: format!("{name}!"),
                            qualifier,
                            raw_target,
                            line: pos.row + 1,
                            col: pos.column + 1,
                            byte: curr.start_byte(),
                            is_method_call: false,
                            is_constructor_call: false,
                        });
                    }
                    continue;
                }

                if curr.kind() != "identifier" {
                    continue;
                }

                // Check for direct `ident(...)` or turbofish `ident::<T>(...)`.
                let Some(arg_idx) = find_call_parens_after(&children, i, self.source) else {
                    continue;
                };
                let _ = arg_idx;

                let name = node_text(curr, self.source).trim();
                if name.is_empty() || RUST_KEYWORDS.contains(&name) {
                    continue;
                }

                if i >= 1 && node_text(children[i - 1], self.source) == "." {
                    let recv = if i >= 2 {
                        let prev = children[i - 2];
                        let prev_txt = node_text(prev, self.source).trim();
                        if prev.kind() == "identifier" || prev_txt == "self" {
                            Some(prev_txt.to_string())
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    let raw_target = match &recv {
                        Some(r) => format!("{r}.{name}"),
                        None => format!(".{name}"),
                    };
                    let pos = curr.start_position();
                    self.calls.push(RawCall {
                        callee_name: name.to_string(),
                        qualifier: recv,
                        raw_target,
                        line: pos.row + 1,
                        col: pos.column + 1,
                        byte: curr.start_byte(),
                        is_method_call: true,
                        is_constructor_call: false,
                    });
                } else {
                    let (qualifier, full_path) =
                        collect_preceding_rust_path(&children, i, self.source);
                    let raw_target = full_path.unwrap_or_else(|| name.to_string());
                    let pos = curr.start_position();
                    self.calls.push(RawCall {
                        callee_name: name.to_string(),
                        qualifier,
                        raw_target,
                        line: pos.row + 1,
                        col: pos.column + 1,
                        byte: curr.start_byte(),
                        is_method_call: false,
                        is_constructor_call: false,
                    });
                }
            }
        }
    }
}

fn find_call_parens_after(children: &[Node<'_>], ident_idx: usize, source: &str) -> Option<usize> {
    let next = children.get(ident_idx + 1)?;
    if next.kind() == "token_tree" && node_text(*next, source).starts_with('(') {
        return Some(ident_idx + 1);
    }
    // Handle turbofish `conv::<i32>()` inside macro token trees.
    if node_text(*next, source) == "::"
        && children
            .get(ident_idx + 2)
            .is_some_and(|n| node_text(*n, source) == "<")
    {
        let mut depth = 0usize;
        let mut j = ident_idx + 2;
        while j < children.len() {
            let txt = node_text(children[j], source);
            if txt == "<" {
                depth += 1;
            } else if txt == ">" {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    if let Some(after) = children.get(j + 1) {
                        if after.kind() == "token_tree"
                            && node_text(*after, source).starts_with('(')
                        {
                            return Some(j + 1);
                        }
                    }
                    return None;
                }
            } else if txt == ">>" {
                depth = depth.saturating_sub(2);
                if depth == 0 {
                    if let Some(after) = children.get(j + 1) {
                        if after.kind() == "token_tree"
                            && node_text(*after, source).starts_with('(')
                        {
                            return Some(j + 1);
                        }
                    }
                    return None;
                }
            }
            j += 1;
        }
    }
    None
}

fn collect_preceding_rust_path(
    children: &[Node<'_>],
    ident_idx: usize,
    source: &str,
) -> (Option<String>, Option<String>) {
    let mut segments: Vec<&str> = Vec::new();
    let mut cursor = ident_idx;
    while cursor >= 2 && node_text(children[cursor - 1], source) == "::" {
        let seg_node = children[cursor - 2];
        let seg_text = node_text(seg_node, source).trim();
        if matches!(
            seg_node.kind(),
            "identifier" | "self" | "super" | "crate" | "metavariable"
        ) || matches!(seg_text, "self" | "Self" | "super" | "crate")
        {
            segments.push(seg_text);
            cursor -= 2;
        } else {
            break;
        }
    }
    if segments.is_empty() {
        return (None, None);
    }
    segments.reverse();
    let qual = segments.join("::");
    let name = node_text(children[ident_idx], source).trim();
    let full = format!("{qual}::{name}");
    (Some(qual), Some(full))
}

fn unwrap_generic(node: Node<'_>) -> Node<'_> {
    if node.kind() == "generic_function" {
        node.child_by_field_name("function").unwrap_or(node)
    } else {
        node
    }
}

/// Iteratively normalizes a Rust path/type node without recursion (safe on arbitrarily deep paths).
fn normalize_rust_path(root: Node<'_>, source: &str) -> Option<String> {
    let mut segments: Vec<String> = Vec::new();
    let mut leading_colons = false;
    let mut curr = Some(root);

    while let Some(node) = curr {
        match node.kind() {
            "identifier" | "self" | "super" | "crate" | "type_identifier" => {
                let txt = node_text(node, source).trim();
                if !txt.is_empty() {
                    segments.push(txt.to_string());
                }
                curr = None;
            }
            "generic_type" | "generic_type_with_turbofish" => {
                curr = node.child_by_field_name("type");
            }
            "scoped_identifier" | "scoped_type_identifier" => {
                if let Some(name_node) = node.child_by_field_name("name") {
                    let name = node_text(name_node, source).trim();
                    if !name.is_empty() {
                        segments.push(name.to_string());
                    }
                }
                curr = node.child_by_field_name("path");
                if curr.is_none() && node_text(node, source).trim_start().starts_with("::") {
                    leading_colons = true;
                }
            }
            "bracketed_type" => {
                curr = node.named_child(0);
            }
            "qualified_type" => {
                curr = node.child_by_field_name("type");
            }
            _ => {
                let raw = node_text(node, source).trim();
                let cleaned = strip_rust_generics(raw);
                if !cleaned.is_empty() {
                    segments.push(cleaned);
                }
                curr = None;
            }
        }
    }

    if segments.is_empty() {
        None
    } else {
        segments.reverse();
        let joined = segments.join("::");
        if leading_colons {
            Some(format!("::{joined}"))
        } else {
            Some(joined)
        }
    }
}

fn strip_rust_generics(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut depth = 0usize;
    for ch in raw.chars() {
        if ch == '<' {
            if out.ends_with("::") {
                out.truncate(out.len() - 2);
            }
            depth += 1;
        } else if ch == '>' {
            depth = depth.saturating_sub(1);
        } else if depth == 0 {
            out.push(ch);
        }
    }
    out.trim().to_string()
}

fn extract_receiver_name(node: Node<'_>, source: &str) -> Option<String> {
    match node.kind() {
        "self" => Some("self".to_string()),
        "identifier" => Some(node_text(node, source).trim().to_string()),
        "field_expression" => node
            .child_by_field_name("field")
            .map(|f| node_text(f, source).trim().to_string()),
        _ => None,
    }
}

fn extract_impl_type(node: Node<'_>, source: &str) -> Option<String> {
    let ty = node.child_by_field_name("type")?;
    let normalized = normalize_rust_path(ty, source)?;
    let simple = normalized.rsplit("::").next().unwrap_or(&normalized).trim();
    if simple.is_empty() {
        None
    } else {
        Some(simple.to_string())
    }
}

fn has_pub_visibility(node: Node<'_>, source: &str) -> bool {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "visibility_modifier" {
            return node_text(child, source).starts_with("pub");
        }
    }
    false
}

fn join_rust_path(prefix: &str, segment: &str) -> String {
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
    while let Some(sib) = prev {
        match sib.kind() {
            "line_comment" | "block_comment" => {
                prev = sib.prev_named_sibling();
                continue;
            }
            "attribute_item" => {
                let text = node_text(sib, source);
                let trimmed = text
                    .trim_start_matches("#[")
                    .trim_start_matches("#![")
                    .trim_start();
                let is_cfg_attr = trimmed.starts_with("cfg_attr")
                    && trimmed
                        .as_bytes()
                        .get("cfg_attr".len())
                        .is_some_and(|b| !b.is_ascii_alphanumeric() && *b != b'_');
                let is_cfg = !is_cfg_attr
                    && trimmed.starts_with("cfg")
                    && trimmed
                        .as_bytes()
                        .get("cfg".len())
                        .is_some_and(|b| !b.is_ascii_alphanumeric() && *b != b'_');
                if is_cfg {
                    is_cfg_gated = true;
                }
                let mut found_in_attr = parse_path_attr_values(text);
                if !found_in_attr.is_empty() {
                    if !is_cfg_attr {
                        has_unconditional_path_attr = true;
                    }
                    found_in_attr.reverse();
                    path_attrs.extend(found_in_attr);
                }
                prev = sib.prev_named_sibling();
            }
            _ => break,
        }
    }
    path_attrs.reverse();
    (path_attrs, has_unconditional_path_attr, is_cfg_gated)
}

fn parse_path_attr_values(attr_text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = attr_text.as_bytes();
    let mut i = 0;
    while i + 4 <= bytes.len() {
        if &bytes[i..i + 4] == b"path" {
            let before_ok =
                i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let mut j = i + 4;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if before_ok && j < bytes.len() && bytes[j] == b'=' {
                j += 1;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b'"' {
                    j += 1;
                    let start = j;
                    while j < bytes.len() && bytes[j] != b'"' {
                        j += 1;
                    }
                    if j < bytes.len() && j > start {
                        out.push(attr_text[start..j].to_string());
                        i = j + 1;
                        continue;
                    }
                } else if j < bytes.len() && bytes[j] == b'r' {
                    // Support raw string paths like `#[path = r"win.rs"]` or `#[path = r#"win.rs"#]`.
                    let mut k = j + 1;
                    let mut hashes = 0usize;
                    while k < bytes.len() && bytes[k] == b'#' {
                        hashes += 1;
                        k += 1;
                    }
                    if k < bytes.len() && bytes[k] == b'"' {
                        k += 1;
                        let start = k;
                        let close = format!("\"{}", "#".repeat(hashes));
                        if let Some(rel_end) = attr_text[start..].find(&close) {
                            if rel_end > 0 {
                                out.push(attr_text[start..start + rel_end].to_string());
                            }
                            i = start + rel_end + close.len();
                            continue;
                        }
                    }
                }
            }
        }
        i += 1;
    }
    out
}
