use crate::analyze::{
    format_signature, line_count, node_text, ExtractedFile, ImportKind, LanguageExtractor, RawCall,
    RawDef, RawImport,
};
use crate::schema::{Language, SymbolKind};
use std::collections::{HashMap, HashSet};
use tree_sitter::{Node, Tree};

pub struct GoExtractor;

const MAX_QUALIFIED_SCOPES: usize = 12;

impl LanguageExtractor for GoExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_go::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        let mut ctx = ExtractCtx {
            source,
            defs: Vec::new(),
            imports: Vec::new(),
            calls: Vec::new(),
            class_bases: HashMap::new(),
            defined_types: HashMap::new(),
            package_name: None,
            scopes: Vec::new(),
            recv_stack: Vec::new(),
            fn_ranges: Vec::new(),
        };
        ctx.walk_iterative(tree.root_node());
        ExtractedFile {
            path: path.to_string(),
            language: Language::Go,
            defs: ctx.defs,
            imports: ctx.imports,
            calls: ctx.calls,
            class_bases: ctx.class_bases,
            defined_types: ctx.defined_types,
            declared_mods: Vec::new(),
            package_name: ctx.package_name,
            allow_module_entry: false,
            line_count: line_count(source),
        }
    }
}

enum WalkEvent<'a> {
    Enter(Node<'a>),
    PopScope,
    PopRecv,
    PopFnRange,
}

struct ExtractCtx<'a> {
    source: &'a str,
    defs: Vec<RawDef>,
    imports: Vec<RawImport>,
    calls: Vec<RawCall>,
    class_bases: HashMap<String, Vec<String>>,
    defined_types: HashMap<String, HashSet<String>>,
    package_name: Option<String>,
    scopes: Vec<String>,
    /// Tracks `(receiver_var_name, receiver_type_name)` of enclosing method declarations so
    /// `s.helper()` inside `func (s *Server) Run()` resolves directly to `Server.helper`.
    recv_stack: Vec<Option<(Option<String>, String)>>,
    fn_ranges: Vec<(usize, usize)>,
}

impl<'a> ExtractCtx<'a> {
    fn current_recv(&self) -> Option<&(Option<String>, String)> {
        self.recv_stack.last().and_then(|r| r.as_ref())
    }

    fn walk_iterative(&mut self, root: Node<'a>) {
        let mut stack = vec![WalkEvent::Enter(root)];
        while let Some(event) = stack.pop() {
            match event {
                WalkEvent::PopScope => {
                    self.scopes.pop();
                }
                WalkEvent::PopRecv => {
                    self.recv_stack.pop();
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
            "package_clause" => {
                let mut cursor = node.walk();
                for child in node.named_children(&mut cursor) {
                    if child.kind() == "package_identifier" {
                        let pkg = node_text(child, self.source).trim();
                        if !pkg.is_empty() {
                            self.package_name = Some(pkg.to_string());
                        }
                        break;
                    }
                }
            }
            "import_spec" => {
                self.record_import_spec(node);
            }
            "type_spec" => {
                self.record_type_spec(node);
                self.push_children(node, stack);
            }
            "function_declaration" => {
                self.handle_function_decl(node, stack);
            }
            "method_declaration" => {
                self.handle_method_decl(node, stack);
            }
            "short_var_declaration" | "var_spec" => {
                if !self.handle_var_func_literal(node, stack) {
                    self.push_children(node, stack);
                }
            }
            "func_literal" => {
                // Anonymous closure: push `fn_ranges` so inner local functions don't leak out.
                self.fn_ranges.push((node.start_byte(), node.end_byte()));
                stack.push(WalkEvent::PopFnRange);
                self.push_children(node, stack);
            }
            "call_expression" => {
                self.record_call_expression(node);
                self.push_children(node, stack);
            }
            "type_conversion_expression" => {
                self.record_generic_type_conversion_call(node);
                self.push_children(node, stack);
            }
            _ => self.push_children(node, stack),
        }
    }

    fn record_import_spec(&mut self, node: Node<'a>) {
        let Some(path_node) = node.child_by_field_name("path") else {
            return;
        };
        let path = strip_go_quotes(node_text(path_node, self.source));
        if path.is_empty() {
            return;
        }
        let alias = node
            .child_by_field_name("name")
            .map(|n| node_text(n, self.source).trim().to_string())
            .filter(|s| !s.is_empty());

        match alias.as_deref() {
            Some("_") => {}
            Some(".") => {
                self.imports.push(RawImport {
                    local_name: "*".to_string(),
                    imported_name: None,
                    source_hint: path,
                    kind: ImportKind::Glob,
                    relative_dots: 0,
                    module_scope: String::new(),
                    is_reexport: false,
                    is_aliased: false,
                });
            }
            Some(name) => {
                self.imports.push(RawImport {
                    local_name: name.to_string(),
                    imported_name: None,
                    source_hint: path,
                    kind: ImportKind::Module,
                    relative_dots: 0,
                    module_scope: String::new(),
                    is_reexport: false,
                    is_aliased: true,
                });
            }
            None => {
                let default_local = default_go_import_name(&path);
                if !default_local.is_empty() {
                    self.imports.push(RawImport {
                        local_name: default_local,
                        imported_name: None,
                        source_hint: path,
                        kind: ImportKind::Module,
                        relative_dots: 0,
                        module_scope: String::new(),
                        is_reexport: false,
                        is_aliased: false,
                    });
                }
            }
        }
    }

    fn record_type_spec(&mut self, node: Node<'a>) {
        let Some(name_node) = node.child_by_field_name("name") else {
            return;
        };
        let type_name = node_text(name_node, self.source).trim().to_string();
        if type_name.is_empty() {
            return;
        }
        if self.fn_ranges.is_empty() {
            self.defined_types
                .entry(String::new())
                .or_default()
                .insert(type_name.clone());
        }

        // Record embedded struct types (`type Admin struct { Base; *Logger }`) so promoted methods resolve.
        let Some(ty_node) = node.child_by_field_name("type") else {
            return;
        };
        if ty_node.kind() != "struct_type" {
            return;
        }
        let mut cursor = ty_node.walk();
        for child in ty_node.named_children(&mut cursor) {
            if child.kind() != "field_declaration_list" {
                continue;
            }
            let mut fc = child.walk();
            for field in child.named_children(&mut fc) {
                if field.kind() != "field_declaration" {
                    continue;
                }
                // Embedded field has no `name` field, only a `type` field.
                if field.child_by_field_name("name").is_some() {
                    continue;
                }
                if let Some(ft) = field.child_by_field_name("type") {
                    if let Some(base) = extract_go_embedded_type(ft, self.source) {
                        if base != type_name {
                            self.class_bases
                                .entry(type_name.clone())
                                .or_default()
                                .push(base);
                        }
                    }
                }
            }
        }
    }

    fn handle_function_decl(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        let Some(name_node) = node.child_by_field_name("name") else {
            self.push_children(node, stack);
            return;
        };
        let name = node_text(name_node, self.source).trim().to_string();
        if name.is_empty() {
            self.push_children(node, stack);
            return;
        }
        let is_exported = is_go_exported(&name);
        let is_main = name == "main" && self.scopes.is_empty();
        self.push_def(
            node,
            node,
            &name,
            SymbolKind::Function,
            None,
            is_exported,
            is_main,
        );
        self.scopes.push(name);
        self.recv_stack.push(None);
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
        stack.push(WalkEvent::PopFnRange);
        stack.push(WalkEvent::PopRecv);
        stack.push(WalkEvent::PopScope);
        self.push_children(node, stack);
    }

    fn handle_method_decl(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        let Some(name_node) = node.child_by_field_name("name") else {
            self.push_children(node, stack);
            return;
        };
        let name = node_text(name_node, self.source).trim().to_string();
        if name.is_empty() {
            self.push_children(node, stack);
            return;
        }
        let recv_info = node
            .child_by_field_name("receiver")
            .and_then(|r| extract_go_receiver(r, self.source));
        let container = recv_info.as_ref().map(|(_, ty)| ty.clone());
        let is_exported = is_go_exported(&name);

        if let Some(ref ty) = container {
            self.defined_types
                .entry(String::new())
                .or_default()
                .insert(ty.clone());
            self.scopes.push(ty.clone());
        }
        self.push_def(
            node,
            node,
            &name,
            SymbolKind::Method,
            container.clone(),
            is_exported,
            false,
        );
        if container.is_some() {
            self.scopes.pop();
        }

        let scope_label = match &container {
            Some(ty) => format!("{ty}.{name}"),
            None => name,
        };
        self.scopes.push(scope_label);
        self.recv_stack.push(recv_info);
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
        stack.push(WalkEvent::PopFnRange);
        stack.push(WalkEvent::PopRecv);
        stack.push(WalkEvent::PopScope);
        self.push_children(node, stack);
    }

    fn handle_var_func_literal(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) -> bool {
        let (lhs_node, rhs_node) = if node.kind() == "short_var_declaration" {
            let (Some(l), Some(r)) = (
                node.child_by_field_name("left"),
                node.child_by_field_name("right"),
            ) else {
                return false;
            };
            (l, r)
        } else {
            let (Some(l), Some(r)) = (
                node.child_by_field_name("name"),
                node.child_by_field_name("value"),
            ) else {
                return false;
            };
            (l, r)
        };

        // Match single `f := func(...) { ... }` or `var f = func(...) { ... }`.
        let name_node = if lhs_node.kind() == "expression_list" {
            let mut c = lhs_node.walk();
            let items: Vec<Node<'a>> = lhs_node.named_children(&mut c).collect();
            if items.len() != 1 {
                return false;
            }
            items[0]
        } else {
            lhs_node
        };
        let val_node = if rhs_node.kind() == "expression_list" {
            let mut c = rhs_node.walk();
            let items: Vec<Node<'a>> = rhs_node.named_children(&mut c).collect();
            if items.len() != 1 {
                return false;
            }
            items[0]
        } else {
            rhs_node
        };

        if name_node.kind() != "identifier" || val_node.kind() != "func_literal" {
            return false;
        }
        let name = node_text(name_node, self.source).trim().to_string();
        if name.is_empty() || name == "_" {
            return false;
        }
        let is_exported = self.fn_ranges.is_empty() && is_go_exported(&name);
        let container = self.current_recv().map(|(_, ty)| ty.clone());
        self.push_def(
            node,
            val_node,
            &name,
            SymbolKind::Function,
            container,
            is_exported,
            false,
        );
        self.scopes.push(name);
        self.fn_ranges
            .push((val_node.start_byte(), val_node.end_byte()));
        stack.push(WalkEvent::PopFnRange);
        stack.push(WalkEvent::PopScope);
        self.push_children(val_node, stack);
        true
    }

    fn record_call_expression(&mut self, node: Node<'a>) {
        let Some(raw_func) = node.child_by_field_name("function") else {
            return;
        };
        let func = unwrap_go_callee(raw_func);

        let (callee_name, qualifier, raw_target, is_method_call, pos) = match func.kind() {
            "identifier" => {
                let name = node_text(func, self.source).trim().to_string();
                if is_go_primitive_type(&name) {
                    return;
                }
                (name.clone(), None, name, false, func.start_position())
            }
            "selector_expression" => {
                let Some(field) = func.child_by_field_name("field") else {
                    return;
                };
                let name = node_text(field, self.source).trim().to_string();
                let operand = func.child_by_field_name("operand");
                let raw_qual = operand.and_then(|o| extract_go_qualifier(o, self.source));
                // If `operand` is the current method's receiver variable (`s.helper()`), map
                // qualifier to `"self"` so `resolve_self_call` resolves it directly on the receiver type.
                let (qual, raw) = match raw_qual {
                    Some(ref q)
                        if self
                            .current_recv()
                            .and_then(|(var, _)| var.as_deref())
                            .is_some_and(|rv| rv == q) =>
                    {
                        (Some("self".to_string()), format!("{q}.{name}"))
                    }
                    Some(q) => {
                        let r = format!("{q}.{name}");
                        (Some(q), r)
                    }
                    None => (None, format!(".{name}")),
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

    /// In `tree-sitter-go`, single-argument generic calls (`pkg.Identity[int](42)`, `Fn[T](x)`)
    /// parse as `type_conversion_expression(type: generic_type(...), operand: ...)`.
    fn record_generic_type_conversion_call(&mut self, node: Node<'a>) {
        let Some(ty_node) = node.child_by_field_name("type") else {
            return;
        };
        if ty_node.kind() != "generic_type" {
            return;
        }
        let Some(inner) = ty_node
            .child_by_field_name("type")
            .or_else(|| ty_node.named_child(0))
        else {
            return;
        };

        let (callee_name, qualifier, raw_target, is_method_call, pos) = match inner.kind() {
            "type_identifier" | "identifier" => {
                let name = node_text(inner, self.source).trim().to_string();
                if is_go_primitive_type(&name) {
                    return;
                }
                (name.clone(), None, name, false, inner.start_position())
            }
            "qualified_type" => {
                let Some(pkg) = inner.child_by_field_name("package") else {
                    return;
                };
                let Some(name_node) = inner.child_by_field_name("name") else {
                    return;
                };
                let pkg_name = node_text(pkg, self.source).trim().to_string();
                let name = node_text(name_node, self.source).trim().to_string();
                if pkg_name.is_empty() || name.is_empty() {
                    return;
                }
                let raw = format!("{pkg_name}.{name}");
                (name, Some(pkg_name), raw, true, name_node.start_position())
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

    #[allow(clippy::too_many_arguments)]
    fn push_def(
        &mut self,
        span_node: Node<'a>,
        fn_node: Node<'a>,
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
            format!("{}.{}", self.scopes[start..].join("."), name)
        };

        let sig_source = match fn_node.child_by_field_name("body") {
            Some(body) if body.start_byte() >= span_node.start_byte() => self
                .source
                .get(span_node.start_byte()..body.start_byte())
                .unwrap_or(""),
            _ => node_text(span_node, self.source),
        };

        let start = span_node.start_position();
        let end = span_node.end_position();
        self.defs.push(RawDef {
            name: name.to_string(),
            qualified_name,
            container,
            module_scope: String::new(),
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
            start_byte: fn_node.start_byte(),
            end_byte: fn_node.end_byte(),
        });
    }
}

fn unwrap_go_callee(mut node: Node<'_>) -> Node<'_> {
    for _ in 0..16 {
        match node.kind() {
            "parenthesized_expression" => {
                if let Some(inner) = node.named_child(0) {
                    node = inner;
                    continue;
                }
            }
            "index_expression"
            | "index_list_expression"
            | "generic_function"
            | "type_instantiation_expression"
            | "generic_type" => {
                // Go generic instantiation: `Map[int, string](...)` or `pkg.Map[int](...)`.
                if let Some(inner) = node
                    .child_by_field_name("operand")
                    .or_else(|| node.child_by_field_name("function"))
                    .or_else(|| node.child_by_field_name("type"))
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

fn extract_go_qualifier(root: Node<'_>, source: &str) -> Option<String> {
    let mut segs: Vec<String> = Vec::new();
    let mut curr = root;
    for _ in 0..32 {
        match curr.kind() {
            "parenthesized_expression" => {
                curr = curr.named_child(0)?;
            }
            "identifier" => {
                let text = node_text(curr, source).trim();
                if text.is_empty() {
                    return None;
                }
                segs.push(text.to_string());
                break;
            }
            "selector_expression" => {
                let field = curr.child_by_field_name("field")?;
                let text = node_text(field, source).trim();
                if text.is_empty() {
                    return None;
                }
                segs.push(text.to_string());
                curr = curr.child_by_field_name("operand")?;
            }
            _ => return None,
        }
    }
    if segs.is_empty() {
        return None;
    }
    segs.reverse();
    Some(segs.join("."))
}

fn extract_go_receiver(recv_list: Node<'_>, source: &str) -> Option<(Option<String>, String)> {
    let mut cursor = recv_list.walk();
    for child in recv_list.named_children(&mut cursor) {
        if child.kind() != "parameter_declaration" {
            continue;
        }
        let var_name = child
            .child_by_field_name("name")
            .map(|n| node_text(n, source).trim().to_string())
            .filter(|s| !s.is_empty() && s != "_");
        let ty_node = child.child_by_field_name("type")?;
        let ty_name = extract_go_base_type_name(ty_node, source)?;
        return Some((var_name, ty_name));
    }
    None
}

fn extract_go_base_type_name(mut node: Node<'_>, source: &str) -> Option<String> {
    for _ in 0..16 {
        match node.kind() {
            "pointer_type" => {
                node = node.named_child(0)?;
            }
            "generic_type" => {
                node = node
                    .child_by_field_name("type")
                    .or_else(|| node.named_child(0))?;
            }
            "type_identifier" | "identifier" => {
                let text = node_text(node, source).trim();
                return (!text.is_empty()).then(|| text.to_string());
            }
            _ => return None,
        }
    }
    None
}

fn extract_go_embedded_type(mut node: Node<'_>, source: &str) -> Option<String> {
    for _ in 0..16 {
        match node.kind() {
            "pointer_type" => {
                node = node.named_child(0)?;
            }
            "generic_type" => {
                node = node
                    .child_by_field_name("type")
                    .or_else(|| node.named_child(0))?;
            }
            "type_identifier" | "identifier" => {
                let text = node_text(node, source).trim();
                return (!text.is_empty()).then(|| text.to_string());
            }
            "qualified_type" => {
                let pkg = node
                    .child_by_field_name("package")
                    .map(|n| node_text(n, source).trim())?;
                let name = node
                    .child_by_field_name("name")
                    .map(|n| node_text(n, source).trim())?;
                if !pkg.is_empty() && !name.is_empty() {
                    return Some(format!("{pkg}.{name}"));
                }
                return None;
            }
            _ => return None,
        }
    }
    None
}

fn default_go_import_name(path: &str) -> String {
    let segs: Vec<&str> = path.split('/').filter(|s| !s.is_empty()).collect();
    if segs.is_empty() {
        return String::new();
    }
    let last = *segs.last().unwrap();
    // Major version suffix (`github.com/org/pkg/v2`) defaults to `pkg`.
    if segs.len() >= 2
        && last.starts_with('v')
        && last.len() >= 2
        && last[1..].chars().all(|c| c.is_ascii_digit())
    {
        return segs[segs.len() - 2].to_string();
    }
    // Strip trailing `.v2` style gopkg.in suffixes if present.
    if let Some((prefix, suffix)) = last.rsplit_once(".v") {
        if !prefix.is_empty() && !suffix.is_empty() && suffix.chars().all(|c| c.is_ascii_digit()) {
            return prefix.to_string();
        }
    }
    last.to_string()
}

fn strip_go_quotes(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.len() >= 2 {
        let first = trimmed.as_bytes()[0];
        let last = trimmed.as_bytes()[trimmed.len() - 1];
        if (first == b'"' && last == b'"') || (first == b'`' && last == b'`') {
            return trimmed[1..trimmed.len() - 1].to_string();
        }
    }
    trimmed.to_string()
}

fn is_go_exported(name: &str) -> bool {
    name.chars().next().is_some_and(char::is_uppercase)
}

fn is_go_primitive_type(name: &str) -> bool {
    matches!(
        name,
        "bool"
            | "byte"
            | "complex64"
            | "complex128"
            | "error"
            | "float32"
            | "float64"
            | "int"
            | "int8"
            | "int16"
            | "int32"
            | "int64"
            | "rune"
            | "string"
            | "uint"
            | "uint8"
            | "uint16"
            | "uint32"
            | "uint64"
            | "uintptr"
            | "any"
    )
}
