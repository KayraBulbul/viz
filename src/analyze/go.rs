use crate::analyze::{
    format_signature, line_count, node_text, ExtractedFile, ImportKind, LanguageExtractor, RawCall,
    RawDef, RawImport,
};
use crate::schema::{Language, SymbolKind};
use std::collections::HashMap;
use tree_sitter::{Node, Tree, TreeCursor};

pub struct GoExtractor;

const MAX_QUALIFIED_SCOPES: usize = 12;

const PRIMITIVE_TYPES: [&str; 21] = [
    "bool",
    "byte",
    "complex64",
    "complex128",
    "error",
    "float32",
    "float64",
    "int",
    "int8",
    "int16",
    "int32",
    "int64",
    "rune",
    "string",
    "uint",
    "uint8",
    "uint16",
    "uint32",
    "uint64",
    "uintptr",
    "any",
];

/// `(receiver_var_name, receiver_type_name)` of a method declaration.
type Recv = (Option<String>, String);

impl LanguageExtractor for GoExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_go::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        let root = tree.root_node();
        let mut ctx = ExtractCtx {
            source,
            out: ExtractedFile {
                path: path.to_string(),
                language: Language::Go,
                defs: Vec::new(),
                imports: Vec::new(),
                calls: Vec::new(),
                class_bases: HashMap::new(),
                defined_types: HashMap::new(),
                declared_mods: Vec::new(),
                package_name: None,
                allow_module_entry: false,
                line_count: line_count(source),
            },
            cursor: root.walk(),
            stack: vec![Walk::Enter(root)],
            scopes: Vec::new(),
            recv_stack: Vec::new(),
            fn_ranges: Vec::new(),
        };
        while let Some(event) = ctx.stack.pop() {
            match event {
                Walk::Enter(node) => ctx.handle_node(node),
                Walk::Leave { scope, recv } => {
                    ctx.fn_ranges.pop();
                    if scope {
                        ctx.scopes.pop();
                    }
                    if recv {
                        ctx.recv_stack.pop();
                    }
                }
            }
        }
        ctx.out
    }
}

enum Walk<'a> {
    Enter(Node<'a>),
    /// Closes a function frame opened by `enter_fn`.
    Leave {
        scope: bool,
        recv: bool,
    },
}

struct ExtractCtx<'a> {
    source: &'a str,
    out: ExtractedFile,
    cursor: TreeCursor<'a>,
    stack: Vec<Walk<'a>>,
    scopes: Vec<String>,
    /// Receivers of enclosing method declarations so `s.helper()` inside
    /// `func (s *Server) Run()` resolves directly to `Server.helper`.
    recv_stack: Vec<Option<Recv>>,
    fn_ranges: Vec<(usize, usize)>,
}

impl<'a> ExtractCtx<'a> {
    fn current_recv(&self) -> Option<&Recv> {
        self.recv_stack.last().and_then(|r| r.as_ref())
    }

    fn push_children(&mut self, node: Node<'a>) {
        let base = self.stack.len();
        let children = node.named_children(&mut self.cursor);
        self.stack.extend(children.map(Walk::Enter));
        self.stack[base..].reverse();
    }

    /// Descends into a function body. `scope` and `recv` are only pushed (and popped again on
    /// `Leave`) when given: closures inherit both from their enclosing declaration.
    fn enter_fn(&mut self, node: Node<'a>, scope: Option<String>, recv: Option<Option<Recv>>) {
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
        self.stack.push(Walk::Leave {
            scope: scope.is_some(),
            recv: recv.is_some(),
        });
        self.scopes.extend(scope);
        self.recv_stack.extend(recv);
        self.push_children(node);
    }

    fn handle_node(&mut self, node: Node<'a>) {
        match node.kind() {
            "package_clause" => {
                let mut cursor = node.walk();
                let ident = node
                    .named_children(&mut cursor)
                    .find(|c| c.kind() == "package_identifier");
                if let Some(pkg) = ident
                    .map(|c| text(c, self.source))
                    .filter(|p| !p.is_empty())
                {
                    self.out.package_name = Some(pkg.to_string());
                }
                return;
            }
            "import_spec" => return self.record_import_spec(node),
            "function_declaration" | "method_declaration" => return self.handle_func_decl(node),
            "short_var_declaration" | "var_spec" if self.handle_var_func_literal(node) => return,
            "func_literal" => return self.enter_fn(node, None, None),
            "type_spec" => self.record_type_spec(node),
            "call_expression" => self.record_call_expression(node),
            "type_conversion_expression" => self.record_generic_conversion_call(node),
            _ => {}
        }
        self.push_children(node);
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
            .map(|n| text(n, self.source))
            .filter(|s| !s.is_empty());
        let (local_name, kind, is_aliased) = match alias {
            Some("_") => return,
            Some(".") => ("*", ImportKind::Glob, false),
            Some(name) => (name, ImportKind::Module, true),
            None => match default_go_import_name(path) {
                "" => return,
                name => (name, ImportKind::Module, false),
            },
        };
        self.out.imports.push(RawImport {
            local_name: local_name.to_string(),
            imported_name: None,
            source_hint: path.to_string(),
            kind,
            relative_dots: 0,
            module_scope: String::new(),
            is_reexport: false,
            is_aliased,
        });
    }

    fn define_type(&mut self, name: &str) {
        let types = self.out.defined_types.entry(String::new()).or_default();
        types.insert(name.to_string());
    }

    fn record_type_spec(&mut self, node: Node<'a>) {
        let Some(name) = decl_name(node, self.source) else {
            return;
        };
        if self.fn_ranges.is_empty() {
            self.define_type(name);
        }

        // Embedded struct fields (`type Admin struct { Base; *Logger }`) so promoted methods resolve.
        let Some(struct_type) = node
            .child_by_field_name("type")
            .filter(|t| t.kind() == "struct_type")
        else {
            return;
        };
        let mut cursor = struct_type.walk();
        let lists = struct_type
            .named_children(&mut cursor)
            .filter(|c| c.kind() == "field_declaration_list");
        for list in lists {
            let mut cursor = list.walk();
            let bases = list
                .named_children(&mut cursor)
                .filter(|f| {
                    f.kind() == "field_declaration" && f.child_by_field_name("name").is_none()
                })
                .filter_map(|f| f.child_by_field_name("type"))
                .filter_map(|t| go_type_name(t, self.source, true))
                .filter(|base| base != name);
            for base in bases {
                let class_bases = self.out.class_bases.entry(name.to_string());
                class_bases.or_default().push(base);
            }
        }
    }

    fn handle_func_decl(&mut self, node: Node<'a>) {
        let Some(name) = decl_name(node, self.source) else {
            return self.push_children(node);
        };
        let is_method = node.kind() == "method_declaration";
        let recv = node
            .child_by_field_name("receiver")
            .filter(|_| is_method)
            .and_then(|r| extract_go_receiver(r, self.source));
        let container = recv.as_ref().map(|(_, ty)| ty.clone());
        let kind = if is_method {
            SymbolKind::Method
        } else {
            SymbolKind::Function
        };

        // The def itself is qualified under its receiver type.
        if let Some(ty) = &container {
            self.define_type(ty);
            self.scopes.push(ty.clone());
        }
        self.push_def(node, node, name, kind, container.clone());
        let scope = match container {
            Some(ty) => {
                self.scopes.pop();
                format!("{ty}.{name}")
            }
            None => name.to_string(),
        };
        self.enter_fn(node, Some(scope), Some(recv));
    }

    /// Matches a single `f := func(...) { ... }` or `var f = func(...) { ... }`.
    fn handle_var_func_literal(&mut self, node: Node<'a>) -> bool {
        let (lhs, rhs) = if node.kind() == "short_var_declaration" {
            ("left", "right")
        } else {
            ("name", "value")
        };
        let single = |field| node.child_by_field_name(field).and_then(single_expr);
        let (Some(name_node), Some(val)) = (single(lhs), single(rhs)) else {
            return false;
        };
        if name_node.kind() != "identifier" || val.kind() != "func_literal" {
            return false;
        }
        let name = text(name_node, self.source);
        if name.is_empty() || name == "_" {
            return false;
        }
        let container = self.current_recv().map(|(_, ty)| ty.clone());
        self.push_def(node, val, name, SymbolKind::Function, container);
        self.enter_fn(val, Some(name.to_string()), None);
        true
    }

    fn record_call_expression(&mut self, node: Node<'a>) {
        let Some(func) = node.child_by_field_name("function").map(unwrap_go_callee) else {
            return;
        };
        match func.kind() {
            "identifier" => self.push_plain_call(node, func),
            "selector_expression" => {
                let Some(field) = func.child_by_field_name("field") else {
                    return;
                };
                let qualifier = func
                    .child_by_field_name("operand")
                    .and_then(|o| extract_go_qualifier(o, self.source));
                let name = text(field, self.source);
                let Some(qualifier) = qualifier else {
                    return self.push_call(node, field, None, format!(".{name}"), true);
                };
                let raw_target = format!("{qualifier}.{name}");
                // `s.helper()` on the current method's receiver variable resolves via `self`.
                let on_receiver = self
                    .current_recv()
                    .and_then(|(var, _)| var.as_deref())
                    .is_some_and(|var| var == qualifier);
                let qualifier = if on_receiver {
                    "self".into()
                } else {
                    qualifier
                };
                self.push_call(node, field, Some(qualifier), raw_target, true);
            }
            _ => {}
        }
    }

    /// In `tree-sitter-go`, single-argument generic calls (`pkg.Identity[int](42)`, `Fn[T](x)`)
    /// parse as `type_conversion_expression(type: generic_type(...), operand: ...)`.
    fn record_generic_conversion_call(&mut self, node: Node<'a>) {
        let Some(generic) = node
            .child_by_field_name("type")
            .filter(|t| t.kind() == "generic_type")
        else {
            return;
        };
        let Some(inner) = generic
            .child_by_field_name("type")
            .or_else(|| generic.named_child(0))
        else {
            return;
        };
        match inner.kind() {
            "type_identifier" | "identifier" => self.push_plain_call(node, inner),
            "qualified_type" => {
                let (Some(pkg), Some(name)) = (
                    inner.child_by_field_name("package"),
                    inner.child_by_field_name("name"),
                ) else {
                    return;
                };
                let pkg = text(pkg, self.source);
                if !pkg.is_empty() {
                    let raw_target = format!("{pkg}.{}", text(name, self.source));
                    self.push_call(node, name, Some(pkg.to_string()), raw_target, true);
                }
            }
            _ => {}
        }
    }

    /// Records a call to a bare function name, ignoring conversions to builtin types.
    fn push_plain_call(&mut self, call: Node<'a>, ident: Node<'a>) {
        let name = text(ident, self.source);
        if !PRIMITIVE_TYPES.contains(&name) {
            self.push_call(call, ident, None, name.to_string(), false);
        }
    }

    /// `name_node` is the callee's name: it gives both `callee_name` and the call position.
    fn push_call(
        &mut self,
        call: Node<'a>,
        name_node: Node<'a>,
        qualifier: Option<String>,
        raw_target: String,
        is_method_call: bool,
    ) {
        let callee_name = text(name_node, self.source);
        if callee_name.is_empty() {
            return;
        }
        let pos = name_node.start_position();
        self.out.calls.push(RawCall {
            callee_name: callee_name.to_string(),
            qualifier,
            raw_target,
            line: pos.row + 1,
            col: pos.column + 1,
            byte: call.start_byte(),
            is_method_call,
            is_constructor_call: false,
        });
    }

    /// `span_node` gives the def's position and signature start, `fn_node` its body and byte range.
    fn push_def(
        &mut self,
        span_node: Node<'a>,
        fn_node: Node<'a>,
        name: &str,
        kind: SymbolKind,
        container: Option<String>,
    ) {
        let qualified_name = if self.scopes.is_empty() {
            name.to_string()
        } else {
            let start = self.scopes.len().saturating_sub(MAX_QUALIFIED_SCOPES);
            format!("{}.{}", self.scopes[start..].join("."), name)
        };

        let span_start = span_node.start_byte();
        let sig_end = fn_node
            .child_by_field_name("body")
            .map(|body| body.start_byte())
            .filter(|&end| end >= span_start);
        let sig_source = match sig_end {
            Some(end) => self.source.get(span_start..end).unwrap_or(""),
            None => node_text(span_node, self.source),
        };

        let start = span_node.start_position();
        self.out.defs.push(RawDef {
            name: name.to_string(),
            qualified_name,
            container,
            module_scope: String::new(),
            lexical_parent_range: self.fn_ranges.last().copied(),
            kind,
            line: start.row + 1,
            end_line: span_node.end_position().row + 1,
            col: start.column + 1,
            signature: format_signature(sig_source, true),
            // Closures are only exported at package level.
            is_exported: is_go_exported(name)
                && (fn_node.kind() != "func_literal" || self.fn_ranges.is_empty()),
            is_export_only: false,
            inner_self_name: None,
            in_anon_wrapper: false,
            is_main: fn_node.kind() == "function_declaration"
                && name == "main"
                && self.scopes.is_empty(),
            start_byte: fn_node.start_byte(),
            end_byte: fn_node.end_byte(),
        });
    }
}

fn text<'a>(node: Node<'_>, source: &'a str) -> &'a str {
    node_text(node, source).trim()
}

/// Text of a declaration's `name` field, if non-empty.
fn decl_name<'a>(node: Node<'_>, source: &'a str) -> Option<&'a str> {
    let name = text(node.child_by_field_name("name")?, source);
    (!name.is_empty()).then_some(name)
}

/// The node itself, or the only element when it is an `expression_list`.
fn single_expr(node: Node<'_>) -> Option<Node<'_>> {
    if node.kind() != "expression_list" {
        return Some(node);
    }
    node.named_child(0)
        .filter(|_| node.named_child_count() == 1)
}

fn unwrap_go_callee(mut node: Node<'_>) -> Node<'_> {
    for _ in 0..16 {
        let inner = match node.kind() {
            "parenthesized_expression" => node.named_child(0),
            // Go generic instantiation: `Map[int, string](...)` or `pkg.Map[int](...)`.
            "index_expression"
            | "index_list_expression"
            | "generic_function"
            | "type_instantiation_expression"
            | "generic_type" => node
                .child_by_field_name("operand")
                .or_else(|| node.child_by_field_name("function"))
                .or_else(|| node.child_by_field_name("type"))
                .or_else(|| node.named_child(0)),
            _ => None,
        };
        match inner {
            Some(inner) => node = inner,
            None => break,
        }
    }
    node
}

fn extract_go_qualifier(root: Node<'_>, source: &str) -> Option<String> {
    let segment = |node| Some(text(node, source)).filter(|s| !s.is_empty());
    let mut segs: Vec<&str> = Vec::new();
    let mut curr = root;
    for _ in 0..32 {
        match curr.kind() {
            "parenthesized_expression" => curr = curr.named_child(0)?,
            "identifier" => {
                segs.push(segment(curr)?);
                break;
            }
            "selector_expression" => {
                segs.push(segment(curr.child_by_field_name("field")?)?);
                curr = curr.child_by_field_name("operand")?;
            }
            _ => return None,
        }
    }
    segs.reverse();
    (!segs.is_empty()).then(|| segs.join("."))
}

fn extract_go_receiver(recv_list: Node<'_>, source: &str) -> Option<Recv> {
    let mut cursor = recv_list.walk();
    let param = recv_list
        .named_children(&mut cursor)
        .find(|c| c.kind() == "parameter_declaration")?;
    let var_name = param
        .child_by_field_name("name")
        .map(|n| text(n, source))
        .filter(|s| !s.is_empty() && *s != "_")
        .map(str::to_string);
    let ty_name = go_type_name(param.child_by_field_name("type")?, source, false)?;
    Some((var_name, ty_name))
}

/// Base type name of `T`, `*T` or `T[A]`; with `qualified`, also `pkg.T` (embedded fields).
fn go_type_name(mut node: Node<'_>, source: &str, qualified: bool) -> Option<String> {
    for _ in 0..16 {
        match node.kind() {
            "pointer_type" => node = node.named_child(0)?,
            "generic_type" => {
                node = node
                    .child_by_field_name("type")
                    .or_else(|| node.named_child(0))?;
            }
            "type_identifier" | "identifier" => {
                let name = text(node, source);
                return (!name.is_empty()).then(|| name.to_string());
            }
            "qualified_type" if qualified => {
                let pkg = text(node.child_by_field_name("package")?, source);
                let name = text(node.child_by_field_name("name")?, source);
                return (!pkg.is_empty() && !name.is_empty()).then(|| format!("{pkg}.{name}"));
            }
            _ => return None,
        }
    }
    None
}

fn default_go_import_name(path: &str) -> &str {
    let is_number = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let mut segs = path.rsplit('/').filter(|s| !s.is_empty());
    let Some(last) = segs.next() else {
        return "";
    };
    // Major version suffix (`github.com/org/pkg/v2`) defaults to `pkg`.
    if last.strip_prefix('v').is_some_and(is_number) {
        if let Some(prev) = segs.next() {
            return prev;
        }
    }
    // gopkg.in style `yaml.v3` defaults to `yaml`.
    match last.rsplit_once(".v") {
        Some((prefix, version)) if !prefix.is_empty() && is_number(version) => prefix,
        _ => last,
    }
}

fn strip_go_quotes(raw: &str) -> &str {
    let trimmed = raw.trim();
    ['"', '`']
        .into_iter()
        .find_map(|q| trimmed.strip_prefix(q)?.strip_suffix(q))
        .unwrap_or(trimmed)
}

fn is_go_exported(name: &str) -> bool {
    name.chars().next().is_some_and(char::is_uppercase)
}
