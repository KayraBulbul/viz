use crate::analyze::odin::FILE_PRIVATE;
use crate::analyze::{
    define_type, join_dot, named_child_of_kind, named_children, node_text, qualify, strip_quotes,
    text, ExtractedFile, ImportKind, LanguageExtractor, RawCall, RawDef, RawImport,
    MAX_QUALIFIED_SCOPES,
};
use crate::schema::{Language, SymbolKind};
use std::collections::{HashMap, HashSet};
use tree_sitter::{Node, Tree, TreeCursor};

pub struct LuaExtractor;

impl LanguageExtractor for LuaExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_lua::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        let root = tree.root_node();
        let mut ctx = ExtractCtx {
            source,
            out: ExtractedFile::new(path, Language::Lua, source),
            cursor: root.walk(),
            stack: vec![Walk::Enter(root)],
            scopes: Vec::new(),
            fn_ranges: Vec::new(),
            table_owners: HashMap::new(),
            seen_synth_reqs: HashSet::new(),
            bound: HashMap::new(),
            factory: None,
        };
        while let Some(event) = ctx.stack.pop() {
            match event {
                Walk::Enter(node) => ctx.handle_node(node),
                Walk::Pair { stmt, var, expr } => {
                    if !ctx.handle_assign_pair(stmt, var, expr) {
                        ctx.stack.push(Walk::Enter(expr));
                        ctx.stack.push(Walk::Enter(var));
                    }
                }
                Walk::Leave { scopes, fn_ranges } => {
                    ctx.scopes.truncate(scopes);
                    ctx.fn_ranges.truncate(fn_ranges);
                }
            }
        }
        ctx.out
    }
}

enum Walk<'a> {
    Enter(Node<'a>),
    /// One `var = expr` pair of a multi-assignment `stmt`.
    Pair {
        stmt: Node<'a>,
        var: Node<'a>,
        expr: Node<'a>,
    },
    /// Closes a frame opened by `open_frame`: restores the stack lengths recorded then.
    Leave {
        scopes: usize,
        fn_ranges: usize,
    },
}

struct ExtractCtx<'a> {
    source: &'a str,
    out: ExtractedFile,
    cursor: TreeCursor<'a>,
    stack: Vec<Walk<'a>>,
    scopes: Vec<String>,
    /// Byte ranges of the enclosing function bodies; empty at module level.
    fn_ranges: Vec<(usize, usize)>,
    /// Maps a table constructor's node `id()` to its owning table name
    /// (e.g. `"M"`, `"M.sub"`, `"default"`).
    table_owners: HashMap<usize, String>,
    /// Deduplicates synthetic `__req__:<spec>` imports for inline `require("x").fn()` calls.
    seen_synth_reqs: HashSet<String>,
    /// Index in `out.imports` of the module (or part of one) each name was last bound to.
    bound: HashMap<&'a str, usize>,
    /// Start of the function the file returns, whose own `return` is what `require("x")()` gives.
    factory: Option<usize>,
}

impl<'a> ExtractCtx<'a> {
    fn push_children(&mut self, node: Node<'a>) {
        let base = self.stack.len();
        let children = node.named_children(&mut self.cursor);
        self.stack.extend(children.map(Walk::Enter));
        self.stack[base..].reverse();
    }

    fn open_frame(&mut self) {
        self.stack.push(Walk::Leave {
            scopes: self.scopes.len(),
            fn_ranges: self.fn_ranges.len(),
        });
    }

    /// Descends into a function body; `scope` is the name its contents are qualified under.
    fn enter_fn(&mut self, func: Node<'a>, scope: Option<String>) {
        self.open_frame();
        self.fn_ranges.push((func.start_byte(), func.end_byte()));
        self.scopes.extend(scope);
        self.push_children(func);
    }

    /// Descends into a table constructor whose fields are owned by `owner`.
    fn enter_table(&mut self, table: Node<'a>, owner: String, scope: String) {
        define_type(&mut self.out.defined_types, "", &owner);
        self.table_owners.insert(table.id(), owner);
        self.open_frame();
        self.scopes.push(scope);
        self.push_children(table);
    }

    fn handle_node(&mut self, node: Node<'a>) {
        match node.kind() {
            "function_declaration" if self.handle_function_decl(node) => return,
            "assignment_statement" if self.handle_assignment(node) => return,
            "field" if self.handle_table_field(node) => return,
            "return_statement" if self.handle_return_statement(node) => return,
            "variable_declaration" if self.fn_ranges.is_empty() => self.mark_locals(node),
            // Anonymous callback: its range keeps inner local functions from leaking out.
            "function_definition" => return self.enter_fn(node, None),
            "function_call" => self.record_function_call(node),
            _ => {}
        }
        self.push_children(node);
    }

    /// Records the names that `local a, b` or `local a, b = ...` declares for this file only.
    fn mark_locals(&mut self, declaration: Node<'a>) {
        let Some(inner) = declaration.named_child(0) else {
            return;
        };
        let vars = named_child_of_kind(inner, "variable_list").unwrap_or(inner);
        for var in named_children(vars) {
            let name = text(var, self.source);
            define_type(&mut self.out.defined_types, FILE_PRIVATE, name);
        }
    }

    fn handle_function_decl(&mut self, node: Node<'a>) -> bool {
        let is_local = node.child(0).is_some_and(|c| c.kind() == "local");
        node.child_by_field_name("name")
            .is_some_and(|target| self.define_fn(node, node, target, is_local))
    }

    /// Defines the function `func` bound to `target` (`f`, `M.f` or `M:f`) and descends into it.
    fn define_fn(
        &mut self,
        span: Node<'a>,
        func: Node<'a>,
        target: Node<'a>,
        is_local: bool,
    ) -> bool {
        let Some((name, container, kind)) = fn_target(target, self.source) else {
            return false;
        };
        if let Some(owner) = &container {
            if self.fn_ranges.is_empty() {
                define_type(&mut self.out.defined_types, "", owner);
            }
            // The def itself is qualified under its owner table.
            self.scopes.push(owner.clone());
        }
        // `local f` may come before `f = function() end`.
        let private = || self.out.defined_types.get(FILE_PRIVATE);
        let is_local = is_local || private().is_some_and(|names| names.contains(name));
        let is_exported = !is_local || container.is_some();
        self.push_def(span, func, name, kind, container.clone(), is_exported);
        let scope = match container {
            Some(owner) => {
                self.scopes.pop();
                format!("{owner}.{name}")
            }
            None => name.to_string(),
        };
        self.enter_fn(func, Some(scope));
        true
    }

    fn handle_assignment(&mut self, node: Node<'a>) -> bool {
        let list = |kind| named_child_of_kind(node, kind).map(named_children);
        let (Some(vars), Some(exprs)) = (list("variable_list"), list("expression_list")) else {
            return false;
        };

        // `local ok, m = pcall(require, "x")`
        if let ([_, var], [expr]) = (&vars[..], &exprs[..]) {
            let module = text(*var, self.source);
            let spec = extract_lua_pcall_require(unwrap_lua_expr(*expr), self.source);
            if let Some(spec) = spec.filter(|_| var.kind() == "identifier" && !module.is_empty()) {
                self.push_import(module, None, spec, false, true);
                return true;
            }
        }
        if let ([var], [expr]) = (&vars[..], &exprs[..]) {
            return self.handle_assign_pair(node, *var, *expr);
        }
        // Multi-variable assignment: defer each pair as its own event so `require(...)` imports,
        // `function() ... end` definitions and arbitrary calls are ALL handled without dropping
        // siblings or corrupting scopes.
        if vars.len() > 1 && !exprs.is_empty() {
            let pairs = vars.len().min(exprs.len());
            let extra = exprs[pairs..].iter().rev().map(|&e| Walk::Enter(e));
            self.stack.extend(extra);
            let pair = |i: usize| Walk::Pair {
                stmt: node,
                var: vars[i],
                expr: exprs[i],
            };
            self.stack.extend((0..pairs).rev().map(pair));
            return true;
        }
        false
    }

    fn handle_assign_pair(&mut self, stmt: Node<'a>, var: Node<'a>, raw_val: Node<'a>) -> bool {
        let val = unwrap_lua_expr(raw_val);

        // `local mod = require("a.b")` or `local fn = require("a.b").fn`
        if self.record_require_binding(var, val) {
            return true;
        }

        // Table property export by reference: `M.lf = lf`, `M.alias = M.f`, `M.f = impl.f`,
        // `M.sub = require("sub")`, `M.fn = require("x").go`.
        if var.kind() == "dot_index_expression" && self.fn_ranges.is_empty() {
            let owner = var
                .child_by_field_name("table")
                .and_then(|t| extract_lua_path(t, self.source));
            let field = var
                .child_by_field_name("field")
                .map(|f| text(f, self.source))
                .filter(|f| !f.is_empty());
            if let (Some(owner), Some(field)) = (owner, field) {
                if self.record_export_ref(&owner, field, val) {
                    return true;
                }
            }
        }

        match val.kind() {
            // `local f = function() ... end` or `M.foo = function() ... end`
            "function_definition" => {
                let is_local = stmt
                    .parent()
                    .is_some_and(|p| p.kind() == "variable_declaration");
                return self.define_fn(stmt, val, var, is_local);
            }
            // Top-level table literal: `local M = { foo = function() ... end }`
            "table_constructor" if self.fn_ranges.is_empty() => {
                if let Some(name) = extract_lua_path(var, self.source) {
                    self.enter_table(val, name.clone(), name);
                    return true;
                }
            }
            _ => {}
        }
        false
    }

    fn handle_table_field(&mut self, node: Node<'a>) -> bool {
        let Some(owner) = node
            .parent()
            .filter(|p| p.kind() == "table_constructor")
            .and_then(|p| self.table_owners.get(&p.id()))
            .cloned()
        else {
            return false;
        };
        let (Some(name_node), Some(raw_val)) = (
            node.child_by_field_name("name"),
            node.child_by_field_name("value"),
        ) else {
            return false;
        };
        let name = strip_lua_quotes(node_text(name_node, self.source));
        if name.is_empty() {
            return false;
        }
        let val = unwrap_lua_expr(raw_val);

        if val.kind() == "function_definition" {
            self.push_def(node, val, name, SymbolKind::Method, Some(owner), true);
            self.enter_fn(val, Some(name.to_string()));
        } else if val.kind() == "table_constructor" && self.scopes.len() < MAX_QUALIFIED_SCOPES {
            self.enter_table(val, format!("{owner}.{name}"), name.to_string());
        } else {
            // Export by reference inside returned/owned table:
            // `return { a = a }`, `M.n = { r = require("x"), f = require("x").go, g = impl.g }`.
            return self.record_export_ref(&owner, name, val);
        }
        true
    }

    /// Records `owner.field = <val>` as a re-export when `val` names something importable.
    fn record_export_ref(&mut self, owner: &str, field: &str, val: Node<'a>) -> bool {
        let target = if let Some(spec) = extract_lua_require(val, self.source) {
            (None, spec.to_string())
        } else if let Some((spec, orig)) = extract_lua_require_member(val, self.source) {
            (Some(orig.to_string()), spec.to_string())
        } else {
            let path = match val.kind() {
                "dot_index_expression" => extract_lua_path(val, self.source),
                "identifier" => Some(text(val, self.source).to_string()).filter(|p| !p.is_empty()),
                _ => None,
            };
            let Some(path) = path else {
                return false;
            };
            (Some(path), String::new())
        };
        define_type(&mut self.out.defined_types, "", owner);
        let (imported_name, source_hint) = target;
        let local_name = format!("{owner}.{field}");
        self.push_import(
            &local_name,
            imported_name.as_deref(),
            &source_hint,
            true,
            true,
        );
        true
    }

    fn record_require_binding(&mut self, var: Node<'a>, val: Node<'a>) -> bool {
        let name = text(var, self.source);
        if var.kind() != "identifier" || name.is_empty() {
            return false;
        }
        let factory = call_target(val).and_then(|f| extract_lua_require(f, self.source));
        let (imported, spec) = if let Some(spec) = extract_lua_require(val, self.source) {
            (None, spec)
        } else if let Some((spec, orig)) = extract_lua_require_member(val, self.source) {
            (Some(orig), spec)
        } else if let Some(spec) = factory {
            (Some("()"), spec)
        } else {
            self.bound.remove(name);
            return self.record_alias(name, val);
        };
        self.bound.insert(name, self.out.imports.len());
        self.push_import(name, imported, spec, false, imported != Some(name));
        factory.is_none() // The arguments of `require("x")(...)` are still to be visited.
    }

    /// `local eq = t.eq`: binds `name` to what it names in the module that `t` is bound to, or in
    /// this file's own table `t`.
    fn record_alias(&mut self, name: &'a str, val: Node<'a>) -> bool {
        let Some(path) = extract_lua_path(val, self.source) else {
            return false;
        };
        let (root, field) = path.split_once('.').unwrap_or((&path, ""));
        let tables = self.out.defined_types.get("");
        let (member, spec) = if let Some(&i) = self.bound.get(root) {
            let module = &self.out.imports[i];
            let within = module.imported_name.as_deref().unwrap_or("");
            (join_dot(within, field), module.source_hint.clone())
        } else if tables.is_some_and(|tables| tables.contains(root)) {
            (path, String::new())
        } else {
            return false;
        };
        self.bound.insert(name, self.out.imports.len());
        self.push_import(name, Some(&member), &spec, false, true);
        true
    }

    fn handle_return_statement(&mut self, node: Node<'a>) -> bool {
        // Only record what the module returns (`return M` or `return { ... }`), or what the
        // function it returns does (`return function() ... return M end`).
        let of_factory = matches!(self.fn_ranges[..], [(start, _)] if self.factory == Some(start));
        if !self.fn_ranges.is_empty() && !of_factory {
            return false;
        }
        let list = named_child_of_kind(node, "expression_list");
        let Some(first) = list.and_then(|l| l.named_child(0)) else {
            return false;
        };
        let val = unwrap_lua_expr(first);
        match val.kind() {
            "identifier" => {
                let ident = text(val, self.source);
                if !ident.is_empty() {
                    let returned = if of_factory { "default.()" } else { "default" };
                    self.push_import(returned, Some(ident), "", true, true);
                }
            }
            _ if of_factory => return false,
            "function_definition" => {
                self.factory = Some(val.start_byte());
                return false;
            }
            "table_constructor" => self.enter_table(val, "default".into(), "default".into()),
            _ => {
                let Some(spec) = extract_lua_require(val, self.source) else {
                    return false;
                };
                self.push_import("default", None, spec, true, false);
            }
        }
        true
    }

    /// The import is a module import unless a symbol (`imported_name`) is picked out of it.
    fn push_import(
        &mut self,
        local_name: &str,
        imported_name: Option<&str>,
        source_hint: &str,
        is_reexport: bool,
        is_aliased: bool,
    ) {
        self.out.imports.push(RawImport {
            local_name: local_name.to_string(),
            imported_name: imported_name.map(str::to_string),
            source_hint: source_hint.to_string(),
            kind: match imported_name {
                Some(_) => ImportKind::Symbol,
                None => ImportKind::Module,
            },
            is_reexport,
            is_aliased,
            ..Default::default()
        });
    }

    fn record_function_call(&mut self, node: Node<'a>) {
        // Skip standalone `require("...")` used as import target in `require("a.b").fn()`.
        if extract_lua_require(node, self.source).is_some() {
            return;
        }
        let Some(func) = node.child_by_field_name("name").map(unwrap_lua_expr) else {
            return;
        };
        let (name_node, separator) = match func.kind() {
            "identifier" => {
                let name = text(func, self.source).to_string();
                return self.push_call(node, func, None, name, false);
            }
            "dot_index_expression" => (func.child_by_field_name("field"), '.'),
            "method_index_expression" => (func.child_by_field_name("method"), ':'),
            _ => return,
        };
        let Some(name_node) = name_node else {
            return;
        };
        let name = text(name_node, self.source);
        let table = func.child_by_field_name("table").map(unwrap_lua_expr);
        let (qualifier, raw_target) =
            if let Some(spec) = table.and_then(|t| extract_lua_require(t, self.source)) {
                let synth = format!("__req__:{spec}");
                if self.seen_synth_reqs.insert(synth.clone()) {
                    self.push_import(&synth, None, spec, false, true);
                }
                (Some(synth), format!("require(\"{spec}\"){separator}{name}"))
            } else {
                let qualifier = table.and_then(|t| extract_lua_path(t, self.source));
                let raw_target = format!("{}{separator}{name}", qualifier.as_deref().unwrap_or(""));
                (qualifier, raw_target)
            };
        self.push_call(node, name_node, qualifier, raw_target, true);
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
        self.out.calls.push(RawCall::new(
            name_node,
            call.start_byte(),
            callee_name.to_string(),
            qualifier,
            raw_target,
            is_method_call,
        ));
    }

    fn takes_self(&self, func: Node<'a>) -> bool {
        let field = |name| func.child_by_field_name(name);
        let first_param = field("parameters").and_then(|params| params.named_child(0));
        field("name").is_some_and(|name| name.kind() == "method_index_expression")
            || first_param.is_some_and(|param| text(param, self.source) == "self")
    }

    /// `span_node` gives the def's position and signature start, `fn_node` its body and byte range.
    fn push_def(
        &mut self,
        span_node: Node<'a>,
        fn_node: Node<'a>,
        name: &str,
        kind: SymbolKind,
        container: Option<String>,
        is_exported: bool,
    ) {
        let qualified_name = qualify(&self.scopes, ".", name);

        self.out.defs.push(RawDef {
            name: name.to_string(),
            qualified_name,
            container,
            lexical_parent_range: self.fn_ranges.last().copied(),
            kind,
            is_exported,
            takes_self: self.takes_self(fn_node),
            is_main: fn_node.kind() == "function_declaration"
                && kind == SymbolKind::Function
                && name == "main"
                && self.scopes.is_empty(),
            ..RawDef::of_function(self.source, span_node, fn_node)
        });
    }
}

/// Splits the name a function is bound to into `(name, owner_table, kind)`.
fn fn_target<'a>(
    target: Node<'_>,
    source: &'a str,
) -> Option<(&'a str, Option<String>, SymbolKind)> {
    let (name_node, kind) = match target.kind() {
        "identifier" => (target, SymbolKind::Function),
        "dot_index_expression" => (target.child_by_field_name("field")?, SymbolKind::Method),
        "method_index_expression" => (target.child_by_field_name("method")?, SymbolKind::Method),
        _ => return None,
    };
    let name = text(name_node, source);
    let owner = target
        .child_by_field_name("table")
        .and_then(|t| extract_lua_path(t, source));
    (!name.is_empty()).then_some((name, owner, kind))
}

fn unwrap_lua_expr(mut node: Node<'_>) -> Node<'_> {
    for _ in 0..16 {
        let inner = node.named_child(0);
        match inner.filter(|_| node.kind() == "parenthesized_expression") {
            Some(inner) => node = inner,
            None => break,
        }
    }
    node
}

/// Dotted path of `a.b.c` (identifiers and field accesses only).
fn extract_lua_path(root: Node<'_>, source: &str) -> Option<String> {
    let segment = |node| Some(text(node, source)).filter(|s| !s.is_empty());
    let mut segs: Vec<&str> = Vec::new();
    let mut curr = unwrap_lua_expr(root);
    for _ in 0..32 {
        match curr.kind() {
            "identifier" => {
                segs.push(segment(curr)?);
                break;
            }
            "dot_index_expression" => {
                segs.push(segment(curr.child_by_field_name("field")?)?);
                curr = unwrap_lua_expr(curr.child_by_field_name("table")?);
            }
            _ => return None,
        }
    }
    segs.reverse();
    Some(segs.join("."))
}

/// What the call `node` calls.
fn call_target(node: Node<'_>) -> Option<Node<'_>> {
    let name = node.child_by_field_name("name")?;
    (node.kind() == "function_call").then(|| unwrap_lua_expr(name))
}

/// The arguments of `callee(...)` when `node` is a call of the plain identifier `callee`.
fn call_args<'t>(node: Node<'t>, source: &str, callee: &str) -> Option<Node<'t>> {
    if node.kind() != "function_call" {
        return None;
    }
    let name = node.child_by_field_name("name")?;
    if name.kind() != "identifier" || text(name, source) != callee {
        return None;
    }
    node.child_by_field_name("arguments")
}

fn lua_string<'a>(node: Node<'_>, source: &'a str) -> Option<&'a str> {
    let spec = strip_lua_quotes(node_text(node, source));
    (node.kind() == "string" && !spec.is_empty()).then_some(spec)
}

/// `pcall(require, "x")` -> `x`
fn extract_lua_pcall_require<'a>(node: Node<'_>, source: &'a str) -> Option<&'a str> {
    let args = call_args(node, source, "pcall")?;
    let (first, second) = (args.named_child(0)?, args.named_child(1)?);
    if first.kind() != "identifier" || text(first, source) != "require" {
        return None;
    }
    lua_string(second, source)
}

/// `require("x")` or `require "x"` -> `x`
fn extract_lua_require<'a>(node: Node<'_>, source: &'a str) -> Option<&'a str> {
    let args = call_args(node, source, "require")?;
    let arg = if args.kind() == "string" {
        args
    } else {
        args.named_child(0)?
    };
    lua_string(arg, source)
}

/// `require("x").name` -> `(x, name)`
fn extract_lua_require_member<'a>(node: Node<'_>, source: &'a str) -> Option<(&'a str, &'a str)> {
    if node.kind() != "dot_index_expression" {
        return None;
    }
    let table = unwrap_lua_expr(node.child_by_field_name("table")?);
    let spec = extract_lua_require(table, source)?;
    let field = text(node.child_by_field_name("field")?, source);
    (!field.is_empty()).then_some((spec, field))
}

fn strip_lua_quotes(raw: &str) -> &str {
    let long = raw
        .trim()
        .strip_prefix("[[")
        .and_then(|s| s.strip_suffix("]]"));
    long.unwrap_or_else(|| strip_quotes(raw, &['"', '\'']))
}
