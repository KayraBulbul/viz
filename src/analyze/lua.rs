use crate::analyze::{
    format_signature, line_count, node_text, ExtractedFile, ImportKind, LanguageExtractor, RawCall,
    RawDef, RawImport,
};
use crate::schema::{Language, SymbolKind};
use std::collections::{HashMap, HashSet};
use tree_sitter::{Node, Tree};

pub struct LuaExtractor;

const MAX_QUALIFIED_SCOPES: usize = 12;

impl LanguageExtractor for LuaExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_lua::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        let mut ctx = ExtractCtx {
            source,
            defs: Vec::new(),
            imports: Vec::new(),
            calls: Vec::new(),
            defined_types: HashMap::new(),
            scopes: Vec::new(),
            container_stack: Vec::new(),
            fn_ranges: Vec::new(),
            table_owners: HashMap::new(),
            seen_synth_reqs: HashSet::new(),
        };
        ctx.walk_iterative(tree.root_node());
        ExtractedFile {
            path: path.to_string(),
            language: Language::Lua,
            defs: ctx.defs,
            imports: ctx.imports,
            calls: ctx.calls,
            class_bases: HashMap::new(),
            defined_types: ctx.defined_types,
            declared_mods: Vec::new(),
            package_name: None,
            allow_module_entry: true,
            line_count: line_count(source),
        }
    }
}

enum WalkEvent<'a> {
    Enter(Node<'a>),
    EnterAssignPair {
        stmt: Node<'a>,
        var: Node<'a>,
        expr: Node<'a>,
        is_local: bool,
    },
    PopScope,
    PopContainer,
    PopFnRange,
}

struct ExtractCtx<'a> {
    source: &'a str,
    defs: Vec<RawDef>,
    imports: Vec<RawImport>,
    calls: Vec<RawCall>,
    defined_types: HashMap<String, HashSet<String>>,
    scopes: Vec<String>,
    container_stack: Vec<Option<String>>,
    fn_ranges: Vec<(usize, usize)>,
    /// Maps a top-level `table_constructor` AST node's `id()` to its owning table name
    /// (e.g. `"M"`, `"M.sub"`, `"default"`).
    table_owners: HashMap<usize, String>,
    /// Deduplicates synthetic `__req__:<spec>` imports for inline `require("x").fn()` calls.
    seen_synth_reqs: HashSet<String>,
}

impl<'a> ExtractCtx<'a> {
    fn walk_iterative(&mut self, root: Node<'a>) {
        let mut stack = vec![WalkEvent::Enter(root)];
        while let Some(event) = stack.pop() {
            match event {
                WalkEvent::PopScope => {
                    self.scopes.pop();
                }
                WalkEvent::PopContainer => {
                    self.container_stack.pop();
                }
                WalkEvent::PopFnRange => {
                    self.fn_ranges.pop();
                }
                WalkEvent::EnterAssignPair {
                    stmt,
                    var,
                    expr,
                    is_local,
                } => {
                    if !self.handle_assign_pair(stmt, var, expr, is_local, &mut stack) {
                        stack.push(WalkEvent::Enter(expr));
                        stack.push(WalkEvent::Enter(var));
                    }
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
            "function_declaration" => {
                self.handle_function_decl(node, stack);
            }
            "assignment_statement" => {
                if !self.handle_assignment(node, stack) {
                    self.push_children(node, stack);
                }
            }
            "field" => {
                if !self.handle_table_field(node, stack) {
                    self.push_children(node, stack);
                }
            }
            "return_statement" => {
                if !self.handle_return_statement(node, stack) {
                    self.push_children(node, stack);
                }
            }
            "function_definition" => {
                // Anonymous callback: push `fn_ranges` so inner local functions don't leak out.
                self.fn_ranges.push((node.start_byte(), node.end_byte()));
                self.container_stack.push(None);
                stack.push(WalkEvent::PopContainer);
                stack.push(WalkEvent::PopFnRange);
                self.push_children(node, stack);
            }
            "function_call" => {
                self.record_function_call(node);
                self.push_children(node, stack);
            }
            _ => self.push_children(node, stack),
        }
    }

    fn handle_function_decl(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        let Some(name_node) = node.child_by_field_name("name") else {
            self.push_children(node, stack);
            return;
        };
        let is_local = has_local_keyword(node, self.source);
        let (name, container, kind) = match name_node.kind() {
            "identifier" => {
                let n = node_text(name_node, self.source).trim().to_string();
                (n, None, SymbolKind::Function)
            }
            "dot_index_expression" => {
                let Some(field) = name_node.child_by_field_name("field") else {
                    self.push_children(node, stack);
                    return;
                };
                let n = node_text(field, self.source).trim().to_string();
                let table = name_node
                    .child_by_field_name("table")
                    .and_then(|t| extract_lua_path(t, self.source));
                (n, table, SymbolKind::Method)
            }
            "method_index_expression" => {
                let Some(method) = name_node.child_by_field_name("method") else {
                    self.push_children(node, stack);
                    return;
                };
                let n = node_text(method, self.source).trim().to_string();
                let table = name_node
                    .child_by_field_name("table")
                    .and_then(|t| extract_lua_path(t, self.source));
                (n, table, SymbolKind::Method)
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

        if let Some(ref tbl) = container {
            if self.fn_ranges.is_empty() {
                self.defined_types
                    .entry(String::new())
                    .or_default()
                    .insert(tbl.clone());
            }
        }

        let is_exported = !is_local || container.is_some();
        let is_main = kind == SymbolKind::Function && name == "main" && self.scopes.is_empty();
        let qual_scope = match &container {
            Some(c) => format!("{c}.{name}"),
            None => name.clone(),
        };

        if let Some(ref c) = container {
            self.scopes.push(c.clone());
        }
        self.push_def(
            node,
            node,
            &name,
            kind,
            container.clone(),
            is_exported,
            is_main,
        );
        if container.is_some() {
            self.scopes.pop();
        }

        self.scopes.push(qual_scope);
        self.container_stack.push(container);
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
        stack.push(WalkEvent::PopFnRange);
        stack.push(WalkEvent::PopContainer);
        stack.push(WalkEvent::PopScope);
        self.push_children(node, stack);
    }

    fn handle_assignment(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) -> bool {
        let mut cursor = node.walk();
        let mut var_list = None;
        let mut expr_list = None;
        for child in node.named_children(&mut cursor) {
            match child.kind() {
                "variable_list" => var_list = Some(child),
                "expression_list" => expr_list = Some(child),
                _ => {}
            }
        }
        let (Some(vl), Some(el)) = (var_list, expr_list) else {
            return false;
        };
        let vars: Vec<Node<'a>> = vl.named_children(&mut vl.walk()).collect();
        let exprs: Vec<Node<'a>> = el.named_children(&mut el.walk()).collect();
        let is_local = node
            .parent()
            .is_some_and(|p| p.kind() == "variable_declaration");

        // `local ok, m = pcall(require, "x")`
        if vars.len() == 2 && exprs.len() == 1 && vars[1].kind() == "identifier" {
            if let Some(spec) = extract_lua_pcall_require(unwrap_lua_expr(exprs[0]), self.source) {
                let mod_var = node_text(vars[1], self.source).trim().to_string();
                if !mod_var.is_empty() {
                    self.imports.push(RawImport {
                        local_name: mod_var,
                        imported_name: None,
                        source_hint: spec,
                        kind: ImportKind::Module,
                        relative_dots: 0,
                        module_scope: String::new(),
                        is_reexport: false,
                        is_aliased: true,
                    });
                    return true;
                }
            }
        }

        if vars.len() == 1 && exprs.len() == 1 {
            return self.handle_assign_pair(node, vars[0], exprs[0], is_local, stack);
        }

        // Multi-variable assignment: defer each pair as its own WalkEvent so `require(...)`
        // imports, `function() ... end` definitions, and arbitrary call expressions are ALL
        // handled without dropping siblings or corrupting scopes.
        if vars.len() > 1 && !exprs.is_empty() {
            let pair_count = vars.len().min(exprs.len());
            for &extra_expr in exprs[pair_count..].iter().rev() {
                stack.push(WalkEvent::Enter(extra_expr));
            }
            for idx in (0..pair_count).rev() {
                stack.push(WalkEvent::EnterAssignPair {
                    stmt: node,
                    var: vars[idx],
                    expr: exprs[idx],
                    is_local,
                });
            }
            return true;
        }

        false
    }

    fn handle_assign_pair(
        &mut self,
        node: Node<'a>,
        var: Node<'a>,
        raw_val: Node<'a>,
        is_local: bool,
        stack: &mut Vec<WalkEvent<'a>>,
    ) -> bool {
        let val = unwrap_lua_expr(raw_val);

        // 1. `local mod = require("a.b")` or `local fn = require("a.b").fn`
        if self.try_record_lua_require_binding(var, val) {
            return true;
        }

        // 1b. Table property export by reference: `M.lf = lf`, `M.alias = M.f`, `M.f = impl.f`,
        // `M.sub = require("sub")`, `M.fn = require("x").go`.
        if var.kind() == "dot_index_expression" && self.fn_ranges.is_empty() {
            if let (Some(tbl), Some(field)) = (
                var.child_by_field_name("table")
                    .and_then(|t| extract_lua_path(t, self.source)),
                var.child_by_field_name("field")
                    .map(|f| node_text(f, self.source).trim().to_string())
                    .filter(|s| !s.is_empty()),
            ) {
                if self.try_record_lua_table_export_ref(&tbl, &field, val) {
                    return true;
                }
            }
        }

        // 2. `local f = function() ... end` or `M.foo = function() ... end`
        if val.kind() == "function_definition" {
            let (name, container, kind) = match var.kind() {
                "identifier" => {
                    let n = node_text(var, self.source).trim().to_string();
                    (n, None, SymbolKind::Function)
                }
                "dot_index_expression" => {
                    let Some(field) = var.child_by_field_name("field") else {
                        return false;
                    };
                    let n = node_text(field, self.source).trim().to_string();
                    let tbl = var
                        .child_by_field_name("table")
                        .and_then(|t| extract_lua_path(t, self.source));
                    (n, tbl, SymbolKind::Method)
                }
                _ => return false,
            };
            if name.is_empty() {
                return false;
            }
            if let Some(ref tbl) = container {
                if self.fn_ranges.is_empty() {
                    self.defined_types
                        .entry(String::new())
                        .or_default()
                        .insert(tbl.clone());
                }
            }
            let is_exported = !is_local || container.is_some();
            if let Some(ref c) = container {
                self.scopes.push(c.clone());
            }
            self.push_def(
                node,
                val,
                &name,
                kind,
                container.clone(),
                is_exported,
                false,
            );
            if container.is_some() {
                self.scopes.pop();
            }

            let scope_label = match &container {
                Some(c) => format!("{c}.{name}"),
                None => name,
            };
            self.scopes.push(scope_label);
            self.container_stack.push(container);
            self.fn_ranges.push((val.start_byte(), val.end_byte()));
            stack.push(WalkEvent::PopFnRange);
            stack.push(WalkEvent::PopContainer);
            stack.push(WalkEvent::PopScope);
            self.push_children(val, stack);
            return true;
        }

        // 3. Top-level table literal: `local M = { foo = function() ... end }`
        if val.kind() == "table_constructor" && self.fn_ranges.is_empty() {
            if let Some(tbl_name) = extract_lua_path(var, self.source) {
                self.defined_types
                    .entry(String::new())
                    .or_default()
                    .insert(tbl_name.clone());
                self.table_owners.insert(val.id(), tbl_name.clone());
                self.scopes.push(tbl_name);
                stack.push(WalkEvent::PopScope);
                self.push_children(val, stack);
                return true;
            }
        }

        false
    }

    fn handle_table_field(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) -> bool {
        let Some(parent_tbl) = node.parent().filter(|p| p.kind() == "table_constructor") else {
            return false;
        };
        let Some(owner) = self.table_owners.get(&parent_tbl.id()).cloned() else {
            return false;
        };
        let Some(name_node) = node.child_by_field_name("name") else {
            return false;
        };
        let Some(raw_val) = node.child_by_field_name("value") else {
            return false;
        };
        let name = strip_lua_quotes(node_text(name_node, self.source));
        if name.is_empty() {
            return false;
        }
        let val = unwrap_lua_expr(raw_val);

        if val.kind() == "function_definition" {
            self.push_def(
                node,
                val,
                &name,
                SymbolKind::Method,
                Some(owner.clone()),
                true,
                false,
            );
            self.scopes.push(name);
            self.container_stack.push(Some(owner));
            self.fn_ranges.push((val.start_byte(), val.end_byte()));
            stack.push(WalkEvent::PopFnRange);
            stack.push(WalkEvent::PopContainer);
            stack.push(WalkEvent::PopScope);
            self.push_children(val, stack);
            return true;
        }

        if val.kind() == "table_constructor" && self.scopes.len() < MAX_QUALIFIED_SCOPES {
            let nested = format!("{owner}.{name}");
            self.defined_types
                .entry(String::new())
                .or_default()
                .insert(nested.clone());
            self.table_owners.insert(val.id(), nested);
            self.scopes.push(name);
            stack.push(WalkEvent::PopScope);
            self.push_children(val, stack);
            return true;
        }

        // Export by reference inside returned/owned table:
        // `return { a = a }`, `M.n = { r = require("x"), f = require("x").go, g = impl.g }`.
        if self.try_record_lua_table_export_ref(&owner, &name, val) {
            return true;
        }

        false
    }

    fn try_record_lua_table_export_ref(&mut self, owner: &str, field: &str, val: Node<'a>) -> bool {
        if let Some(spec) = extract_lua_require(val, self.source) {
            self.defined_types
                .entry(String::new())
                .or_default()
                .insert(owner.to_string());
            self.imports.push(RawImport {
                local_name: format!("{owner}.{field}"),
                imported_name: None,
                source_hint: spec,
                kind: ImportKind::Module,
                relative_dots: 0,
                module_scope: String::new(),
                is_reexport: true,
                is_aliased: true,
            });
            return true;
        }
        if val.kind() == "dot_index_expression" {
            if let (Some(tbl), Some(rhs_field)) = (
                val.child_by_field_name("table"),
                val.child_by_field_name("field"),
            ) {
                if let Some(spec) = extract_lua_require(unwrap_lua_expr(tbl), self.source) {
                    let orig = node_text(rhs_field, self.source).trim().to_string();
                    if !orig.is_empty() {
                        self.defined_types
                            .entry(String::new())
                            .or_default()
                            .insert(owner.to_string());
                        self.imports.push(RawImport {
                            local_name: format!("{owner}.{field}"),
                            imported_name: Some(orig),
                            source_hint: spec,
                            kind: ImportKind::Symbol,
                            relative_dots: 0,
                            module_scope: String::new(),
                            is_reexport: true,
                            is_aliased: true,
                        });
                        return true;
                    }
                }
            }
            if let Some(rhs_path) = extract_lua_path(val, self.source) {
                self.defined_types
                    .entry(String::new())
                    .or_default()
                    .insert(owner.to_string());
                self.imports.push(RawImport {
                    local_name: format!("{owner}.{field}"),
                    imported_name: Some(rhs_path),
                    source_hint: String::new(),
                    kind: ImportKind::Symbol,
                    relative_dots: 0,
                    module_scope: String::new(),
                    is_reexport: true,
                    is_aliased: true,
                });
                return true;
            }
        }
        if val.kind() == "identifier" {
            let target = node_text(val, self.source).trim().to_string();
            if !target.is_empty() {
                self.defined_types
                    .entry(String::new())
                    .or_default()
                    .insert(owner.to_string());
                self.imports.push(RawImport {
                    local_name: format!("{owner}.{field}"),
                    imported_name: Some(target),
                    source_hint: String::new(),
                    kind: ImportKind::Symbol,
                    relative_dots: 0,
                    module_scope: String::new(),
                    is_reexport: true,
                    is_aliased: true,
                });
                return true;
            }
        }
        false
    }

    fn try_record_lua_require_binding(&mut self, var: Node<'a>, val: Node<'a>) -> bool {
        if var.kind() != "identifier" {
            return false;
        }
        let var_name = node_text(var, self.source).trim().to_string();
        if var_name.is_empty() {
            return false;
        }
        if let Some(spec) = extract_lua_require(val, self.source) {
            self.imports.push(RawImport {
                local_name: var_name,
                imported_name: None,
                source_hint: spec,
                kind: ImportKind::Module,
                relative_dots: 0,
                module_scope: String::new(),
                is_reexport: false,
                is_aliased: true,
            });
            return true;
        }
        if val.kind() == "dot_index_expression" {
            if let (Some(tbl), Some(field)) = (
                val.child_by_field_name("table"),
                val.child_by_field_name("field"),
            ) {
                if let Some(spec) = extract_lua_require(unwrap_lua_expr(tbl), self.source) {
                    let orig = node_text(field, self.source).trim().to_string();
                    if !orig.is_empty() {
                        self.imports.push(RawImport {
                            local_name: var_name.clone(),
                            imported_name: Some(orig.clone()),
                            source_hint: spec,
                            kind: ImportKind::Symbol,
                            relative_dots: 0,
                            module_scope: String::new(),
                            is_reexport: false,
                            is_aliased: var_name != orig,
                        });
                        return true;
                    }
                }
            }
        }
        false
    }

    fn handle_return_statement(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) -> bool {
        // Only record top-level module return (`return M` or `return { ... }`).
        if !self.fn_ranges.is_empty() {
            return false;
        }
        let mut cursor = node.walk();
        let expr_list = node
            .named_children(&mut cursor)
            .find(|c| c.kind() == "expression_list");
        let Some(el) = expr_list else {
            return false;
        };
        let Some(first) = el.named_children(&mut el.walk()).next() else {
            return false;
        };
        let val = unwrap_lua_expr(first);
        if val.kind() == "identifier" {
            let ident = node_text(val, self.source).trim();
            if !ident.is_empty() {
                self.imports.push(RawImport {
                    local_name: "default".to_string(),
                    imported_name: Some(ident.to_string()),
                    source_hint: String::new(),
                    kind: ImportKind::Symbol,
                    relative_dots: 0,
                    module_scope: String::new(),
                    is_reexport: true,
                    is_aliased: true,
                });
            }
            return true;
        }
        if val.kind() == "table_constructor" {
            self.defined_types
                .entry(String::new())
                .or_default()
                .insert("default".to_string());
            self.table_owners.insert(val.id(), "default".to_string());
            self.scopes.push("default".to_string());
            stack.push(WalkEvent::PopScope);
            self.push_children(val, stack);
            return true;
        }
        if let Some(spec) = extract_lua_require(val, self.source) {
            self.imports.push(RawImport {
                local_name: "default".to_string(),
                imported_name: Some("default".to_string()),
                source_hint: spec,
                kind: ImportKind::Symbol,
                relative_dots: 0,
                module_scope: String::new(),
                is_reexport: true,
                is_aliased: false,
            });
            return true;
        }
        false
    }

    fn record_function_call(&mut self, node: Node<'a>) {
        // Skip standalone `require("...")` used as import target in `require("a.b").fn()`.
        if extract_lua_require(node, self.source).is_some() {
            return;
        }
        let Some(raw_name) = node.child_by_field_name("name") else {
            return;
        };
        let func = unwrap_lua_expr(raw_name);

        let (callee_name, qualifier, raw_target, is_method_call, pos) = match func.kind() {
            "identifier" => {
                let name = node_text(func, self.source).trim().to_string();
                (name.clone(), None, name, false, func.start_position())
            }
            "dot_index_expression" => {
                let Some(field) = func.child_by_field_name("field") else {
                    return;
                };
                let name = node_text(field, self.source).trim().to_string();
                let tbl_node = func.child_by_field_name("table").map(unwrap_lua_expr);
                if let Some(spec) = tbl_node.and_then(|t| extract_lua_require(t, self.source)) {
                    let synth = format!("__req__:{spec}");
                    if self.seen_synth_reqs.insert(synth.clone()) {
                        self.imports.push(RawImport {
                            local_name: synth.clone(),
                            imported_name: None,
                            source_hint: spec.clone(),
                            kind: ImportKind::Module,
                            relative_dots: 0,
                            module_scope: String::new(),
                            is_reexport: false,
                            is_aliased: true,
                        });
                    }
                    (
                        name.clone(),
                        Some(synth),
                        format!("require(\"{spec}\").{name}"),
                        true,
                        field.start_position(),
                    )
                } else {
                    let qual = tbl_node.and_then(|t| extract_lua_path(t, self.source));
                    let raw = match &qual {
                        Some(q) => format!("{q}.{name}"),
                        None => format!(".{name}"),
                    };
                    (name, qual, raw, true, field.start_position())
                }
            }
            "method_index_expression" => {
                let Some(method) = func.child_by_field_name("method") else {
                    return;
                };
                let name = node_text(method, self.source).trim().to_string();
                let tbl_node = func.child_by_field_name("table").map(unwrap_lua_expr);
                if let Some(spec) = tbl_node.and_then(|t| extract_lua_require(t, self.source)) {
                    let synth = format!("__req__:{spec}");
                    if self.seen_synth_reqs.insert(synth.clone()) {
                        self.imports.push(RawImport {
                            local_name: synth.clone(),
                            imported_name: None,
                            source_hint: spec.clone(),
                            kind: ImportKind::Module,
                            relative_dots: 0,
                            module_scope: String::new(),
                            is_reexport: false,
                            is_aliased: true,
                        });
                    }
                    (
                        name.clone(),
                        Some(synth),
                        format!("require(\"{spec}\"):{name}"),
                        true,
                        method.start_position(),
                    )
                } else {
                    let qual = tbl_node.and_then(|t| extract_lua_path(t, self.source));
                    let raw = match &qual {
                        Some(q) => format!("{q}:{name}"),
                        None => format!(":{name}"),
                    };
                    (name, qual, raw, true, method.start_position())
                }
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
            signature: format_signature(sig_source, false),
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

fn unwrap_lua_expr(mut node: Node<'_>) -> Node<'_> {
    for _ in 0..16 {
        if node.kind() == "parenthesized_expression" {
            if let Some(inner) = node.named_child(0) {
                node = inner;
                continue;
            }
        }
        break;
    }
    node
}

fn extract_lua_path(root: Node<'_>, source: &str) -> Option<String> {
    let mut segs: Vec<String> = Vec::new();
    let mut curr = unwrap_lua_expr(root);
    for _ in 0..32 {
        match curr.kind() {
            "identifier" => {
                let text = node_text(curr, source).trim();
                if text.is_empty() {
                    return None;
                }
                segs.push(text.to_string());
                break;
            }
            "dot_index_expression" => {
                let field = curr.child_by_field_name("field")?;
                let text = node_text(field, source).trim();
                if text.is_empty() {
                    return None;
                }
                segs.push(text.to_string());
                curr = unwrap_lua_expr(curr.child_by_field_name("table")?);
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

fn extract_lua_pcall_require(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "function_call" {
        return None;
    }
    let name_node = node.child_by_field_name("name")?;
    if name_node.kind() != "identifier" || node_text(name_node, source).trim() != "pcall" {
        return None;
    }
    let args = node.child_by_field_name("arguments")?;
    let mut cursor = args.walk();
    let mut children = args.named_children(&mut cursor);
    let first = children.next()?;
    let second = children.next()?;
    if first.kind() != "identifier" || node_text(first, source).trim() != "require" {
        return None;
    }
    if second.kind() != "string" {
        return None;
    }
    let spec = strip_lua_quotes(node_text(second, source));
    (!spec.is_empty()).then_some(spec)
}

fn extract_lua_require(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "function_call" {
        return None;
    }
    let name_node = node.child_by_field_name("name")?;
    if name_node.kind() != "identifier" || node_text(name_node, source).trim() != "require" {
        return None;
    }
    let args = node.child_by_field_name("arguments")?;
    let str_node = if args.kind() == "string" {
        args
    } else {
        let mut cursor = args.walk();
        let first = args.named_children(&mut cursor).next()?;
        if first.kind() != "string" {
            return None;
        }
        first
    };
    let spec = strip_lua_quotes(node_text(str_node, source));
    (!spec.is_empty()).then_some(spec)
}

fn has_local_keyword(node: Node<'_>, source: &str) -> bool {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if !child.is_named() && node_text(child, source).trim() == "local" {
            return true;
        }
        if child.kind() == "function" || child.is_named() {
            break;
        }
    }
    false
}

fn strip_lua_quotes(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.len() >= 2 {
        let first = trimmed.as_bytes()[0];
        let last = trimmed.as_bytes()[trimmed.len() - 1];
        if (first == b'"' && last == b'"') || (first == b'\'' && last == b'\'') {
            return trimmed[1..trimmed.len() - 1].to_string();
        }
    }
    if let Some(rest) = trimmed.strip_prefix("[[") {
        if let Some(inner) = rest.strip_suffix("]]") {
            return inner.to_string();
        }
    }
    trimmed.to_string()
}
