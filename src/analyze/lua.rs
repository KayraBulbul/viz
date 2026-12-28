use crate::analyze::odin::FILE_PRIVATE;
use crate::analyze::{
    define_type, inner_children, named_child_of_kind, named_children, node_text, path_heads,
    qualify, strip_quotes, text, ExtractedFile, LanguageExtractor, RawCall, RawDef, RawHeld,
    RawImport, Slot, MAX_QUALIFIED_SCOPES,
};
use crate::schema::{Language, SymbolKind};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use tree_sitter::{Node, Tree, TreeCursor};

/// Lua and Neovim standard library tables, sorted.
#[rustfmt::skip]
pub(crate) const LUA_GLOBALS: &[&str] = &[
    "_G", "bit", "bit32", "coroutine", "debug", "ffi", "io", "jit", "math", "os", "package",
    "string", "table", "utf8", "vim",
];

/// The `string` library, sorted. Every Lua string has these as methods, and strings are by far
/// their most common receiver, so when the `x` of `x:gsub()` is unknown the name says nothing
/// about which project function is meant.
#[rustfmt::skip]
pub(crate) const LUA_STRING_METHODS: &[&str] = &[
    "byte", "char", "dump", "find", "format", "gmatch", "gsub", "len", "lower", "match", "pack",
    "packsize", "rep", "reverse", "sub", "unpack", "upper",
];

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
            field_owners: HashMap::default(),
            visible: HashMap::default(),
            declared: Vec::new(),
            last_binding: 0,
            followable: HashSet::default(),
            opaque: HashMap::default(),
            factory: None,
            tables: HashMap::default(),
            held: HashMap::default(),
        };
        while let Some(event) = ctx.stack.pop() {
            match event {
                Walk::Enter(node) => ctx.handle_node(node),
                Walk::Pair {
                    stmt,
                    var,
                    expr,
                    declares,
                } => {
                    if !ctx.handle_assign_pair(stmt, var, expr, declares) {
                        ctx.stack.push(Walk::Enter(expr));
                        ctx.stack.push(Walk::Enter(var));
                    }
                }
                Walk::Declare(name, binding) => ctx.declare(name, binding),
                Walk::Leave {
                    scopes,
                    fn_ranges,
                    declared,
                } => {
                    ctx.scopes.truncate(scopes);
                    ctx.fn_ranges.truncate(fn_ranges);
                    for name in ctx.declared.drain(declared..) {
                        ctx.visible.get_mut(name).and_then(Vec::pop);
                    }
                }
            }
        }
        ctx.mark_uncertain();
        ctx.hold_called();
        ctx.out
    }
}

enum Walk<'a> {
    Enter(Node<'a>),
    /// One `var = expr` pair of a multi-assignment `stmt`; `declares` is the binding of a `local`.
    Pair {
        stmt: Node<'a>,
        var: Node<'a>,
        expr: Node<'a>,
        declares: Option<usize>,
    },
    /// Makes a local visible, once the values of its declaration are visited.
    Declare(&'a str, usize),
    /// Closes a frame opened by `open_frame`: restores the stack lengths recorded then.
    Leave {
        scopes: usize,
        fn_ranges: usize,
        declared: usize,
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
    /// Maps the `id()` of a field in a table constructor to the name of the table that owns it
    /// (e.g. `"M"`, `"M.sub"`, `"default"`) and that name's binding.
    field_owners: HashMap<usize, (String, usize)>,
    /// The bindings each name has here, innermost last; a global's is at the bottom. Every
    /// declared local, parameter and loop variable is a binding of its own, and so is every
    /// global of the file. `0` stands for what the file returns.
    visible: HashMap<String, Vec<usize>>,
    /// The locals visible here, in order of declaration.
    declared: Vec<&'a str>,
    last_binding: usize,
    /// Bindings that hold a module, a part of one, or a table of this file.
    followable: HashSet<usize>,
    /// Bindings, and fields of them (`M.f`), that may hold a value that cannot be followed, and
    /// whether that may be anything rather than a function or table of this file.
    opaque: HashMap<(usize, String), bool>,
    /// Start of the function the file returns, whose own `return` is what `require("x")()` gives.
    factory: Option<usize>,
    /// The name of the variable or field that each table constructor not visited yet is for, by
    /// node id.
    tables: HashMap<usize, &'a str>,
    /// Where the bindings that hold what was read from a field or a table got it. `None` for those
    /// that also hold something known, which calls are resolved to instead.
    held: HashMap<usize, Option<Slot>>,
}

impl<'a> ExtractCtx<'a> {
    fn push_children(&mut self, node: Node<'a>) {
        let base = self.stack.len();
        let children = inner_children(node, &mut self.cursor);
        self.stack.extend(children.map(Walk::Enter));
        self.stack[base..].reverse();
    }

    fn open_frame(&mut self) {
        self.stack.push(Walk::Leave {
            scopes: self.scopes.len(),
            fn_ranges: self.fn_ranges.len(),
            declared: self.declared.len(),
        });
    }

    fn new_binding(&mut self) -> usize {
        self.last_binding += 1;
        self.last_binding
    }

    fn declare(&mut self, name: &'a str, binding: usize) {
        self.declared.push(name);
        match self.visible.get_mut(name) {
            Some(bindings) => bindings.push(binding),
            None => _ = self.visible.insert(name.to_string(), vec![binding]),
        }
    }

    fn set_opaque(&mut self, binding: usize, path: &str, is_unknown: bool) {
        *self.opaque.entry((binding, path.to_string())).or_default() |= is_unknown;
        if !is_unknown && !path.contains('.') {
            self.held.insert(binding, None);
        }
    }

    /// Declares a parameter or loop variable, or, not `is_unknown`, a function.
    fn declare_opaque(&mut self, name: &'a str, is_unknown: bool) {
        let binding = self.new_binding();
        self.set_opaque(binding, name, is_unknown);
        self.declare(name, binding);
    }

    /// The binding that the first name of the dotted `path` refers to here.
    fn binding(&mut self, path: &str) -> usize {
        self.binding_of(path.split('.').next().unwrap_or(path))
    }

    fn binding_of(&mut self, name: &str) -> usize {
        if let Some(&binding) = self.visible.get(name).and_then(|b| b.last()) {
            return binding;
        }
        let global = self.new_binding();
        self.set_opaque(global, name, true); // Any file may set it.
        self.visible.insert(name.to_string(), vec![global]);
        global
    }

    /// Marks the imports whose name may also hold something else, so that they only give guesses.
    fn mark_uncertain(&mut self) {
        let mut first: HashMap<(usize, &str), &RawImport> = HashMap::default();
        let is_rebindable = |imp: &&RawImport| imp.binding != 0 || imp.local_name == "default.()";
        for imp in self.out.imports.iter().filter(is_rebindable) {
            let other = first.entry((imp.binding, &imp.local_name)).or_insert(imp);
            if *other != imp {
                let key = (imp.binding, imp.local_name.clone());
                self.opaque.entry(key).or_default();
            }
        }
        for imp in &mut self.out.imports {
            let key = (imp.binding, imp.local_name.clone());
            imp.uncertain = self.opaque.contains_key(&key);
            // Other files look up what this one returns once it has run.
            let is_alias = imp.source_hint.is_empty() && imp.binding != 0;
            let alias = imp.imported_name.as_deref().filter(|_| is_alias);
            imp.uncertain |= alias.is_some_and(|path| is_unknown(&self.opaque, imp.target, path));
        }
        let stored = self.out.stored.iter_mut().map(|(_, function)| function);
        for call in self.out.calls.iter_mut().chain(stored) {
            let table = call.qualifier.as_ref();
            if let Some(table) = table.filter(|_| self.followable.contains(&call.binding)) {
                let path = format!("{table}.{}", call.callee_name);
                call.uncertain = is_unknown(&self.opaque, call.binding, &path);
            }
        }
    }

    /// Descends into a function body; `scope` is the name its contents are qualified under.
    fn enter_fn(&mut self, func: Node<'a>, scope: Option<String>) {
        self.open_frame();
        self.fn_ranges.push((func.start_byte(), func.end_byte()));
        self.scopes.extend(scope);
        if self.takes_self(func) {
            self.declare_opaque("self", true);
        }
        for param in func
            .child_by_field_name("parameters")
            .map_or(vec![], named_children)
        {
            self.declare_opaque(text(param, self.source), true);
        }
        self.push_children(func);
    }

    /// Descends into a table constructor whose fields are owned by `owner`.
    fn enter_table(&mut self, table: Node<'a>, owner: String, binding: usize, scope: String) {
        define_type(&mut self.out.defined_types, "", &owner);
        self.followable.insert(binding);
        for field in named_children(table) {
            self.field_owners
                .insert(field.id(), (owner.clone(), binding));
        }
        self.record_table(table, !owner.contains('.'));
        self.open_frame();
        self.scopes.push(scope);
        self.push_children(table);
    }

    fn handle_node(&mut self, node: Node<'a>) {
        match node.kind() {
            "function_declaration" if self.handle_function_decl(node) => return,
            "assignment_statement" if self.handle_assignment(node, None) => return,
            "field" if self.handle_table_field(node) => return,
            "return_statement" if self.handle_return_statement(node) => return,
            "variable_declaration" if is_local(node) => return self.handle_locals(node),
            "block" | "for_statement" => self.open_frame(),
            "table_constructor" => self.record_table(node, false),
            "for_generic_clause" | "for_numeric_clause" => {
                let table = self.looped_table(node);
                for (i, var) in variables(node).into_iter().enumerate() {
                    let (name, binding) = (text(var, self.source), self.new_binding());
                    self.set_opaque(binding, name, true);
                    if let (1, Some(table)) = (i, table) {
                        self.held.insert(binding, Some(Slot::Element(table.into())));
                    }
                    self.stack.push(Walk::Declare(name, binding));
                }
            }
            // `until` sees the locals of the body.
            "repeat_statement" => {
                self.open_frame();
                let part = |name| node.child_by_field_name(name);
                self.stack.extend(part("condition").map(Walk::Enter));
                return part("body").into_iter().for_each(|b| self.push_children(b));
            }
            // Anonymous callback: its range keeps inner local functions from leaking out.
            "function_definition" => return self.enter_fn(node, None),
            "function_call" => self.record_function_call(node),
            _ => {}
        }
        self.push_children(node);
    }

    /// `local a, b` or `local a, b = ...`: the names become visible after their values.
    fn handle_locals(&mut self, declaration: Node<'a>) {
        let Some(inner) = declaration.named_child(0) else {
            return;
        };
        let first = self.last_binding + 1;
        for var in variables(inner) {
            let (name, binding) = (text(var, self.source), self.new_binding());
            if self.fn_ranges.is_empty() {
                define_type(&mut self.out.defined_types, FILE_PRIVATE, name);
            }
            self.stack.push(Walk::Declare(name, binding));
        }
        if inner.kind() == "assignment_statement" && !self.handle_assignment(inner, Some(first)) {
            self.push_children(inner);
        }
    }

    fn handle_function_decl(&mut self, node: Node<'a>) -> bool {
        let Some(target) = node.child_by_field_name("name") else {
            return false;
        };
        if target.kind() == "identifier" {
            let name = text(target, self.source);
            if is_local(node) {
                self.declare_opaque(name, false);
            } else {
                let binding = self.binding(name);
                self.set_opaque(binding, name, false);
            }
        }
        self.define_fn(node, node, target, is_local(node))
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
                let binding = self.binding(owner);
                self.followable.insert(binding);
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

    /// `declares` is the binding of the first name when `node` declares locals.
    fn handle_assignment(&mut self, node: Node<'a>, declares: Option<usize>) -> bool {
        let vars = variables(node);
        let Some(exprs) = named_child_of_kind(node, "expression_list").map(named_children) else {
            return false;
        };
        let declares = |i: usize| declares.map(|first| first + i);

        // `local ok, m = pcall(require, "x")`
        if let ([_, var], [expr]) = (&vars[..], &exprs[..]) {
            let module = text(*var, self.source);
            let spec = extract_lua_pcall_require(unwrap_lua_expr(*expr), self.source);
            if let Some(spec) = spec.filter(|_| var.kind() == "identifier" && !module.is_empty()) {
                let binding = declares(1).unwrap_or_else(|| self.binding(module));
                self.followable.insert(binding);
                self.push_import(module, binding, None, spec, false);
                return true;
            }
        }
        if let ([var], [expr]) = (&vars[..], &exprs[..]) {
            return self.handle_assign_pair(node, *var, *expr, declares(0));
        }
        // Multi-variable assignment: defer each pair as its own event so `require(...)` imports,
        // `function() ... end` definitions and arbitrary calls are ALL handled without dropping
        // siblings or corrupting scopes.
        if !exprs.is_empty() {
            let pairs = vars.len().min(exprs.len());
            // The other names get further results of the last call, or nothing.
            for (i, &var) in vars.iter().enumerate().skip(pairs) {
                self.mark_opaque(var, None, declares(i));
            }
            let extra = exprs[pairs..].iter().rev().map(|&e| Walk::Enter(e));
            self.stack.extend(extra);
            let pair = |i: usize| Walk::Pair {
                stmt: node,
                var: vars[i],
                expr: exprs[i],
                declares: declares(i),
            };
            self.stack.extend((0..pairs).rev().map(pair));
            return true;
        }
        false
    }

    /// Notes that `var` may hold `val`, which cannot be followed.
    fn mark_opaque(&mut self, var: Node<'a>, val: Option<Node<'a>>, declares: Option<usize>) {
        if let Some(path) = extract_lua_path(var, self.source) {
            let binding = declares.unwrap_or_else(|| self.binding(&path));
            let is_unknown = !val.is_some_and(|val| self.is_own_value(val));
            self.set_opaque(binding, &path, is_unknown);
            // Other files see `M.f = wrap(M.f)` as well: `M.f` is bound to what no path names.
            if is_unknown && val.is_some() && path.contains('.') && self.fn_ranges.is_empty() {
                self.push_import(&path, binding, Some("()"), "", true);
            }
        }
    }

    /// Whether `val` is a function or a table whose fields are visited.
    fn is_own_value(&self, val: Node<'a>) -> bool {
        val.kind() == "function_definition"
            || val.kind() == "table_constructor"
                && (self.fn_ranges.is_empty() || val.named_child_count() == 0)
    }

    fn handle_assign_pair(
        &mut self,
        stmt: Node<'a>,
        var: Node<'a>,
        raw_val: Node<'a>,
        declares: Option<usize>,
    ) -> bool {
        let val = unwrap_lua_expr(raw_val);
        self.record_stored(var, val);

        // `local mod = require("a.b")`, `local fn = require("a.b").fn` or `local fn = mod.fn`
        if var.kind() == "identifier" {
            if let Some(done) = self.record_binding(text(var, self.source), val, declares) {
                return done;
            }
            // `local f = opts.f or f` is mostly still the `f` that is known.
            let default = val.child_by_field_name("right");
            let is_own = default.is_some_and(|f| text(f, self.source) == text(var, self.source));
            if let Some(slot) = self.slot(val).filter(|_| !is_own) {
                let binding = declares.unwrap_or_else(|| self.binding(text(var, self.source)));
                self.held.entry(binding).or_insert(Some(slot));
            }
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
                let binding = self.binding(&owner);
                if self.record_export_ref(&owner, binding, field, val) {
                    return true;
                }
            }
        }
        if val.kind() != "nil" {
            self.mark_opaque(var, Some(val), declares);
        }

        match val.kind() {
            // `local f = function() ... end` or `M.foo = function() ... end`
            "function_definition" => return self.define_fn(stmt, val, var, declares.is_some()),
            // Top-level table literal: `local M = { foo = function() ... end }`
            "table_constructor" if self.fn_ranges.is_empty() => {
                if let Some(name) = extract_lua_path(var, self.source) {
                    let binding = declares.unwrap_or_else(|| self.binding(&name));
                    self.enter_table(val, name.clone(), binding, name);
                    return true;
                }
            }
            _ => {}
        }
        false
    }

    fn handle_table_field(&mut self, node: Node<'a>) -> bool {
        let Some((owner, binding)) = self.field_owners.remove(&node.id()) else {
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
            let owner = format!("{owner}.{name}");
            self.enter_table(val, owner, binding, name.to_string());
        } else {
            // Export by reference inside returned/owned table:
            // `return { a = a }`, `M.n = { r = require("x"), f = require("x").go, g = impl.g }`.
            if !self.record_export_ref(&owner, binding, name, val) {
                self.set_opaque(binding, &format!("{owner}.{name}"), true);
                return false;
            }
        }
        true
    }

    /// Records `owner.field = <val>` as a re-export when `val` names something importable.
    /// `binding` is the owner's.
    fn record_export_ref(
        &mut self,
        owner: &str,
        binding: usize,
        field: &str,
        val: Node<'a>,
    ) -> bool {
        let path = match val.kind() {
            "dot_index_expression" | "identifier" => extract_lua_path(val, self.source),
            _ => None,
        };
        let (imported_name, source_hint) = match self.require_part(val) {
            Some((part, spec)) => (part.map(str::to_string), spec),
            None if path.is_some() => (path, ""),
            None => return false,
        };
        define_type(&mut self.out.defined_types, "", owner);
        self.followable.insert(binding);
        let local_name = format!("{owner}.{field}");
        self.push_import(
            &local_name,
            binding,
            imported_name.as_deref(),
            source_hint,
            true,
        );
        true
    }

    /// `require("x")` -> `x`, `require("x").f` -> `f` in `x`.
    fn require_part(&self, val: Node<'a>) -> Option<(Option<&'a str>, &'a str)> {
        extract_lua_require(val, self.source)
            .map(|spec| (None, spec))
            .or_else(|| {
                let (spec, part) = extract_lua_require_member(val, self.source)?;
                Some((Some(part), spec))
            })
    }

    /// Binds `name` to the module, or the part of a module or of one of this file's tables, that
    /// `val` names. `None` when it names none; otherwise whether `val` is fully handled.
    fn record_binding(
        &mut self,
        name: &str,
        val: Node<'a>,
        declares: Option<usize>,
    ) -> Option<bool> {
        let factory = call_target(val).and_then(|f| extract_lua_require(f, self.source));
        let part = self.require_part(val);
        let alias = extract_lua_path(val, self.source);
        let (part, spec) = if let Some((part, spec)) = part.or(factory.map(|f| (Some("()"), f))) {
            (part, spec)
        } else {
            let target = self.binding(alias.as_deref()?);
            self.followable.contains(&target).then_some(())?;
            (alias.as_deref(), "")
        };
        let binding = declares.unwrap_or_else(|| self.binding(name));
        self.followable.insert(binding);
        self.push_import(name, binding, part, spec, false);
        // The arguments of `require("x")(...)` are still to be visited.
        Some(factory.is_none())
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
                    self.push_import(returned, 0, Some(ident), "", true);
                }
            }
            _ if of_factory => {
                if val.kind() != "nil" {
                    self.set_opaque(0, "default.()", true);
                }
                return false;
            }
            "function_definition" => {
                self.factory = Some(val.start_byte());
                return false;
            }
            "table_constructor" => self.enter_table(val, "default".into(), 0, "default".into()),
            _ => {
                let Some(spec) = extract_lua_require(val, self.source) else {
                    return false;
                };
                self.push_import("default", 0, None, spec, true);
            }
        }
        true
    }

    /// Records that `local_name`, whose binding is `binding`, names a module or `imported_name` in
    /// it; without a `source_hint`, `imported_name` is a path in this file.
    fn push_import(
        &mut self,
        local_name: &str,
        binding: usize,
        imported_name: Option<&str>,
        source_hint: &str,
        is_reexport: bool,
    ) {
        let target = match imported_name {
            Some(path) if source_hint.is_empty() => self.binding(path),
            _ => 0,
        };
        if !local_name.contains('.') {
            self.held.insert(binding, None);
        }
        self.out.imports.push(RawImport {
            local_name: local_name.to_string(),
            imported_name: imported_name.map(str::to_string),
            source_hint: source_hint.to_string(),
            is_reexport,
            binding,
            target,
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
        // The table may already have, or inherit, what this file defines on it later.
        let args = call_args(node, self.source, "setmetatable");
        if let Some(table) = args.and_then(|args| args.named_child(0)) {
            self.mark_opaque(table, None, None);
        }
        if let Some(call) = self.call(node, func) {
            self.out.calls.push(call);
        } else if let Some(slot) = self.slot(func) {
            let (byte, name) = (node.start_byte(), String::new());
            let call = RawCall::new(func, byte, name.clone(), None, name, false);
            let slot = Some(Box::new(slot));
            self.out.calls.push(RawCall { slot, ..call });
        }
    }

    /// The call `node` of `func`, if that is a name or a field: `f`, `t.f`, `t:f`.
    fn call(&mut self, node: Node<'a>, func: Node<'a>) -> Option<RawCall> {
        let (name_node, separator) = match func.kind() {
            "identifier" => (func, ""),
            "dot_index_expression" => (func.child_by_field_name("field")?, "."),
            "method_index_expression" => (func.child_by_field_name("method")?, ":"),
            "bracket_index_expression" => (constant_key(func)?, "."),
            _ => return None,
        };
        let name = strip_lua_quotes(text(name_node, self.source));
        if name.is_empty() {
            return None;
        }
        let table = func.child_by_field_name("table").map(unwrap_lua_expr);
        let (qualifier, raw_target) =
            if let Some(spec) = table.and_then(|t| extract_lua_require(t, self.source)) {
                let synth = format!("__req__:{spec}");
                if !self.visible.contains_key(&synth) {
                    let binding = self.new_binding();
                    self.visible.insert(synth.clone(), vec![binding]);
                    self.push_import(&synth, binding, None, spec, false);
                }
                (Some(synth), format!("require(\"{spec}\"){separator}{name}"))
            } else {
                let qualifier = table.and_then(|t| extract_lua_path(t, self.source));
                let raw_target = format!("{}{separator}{name}", qualifier.as_deref().unwrap_or(""));
                (qualifier, raw_target)
            };
        let is_method_call = !separator.is_empty();
        let binding = match qualifier.as_deref() {
            Some(inline) if inline.starts_with("__req__:") => self.binding_of(inline),
            Some(path) => self.binding(path),
            None if is_method_call => 0,
            None => self.binding(name),
        };
        let (byte, name) = (node.start_byte(), name.to_string());
        let call = RawCall::new(name_node, byte, name, qualifier, raw_target, is_method_call);
        Some(RawCall { binding, ..call })
    }

    /// The field or table that the expression `node` reads: `c.run`, `commands[name]`, or either
    /// in `c and c.run or help`.
    fn slot(&self, mut node: Node<'a>) -> Option<Slot> {
        while node.kind() == "binary_expression" {
            let operator = node.children(&mut node.walk()).find(|c| !c.is_named());
            let read = match operator?.kind() {
                "or" => "left",
                "and" => "right",
                _ => return None,
            };
            node = unwrap_lua_expr(node.child_by_field_name(read)?);
        }
        match node.kind() {
            "dot_index_expression" => Some(Slot::Field(self.place_name(node)?.to_string())),
            "bracket_index_expression" if constant_key(node).is_some() => {
                let key = strip_lua_quotes(text(constant_key(node)?, self.source));
                Some(Slot::Field(key.to_string()))
            }
            "bracket_index_expression" => self.element_of(node.child_by_field_name("table")?),
            _ => None,
        }
    }

    fn element_of(&self, table: Node<'a>) -> Option<Slot> {
        let name = self.place_name(unwrap_lua_expr(table))?;
        Some(Slot::Element(name.to_string()))
    }

    /// `c` for `a.b.c`, and the name of a plain variable. Nothing in the standard library.
    fn place_name(&self, node: Node<'a>) -> Option<&'a str> {
        if is_in_stdlib(&extract_lua_path(node, self.source).unwrap_or_default()) {
            return None;
        }
        let name = match node.kind() {
            "dot_index_expression" => node.child_by_field_name("field")?,
            _ => node,
        };
        (name.kind() == "identifier").then(|| text(name, self.source))
    }

    /// `c.run = exit`, `commands[name] = exit`, and the tables that are given a name.
    fn record_stored(&mut self, var: Node<'a>, val: Node<'a>) {
        if val.kind() == "table_constructor" {
            let name = self.place_name(var);
            self.tables.extend(name.map(|name| (val.id(), name)));
        } else if let Some(slot) = self.slot(var) {
            // `M.get = fetch` exports a function of the module: `M` is not a command or the like.
            let is_export = self.fn_ranges.is_empty();
            let table = var.child_by_field_name("table");
            let element = table.and_then(|table| self.element_of(table));
            self.store([element, (!is_export).then_some(slot)], val);
        }
    }

    /// The functions in a table constructor, `{ run = exit }` or `{ exit, echo }`.
    fn record_table(&mut self, table: Node<'a>, is_export: bool) {
        let element = self.tables.remove(&table.id());
        let element = element.map(|name| Slot::Element(name.to_string()));
        for field in named_children(table) {
            let Some(val) = field.child_by_field_name("value").map(unwrap_lua_expr) else {
                continue;
            };
            // Not the variable of `[key] = exit`.
            let key = field.child_by_field_name("name");
            let key = key.filter(|key| key.kind() == "string" || field.child(0) == Some(*key));
            let key = key.map(|key| strip_lua_quotes(node_text(key, self.source)));
            if val.kind() == "table_constructor" {
                self.tables.extend(key.map(|key| (val.id(), key)));
            } else {
                let field = key.filter(|_| !is_export);
                let field = field.map(|key| Slot::Field(key.to_string()));
                self.store([element.clone(), field], val);
            }
        }
    }

    /// Records that `slots` hold `val` if that names something, `exit` or `m.exit`. The resolver
    /// finds out whether it is a function.
    fn store(&mut self, slots: [Option<Slot>; 2], val: Node<'a>) {
        let Some(function) = self.call(val, val) else {
            return;
        };
        // `x:format()` is mostly a call on a string.
        let of_string = |field: &str| LUA_STRING_METHODS.binary_search(&field).is_ok();
        for slot in slots.into_iter().flatten() {
            if !matches!(&slot, Slot::Field(field) if of_string(field)) {
                self.out.stored.push((slot, function.clone()));
            }
        }
    }

    /// The table that `for _, x in pairs(table)` or another iterator goes through.
    fn looped_table(&self, clause: Node<'a>) -> Option<&'a str> {
        let first = |list| named_children(list).into_iter().find(|n| !n.is_extra());
        let iterator = first(named_child_of_kind(clause, "expression_list")?)?;
        self.place_name(first(iterator.child_by_field_name("arguments")?)?)
    }

    /// Records the calls of variables that hold what was read from a field or a table.
    fn hold_called(&mut self) {
        // The binding that each name had in its last call, and where that is in `out.held`.
        let mut last: HashMap<&str, (usize, usize)> = HashMap::default();
        let calls = self.out.calls.iter();
        let mut calls: Vec<&RawCall> = calls.filter(|c| c.raw_target == c.callee_name).collect();
        calls.sort_unstable_by_key(|call| call.byte);
        for call in calls {
            let (name, held) = (&*call.callee_name, &mut self.out.held);
            let range = call.byte..call.byte + 1;
            match (last.get(name), self.held.get(&call.binding)) {
                (Some(&(binding, at)), _) if binding == call.binding => {
                    held[at].range.end = range.end;
                }
                (_, Some(Some(slot))) => {
                    last.insert(name, (call.binding, held.len()));
                    let (name, slot) = (name.to_string(), slot.clone());
                    held.push(RawHeld {
                        name,
                        slot,
                        range,
                        is_assigned: false,
                    });
                }
                _ => _ = last.remove(name),
            }
        }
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
        let owner = container.as_deref();
        if let Some(owner) = owner.filter(|o| *o != "default" && !is_in_stdlib(o)) {
            let table = owner.rsplit('.').next().unwrap_or(owner).to_string();
            let (at, target) = (fn_node.start_byte(), format!("{owner}.{name}"));
            let function = RawCall::new(fn_node, at, name.into(), container.clone(), target, true);
            self.out.stored.push((Slot::Element(table), function));
        }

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

/// Whether the declaration `node` starts with `local`.
fn is_local(node: Node<'_>) -> bool {
    node.child(0).is_some_and(|c| c.kind() == "local")
}

/// The variables that an assignment, a `local` without values or a `for` clause sets.
fn variables(node: Node<'_>) -> Vec<Node<'_>> {
    let list = named_child_of_kind(node, "variable_list");
    let mut vars = match list {
        Some(list) => named_children(list),
        None if node.kind() == "for_numeric_clause" => node.named_child(0).into_iter().collect(),
        None => named_children(node),
    };
    vars.retain(|var| var.kind() != "attribute" && !var.is_extra());
    vars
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

/// The string `"b"` of `a["b"]`, which is `a.b`.
fn constant_key(node: Node<'_>) -> Option<Node<'_>> {
    let key = node.child_by_field_name("field")?;
    (key.kind() == "string").then_some(key)
}

/// Whether the dotted `path` starts at a table of the standard library.
fn is_in_stdlib(path: &str) -> bool {
    LUA_GLOBALS
        .binary_search(&path.split('.').next().unwrap_or(path))
        .is_ok()
}

/// Whether `path` or a table on the way to it may hold a value from outside this file.
fn is_unknown(opaque: &HashMap<(usize, String), bool>, binding: usize, path: &str) -> bool {
    path_heads(path).any(|(head, _)| opaque.get(&(binding, head.to_string())) == Some(&true))
}
