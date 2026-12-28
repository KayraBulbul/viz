use crate::analyze::{
    define_type, field_text, inner_children, named_child_of_kind, named_children, node_text,
    qualify, strip_quotes, text, ExtractedFile, ImportKind, LanguageExtractor, RawCall, RawDef,
    RawHeld, RawImport, Slot, MAX_QUALIFIED_SCOPES,
};
use crate::schema::{Language, SymbolKind};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::collections::BTreeSet;
use std::ops::Range;
use tree_sitter::{Node, Tree, TreeCursor};

pub struct TsExtractor;
pub struct TsxExtractor;
pub struct JsExtractor;

const MODULE_EXPORTS: &str = "module.exports";

impl LanguageExtractor for TsExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        extract_jsts(path, source, tree, Language::TypeScript)
    }
}

impl LanguageExtractor for TsxExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_typescript::LANGUAGE_TSX.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        extract_jsts(path, source, tree, Language::Tsx)
    }
}

impl LanguageExtractor for JsExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_javascript::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        let lang = if path.to_ascii_lowercase().ends_with(".jsx") {
            Language::Jsx
        } else {
            Language::JavaScript
        };
        extract_jsts(path, source, tree, lang)
    }
}

fn extract_jsts(path: &str, source: &str, tree: &Tree, language: Language) -> ExtractedFile {
    let mut ctx = ExtractCtx {
        source,
        ..Default::default()
    };
    ctx.walk(tree.root_node());
    // A variable means itself until a function of the same name is declared.
    let mut functions: HashMap<&str, BTreeSet<usize>> = HashMap::default();
    for def in ctx.defs.iter().filter(|d| d.kind == SymbolKind::Function) {
        for name in std::iter::once(&def.name).chain(&def.inner_self_name) {
            functions.entry(name).or_default().insert(def.start_byte);
        }
    }
    for held in &mut ctx.held {
        let at = functions.get(&*held.name);
        let next = at.and_then(|at| at.range(held.range.start..).next());
        held.range.end = next.map_or(held.range.end, |&at| at.min(held.range.end));
    }
    let getters = &ctx.getters;
    (ctx.stored).retain(|(_, f)| !f.is_method_call || !getters.contains(&*f.callee_name));
    ExtractedFile {
        defs: ctx.defs,
        imports: ctx.imports,
        calls: ctx.calls,
        class_bases: ctx.class_bases,
        defined_types: ctx.defined_types,
        stored: ctx.stored,
        held: ctx.held,
        type_fields: ctx.type_fields,
        ..ExtractedFile::new(path, language, source)
    }
}

// Flags for `WalkEvent::Leave`: which scope stacks to pop once a node's children are walked.
const SCOPE: u8 = 1;
const THIS: u8 = 2;
const RANGE: u8 = 4;
const NAMED: u8 = 8;

enum WalkEvent<'a> {
    /// A node and its parent: `Node::parent` searches for it from the root.
    Enter(Node<'a>, Node<'a>),
    /// A `pair` or `method_definition` of a `module.exports = { ... }` object.
    EnterModuleExport(Node<'a>),
    /// Activates a function's scope after its decorators/computed name were walked outside it.
    PushFn(&'a str, Node<'a>),
    Leave(u8),
}

#[derive(Clone, Copy, PartialEq)]
enum Site {
    Call,
    New,
    Jsx,
}

#[derive(Default)]
struct ExtractCtx<'a> {
    source: &'a str,
    defs: Vec<RawDef>,
    imports: Vec<RawImport>,
    calls: Vec<RawCall>,
    class_bases: HashMap<String, Vec<String>>,
    defined_types: HashMap<String, HashSet<String>>,
    scopes: Vec<String>,
    /// Local names of non-reexport imports, and definitions by enclosing function and qualified name.
    imported: HashSet<String>,
    defined: HashSet<(Option<(usize, usize)>, String)>,
    /// Tracks the current lexical `this` container (`Some(class_or_obj)` or `None` inside
    /// non-arrow functions, unowned object methods, and unnamed classes).
    class_stack: Vec<Option<String>>,
    fn_ranges: Vec<(usize, usize)>,
    /// Where the enclosing blocks and loops end, and maybe some that have ended already.
    block_ends: Vec<usize>,
    /// Depth of enclosing *named* functions/methods (excludes anonymous IIFE/UMD wrappers and
    /// top-level callbacks like `describe(() => { ... })`).
    named_fn_depth: usize,
    /// Maps an `object` AST node's `id()` to its owning container name (e.g. `"api"`, `"api.users"`, `"default"`).
    /// Only direct properties of owned objects get a container; anonymous objects and objects inside
    /// named functions/methods stay unowned so they never pollute class methods or top-level functions.
    object_owners: HashMap<usize, String>,
    /// The names of the `get name() {}` of this file: `this.name` is no function there.
    getters: HashSet<&'a str>,
    stored: Vec<(Slot, RawCall)>,
    held: Vec<RawHeld>,
    /// The bytes of the latest pattern that takes names out of an `import('./x')`.
    module_names: Range<usize>,
    /// The bytes of the latest pattern that assigns to names: `({ run } = c)`.
    assigned_names: Range<usize>,
    type_fields: HashMap<String, Vec<String>>,
    /// Pending walk events; an explicit stack keeps deeply nested files from overflowing the call stack.
    stack: Vec<WalkEvent<'a>>,
    /// Reused for every `push_children`: a fresh cursor allocates.
    cursor: Option<TreeCursor<'a>>,
}

impl<'a> ExtractCtx<'a> {
    fn walk(&mut self, root: Node<'a>) {
        self.stack.push(WalkEvent::Enter(root, root));
        while let Some(event) = self.stack.pop() {
            match event {
                WalkEvent::Leave(flags) => {
                    if flags & SCOPE != 0 {
                        self.scopes.pop();
                    }
                    if flags & THIS != 0 {
                        self.class_stack.pop();
                    }
                    if flags & RANGE != 0 {
                        self.fn_ranges.pop();
                    }
                    if flags & NAMED != 0 {
                        self.named_fn_depth = self.named_fn_depth.saturating_sub(1);
                    }
                }
                WalkEvent::PushFn(name, fn_node) => self.push_fn_frame(name, fn_node),
                WalkEvent::EnterModuleExport(node) if node.kind() == "pair" => {
                    self.enter_module_export_pair(node)
                }
                WalkEvent::EnterModuleExport(node) => self.enter_module_export_method(node),
                WalkEvent::Enter(node, parent) => self.handle_node(node, parent),
            }
        }
    }

    fn handle_node(&mut self, node: Node<'a>, parent: Node<'a>) {
        // Handlers that return `false` leave the node to the generic child walk (`_` arm).
        let kind = node.kind();
        match kind {
            "import_statement" => self.record_import_statement(node),
            "export_statement" => self.handle_export_statement(node),
            "class_declaration" | "abstract_class_declaration" | "class" => {
                self.handle_class(node, parent, None)
            }
            "function_declaration" | "generator_function_declaration" => {
                self.handle_function_decl(node, parent)
            }
            "arrow_function" | "function_expression" | "generator_function" => {
                self.enter_anon_fn(node)
            }
            "internal_module" | "module" if node.is_named() => self.handle_namespace(node),
            "method_definition" => self.handle_method_def(node, parent),
            "public_field_definition" | "field_definition"
                if self.handle_class_field_fn(node, parent) => {}
            "variable_declarator" if self.handle_variable_declarator(node, parent) => {}
            "pair" if self.handle_object_pair(node, parent) => {}
            "assignment_expression"
                if self.handle_commonjs_export_assignment(node)
                    || self.handle_fn_assignment(node) => {}
            "call_expression"
            | "new_expression"
            | "jsx_opening_element"
            | "jsx_self_closing_element" => {
                self.record_call(node);
                self.push_children(node);
            }
            // There are no calls in types, and the parameters of one mean nothing outside it.
            _ if kind.ends_with("_type") || kind.ends_with("_signature") => {}
            _ => {
                self.record_stored(node, kind);
                self.push_children(node);
            }
        }
    }

    fn push_children(&mut self, node: Node<'a>) {
        let cursor = self.cursor.get_or_insert_with(|| node.walk());
        push_nodes(&mut self.stack, node, inner_children(node, cursor));
    }

    fn this_container(&self) -> Option<String> {
        self.class_stack.last().cloned().flatten()
    }

    /// Names a class/function declaration, aliasing `default` to it when default-exported.
    /// Unnamed default exports are called `default`; other unnamed declarations stay `None`.
    fn declared_name<'n>(
        &mut self,
        parent: Node<'a>,
        explicit: Option<&'n str>,
    ) -> Option<&'n str> {
        let is_default = parent.kind() == "export_statement" && has_token(parent, "default");
        if let (Some(name), true) = (explicit, is_default) {
            self.alias("default", name);
        }
        explicit.or(is_default.then_some("default"))
    }

    fn handle_class(&mut self, node: Node<'a>, parent: Node<'a>, name_override: Option<&str>) {
        let explicit = name_override.or_else(|| field_text(node, "name", self.source));
        let name = self.declared_name(parent, explicit);
        // Unnamed class expressions (`return class { load() {} }`) must isolate their methods
        // from any enclosing class on `class_stack`.
        self.class_stack.push(name.map(str::to_string));
        let mut leave = THIS;
        if let Some(name) = name {
            if self.named_fn_depth == 0 {
                define_type(&mut self.defined_types, "", name);
            }
            if let Some(base) = extract_class_base(node, self.source) {
                self.class_bases
                    .entry(name.to_string())
                    .or_default()
                    .push(base);
            }
            self.scopes.push(name.to_string());
            leave |= SCOPE;
        }
        self.stack.push(WalkEvent::Leave(leave));
        self.push_children(node);
    }

    /// `namespace A.B { ... }` / `module X { ... }`: members are scoped under the dotted name,
    /// and `A` and `A.B` are types, so `A.B.f()` resolves through an import of `A`.
    /// String-named ambient modules (`declare module "x"`) are not scoped.
    fn handle_namespace(&mut self, node: Node<'a>) {
        if let Some(name) = node
            .child_by_field_name("name")
            .filter(|n| n.kind() != "string")
        {
            let name = dotted_name(name, self.source);
            // An augmentation of an import (`declare module './foo' { namespace Foo {} }`) is no
            // local type, and deep nesting would make the paths quadratic.
            let first = name.split('.').next().unwrap_or_default();
            if self.named_fn_depth == 0
                && self.scopes.len() < MAX_QUALIFIED_SCOPES
                && !self.imported.contains(first)
            {
                let mut path = self.scopes.join(".");
                for part in name.split('.').take(MAX_QUALIFIED_SCOPES) {
                    path.push_str(if path.is_empty() { "" } else { "." });
                    path.push_str(part);
                    define_type(&mut self.defined_types, "", &path);
                }
            }
            self.scopes.push(name);
            self.stack.push(WalkEvent::Leave(SCOPE));
        }
        self.push_children(node);
    }

    fn handle_function_decl(&mut self, node: Node<'a>, parent: Node<'a>) {
        let explicit = field_text(node, "name", self.source);
        let Some(name) = self.declared_name(parent, explicit) else {
            self.enter_anon_fn(node);
            return;
        };
        let is_exported = parent.kind() == "export_statement";
        let kind = SymbolKind::Function;
        self.push_def(node, node, name, kind, None, is_exported, name == "default");
        self.enter_fn(name, node, Some(None));
    }

    fn handle_method_def(&mut self, node: Node<'a>, parent: Node<'a>) {
        let Some(name) = prop_name(node, "name", self.source) else {
            self.push_children(node);
            return;
        };
        if has_token(node, "get") {
            self.getters.insert(name);
        }
        let (container, this) = match parent.kind() {
            "class_body" => {
                let class = self.this_container();
                // A class inside a function does not replace the module's.
                if let (Some(class), "constructor", 0) = (&class, name, self.named_fn_depth) {
                    let params = param_names(node, self.source);
                    self.type_fields.insert(class.clone(), params);
                }
                (class, None)
            }
            "object" => {
                let owner = self.object_owners.get(&parent.id()).cloned();
                (owner.clone(), Some(owner))
            }
            _ => (None, Some(None)),
        };
        // Shorthand methods inside classes or object literals are ALWAYS `SymbolKind::Method`
        // (never bare callable `Function`s), preventing `{ save() { save(); } }` self-loops.
        self.push_def(node, node, name, SymbolKind::Method, container, true, false);
        self.enter_fn(name, node, this);
    }

    fn handle_class_field_fn(&mut self, node: Node<'a>, parent: Node<'a>) -> bool {
        if parent.kind() != "class_body" {
            return false;
        }
        // The JavaScript grammar's `field_definition` calls the name `property`.
        let (Some(name), Some(raw_val)) = (
            prop_name(node, "name", self.source)
                .or_else(|| prop_name(node, "property", self.source)),
            node.child_by_field_name("value"),
        ) else {
            return false;
        };
        let val = unwrap_expr(raw_val);
        if !is_fn_value(val) {
            self.store(Slot::Field(name.to_string()), val);
            return false;
        }
        let container = self.this_container();
        self.push_def(node, val, name, SymbolKind::Method, container, true, false);

        // LIFO stack order: walk decorators and computed property name FIRST (in outer scope),
        // then activate the method's scope/fn_range and walk `val`'s children, then pop.
        self.stack.push(WalkEvent::Leave(SCOPE | RANGE | NAMED));
        self.push_children(val);
        self.stack.push(WalkEvent::PushFn(name, val));
        let cursor = self.cursor.get_or_insert_with(|| node.walk());
        let children = inner_children(node, cursor);
        let children = children.filter(|c| c.id() != raw_val.id());
        push_nodes(&mut self.stack, node, children);
        true
    }

    fn handle_object_pair(&mut self, node: Node<'a>, parent: Node<'a>) -> bool {
        let Some(owner) = self.object_owners.get(&parent.id()).cloned() else {
            return false;
        };
        let (Some(name), Some(raw_val)) = (
            prop_name(node, "key", self.source),
            node.child_by_field_name("value"),
        ) else {
            return false;
        };
        let val = unwrap_expr(raw_val);

        if is_fn_value(val) {
            let kind = SymbolKind::Method;
            self.push_def(node, val, name, kind, Some(owner.clone()), true, false);
            self.enter_fn(name, val, binds_this(val, Some(owner)));
            return true;
        }
        // Nested object literal inside an owned top-level object (`const api = { users: { list() {} } }`):
        // register `"api.users"` so `api.users.list()` resolves cleanly without flattening to `api.list()`.
        if val.kind() == "object" {
            self.enter_object(val, &format!("{owner}.{name}"), name);
            return true;
        }
        false
    }

    fn handle_variable_declarator(&mut self, node: Node<'a>, parent: Node<'a>) -> bool {
        let (Some(name_node), Some(raw_val)) = (
            node.child_by_field_name("name"),
            node.child_by_field_name("value"),
        ) else {
            return false;
        };
        let val = unwrap_expr(raw_val);

        // CommonJS: `const util = require("./util")` / `const { a, b: c } = require("./util")`
        if self.record_commonjs_require(name_node, val) {
            return true;
        }
        if self.is_module(val) {
            self.module_names = name_node.byte_range();
        }
        let var_name = text(name_node, self.source);
        if name_node.kind() != "identifier" || var_name.is_empty() {
            return false;
        }
        let is_exported = || {
            parent
                .parent()
                .is_some_and(|p| p.kind() == "export_statement")
        };
        let kind = SymbolKind::Function;

        if is_fn_value(val) {
            // Arrow functions lexically inherit `this` and `super` from their enclosing class/object method.
            let container = if val.kind() == "arrow_function" {
                self.this_container()
            } else {
                None
            };
            self.push_def(node, val, var_name, kind, container, is_exported(), false);
            self.enter_fn(var_name, val, binds_this(val, None));
            return true;
        }

        // React HOC wrappers: `const Comp = memo(() => ...)` / `const Comp = forwardRef((p, r) => ...)`
        if let Some(inner_fn) = hoc_fn(val, self.source) {
            self.push_def(node, inner_fn, var_name, kind, None, is_exported(), false);
            self.enter_fn(var_name, inner_fn, Some(None));
            return true;
        }

        // React HOC wrapping an existing identifier at module/wrapper scope:
        // `const Bar = memo(Foo)` / `export const Bar = forwardRef(Foo)`.
        // Still return `false` so the call `memo(...)` and any comparator args (`memo(Foo, mkCmp())`)
        // are visited normally.
        if self.named_fn_depth == 0 {
            if let Some(target) = hoc_ident(val, self.source) {
                self.alias_same_file(var_name, target, is_exported());
                return false;
            }
        }

        if val.kind() == "class" {
            let cls_name = field_text(val, "name", self.source).unwrap_or(var_name);
            if self.named_fn_depth == 0 {
                self.alias_same_file(var_name, cls_name, is_exported());
            }
            self.handle_class(val, node, Some(cls_name));
            return true;
        }

        if val.kind() == "object" && self.named_fn_depth == 0 {
            self.enter_object(val, var_name, var_name);
            return true;
        }
        let end = self.scope_end(node);
        self.record_assignment(node, name_node, val, end);
        false
    }

    fn enter_module_export_pair(&mut self, pair: Node<'a>) {
        let (Some(key), Some(raw_val)) = (
            prop_name(pair, "key", self.source),
            pair.child_by_field_name("value"),
        ) else {
            self.push_children(pair);
            return;
        };
        let val = unwrap_expr(raw_val);
        if is_fn_value(val) {
            self.module_export_fn(pair, val, key);
            return;
        }
        if let Some(hint) = require_specifier(val, self.source) {
            self.add_import(ImportKind::Module, key, None, hint, true);
            return;
        }
        match val.kind() {
            "identifier" => {
                self.alias_node(key, val);
                return;
            }
            "class" => match val.child_by_field_name("name") {
                Some(name_node) => {
                    let cls_name = text(name_node, self.source);
                    if !cls_name.is_empty() && cls_name != key {
                        self.alias(key, cls_name);
                    }
                }
                None => {
                    self.handle_class(val, pair, Some(key));
                    return;
                }
            },
            "object" if self.named_fn_depth == 0 => {
                self.enter_object(val, key, key);
                return;
            }
            _ => {}
        }
        // Any other expression (e.g. `x: build()`, `C: class Named { ... }`) is walked normally.
        self.push_children(pair);
    }

    fn enter_module_export_method(&mut self, method: Node<'a>) {
        let Some(name) = prop_name(method, "name", self.source) else {
            self.push_children(method);
            return;
        };
        self.module_export_fn(method, method, name);
    }

    /// A function exported as `module.exports.<name>`.
    fn module_export_fn(&mut self, span_node: Node<'a>, func: Node<'a>, name: &str) {
        let owner = Some(MODULE_EXPORTS.to_string());
        let kind = SymbolKind::Function;
        self.push_def(span_node, func, name, kind, owner.clone(), true, true);
        self.enter_fn(name, func, binds_this(func, owner));
    }

    fn handle_commonjs_export_assignment(&mut self, node: Node<'a>) -> bool {
        let Some((has_module_exports, props, right)) = commonjs_export_chain(node, self.source)
        else {
            return false;
        };
        if has_module_exports {
            return self.module_exports_value(node, right);
        }

        // `exports.a = exports.b = value`: the first property is the definition, the rest alias it.
        let first = props[0].as_str();
        if let Some(hint) = require_specifier(right, self.source) {
            for prop in &props {
                self.add_import(ImportKind::Module, prop, None, hint, true);
            }
            return true;
        }
        if is_fn_value(right) {
            self.module_export_fn(node, right, first);
            self.alias_extra_props(&props);
            return true;
        }
        match right.kind() {
            "identifier" => {
                for prop in &props {
                    self.alias_node(prop, right);
                }
            }
            "class" => match field_text(right, "name", self.source) {
                Some(cls_name) => {
                    for prop in &props {
                        self.alias(prop, cls_name);
                    }
                    self.handle_class(right, node, Some(cls_name));
                }
                None => {
                    self.alias_extra_props(&props);
                    self.handle_class(right, node, Some(first));
                }
            },
            "object" if self.named_fn_depth == 0 => {
                self.alias_extra_props(&props);
                self.enter_object(right, first, first);
            }
            _ => return false,
        }
        true
    }

    /// `f = function () {}` defines function `f`; `X.m = fn` / `X.prototype.m = fn` define method
    /// `m` of `X`.
    fn handle_fn_assignment(&mut self, node: Node<'a>) -> bool {
        let (Some(left), Some(right)) = (
            node.child_by_field_name("left"),
            node.child_by_field_name("right"),
        ) else {
            return false;
        };
        let val = unwrap_expr(right);
        if !is_fn_value(val) {
            let end = self.fn_ranges.last().map_or(self.source.len(), |r| r.1);
            self.record_assignment(node, left, val, end);
            if left.kind() == "object_pattern" {
                self.assigned_names = left.byte_range();
            }
            return false;
        }
        let source = self.source;
        let (name, owner) = match left.kind() {
            // Only at module level: further in, the variable is usually declared outside the
            // function that assigns it, where its callers could not find this definition.
            // A name that is already imported or defined stays that one, and `exports = ...` is
            // not a function.
            "identifier" if self.fn_ranges.is_empty() => {
                let name = text(left, source);
                if self.imported.contains(name)
                    || self.is_defined(&self.qualify(name))
                    || name == "exports"
                {
                    return false;
                }
                (name, None)
            }
            "member_expression" if self.named_fn_depth == 0 => {
                let (Some(mut object), Some(name)) = (
                    left.child_by_field_name("object"),
                    prop_name(left, "property", source),
                ) else {
                    return false;
                };
                if field_text(object, "property", source) == Some("prototype") {
                    let Some(proto_owner) = object.child_by_field_name("object") else {
                        return false;
                    };
                    object = proto_owner;
                }
                let owner = text(object, source);
                // Only functions, classes, objects and namespaces this file declares have members
                // assigned (not `el.onclick = ...` or a stub `service.load = ...`). An imported
                // owner (also when shadowed) and an already defined method keep their definition.
                let declared = self.is_defined(&self.qualify(owner))
                    || (self.defined_types.get("")).is_some_and(|t| t.contains(owner));
                if object.kind() != "identifier"
                    || !declared
                    || self.imported.contains(owner)
                    || self.is_defined(&self.qualify(&format!("{owner}.{name}")))
                {
                    return false;
                }
                (name, Some(owner.to_string()))
            }
            _ => return false,
        };
        let (kind, is_exported) = match owner {
            Some(_) => (SymbolKind::Method, true),
            None => (SymbolKind::Function, false),
        };
        if let Some(owner) = &owner {
            self.scopes.push(owner.clone());
            self.stack.push(WalkEvent::Leave(SCOPE));
        }
        self.push_def(node, val, name, kind, owner.clone(), is_exported, false);
        self.enter_fn(name, val, binds_this(val, owner));
        true
    }

    fn alias_extra_props(&mut self, props: &[String]) {
        for extra in &props[1..] {
            self.alias(extra, &props[0]);
        }
    }

    /// `module.exports = right` (possibly chained with `exports = ...` / `exports.x = ...`).
    fn module_exports_value(&mut self, node: Node<'a>, right: Node<'a>) -> bool {
        if let Some(hint) = require_specifier(right, self.source) {
            self.add_import(ImportKind::Glob, "*", None, hint, true);
            self.add_import(ImportKind::Symbol, "default", Some("default"), hint, true);
            return true;
        }
        match right.kind() {
            "identifier" => self.alias_node("default", right),
            _ if is_fn_value(right) => self.default_fn(node, right, true),
            "class" => {
                let cls_name = field_text(right, "name", self.source);
                if let Some(cls_name) = cls_name {
                    self.alias("default", cls_name);
                }
                self.handle_class(right, node, Some(cls_name.unwrap_or("default")));
            }
            "object" => {
                // Defer every property into its own WalkEvent so sibling functions never nest
                // inside each other and non-function properties (`x: build()`, `...mk()`, classes)
                // are all visited.
                let children: Vec<_> = right.named_children(&mut right.walk()).collect();
                for child in children.into_iter().rev() {
                    match child.kind() {
                        "pair" | "method_definition" => {
                            self.stack.push(WalkEvent::EnterModuleExport(child))
                        }
                        "shorthand_property_identifier" => {
                            self.alias_node(text(child, self.source), child)
                        }
                        "spread_element" => {
                            let spread = child
                                .named_child(0)
                                .and_then(|n| require_specifier(unwrap_expr(n), self.source));
                            match spread {
                                Some(hint) => {
                                    self.add_import(ImportKind::Glob, "*", None, hint, true)
                                }
                                None => self.stack.push(WalkEvent::Enter(child, right)),
                            }
                        }
                        _ => self.stack.push(WalkEvent::Enter(child, right)),
                    }
                }
            }
            _ => return false,
        }
        true
    }

    /// A function value exported as `default` (`export default function ...` or
    /// `module.exports = function ...`), named after its own name when it has one.
    fn default_fn(&mut self, node: Node<'a>, func: Node<'a>, is_commonjs: bool) {
        let own_name = extract_fn_expr_name(func, self.source);
        if let Some(name) = own_name {
            self.alias("default", name);
        }
        let name = own_name.unwrap_or("default");
        let export_only = is_commonjs || own_name.is_none();
        let kind = SymbolKind::Function;
        self.push_def(node, func, name, kind, None, true, export_only);
        self.enter_fn(name, func, binds_this(func, None));
    }

    fn handle_export_statement(&mut self, node: Node<'a>) {
        if has_type_only_modifier(node) {
            return;
        }

        // Re-export from another module: `export { a, b as c } from './m'`, `export * from './m'`, `export * as ns from './m'`
        if let Some(source_node) = node.child_by_field_name("source") {
            let hint = strip_js_quotes(node_text(source_node, self.source));
            if hint.is_empty() {
                return;
            }
            let mut has_clause_or_ns = false;
            for child in node.children(&mut node.walk()) {
                match child.kind() {
                    "export_clause" => {
                        has_clause_or_ns = true;
                        self.record_specifiers(child, "export_specifier", hint, true);
                    }
                    "namespace_export" => {
                        has_clause_or_ns = true;
                        if let Some(id) = find_first_ident(child, self.source) {
                            self.add_import(ImportKind::Module, id, None, hint, true);
                        }
                    }
                    _ => {}
                }
            }
            if !has_clause_or_ns && has_token(node, "*") {
                self.add_import(ImportKind::Glob, "*", None, hint, true);
            }
            return;
        }

        // Local `export { a, b as c }` or `export { foo as default }` — including unchanged names
        // so import-then-export barrels (`import { x } from '...'; export { x };`) work.
        if let Some(clause) = named_child_of_kind(node, "export_clause") {
            self.record_specifiers(clause, "export_specifier", "", true);
            return;
        }

        if has_token(node, "default") {
            let value = node
                .child_by_field_name("value")
                .or_else(|| node.child_by_field_name("declaration"));
            if let Some(value) = value {
                if self.export_default_value(node, unwrap_expr(value)) {
                    return;
                }
            }
        }
        self.push_children(node);
    }

    /// `export default <val>`; returns false when `val` needs no special handling.
    fn export_default_value(&mut self, node: Node<'a>, val: Node<'a>) -> bool {
        if val.kind() == "identifier" {
            self.alias_node("default", val);
        } else if is_fn_value(val) {
            self.default_fn(node, val, false);
        } else if let Some(inner_fn) = hoc_fn(val, self.source) {
            let kind = SymbolKind::Function;
            self.push_def(node, inner_fn, "default", kind, None, true, true);
            self.enter_fn("default", inner_fn, Some(None));
        } else if let Some(target) = hoc_ident(val, self.source) {
            self.alias("default", target);
            self.stack.push(WalkEvent::Enter(val, node));
        } else if val.kind() == "object" {
            self.enter_object(val, "default", "default");
        } else {
            return false;
        }
        true
    }

    /// Records the `import_specifier`/`export_specifier` children of `{ a, b as c }`.
    fn record_specifiers(&mut self, list: Node<'a>, spec_kind: &str, hint: &str, reexport: bool) {
        for spec in list.named_children(&mut list.walk()) {
            if spec.kind() != spec_kind || has_type_only_modifier(spec) {
                continue;
            }
            let Some(imported) = prop_name(spec, "name", self.source) else {
                continue;
            };
            let local = prop_name(spec, "alias", self.source).unwrap_or(imported);
            self.add_import(ImportKind::Symbol, local, Some(imported), hint, reexport);
        }
    }

    fn record_import_statement(&mut self, node: Node<'a>) {
        if has_type_only_modifier(node) {
            return;
        }
        let Some(source_node) = node.child_by_field_name("source") else {
            return;
        };
        let hint = strip_js_quotes(node_text(source_node, self.source));
        if hint.is_empty() {
            return;
        }

        let mut cursor = node.walk();
        let clauses = node
            .named_children(&mut cursor)
            .filter(|c| c.kind() == "import_clause");
        for clause in clauses {
            for part in clause.named_children(&mut clause.walk()) {
                match part.kind() {
                    "identifier" => {
                        let local = text(part, self.source);
                        if !local.is_empty() {
                            let kind = ImportKind::Symbol;
                            self.add_import(kind, local, Some("default"), hint, false);
                        }
                    }
                    "namespace_import" => {
                        if let Some(local) = find_first_ident(part, self.source) {
                            self.add_import(ImportKind::Module, local, None, hint, false);
                        }
                    }
                    "named_imports" => {
                        self.record_specifiers(part, "import_specifier", hint, false)
                    }
                    _ => {}
                }
            }
        }
    }

    fn record_commonjs_require(&mut self, name_node: Node<'a>, val: Node<'a>) -> bool {
        let source = self.source;
        // `const x = require("./mod")` or `const { a, b: c } = require("./mod")`
        if let Some(hint) = require_specifier(val, source) {
            match name_node.kind() {
                "identifier" => {
                    let local = text(name_node, source);
                    if !local.is_empty() {
                        self.add_import(ImportKind::Module, local, None, hint, false);
                    }
                }
                "object_pattern" => {
                    for prop in name_node.named_children(&mut name_node.walk()) {
                        if let Some((local, imported)) = destructured_binding(prop, source) {
                            let kind = ImportKind::Symbol;
                            self.add_import(kind, local, Some(imported), hint, false);
                        }
                    }
                }
                _ => return false,
            }
            return true;
        }

        // `const foo = require("./mod").bar`
        if val.kind() == "member_expression" && name_node.kind() == "identifier" {
            let (Some(obj), Some(prop)) = (
                val.child_by_field_name("object"),
                val.child_by_field_name("property"),
            ) else {
                return false;
            };
            if let Some(hint) = require_specifier(obj, source) {
                let local = text(name_node, source);
                let imported = clean_property_name(node_text(prop, source));
                if !local.is_empty() && !imported.is_empty() {
                    self.add_import(ImportKind::Symbol, local, Some(imported), hint, false);
                    return true;
                }
            }
        }
        false
    }

    /// Records a call (`f()`), `new` expression or JSX component use at `node`.
    fn record_call(&mut self, node: Node<'a>) {
        let (site, field) = match node.kind() {
            "call_expression" => (Site::Call, "function"),
            "new_expression" => (Site::New, "constructor"),
            _ => (Site::Jsx, "name"),
        };
        let Some(raw_target) = node.child_by_field_name(field) else {
            return;
        };
        let target = match site {
            Site::Call => unwrap_callee(raw_target),
            Site::New => unwrap_expr(raw_target),
            Site::Jsx => raw_target,
        };
        let call = self.raw_call(node, site, target).or_else(|| {
            // `table[key](x)`, `table.get(key)(x)` and `(c.run || fallback)(x)` name no function.
            let slot = self.slot(target).filter(|_| site == Site::Call)?;
            let (Slot::Field(name) | Slot::Element(name) | Slot::Position(name, _)) = &slot;
            let (name, start) = (name.clone(), node.start_byte());
            let mut call = RawCall::new(target, start, name.clone(), None, name, false);
            call.slot = Some(Box::new(slot));
            Some(call)
        });
        if let Some(call) = call {
            self.record_arguments(node, target, &call);
            self.calls.push(call);
        }
    }

    /// The use `node` of the function that `target` names.
    fn raw_call(&self, node: Node<'a>, site: Site, target: Node<'a>) -> Option<RawCall> {
        let source = self.source;
        let (name, qualifier, raw_target, is_method_call, at) = match target.kind() {
            "identifier" | "shorthand_property_identifier" => {
                let name = text(target, source);
                // Lowercase ASCII JSX elements (`<div>`, `<span>`) are intrinsic HTML tags,
                // while uppercase (including Unicode), `$`, and `_` identifiers are components.
                if site == Site::Jsx && name.starts_with(|c: char| c.is_ascii_lowercase()) {
                    return None;
                }
                (name, None, name.to_string(), false, target)
            }
            "super" if site == Site::Call => (
                "constructor",
                Some("super".to_string()),
                "super".to_string(),
                true,
                target,
            ),
            "member_expression" => {
                let prop = target.child_by_field_name("property")?;
                let name = clean_property_name(node_text(prop, source));
                let object = target.child_by_field_name("object");
                let qualifier = object.and_then(|o| match site {
                    Site::Call => extract_js_receiver_or_qualifier(o, source),
                    _ => extract_js_qualifier(o, source),
                });
                let raw_target = match (&qualifier, site) {
                    (Some(q), _) => format!("{q}.{name}"),
                    (None, Site::Call) => format!(".{name}"),
                    (None, _) => name.to_string(),
                };
                (name, qualifier, raw_target, site == Site::Call, prop)
            }
            _ => return None,
        };
        if name.is_empty() {
            return None;
        }
        Some(RawCall {
            is_constructor_call: site == Site::New,
            ..RawCall::new(
                at,
                node.start_byte(),
                name.to_string(),
                qualifier,
                raw_target,
                is_method_call,
            )
        })
    }

    /// `import('./x')` or `await import('./x')`.
    fn is_module(&self, node: Node<'a>) -> bool {
        let text = text(node, self.source);
        let call = text.strip_prefix("await").unwrap_or(text);
        call.trim_start().starts_with("import(")
    }

    /// The field or table element that the expression `node` reads.
    fn slot(&self, node: Node<'a>) -> Option<Slot> {
        // `table[key] || fallback`
        let mut node = unwrap_expr(node);
        while node.kind() == "binary_expression" && !has_token(node, "&&") {
            node = unwrap_expr(node.child_by_field_name("left")?);
        }
        let object = match node.kind() {
            "member_expression" => return Some(Slot::Field(self.place_name(node)?.to_string())),
            "subscript_expression" => node,
            "call_expression" => node
                .child_by_field_name("function")
                .filter(|method| prop_name(*method, "property", self.source) == Some("get"))?,
            _ => return None,
        };
        let table = self.place_name(object.child_by_field_name("object")?)?;
        Some(Slot::Element(table.to_string()))
    }

    /// `c` for `a.b.c`, and the table that `table.values()` or `Object.entries(table)` gives.
    fn place_name(&self, node: Node<'a>) -> Option<&'a str> {
        let mut node = unwrap_expr(node);
        if node.kind() == "call_expression" {
            node = if text(node, self.source).starts_with("Object.") {
                parts(node.child_by_field_name("arguments")?).next()?
            } else {
                (node.child_by_field_name("function")?).child_by_field_name("object")?
            };
        }
        match node.kind() {
            "identifier" => Some(text(node, self.source)),
            "member_expression" => prop_name(node, "property", self.source),
            _ => None,
        }
    }

    /// Functions put into fields and tables, and variables read from them.
    fn record_stored(&mut self, node: Node<'a>, kind: &str) {
        let source = self.source;
        let field = |name| node.child_by_field_name(name);
        match kind {
            "statement_block" | "switch_body" | "for_statement" | "catch_clause"
            | "for_in_statement" => {
                self.scope_end(node);
                self.block_ends.push(node.end_byte());
                let table = field("right").and_then(|right| self.place_name(right));
                if let (Some(left), Some(table)) = (field("left"), table) {
                    self.hold_elements(left, table, node);
                }
            }
            "object" => self.record_fields(node),
            "object_pattern" if !self.module_names.contains(&node.start_byte()) => {
                for prop in parts(node) {
                    if let Some((local, field)) = destructured_binding(prop, source) {
                        let end = self.scope_end(node);
                        let slot = Slot::Field(field.to_string());
                        self.hold(local, slot, node.start_byte()..end);
                        let is_assigned = self.assigned_names.contains(&node.start_byte());
                        if let Some(held) = self.held.last_mut() {
                            held.is_assigned = is_assigned;
                        }
                    }
                }
            }
            // `<Dialog onClose={close} />`
            "jsx_attribute" => {
                let (name, value) = (node.named_child(0), node.named_child(1));
                let value = value.and_then(|value| parts(value).next());
                if let (Some(name), Some(value)) = (name, value) {
                    self.store(Slot::Field(text(name, source).to_string()), value);
                }
            }
            _ => {}
        }
    }

    /// Where the block or function around `node` ends.
    fn scope_end(&mut self, node: Node<'a>) -> usize {
        let open = (self.block_ends).partition_point(|&end| end > node.start_byte());
        self.block_ends.truncate(open);
        let function = self.fn_ranges.last().map_or(self.source.len(), |r| r.1);
        (self.block_ends.last()).map_or(function, |&end| end.min(function))
    }

    fn hold(&mut self, name: &str, slot: Slot, range: Range<usize>) {
        let name = name.to_string();
        self.held.push(RawHeld {
            name,
            slot,
            range,
            is_assigned: false,
        });
    }

    /// `run`, `[name, run]` or `(run, i)`: any of the names may be an element of `table`.
    fn hold_elements(&mut self, pattern: Node<'a>, table: &str, scope: Node<'a>) {
        let names = match pattern.kind() {
            "array_pattern" | "formal_parameters" => parts(pattern).collect(),
            _ => vec![pattern],
        };
        for name in names {
            let name = name.child_by_field_name("pattern").unwrap_or(name);
            let slot = Slot::Element(table.to_string());
            self.hold(text(name, self.source), slot, scope.byte_range());
        }
    }

    /// `c.run = f`, `table[key] = f` and `run = table[key]`, whose variable lives until `end`.
    fn record_assignment(&mut self, node: Node<'a>, target: Node<'a>, value: Node<'a>, end: usize) {
        let place = text(target, self.source);
        if target.kind() == "identifier" {
            self.record_table(place, value);
            if let Some(slot) = self.slot(value) {
                self.held.push(RawHeld {
                    name: place.to_string(),
                    slot,
                    range: node.end_byte()..end,
                    is_assigned: node.kind() == "assignment_expression",
                });
            }
        } else if !place.starts_with("exports.") && !place.starts_with(MODULE_EXPORTS) {
            if let Some(slot) = self.slot(target) {
                self.store(slot, value);
            }
        }
    }

    /// The values in an array or object, and the keys of those that have one.
    fn items(&self, literal: Node<'a>) -> impl Iterator<Item = (Option<&'a str>, Node<'a>)> {
        let source = self.source;
        parts(literal).filter_map(move |item| {
            let (key, value) = match item.kind() {
                "pair" => (
                    prop_name(item, "key", source),
                    item.child_by_field_name("value")?,
                ),
                "method_definition" => (prop_name(item, "name", source), item),
                "shorthand_property_identifier" => (Some(text(item, source)), item),
                // `["exit", exit]`
                "array" => (None, parts(item).nth(1)?),
                _ => (None, item),
            };
            Some((key, unwrap_expr(value)))
        })
    }

    /// `{ run: exit, name }`
    fn record_fields(&mut self, object: Node<'a>) {
        for (key, value) in self.items(object) {
            if let Some(key) = key {
                self.store(Slot::Field(key.to_string()), value);
            }
        }
    }

    /// The elements of the array or object `table`, also in `new Map([["exit", exit]])` and
    /// `Object.freeze([exit])`.
    fn record_table(&mut self, table: &str, mut literal: Node<'a>) {
        let is_frozen = |literal| text(literal, self.source).starts_with("Object.freeze(");
        if literal.kind() == "new_expression" || is_frozen(literal) {
            let args = literal.child_by_field_name("arguments");
            let first = args.and_then(|args| parts(args).next());
            literal = first.map_or(literal, unwrap_expr);
        }
        if !matches!(literal.kind(), "array" | "object") {
            return;
        }
        let owner = self.object_owners.get(&literal.id()).cloned();
        for (key, value) in self.items(literal) {
            let slot = Slot::Element(table.to_string());
            if !is_fn_value(value) && value.kind() != "method_definition" {
                self.store(slot, value);
            } else if let (Some(owner), Some(key)) = (owner.clone(), key) {
                // A function written there is a method of the object.
                let (start, target) = (value.start_byte(), format!("{owner}.{key}"));
                let method = RawCall::new(value, start, key.into(), Some(owner), target, true);
                self.stored.push((slot, method));
            }
        }
    }

    /// Records that `slot` holds `value` if that names something, `exit` or `pkg.exit`. The
    /// resolver finds out whether it is a function.
    fn store(&mut self, slot: Slot, value: Node<'a>) {
        let value = unwrap_expr(value);
        if let Slot::Field(name) = &slot {
            self.record_table(name, value);
            // `{ get, map }` must not be what every `x.get()` calls.
            if BUILTIN_METHODS.contains(&name.as_str()) {
                return;
            }
        }
        if matches!(
            value.kind(),
            "identifier" | "shorthand_property_identifier" | "member_expression"
        ) {
            let function = self.raw_call(value, Site::Call, value);
            // Not `make().run`.
            let function = function.filter(|f| f.qualifier.is_some() || !f.is_method_call);
            self.stored
                .extend(function.map(|function| (slot, function)));
        }
    }

    /// The functions in `new Command("exit", exit)`, `table.set("exit", exit)` and
    /// `table.push(exit)`, and the parameter of `table.forEach((run) => ...)`.
    fn record_arguments(&mut self, node: Node<'a>, target: Node<'a>, call: &RawCall) {
        let args = || {
            let args = node.child_by_field_name("arguments");
            args.into_iter().flat_map(parts)
        };
        if call.is_constructor_call {
            for (at, arg) in args().enumerate() {
                self.store(Slot::Position(call.callee_name.clone(), at), arg);
            }
            return;
        }
        let table = || target.child_by_field_name("object");
        match call.callee_name.as_str() {
            method @ ("set" | "push" | "add") => {
                if let Some(table) = table().and_then(|table| self.place_name(table)) {
                    for value in args().skip(usize::from(method == "set")) {
                        self.store(Slot::Element(table.to_string()), value);
                    }
                }
            }
            method @ ("then" | "forEach" | "map" | "filter" | "find" | "some" | "every") => {
                let callback = args().next().map(unwrap_expr);
                let callback = callback.filter(|callback| is_fn_value(*callback));
                let params = callback.and_then(|callback| callback.named_child(0));
                if let (Some(table), Some(callback), Some(params)) = (table(), callback, params) {
                    if self.is_module(table) {
                        self.module_names = params.byte_range();
                    } else if let Some(table) = self.place_name(table).filter(|_| method != "then")
                    {
                        self.hold_elements(params, table, callback);
                    }
                }
            }
            _ => {}
        }
    }

    fn add_import(
        &mut self,
        kind: ImportKind,
        local: &str,
        imported: Option<&str>,
        hint: &str,
        is_reexport: bool,
    ) {
        if !is_reexport {
            self.imported.insert(local.to_string());
        }
        let is_aliased = match kind {
            ImportKind::Module => true,
            ImportKind::Glob => false,
            ImportKind::Symbol => imported != Some(local),
        };
        self.imports.push(RawImport {
            local_name: local.to_string(),
            imported_name: imported.map(str::to_string),
            source_hint: hint.to_string(),
            kind,
            is_reexport,
            is_aliased,
            ..Default::default()
        });
    }

    /// Re-exports a same-file name: `export { target as exported }`.
    fn alias(&mut self, exported: &str, target: &str) {
        self.add_import(ImportKind::Symbol, exported, Some(target), "", true);
    }

    /// `alias(exported, ident_node text)` unless the node is empty.
    fn alias_node(&mut self, exported: &str, ident: Node<'a>) {
        let target = text(ident, self.source);
        if !target.is_empty() {
            self.alias(exported, target);
        }
    }

    /// `const name = wrapper(target)` / `const name = class target {}` at module scope: `name`
    /// resolves to `target`, and is re-exported as such when the declaration is exported.
    fn alias_same_file(&mut self, name: &str, target: &str, is_exported: bool) {
        if name == target {
            return;
        }
        self.add_import(ImportKind::Symbol, name, Some(target), "", false);
        if is_exported {
            self.alias(name, target);
        }
    }

    /// Walks an owned object literal: its direct properties become members of `owner`.
    fn enter_object(&mut self, obj: Node<'a>, owner: &str, scope: &str) {
        define_type(&mut self.defined_types, "", owner);
        self.object_owners.insert(obj.id(), owner.to_string());
        // What a module exports is called through imports.
        if owner != "default" {
            self.record_fields(obj);
            self.record_table(owner.rsplit('.').next().unwrap_or(owner), obj);
        }
        self.scopes.push(scope.to_string());
        self.stack.push(WalkEvent::Leave(SCOPE));
        self.push_children(obj);
    }

    fn push_fn_frame(&mut self, name: &str, fn_node: Node<'a>) {
        self.scopes.push(name.to_string());
        self.fn_ranges
            .push((fn_node.start_byte(), fn_node.end_byte()));
        self.named_fn_depth += 1;
    }

    /// Walks a named function's children inside its scope. `this` is `Some(owner)` when the
    /// function binds its own `this` container, `None` when it inherits it (arrow functions).
    fn enter_fn(&mut self, name: &str, fn_node: Node<'a>, this: Option<Option<String>>) {
        self.push_fn_frame(name, fn_node);
        let mut leave = SCOPE | RANGE | NAMED;
        if let Some(this) = this {
            self.class_stack.push(this);
            leave |= THIS;
        }
        self.stack.push(WalkEvent::Leave(leave));
        self.push_children(fn_node);
    }

    /// Anonymous callbacks (`useEffect(() => { const load = ... })`) track their lexical range so
    /// inner declarations never leak into the enclosing or file scope. Non-arrow functions also
    /// reset `this` so inner arrows do not inherit an outer class.
    fn enter_anon_fn(&mut self, node: Node<'a>) {
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
        let mut leave = RANGE;
        if node.kind() != "arrow_function" {
            self.class_stack.push(None);
            leave |= THIS;
        }
        self.stack.push(WalkEvent::Leave(leave));
        self.push_children(node);
    }

    /// Whether `qualified_name` is defined at module level or in an enclosing function.
    fn is_defined(&self, qualified_name: &str) -> bool {
        let mut key = (None, qualified_name.to_string());
        let scopes = std::iter::once(None).chain(self.fn_ranges.iter().copied().map(Some));
        scopes.into_iter().any(|scope| {
            key.0 = scope;
            self.defined.contains(&key)
        })
    }

    fn qualify(&self, name: &str) -> String {
        qualify(&self.scopes, ".", name)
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
        is_export_only: bool,
    ) {
        let qualified_name = self.qualify(name);
        let scope = self.fn_ranges.last().copied();
        self.defined.insert((scope, qualified_name.clone()));
        let is_main = kind == SymbolKind::Function && name == "main" && self.scopes.is_empty();

        self.defs.push(RawDef {
            name: name.to_string(),
            qualified_name,
            container,
            lexical_parent_range: self.fn_ranges.last().copied(),
            kind,
            is_exported,
            is_export_only,
            inner_self_name: extract_fn_expr_name(fn_node, self.source).map(str::to_string),
            in_anon_wrapper: self.named_fn_depth == 0 && !self.fn_ranges.is_empty(),
            is_main,
            ..RawDef::of_function(self.source, span_node, fn_node)
        });
    }
}

/// Pushes the children `nodes` of `parent` so they are walked in iteration order.
fn push_nodes<'a>(
    stack: &mut Vec<WalkEvent<'a>>,
    parent: Node<'a>,
    nodes: impl Iterator<Item = Node<'a>>,
) {
    let start = stack.len();
    stack.extend(nodes.map(|node| WalkEvent::Enter(node, parent)));
    stack[start..].reverse();
}

/// `this` binding of a function value: arrows inherit it, other functions bind `owner`.
fn binds_this(func: Node<'_>, owner: Option<String>) -> Option<Option<String>> {
    (func.kind() != "arrow_function").then_some(owner)
}

/// `A.B` of a `nested_identifier`, without any whitespace or comments between the parts.
fn dotted_name(mut node: Node<'_>, source: &str) -> String {
    let mut parts = Vec::new();
    while let (Some(object), Some(property)) = (
        node.child_by_field_name("object"),
        node.child_by_field_name("property"),
    ) {
        parts.push(text(property, source));
        node = object;
    }
    parts.push(text(node, source));
    parts.reverse();
    parts.join(".")
}

/// Unquoted text of `node`'s `field` child, `None` when missing or empty.
fn prop_name<'s>(node: Node<'_>, field: &str, source: &'s str) -> Option<&'s str> {
    let name = clean_property_name(node_text(node.child_by_field_name(field)?, source));
    (!name.is_empty()).then_some(name)
}

/// The named children of `node` without comments.
fn parts(node: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    named_children(node).into_iter().filter(|n| !n.is_extra())
}

/// The methods of the built-in objects, and what every module or class has.
#[rustfmt::skip]
const BUILTIN_METHODS: &[&str] = &[
    "add", "apply", "at", "bind", "call", "catch", "clear", "concat", "constructor", "default",
    "delete", "entries", "every", "fill", "filter", "finally", "find", "findIndex", "flat",
    "flatMap", "forEach", "from", "get", "has", "includes", "indexOf", "join", "keys", "map",
    "match", "next", "pop", "push", "reduce", "replace", "return", "reverse", "set", "shift",
    "slice", "some", "sort", "splice", "split", "test", "then", "toJSON", "toString",
    "toggle", "trim", "unshift", "values",
];

/// The names of the parameters of `func` in order.
fn param_names(func: Node<'_>, source: &str) -> Vec<String> {
    let params = func.child_by_field_name("parameters");
    let names = params.into_iter().flat_map(parts).map(|param| {
        let name = param.child_by_field_name("pattern");
        let name = name.or_else(|| param.child_by_field_name("left"));
        let name = text(name.unwrap_or(param), source);
        // `x.get()` is hardly ever what a constructor was given as `get`.
        let name = Some(name).filter(|name| !BUILTIN_METHODS.contains(name));
        name.unwrap_or_default().to_string()
    });
    names.collect()
}

fn is_fn_value(node: Node<'_>) -> bool {
    matches!(
        node.kind(),
        "arrow_function" | "function_expression" | "generator_function"
    )
}

fn extract_fn_expr_name<'s>(val: Node<'_>, source: &'s str) -> Option<&'s str> {
    match val.kind() {
        "function_expression" | "generator_function" => field_text(val, "name", source),
        _ => None,
    }
}

/// Finds the first argument of a `memo(...)`/`forwardRef(...)` wrapper that satisfies `want`,
/// looking through up to 2 layers (`memo(forwardRef(...))`).
fn react_hoc_arg<'a>(
    mut node: Node<'a>,
    source: &str,
    want: impl Fn(Node<'a>) -> bool,
) -> Option<Node<'a>> {
    for _ in 0..2 {
        node = unwrap_expr(node);
        if node.kind() != "call_expression" {
            return None;
        }
        let func = unwrap_expr(node.child_by_field_name("function")?);
        let hoc_name = match func.kind() {
            "identifier" => text(func, source),
            "member_expression" => {
                clean_property_name(node_text(func.child_by_field_name("property")?, source))
            }
            _ => return None,
        };
        if !matches!(hoc_name, "memo" | "forwardRef") {
            return None;
        }
        let args = node.child_by_field_name("arguments")?;
        let first_arg = unwrap_expr(args.named_children(&mut args.walk()).next()?);
        if want(first_arg) {
            return Some(first_arg);
        }
        node = first_arg;
    }
    None
}

/// The component function inside `memo(() => ...)` / `React.forwardRef((props, ref) => ...)`.
fn hoc_fn<'a>(node: Node<'a>, source: &str) -> Option<Node<'a>> {
    react_hoc_arg(node, source, is_fn_value)
}

/// The component identifier inside `memo(Foo)` / `memo(forwardRef(Foo))`.
fn hoc_ident<'s>(node: Node<'_>, source: &'s str) -> Option<&'s str> {
    let is_ident = |n: Node| n.kind() == "identifier" && !text(n, source).is_empty();
    react_hoc_arg(node, source, is_ident).map(|n| text(n, source))
}

/// Parenthesized/type-assertion wrappers around an expression, one layer at a time.
fn peel(node: Node<'_>) -> Option<Node<'_>> {
    match node.kind() {
        "parenthesized_expression"
        | "as_expression"
        | "satisfies_expression"
        | "non_null_expression" => node.named_child(0),
        "instantiation_expression" => node
            .child_by_field_name("expression")
            .or_else(|| node.named_child(0)),
        _ => None,
    }
}

fn unwrap_expr(mut node: Node<'_>) -> Node<'_> {
    while let Some(inner) = peel(node) {
        node = inner;
    }
    node
}

/// Unwraps a call expression's `function` child, handling tree-sitter-typescript parses where
/// unparenthesized `await f<T>()`, `!f<T>()`, `void f<T>()`, `!f!(x)`, or `a && f!(x)` attach
/// the operator inside the `function` field. Never peels operators through parentheses so
/// `(await f)<T>()` is not mistaken for a direct call to `f`.
fn unwrap_callee(mut node: Node<'_>) -> Node<'_> {
    let mut saw_parens = false;
    for _ in 0..16 {
        let inner = match node.kind() {
            "await_expression" | "unary_expression" if !saw_parens => node
                .child_by_field_name("argument")
                .or_else(|| node.named_child(0)),
            "binary_expression" if !saw_parens => node.child_by_field_name("right"),
            kind => {
                saw_parens |= kind == "parenthesized_expression";
                peel(node)
            }
        };
        let Some(inner) = inner else { break };
        node = inner;
    }
    node
}

/// Whether `node` has an anonymous keyword/punctuation child such as `default` or `*`.
fn has_token(node: Node<'_>, token: &str) -> bool {
    node.children(&mut node.walk())
        .any(|c| !c.is_named() && c.kind() == token)
}

fn has_type_only_modifier(node: Node<'_>) -> bool {
    for child in node.children(&mut node.walk()) {
        if !child.is_named() && child.kind() == "type" {
            return true;
        }
        if matches!(
            child.kind(),
            "import_clause" | "export_clause" | "namespace_export" | "identifier"
        ) {
            break;
        }
    }
    false
}

fn find_first_ident<'s>(node: Node<'_>, source: &'s str) -> Option<&'s str> {
    node.named_children(&mut node.walk())
        .filter(|c| c.kind() == "identifier")
        .map(|c| text(c, source))
        .find(|text| !text.is_empty())
}

fn require_specifier<'s>(node: Node<'_>, source: &'s str) -> Option<&'s str> {
    if node.kind() != "call_expression" {
        return None;
    }
    let func = node.child_by_field_name("function")?;
    if func.kind() != "identifier" || text(func, source) != "require" {
        return None;
    }
    let args = node.child_by_field_name("arguments")?;
    let first_arg = args.named_children(&mut args.walk()).next()?;
    if first_arg.kind() != "string" {
        return None;
    }
    Some(strip_js_quotes(node_text(first_arg, source))).filter(|spec| !spec.is_empty())
}

/// `(local, imported)` of one property of `const { a, b: c, d = 1 } = require(...)`.
fn destructured_binding<'s>(prop: Node<'_>, source: &'s str) -> Option<(&'s str, &'s str)> {
    let (local, imported) = match prop.kind() {
        "shorthand_property_identifier_pattern" => {
            let name = text(prop, source);
            (name, name)
        }
        "object_assignment_pattern" => {
            let name = text(prop.child_by_field_name("left")?, source);
            (name, name)
        }
        "pair_pattern" => {
            let key = prop.child_by_field_name("key")?;
            let value = prop.child_by_field_name("value")?;
            let target = match value.kind() {
                "assignment_pattern" => value.child_by_field_name("left").unwrap_or(value),
                _ => value,
            };
            if target.kind() != "identifier" {
                return None;
            }
            (
                text(target, source),
                clean_property_name(node_text(key, source)),
            )
        }
        _ => return None,
    };
    (!local.is_empty() && !imported.is_empty()).then_some((local, imported))
}

/// Walks chained CommonJS assignments (`module.exports = exports = { ... }` or
/// `exports.a = exports.b = fn`) down to the final right-hand expression. Returns whether
/// `module.exports` is assigned, the distinct `exports.<prop>` targets, and that expression.
fn commonjs_export_chain<'a>(
    node: Node<'a>,
    source: &str,
) -> Option<(bool, Vec<String>, Node<'a>)> {
    let mut has_module_exports = false;
    let mut props: Vec<String> = Vec::new();
    let mut curr = node;
    loop {
        let left = curr.child_by_field_name("left")?;
        let right = unwrap_expr(curr.child_by_field_name("right")?);
        let path = extract_js_qualifier(left, source)?;
        if path == MODULE_EXPORTS {
            has_module_exports = true;
        } else if path != "exports" {
            // Bare `exports` is only valid as part of a chain with `module.exports`.
            let prop = path
                .strip_prefix("module.exports.")
                .or_else(|| path.strip_prefix("exports."))?;
            if prop.is_empty() || prop.contains('.') {
                return None;
            }
            if !props.iter().any(|p| p == prop) {
                props.push(prop.to_string());
            }
        }
        if right.kind() != "assignment_expression" {
            return (has_module_exports || !props.is_empty()).then_some((
                has_module_exports,
                props,
                right,
            ));
        }
        curr = right;
    }
}

fn extract_class_base(class_node: Node<'_>, source: &str) -> Option<String> {
    let mut cursor = class_node.walk();
    let heritages = class_node
        .named_children(&mut cursor)
        .filter(|c| c.kind() == "class_heritage");
    for heritage in heritages {
        for part in heritage.named_children(&mut heritage.walk()) {
            let base = match part.kind() {
                "implements_clause" => continue,
                "extends_clause" => part
                    .named_children(&mut part.walk())
                    .filter(|c| c.kind() != "type_arguments")
                    .find_map(|c| extract_js_qualifier(c, source)),
                _ => extract_js_qualifier(part, source),
            };
            if base.is_some() {
                return base;
            }
        }
    }
    None
}

/// Like `extract_js_qualifier`, but also maps built-in JS literal receivers (`[].map()`,
/// `"x".split()`, `/re/.test()`) to their built-in global constructor names so they stay External.
fn extract_js_receiver_or_qualifier(root: Node<'_>, source: &str) -> Option<String> {
    let curr = unwrap_expr(root);
    match curr.kind() {
        "array" => Some("Array".to_string()),
        "string" | "template_string" => Some("String".to_string()),
        "number" => Some("Number".to_string()),
        "regex" => Some("RegExp".to_string()),
        _ => extract_js_qualifier(curr, source),
    }
}

/// Iteratively extracts a dotted qualifier (`this`, `super`, `foo`, `a.b.c`) from a JS/TS
/// expression node, returning `None` for call chains (`getObj().x`) or complex expressions.
fn extract_js_qualifier(root: Node<'_>, source: &str) -> Option<String> {
    let mut segs: Vec<&str> = Vec::new();
    let mut curr = unwrap_expr(root);
    loop {
        match curr.kind() {
            "this" | "super" => {
                segs.push(curr.kind());
                break;
            }
            "identifier" | "type_identifier" => {
                let text = text(curr, source);
                if text.is_empty() {
                    return None;
                }
                segs.push(text);
                break;
            }
            "member_expression" | "nested_identifier" => {
                let prop = curr
                    .child_by_field_name("property")
                    .or_else(|| curr.named_child(1))?;
                let name = clean_property_name(node_text(prop, source));
                if name.is_empty() {
                    return None;
                }
                segs.push(name);
                let obj = curr
                    .child_by_field_name("object")
                    .or_else(|| curr.named_child(0))?;
                curr = unwrap_expr(obj);
            }
            "generic_type" => {
                curr = curr
                    .child_by_field_name("name")
                    .or_else(|| curr.named_child(0))?;
            }
            _ => return None,
        }
    }
    segs.reverse();
    Some(segs.join("."))
}

fn strip_js_quotes(raw: &str) -> &str {
    strip_quotes(raw, &['"', '\'', '`'])
}

fn clean_property_name(raw: &str) -> &str {
    strip_js_quotes(raw).trim()
}
