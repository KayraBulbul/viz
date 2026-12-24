use crate::analyze::{
    format_signature, line_count, node_text, ExtractedFile, ImportKind, LanguageExtractor, RawCall,
    RawDef, RawImport,
};
use crate::schema::{Language, SymbolKind};
use std::collections::{HashMap, HashSet};
use tree_sitter::{Node, Tree};

pub struct TsExtractor;
pub struct TsxExtractor;
pub struct JsExtractor;

const MAX_QUALIFIED_SCOPES: usize = 12;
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
        allow_module_entry: true,
        line_count: line_count(source),
    }
}

// Flags for `WalkEvent::Leave`: which scope stacks to pop once a node's children are walked.
const SCOPE: u8 = 1;
const THIS: u8 = 2;
const RANGE: u8 = 4;
const NAMED: u8 = 8;

enum WalkEvent<'a> {
    Enter(Node<'a>),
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
    /// Depth of enclosing *named* functions/methods (excludes anonymous IIFE/UMD wrappers and
    /// top-level callbacks like `describe(() => { ... })`).
    named_fn_depth: usize,
    /// Maps an `object` AST node's `id()` to its owning container name (e.g. `"api"`, `"api.users"`, `"default"`).
    /// Only direct properties of owned objects get a container; anonymous objects and objects inside
    /// named functions/methods stay unowned so they never pollute class methods or top-level functions.
    object_owners: HashMap<usize, String>,
    /// Pending walk events; an explicit stack keeps deeply nested files from overflowing the call stack.
    stack: Vec<WalkEvent<'a>>,
}

impl<'a> ExtractCtx<'a> {
    fn walk(&mut self, root: Node<'a>) {
        self.stack.push(WalkEvent::Enter(root));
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
                WalkEvent::Enter(node) => self.handle_node(node),
            }
        }
    }

    fn handle_node(&mut self, node: Node<'a>) {
        // Handlers that return `false` leave the node to the generic child walk (`_` arm).
        match node.kind() {
            "import_statement" => self.record_import_statement(node),
            "export_statement" => self.handle_export_statement(node),
            "class_declaration" | "abstract_class_declaration" | "class" => {
                self.handle_class(node, None)
            }
            "function_declaration" | "generator_function_declaration" => {
                self.handle_function_decl(node)
            }
            "arrow_function" | "function_expression" | "generator_function" => {
                self.enter_anon_fn(node)
            }
            "internal_module" | "module" if node.is_named() => self.handle_namespace(node),
            "method_definition" => self.handle_method_def(node),
            "public_field_definition" | "field_definition" if self.handle_class_field_fn(node) => {}
            "variable_declarator" if self.handle_variable_declarator(node) => {}
            "pair" if self.handle_object_pair(node) => {}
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
            _ => self.push_children(node),
        }
    }

    /// Pushes `nodes` so they are walked in iteration order.
    fn push_nodes(&mut self, nodes: impl Iterator<Item = Node<'a>>) {
        let start = self.stack.len();
        self.stack.extend(nodes.map(WalkEvent::Enter));
        self.stack[start..].reverse();
    }

    fn push_children(&mut self, node: Node<'a>) {
        self.push_nodes(node.children(&mut node.walk()));
    }

    fn this_container(&self) -> Option<String> {
        self.class_stack.last().cloned().flatten()
    }

    /// Names a class/function declaration, aliasing `default` to it when default-exported.
    /// Unnamed default exports are called `default`; other unnamed declarations stay `None`.
    fn declared_name<'n>(&mut self, node: Node<'a>, explicit: Option<&'n str>) -> Option<&'n str> {
        let is_default = is_default_exported(node);
        if let (Some(name), true) = (explicit, is_default) {
            self.alias("default", name);
        }
        explicit.or(is_default.then_some("default"))
    }

    fn handle_class(&mut self, node: Node<'a>, name_override: Option<&str>) {
        let explicit = name_override.or_else(|| field_text(node, "name", self.source));
        let name = self.declared_name(node, explicit);
        // Unnamed class expressions (`return class { load() {} }`) must isolate their methods
        // from any enclosing class on `class_stack`.
        self.class_stack.push(name.map(str::to_string));
        let mut leave = THIS;
        if let Some(name) = name {
            if self.named_fn_depth == 0 {
                self.add_defined_type(name);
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
                    self.add_defined_type(&path);
                }
            }
            self.scopes.push(name);
            self.stack.push(WalkEvent::Leave(SCOPE));
        }
        self.push_children(node);
    }

    fn handle_function_decl(&mut self, node: Node<'a>) {
        let explicit = field_text(node, "name", self.source);
        let Some(name) = self.declared_name(node, explicit) else {
            self.enter_anon_fn(node);
            return;
        };
        let is_exported = is_inside_export_statement(node);
        let kind = SymbolKind::Function;
        self.push_def(node, node, name, kind, None, is_exported, name == "default");
        self.enter_fn(name, node, Some(None));
    }

    fn handle_method_def(&mut self, node: Node<'a>) {
        let Some(name) = prop_name(node, "name", self.source) else {
            self.push_children(node);
            return;
        };
        let (container, this) = match node.parent() {
            Some(p) if p.kind() == "class_body" => (self.this_container(), None),
            Some(p) if p.kind() == "object" => {
                let owner = self.object_owners.get(&p.id()).cloned();
                (owner.clone(), Some(owner))
            }
            _ => (None, Some(None)),
        };
        // Shorthand methods inside classes or object literals are ALWAYS `SymbolKind::Method`
        // (never bare callable `Function`s), preventing `{ save() { save(); } }` self-loops.
        self.push_def(node, node, name, SymbolKind::Method, container, true, false);
        self.enter_fn(name, node, this);
    }

    fn handle_class_field_fn(&mut self, node: Node<'a>) -> bool {
        if !node.parent().is_some_and(|p| p.kind() == "class_body") {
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
            return false;
        }
        let container = self.this_container();
        self.push_def(node, val, name, SymbolKind::Method, container, true, false);

        // LIFO stack order: walk decorators and computed property name FIRST (in outer scope),
        // then activate the method's scope/fn_range and walk `val`'s children, then pop.
        self.stack.push(WalkEvent::Leave(SCOPE | RANGE | NAMED));
        self.push_children(val);
        self.stack.push(WalkEvent::PushFn(name, val));
        let mut cursor = node.walk();
        self.push_nodes(
            node.children(&mut cursor)
                .filter(|c| c.id() != raw_val.id()),
        );
        true
    }

    fn handle_object_pair(&mut self, node: Node<'a>) -> bool {
        let Some(owner) = node
            .parent()
            .filter(|p| p.kind() == "object")
            .and_then(|p| self.object_owners.get(&p.id()).cloned())
        else {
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

    fn handle_variable_declarator(&mut self, node: Node<'a>) -> bool {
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
        let var_name = trimmed(name_node, self.source);
        if name_node.kind() != "identifier" || var_name.is_empty() {
            return false;
        }
        let is_exported = node.parent().is_some_and(is_inside_export_statement);
        let kind = SymbolKind::Function;

        if is_fn_value(val) {
            // Arrow functions lexically inherit `this` and `super` from their enclosing class/object method.
            let container = if val.kind() == "arrow_function" {
                self.this_container()
            } else {
                None
            };
            self.push_def(node, val, var_name, kind, container, is_exported, false);
            self.enter_fn(var_name, val, binds_this(val, None));
            return true;
        }

        // React HOC wrappers: `const Comp = memo(() => ...)` / `const Comp = forwardRef((p, r) => ...)`
        if let Some(inner_fn) = hoc_fn(val, self.source) {
            self.push_def(node, inner_fn, var_name, kind, None, is_exported, false);
            self.enter_fn(var_name, inner_fn, Some(None));
            return true;
        }

        // React HOC wrapping an existing identifier at module/wrapper scope:
        // `const Bar = memo(Foo)` / `export const Bar = forwardRef(Foo)`.
        // Still return `false` so the call `memo(...)` and any comparator args (`memo(Foo, mkCmp())`)
        // are visited normally.
        if self.named_fn_depth == 0 {
            if let Some(target) = hoc_ident(val, self.source) {
                self.alias_same_file(var_name, target, is_exported);
                return false;
            }
        }

        if val.kind() == "class" {
            let cls_name = field_text(val, "name", self.source).unwrap_or(var_name);
            if self.named_fn_depth == 0 {
                self.alias_same_file(var_name, cls_name, is_exported);
            }
            self.handle_class(val, Some(cls_name));
            return true;
        }

        if val.kind() == "object" && self.named_fn_depth == 0 {
            self.enter_object(val, var_name, var_name);
            return true;
        }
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
                    let cls_name = trimmed(name_node, self.source);
                    if !cls_name.is_empty() && cls_name != key {
                        self.alias(key, cls_name);
                    }
                }
                None => {
                    self.handle_class(val, Some(key));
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
                    self.handle_class(right, Some(cls_name));
                }
                None => {
                    self.alias_extra_props(&props);
                    self.handle_class(right, Some(first));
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
            return false;
        }
        let source = self.source;
        let (name, owner) = match left.kind() {
            // Only at module level: further in, the variable is usually declared outside the
            // function that assigns it, where its callers could not find this definition.
            // A name that is already imported or defined stays that one, and `exports = ...` is
            // not a function.
            "identifier" if self.fn_ranges.is_empty() => {
                let name = trimmed(left, source);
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
                let owner = trimmed(object, source);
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
                self.handle_class(right, Some(cls_name.unwrap_or("default")));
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
                            self.alias_node(trimmed(child, self.source), child)
                        }
                        "spread_element" => {
                            let spread = child
                                .named_child(0)
                                .and_then(|n| require_specifier(unwrap_expr(n), self.source));
                            match spread {
                                Some(hint) => {
                                    self.add_import(ImportKind::Glob, "*", None, hint, true)
                                }
                                None => self.stack.push(WalkEvent::Enter(child)),
                            }
                        }
                        _ => self.stack.push(WalkEvent::Enter(child)),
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
        let clause = node
            .children(&mut node.walk())
            .find(|c| c.kind() == "export_clause");
        if let Some(clause) = clause {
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
            self.stack.push(WalkEvent::Enter(val));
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
                        let local = trimmed(part, self.source);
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
                    let local = trimmed(name_node, source);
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
                let local = trimmed(name_node, source);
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
        let source = self.source;

        let (name, qualifier, raw_target, is_method_call, pos) = match target.kind() {
            "identifier" => {
                let name = trimmed(target, source);
                // Lowercase ASCII JSX elements (`<div>`, `<span>`) are intrinsic HTML tags,
                // while uppercase (including Unicode), `$`, and `_` identifiers are components.
                if site == Site::Jsx && name.starts_with(|c: char| c.is_ascii_lowercase()) {
                    return;
                }
                (name, None, name.to_string(), false, target.start_position())
            }
            "super" if site == Site::Call => (
                "constructor",
                Some("super".to_string()),
                "super".to_string(),
                true,
                target.start_position(),
            ),
            "member_expression" => {
                let Some(prop) = target.child_by_field_name("property") else {
                    return;
                };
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
                (
                    name,
                    qualifier,
                    raw_target,
                    site == Site::Call,
                    prop.start_position(),
                )
            }
            _ => return,
        };
        if name.is_empty() {
            return;
        }
        self.calls.push(RawCall {
            callee_name: name.to_string(),
            qualifier,
            raw_target,
            line: pos.row + 1,
            col: pos.column + 1,
            byte: node.start_byte(),
            is_method_call,
            is_constructor_call: site == Site::New,
        });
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
            relative_dots: 0,
            module_scope: String::new(),
            is_reexport,
            is_aliased,
        });
    }

    /// Re-exports a same-file name: `export { target as exported }`.
    fn alias(&mut self, exported: &str, target: &str) {
        self.add_import(ImportKind::Symbol, exported, Some(target), "", true);
    }

    /// `alias(exported, ident_node text)` unless the node is empty.
    fn alias_node(&mut self, exported: &str, ident: Node<'a>) {
        let target = trimmed(ident, self.source);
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

    fn add_defined_type(&mut self, name: &str) {
        self.defined_types
            .entry(String::new())
            .or_default()
            .insert(name.to_string());
    }

    /// Walks an owned object literal: its direct properties become members of `owner`.
    fn enter_object(&mut self, obj: Node<'a>, owner: &str, scope: &str) {
        self.add_defined_type(owner);
        self.object_owners.insert(obj.id(), owner.to_string());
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

    /// `name` under the current scopes. The scope chain is capped to prevent quadratic JSON
    /// growth on pathologically nested code.
    fn qualify(&self, name: &str) -> String {
        if self.scopes.is_empty() {
            return name.to_string();
        }
        let start = self.scopes.len().saturating_sub(MAX_QUALIFIED_SCOPES);
        format!("{}.{}", self.scopes[start..].join("."), name)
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
            is_export_only,
            inner_self_name: extract_fn_expr_name(fn_node, self.source).map(str::to_string),
            in_anon_wrapper: self.named_fn_depth == 0 && !self.fn_ranges.is_empty(),
            is_main,
            start_byte: fn_node.start_byte(),
            end_byte: fn_node.end_byte(),
        });
    }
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
        parts.push(trimmed(property, source));
        node = object;
    }
    parts.push(trimmed(node, source));
    parts.reverse();
    parts.join(".")
}

fn trimmed<'s>(node: Node<'_>, source: &'s str) -> &'s str {
    node_text(node, source).trim()
}

/// Trimmed text of `node`'s `field` child, `None` when missing or empty.
fn field_text<'s>(node: Node<'_>, field: &str, source: &'s str) -> Option<&'s str> {
    let text = trimmed(node.child_by_field_name(field)?, source);
    (!text.is_empty()).then_some(text)
}

/// Unquoted text of `node`'s `field` child, `None` when missing or empty.
fn prop_name<'s>(node: Node<'_>, field: &str, source: &'s str) -> Option<&'s str> {
    let name = clean_property_name(node_text(node.child_by_field_name(field)?, source));
    (!name.is_empty()).then_some(name)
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
            "identifier" => trimmed(func, source),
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
    let is_ident = |n: Node| n.kind() == "identifier" && !trimmed(n, source).is_empty();
    react_hoc_arg(node, source, is_ident).map(|n| trimmed(n, source))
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

fn is_inside_export_statement(node: Node<'_>) -> bool {
    node.parent()
        .is_some_and(|p| p.kind() == "export_statement")
}

fn is_default_exported(node: Node<'_>) -> bool {
    node.parent()
        .is_some_and(|p| p.kind() == "export_statement" && has_token(p, "default"))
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
        .map(|c| trimmed(c, source))
        .find(|text| !text.is_empty())
}

fn require_specifier<'s>(node: Node<'_>, source: &'s str) -> Option<&'s str> {
    if node.kind() != "call_expression" {
        return None;
    }
    let func = node.child_by_field_name("function")?;
    if func.kind() != "identifier" || trimmed(func, source) != "require" {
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
            let name = trimmed(prop, source);
            (name, name)
        }
        "object_assignment_pattern" => {
            let name = trimmed(prop.child_by_field_name("left")?, source);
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
                trimmed(target, source),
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
                let text = trimmed(curr, source);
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
    let trimmed = raw.trim();
    match trimmed.as_bytes() {
        [quote @ (b'"' | b'\'' | b'`'), .., last] if quote == last => {
            &trimmed[1..trimmed.len() - 1]
        }
        _ => trimmed,
    }
}

fn clean_property_name(raw: &str) -> &str {
    strip_js_quotes(raw).trim()
}
