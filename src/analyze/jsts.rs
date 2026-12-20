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
        defs: Vec::new(),
        imports: Vec::new(),
        calls: Vec::new(),
        class_bases: HashMap::new(),
        defined_types: HashMap::new(),
        scopes: Vec::new(),
        class_stack: Vec::new(),
        fn_ranges: Vec::new(),
        named_fn_depth: 0,
        object_owners: HashMap::new(),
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
        allow_module_entry: true,
        line_count: line_count(source),
    }
}

enum WalkEvent<'a> {
    Enter(Node<'a>),
    EnterModuleExportPair(Node<'a>),
    EnterModuleExportMethod(Node<'a>),
    PushFnScope(String, (usize, usize)),
    PopScope,
    PopClass,
    PopFnRange,
    PopNamedFn,
}

struct ExtractCtx<'a> {
    source: &'a str,
    defs: Vec<RawDef>,
    imports: Vec<RawImport>,
    calls: Vec<RawCall>,
    class_bases: HashMap<String, Vec<String>>,
    defined_types: HashMap<String, HashSet<String>>,
    scopes: Vec<String>,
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
}

impl<'a> ExtractCtx<'a> {
    fn current_this_container(&self) -> Option<String> {
        self.class_stack.last().and_then(|c| c.clone())
    }

    fn walk_iterative(&mut self, root: Node<'a>) {
        let mut stack = vec![WalkEvent::Enter(root)];
        while let Some(event) = stack.pop() {
            match event {
                WalkEvent::PopScope => {
                    self.scopes.pop();
                }
                WalkEvent::PopClass => {
                    self.class_stack.pop();
                }
                WalkEvent::PopFnRange => {
                    self.fn_ranges.pop();
                }
                WalkEvent::PopNamedFn => {
                    self.named_fn_depth = self.named_fn_depth.saturating_sub(1);
                }
                WalkEvent::PushFnScope(name, range) => {
                    self.scopes.push(name);
                    self.fn_ranges.push(range);
                    self.named_fn_depth += 1;
                }
                WalkEvent::EnterModuleExportPair(pair_node) => {
                    self.enter_module_export_pair(pair_node, &mut stack);
                }
                WalkEvent::EnterModuleExportMethod(method_node) => {
                    self.enter_module_export_method(method_node, &mut stack);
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
            "import_statement" => {
                self.record_import_statement(node);
            }
            "export_statement" => {
                self.handle_export_statement(node, stack);
            }
            "class_declaration" | "abstract_class_declaration" | "class" => {
                self.handle_class(node, None, stack);
            }
            "function_declaration" | "generator_function_declaration" => {
                self.handle_function_decl(node, stack);
            }
            "arrow_function" | "function_expression" | "generator_function" => {
                // Track lexical function range for anonymous callbacks (`useEffect(() => { const load = ... })`)
                // so inner declarations never leak into enclosing or file scope. Non-arrow functions
                // also reset `this` so inner arrows do not inherit an outer class.
                self.fn_ranges.push((node.start_byte(), node.end_byte()));
                stack.push(WalkEvent::PopFnRange);
                if node.kind() != "arrow_function" {
                    self.class_stack.push(None);
                    stack.push(WalkEvent::PopClass);
                }
                self.push_children(node, stack);
            }
            "method_definition" => {
                self.handle_method_def(node, stack);
            }
            "public_field_definition" | "field_definition" => {
                if !self.handle_class_field_fn(node, stack) {
                    self.push_children(node, stack);
                }
            }
            "variable_declarator" => {
                if !self.handle_variable_declarator(node, stack) {
                    self.push_children(node, stack);
                }
            }
            "pair" => {
                if !self.handle_object_pair(node, stack) {
                    self.push_children(node, stack);
                }
            }
            "assignment_expression" => {
                if !self.handle_commonjs_export_assignment(node, stack) {
                    self.push_children(node, stack);
                }
            }
            "call_expression" => {
                self.record_call_expression(node);
                self.push_children(node, stack);
            }
            "new_expression" => {
                self.record_new_expression(node);
                self.push_children(node, stack);
            }
            "jsx_opening_element" | "jsx_self_closing_element" => {
                self.record_jsx_component(node);
                self.push_children(node, stack);
            }
            _ => self.push_children(node, stack),
        }
    }

    fn handle_class(
        &mut self,
        node: Node<'a>,
        override_name: Option<String>,
        stack: &mut Vec<WalkEvent<'a>>,
    ) {
        let explicit_name = override_name.or_else(|| {
            node.child_by_field_name("name")
                .map(|n| node_text(n, self.source).trim().to_string())
                .filter(|s| !s.is_empty())
        });
        let is_default = is_default_exported(node);
        let cls_name = match explicit_name {
            Some(n) => {
                if is_default {
                    self.push_local_alias("default", &n);
                }
                Some(n)
            }
            None if is_default => Some("default".to_string()),
            None => None,
        };

        if let Some(cls_name) = cls_name {
            if self.named_fn_depth == 0 {
                self.defined_types
                    .entry(String::new())
                    .or_default()
                    .insert(cls_name.clone());
            }
            if let Some(base) = extract_class_base(node, self.source) {
                self.class_bases
                    .entry(cls_name.clone())
                    .or_default()
                    .push(base);
            }
            self.scopes.push(cls_name.clone());
            self.class_stack.push(Some(cls_name));
            stack.push(WalkEvent::PopClass);
            stack.push(WalkEvent::PopScope);
        } else {
            // Unnamed class expressions (`return class { load() {} }`) must isolate their methods
            // from any enclosing class on `class_stack`.
            self.class_stack.push(None);
            stack.push(WalkEvent::PopClass);
        }
        self.push_children(node, stack);
    }

    fn handle_function_decl(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        let explicit_name = node
            .child_by_field_name("name")
            .map(|n| node_text(n, self.source).trim().to_string())
            .filter(|s| !s.is_empty());
        let is_default = is_default_exported(node);
        let name = match explicit_name {
            Some(n) => {
                if is_default {
                    self.push_local_alias("default", &n);
                }
                n
            }
            None if is_default => "default".to_string(),
            None => {
                self.class_stack.push(None);
                self.fn_ranges.push((node.start_byte(), node.end_byte()));
                stack.push(WalkEvent::PopFnRange);
                stack.push(WalkEvent::PopClass);
                self.push_children(node, stack);
                return;
            }
        };

        let is_exported = is_inside_export_statement(node);
        let is_export_only = name == "default";
        self.push_def(
            node,
            node,
            &name,
            SymbolKind::Function,
            None,
            is_exported,
            is_export_only,
        );
        self.scopes.push(name);
        self.class_stack.push(None);
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
        self.named_fn_depth += 1;
        stack.push(WalkEvent::PopNamedFn);
        stack.push(WalkEvent::PopFnRange);
        stack.push(WalkEvent::PopClass);
        stack.push(WalkEvent::PopScope);
        self.push_children(node, stack);
    }

    fn handle_method_def(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        let Some(name_node) = node.child_by_field_name("name") else {
            self.push_children(node, stack);
            return;
        };
        let name = clean_property_name(node_text(name_node, self.source));
        if name.is_empty() {
            self.push_children(node, stack);
            return;
        }
        let parent = node.parent();
        let (container, push_this_override) = match parent {
            Some(p) if p.kind() == "class_body" => (self.current_this_container(), None),
            Some(p) if p.kind() == "object" => {
                let owner = self.object_owners.get(&p.id()).cloned();
                (owner.clone(), Some(owner))
            }
            _ => (None, Some(None)),
        };
        // Shorthand methods inside classes or object literals are ALWAYS `SymbolKind::Method`
        // (never bare callable `Function`s), preventing `{ save() { save(); } }` self-loops.
        self.push_def(
            node,
            node,
            &name,
            SymbolKind::Method,
            container,
            true,
            false,
        );
        self.scopes.push(name);
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
        self.named_fn_depth += 1;
        stack.push(WalkEvent::PopNamedFn);
        stack.push(WalkEvent::PopFnRange);
        if let Some(this_ctx) = push_this_override {
            self.class_stack.push(this_ctx);
            stack.push(WalkEvent::PopClass);
        }
        stack.push(WalkEvent::PopScope);
        self.push_children(node, stack);
    }

    fn handle_class_field_fn(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) -> bool {
        if !node.parent().is_some_and(|p| p.kind() == "class_body") {
            return false;
        }
        let Some(name_node) = node.child_by_field_name("name") else {
            return false;
        };
        let Some(raw_val) = node.child_by_field_name("value") else {
            return false;
        };
        let val = unwrap_expr(raw_val);
        if !is_fn_value(val) {
            return false;
        }
        let name = clean_property_name(node_text(name_node, self.source));
        if name.is_empty() {
            return false;
        }
        let container = self.current_this_container();
        self.push_def(node, val, &name, SymbolKind::Method, container, true, false);

        // LIFO stack order: walk decorators and computed property name FIRST (in outer scope),
        // then activate the method's scope/fn_range and walk `val`'s children, then pop.
        stack.push(WalkEvent::PopNamedFn);
        stack.push(WalkEvent::PopFnRange);
        stack.push(WalkEvent::PopScope);
        self.push_children(val, stack);
        stack.push(WalkEvent::PushFnScope(
            name,
            (val.start_byte(), val.end_byte()),
        ));
        let mut cursor = node.walk();
        let non_val_children: Vec<Node<'a>> = node
            .children(&mut cursor)
            .filter(|c| c.id() != raw_val.id())
            .collect();
        for child in non_val_children.into_iter().rev() {
            stack.push(WalkEvent::Enter(child));
        }
        true
    }

    fn handle_object_pair(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) -> bool {
        let Some(parent_obj) = node.parent().filter(|p| p.kind() == "object") else {
            return false;
        };
        let Some(owner) = self.object_owners.get(&parent_obj.id()).cloned() else {
            return false;
        };
        let Some(key_node) = node.child_by_field_name("key") else {
            return false;
        };
        let Some(raw_val) = node.child_by_field_name("value") else {
            return false;
        };
        let val = unwrap_expr(raw_val);
        let name = clean_property_name(node_text(key_node, self.source));
        if name.is_empty() {
            return false;
        }

        if is_fn_value(val) {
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
            self.fn_ranges.push((val.start_byte(), val.end_byte()));
            self.named_fn_depth += 1;
            stack.push(WalkEvent::PopNamedFn);
            stack.push(WalkEvent::PopFnRange);
            if val.kind() != "arrow_function" {
                self.class_stack.push(Some(owner));
                stack.push(WalkEvent::PopClass);
            }
            stack.push(WalkEvent::PopScope);
            self.push_children(val, stack);
            return true;
        }

        // Nested object literal inside an owned top-level object (`const api = { users: { list() {} } }`):
        // register `"api.users"` so `api.users.list()` resolves cleanly without flattening to `api.list()`.
        if val.kind() == "object" {
            let nested_owner = format!("{owner}.{name}");
            self.defined_types
                .entry(String::new())
                .or_default()
                .insert(nested_owner.clone());
            self.object_owners.insert(val.id(), nested_owner);
            self.scopes.push(name);
            stack.push(WalkEvent::PopScope);
            self.push_children(val, stack);
            return true;
        }

        false
    }

    fn handle_variable_declarator(
        &mut self,
        node: Node<'a>,
        stack: &mut Vec<WalkEvent<'a>>,
    ) -> bool {
        let Some(name_node) = node.child_by_field_name("name") else {
            return false;
        };
        let Some(raw_val) = node.child_by_field_name("value") else {
            return false;
        };
        let val = unwrap_expr(raw_val);

        // CommonJS: `const util = require("./util")` / `const { a, b: c } = require("./util")`
        if self.try_record_commonjs_require(name_node, val) {
            return true;
        }

        if name_node.kind() != "identifier" {
            return false;
        }
        let var_name = node_text(name_node, self.source).trim().to_string();
        if var_name.is_empty() {
            return false;
        }

        let is_exported = node.parent().is_some_and(is_inside_export_statement);

        if is_fn_value(val) {
            // Arrow functions lexically inherit `this` and `super` from their enclosing class/object method.
            let is_arrow = val.kind() == "arrow_function";
            let container = if is_arrow {
                self.current_this_container()
            } else {
                None
            };
            self.push_def(
                node,
                val,
                &var_name,
                SymbolKind::Function,
                container,
                is_exported,
                false,
            );
            self.scopes.push(var_name);
            self.fn_ranges.push((val.start_byte(), val.end_byte()));
            self.named_fn_depth += 1;
            stack.push(WalkEvent::PopNamedFn);
            stack.push(WalkEvent::PopFnRange);
            if !is_arrow {
                self.class_stack.push(None);
                stack.push(WalkEvent::PopClass);
            }
            stack.push(WalkEvent::PopScope);
            self.push_children(val, stack);
            return true;
        }

        // React HOC wrappers: `const Comp = memo(() => ...)` / `const Comp = forwardRef((p, r) => ...)`
        if let Some(inner_fn) = extract_react_hoc_fn(val, self.source) {
            self.push_def(
                node,
                inner_fn,
                &var_name,
                SymbolKind::Function,
                None,
                is_exported,
                false,
            );
            self.scopes.push(var_name);
            self.fn_ranges
                .push((inner_fn.start_byte(), inner_fn.end_byte()));
            self.named_fn_depth += 1;
            stack.push(WalkEvent::PopNamedFn);
            stack.push(WalkEvent::PopFnRange);
            self.class_stack.push(None);
            stack.push(WalkEvent::PopClass);
            stack.push(WalkEvent::PopScope);
            self.push_children(inner_fn, stack);
            return true;
        }

        // React HOC wrapping an existing identifier at module/wrapper scope:
        // `const Bar = memo(Foo)` / `export const Bar = forwardRef(Foo)`.
        // Still return `false` so the call `memo(...)` and any comparator args (`memo(Foo, mkCmp())`)
        // are visited normally.
        if self.named_fn_depth == 0 {
            if let Some(target_ident) = extract_react_hoc_ident(val, self.source) {
                if target_ident != var_name {
                    self.push_same_file_alias(&var_name, &target_ident, false);
                    if is_exported {
                        self.push_local_alias(&var_name, &target_ident);
                    }
                }
                return false;
            }
        }

        if val.kind() == "class" {
            if let Some(cls_name) = val
                .child_by_field_name("name")
                .map(|n| node_text(n, self.source).trim().to_string())
                .filter(|s| !s.is_empty())
            {
                if cls_name != var_name && self.named_fn_depth == 0 {
                    self.push_same_file_alias(&var_name, &cls_name, false);
                    if is_exported {
                        self.push_local_alias(&var_name, &cls_name);
                    }
                }
                self.handle_class(val, Some(cls_name), stack);
            } else {
                self.handle_class(val, Some(var_name), stack);
            }
            return true;
        }

        if val.kind() == "object" && self.named_fn_depth == 0 {
            self.defined_types
                .entry(String::new())
                .or_default()
                .insert(var_name.clone());
            self.object_owners.insert(val.id(), var_name.clone());
            self.scopes.push(var_name);
            stack.push(WalkEvent::PopScope);
            self.push_children(val, stack);
            return true;
        }

        false
    }

    fn enter_module_export_pair(&mut self, pair_node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        let (Some(k), Some(raw_v)) = (
            pair_node.child_by_field_name("key"),
            pair_node.child_by_field_name("value"),
        ) else {
            self.push_children(pair_node, stack);
            return;
        };
        let key_name = clean_property_name(node_text(k, self.source));
        let v = unwrap_expr(raw_v);
        if key_name.is_empty() {
            self.push_children(pair_node, stack);
            return;
        }
        if is_fn_value(v) {
            self.push_def(
                pair_node,
                v,
                &key_name,
                SymbolKind::Function,
                Some("module.exports".to_string()),
                true,
                true,
            );
            self.scopes.push(key_name);
            self.fn_ranges.push((v.start_byte(), v.end_byte()));
            self.named_fn_depth += 1;
            stack.push(WalkEvent::PopNamedFn);
            stack.push(WalkEvent::PopFnRange);
            if v.kind() != "arrow_function" {
                self.class_stack.push(Some("module.exports".to_string()));
                stack.push(WalkEvent::PopClass);
            }
            stack.push(WalkEvent::PopScope);
            self.push_children(v, stack);
            return;
        }
        if let Some(spec) = extract_require_specifier(v, self.source) {
            self.imports.push(RawImport {
                local_name: key_name,
                imported_name: None,
                source_hint: spec,
                kind: ImportKind::Module,
                relative_dots: 0,
                module_scope: String::new(),
                is_reexport: true,
                is_aliased: true,
            });
            return;
        }
        if v.kind() == "identifier" {
            let val_name = node_text(v, self.source).trim();
            if !val_name.is_empty() {
                self.push_local_alias(&key_name, val_name);
            }
            return;
        }
        if v.kind() == "class" {
            if let Some(name_node) = v.child_by_field_name("name") {
                let cls_name = node_text(name_node, self.source).trim();
                if !cls_name.is_empty() && cls_name != key_name {
                    self.push_local_alias(&key_name, cls_name);
                }
            } else {
                self.handle_class(v, Some(key_name), stack);
                return;
            }
        }
        if v.kind() == "object" && self.named_fn_depth == 0 {
            self.defined_types
                .entry(String::new())
                .or_default()
                .insert(key_name.clone());
            self.object_owners.insert(v.id(), key_name.clone());
            self.scopes.push(key_name);
            stack.push(WalkEvent::PopScope);
            self.push_children(v, stack);
            return;
        }
        // Any other expression (e.g. `x: build()`, `C: class Named { ... }`) is walked normally.
        self.push_children(pair_node, stack);
    }

    fn enter_module_export_method(
        &mut self,
        method_node: Node<'a>,
        stack: &mut Vec<WalkEvent<'a>>,
    ) {
        let Some(name_node) = method_node.child_by_field_name("name") else {
            self.push_children(method_node, stack);
            return;
        };
        let name = clean_property_name(node_text(name_node, self.source));
        if name.is_empty() {
            self.push_children(method_node, stack);
            return;
        }
        self.push_def(
            method_node,
            method_node,
            &name,
            SymbolKind::Function,
            Some("module.exports".to_string()),
            true,
            true,
        );
        self.scopes.push(name);
        self.class_stack.push(Some("module.exports".to_string()));
        self.fn_ranges
            .push((method_node.start_byte(), method_node.end_byte()));
        self.named_fn_depth += 1;
        stack.push(WalkEvent::PopNamedFn);
        stack.push(WalkEvent::PopFnRange);
        stack.push(WalkEvent::PopClass);
        stack.push(WalkEvent::PopScope);
        self.push_children(method_node, stack);
    }

    fn handle_commonjs_export_assignment(
        &mut self,
        node: Node<'a>,
        stack: &mut Vec<WalkEvent<'a>>,
    ) -> bool {
        // Walk chained CommonJS assignments (`module.exports = exports = { ... }` or
        // `exports.a = exports.b = fn`) down to the final right-hand expression.
        let mut has_module_exports = false;
        let mut prop_targets: Vec<String> = Vec::new();
        let mut curr = node;
        let right = loop {
            let (Some(left), Some(raw_right)) = (
                curr.child_by_field_name("left"),
                curr.child_by_field_name("right"),
            ) else {
                return false;
            };
            let Some(left_path) = compact_member_path(left, self.source) else {
                return false;
            };
            if left_path == "module.exports" {
                has_module_exports = true;
            } else if left_path == "exports" {
                // Bare `exports` is only valid as part of a chain with `module.exports`.
            } else if let Some(prop) = left_path
                .strip_prefix("module.exports.")
                .or_else(|| left_path.strip_prefix("exports."))
            {
                if prop.is_empty() || prop.contains('.') {
                    return false;
                }
                if !prop_targets.iter().any(|p| p == prop) {
                    prop_targets.push(prop.to_string());
                }
            } else {
                return false;
            }

            let unwrapped = unwrap_expr(raw_right);
            if unwrapped.kind() == "assignment_expression" {
                curr = unwrapped;
                continue;
            }
            break unwrapped;
        };

        if !has_module_exports && prop_targets.is_empty() {
            return false;
        }

        if has_module_exports {
            if let Some(spec) = extract_require_specifier(right, self.source) {
                self.imports.push(RawImport {
                    local_name: "*".to_string(),
                    imported_name: None,
                    source_hint: spec.clone(),
                    kind: ImportKind::Glob,
                    relative_dots: 0,
                    module_scope: String::new(),
                    is_reexport: true,
                    is_aliased: false,
                });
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
            if right.kind() == "identifier" {
                let ident = node_text(right, self.source).trim();
                if !ident.is_empty() {
                    self.push_local_alias("default", ident);
                }
                return true;
            }
            if is_fn_value(right) {
                let def_name = match extract_fn_expr_name(right, self.source) {
                    Some(n) => {
                        self.push_local_alias("default", &n);
                        n
                    }
                    None => "default".to_string(),
                };
                self.push_def(
                    node,
                    right,
                    &def_name,
                    SymbolKind::Function,
                    None,
                    true,
                    true,
                );
                self.scopes.push(def_name);
                self.fn_ranges.push((right.start_byte(), right.end_byte()));
                self.named_fn_depth += 1;
                stack.push(WalkEvent::PopNamedFn);
                stack.push(WalkEvent::PopFnRange);
                if right.kind() != "arrow_function" {
                    self.class_stack.push(None);
                    stack.push(WalkEvent::PopClass);
                }
                stack.push(WalkEvent::PopScope);
                self.push_children(right, stack);
                return true;
            }
            if right.kind() == "class" {
                if let Some(cls_name) = right
                    .child_by_field_name("name")
                    .map(|n| node_text(n, self.source).trim().to_string())
                    .filter(|s| !s.is_empty())
                {
                    self.push_local_alias("default", &cls_name);
                    self.handle_class(right, Some(cls_name), stack);
                } else {
                    self.handle_class(right, Some("default".to_string()), stack);
                }
                return true;
            }
            if right.kind() == "object" {
                // Defer every property into its own WalkEvent so sibling functions never nest
                // inside each other and non-function properties (`x: build()`, `...mk()`, classes)
                // are all visited.
                let mut cursor = right.walk();
                let children: Vec<Node<'a>> = right.named_children(&mut cursor).collect();
                for child in children.into_iter().rev() {
                    match child.kind() {
                        "pair" => stack.push(WalkEvent::EnterModuleExportPair(child)),
                        "method_definition" => {
                            stack.push(WalkEvent::EnterModuleExportMethod(child))
                        }
                        "shorthand_property_identifier" => {
                            let ident = node_text(child, self.source).trim();
                            if !ident.is_empty() {
                                self.push_local_alias(ident, ident);
                            }
                        }
                        "spread_element" => {
                            if let Some(spec) = child.named_child(0).and_then(|n| {
                                extract_require_specifier(unwrap_expr(n), self.source)
                            }) {
                                self.imports.push(RawImport {
                                    local_name: "*".to_string(),
                                    imported_name: None,
                                    source_hint: spec,
                                    kind: ImportKind::Glob,
                                    relative_dots: 0,
                                    module_scope: String::new(),
                                    is_reexport: true,
                                    is_aliased: false,
                                });
                            } else {
                                stack.push(WalkEvent::Enter(child));
                            }
                        }
                        _ => stack.push(WalkEvent::Enter(child)),
                    }
                }
                return true;
            }
            return false;
        }

        let first_prop = &prop_targets[0];
        if let Some(spec) = extract_require_specifier(right, self.source) {
            for prop in &prop_targets {
                self.imports.push(RawImport {
                    local_name: prop.clone(),
                    imported_name: None,
                    source_hint: spec.clone(),
                    kind: ImportKind::Module,
                    relative_dots: 0,
                    module_scope: String::new(),
                    is_reexport: true,
                    is_aliased: true,
                });
            }
            return true;
        }
        if is_fn_value(right) {
            self.push_def(
                node,
                right,
                first_prop,
                SymbolKind::Function,
                Some("module.exports".to_string()),
                true,
                true,
            );
            for extra in &prop_targets[1..] {
                self.push_local_alias(extra, first_prop);
            }
            self.scopes.push(first_prop.clone());
            self.fn_ranges.push((right.start_byte(), right.end_byte()));
            self.named_fn_depth += 1;
            stack.push(WalkEvent::PopNamedFn);
            stack.push(WalkEvent::PopFnRange);
            if right.kind() != "arrow_function" {
                self.class_stack.push(Some("module.exports".to_string()));
                stack.push(WalkEvent::PopClass);
            }
            stack.push(WalkEvent::PopScope);
            self.push_children(right, stack);
            return true;
        }
        if right.kind() == "identifier" {
            let ident = node_text(right, self.source).trim();
            if !ident.is_empty() {
                for prop in &prop_targets {
                    self.push_local_alias(prop, ident);
                }
            }
            return true;
        }
        if right.kind() == "class" {
            if let Some(cls_name) = right
                .child_by_field_name("name")
                .map(|n| node_text(n, self.source).trim().to_string())
                .filter(|s| !s.is_empty())
            {
                for prop in &prop_targets {
                    self.push_local_alias(prop, &cls_name);
                }
                self.handle_class(right, Some(cls_name), stack);
            } else {
                for extra in &prop_targets[1..] {
                    self.push_local_alias(extra, first_prop);
                }
                self.handle_class(right, Some(first_prop.clone()), stack);
            }
            return true;
        }
        if right.kind() == "object" && self.named_fn_depth == 0 {
            self.defined_types
                .entry(String::new())
                .or_default()
                .insert(first_prop.clone());
            for extra in &prop_targets[1..] {
                self.push_local_alias(extra, first_prop);
            }
            self.object_owners.insert(right.id(), first_prop.clone());
            self.scopes.push(first_prop.clone());
            stack.push(WalkEvent::PopScope);
            self.push_children(right, stack);
            return true;
        }
        false
    }

    fn handle_export_statement(&mut self, node: Node<'a>, stack: &mut Vec<WalkEvent<'a>>) {
        if has_type_only_modifier(node, self.source) {
            return;
        }

        // Re-export from another module: `export { a, b as c } from './m'`, `export * from './m'`, `export * as ns from './m'`
        if let Some(source_node) = node.child_by_field_name("source") {
            let source_hint = strip_js_quotes(node_text(source_node, self.source));
            if source_hint.is_empty() {
                return;
            }
            let mut cursor = node.walk();
            let mut saw_clause_or_ns = false;
            for child in node.children(&mut cursor) {
                match child.kind() {
                    "export_clause" => {
                        saw_clause_or_ns = true;
                        self.record_export_clause(child, &source_hint);
                    }
                    "namespace_export" => {
                        saw_clause_or_ns = true;
                        if let Some(id) = find_first_ident(child, self.source) {
                            self.imports.push(RawImport {
                                local_name: id,
                                imported_name: None,
                                source_hint: source_hint.clone(),
                                kind: ImportKind::Module,
                                relative_dots: 0,
                                module_scope: String::new(),
                                is_reexport: true,
                                is_aliased: true,
                            });
                        }
                    }
                    _ => {}
                }
            }
            if !saw_clause_or_ns && has_star_token(node, self.source) {
                self.imports.push(RawImport {
                    local_name: "*".to_string(),
                    imported_name: None,
                    source_hint,
                    kind: ImportKind::Glob,
                    relative_dots: 0,
                    module_scope: String::new(),
                    is_reexport: true,
                    is_aliased: false,
                });
            }
            return;
        }

        // Local `export { a, b as c }` or `export { foo as default }` — including unchanged names
        // so import-then-export barrels (`import { x } from '...'; export { x };`) work.
        let mut cursor = node.walk();
        for child in node.children(&mut cursor) {
            if child.kind() == "export_clause" {
                self.record_export_clause(child, "");
                return;
            }
        }

        // `export default ...`
        if has_default_token(node, self.source) {
            if let Some(val_raw) = node
                .child_by_field_name("value")
                .or_else(|| node.child_by_field_name("declaration"))
            {
                let val = unwrap_expr(val_raw);
                if val.kind() == "identifier" {
                    let ident = node_text(val, self.source).trim();
                    if !ident.is_empty() {
                        self.push_local_alias("default", ident);
                    }
                    return;
                }
                if is_fn_value(val) {
                    let explicit_name = val
                        .child_by_field_name("name")
                        .map(|n| node_text(n, self.source).trim().to_string())
                        .filter(|s| !s.is_empty());
                    let (def_name, is_export_only) = match explicit_name {
                        Some(n) => {
                            self.push_local_alias("default", &n);
                            (n, false)
                        }
                        None => ("default".to_string(), true),
                    };
                    self.push_def(
                        node,
                        val,
                        &def_name,
                        SymbolKind::Function,
                        None,
                        true,
                        is_export_only,
                    );
                    self.scopes.push(def_name);
                    self.fn_ranges.push((val.start_byte(), val.end_byte()));
                    self.named_fn_depth += 1;
                    stack.push(WalkEvent::PopNamedFn);
                    stack.push(WalkEvent::PopFnRange);
                    if val.kind() != "arrow_function" {
                        self.class_stack.push(None);
                        stack.push(WalkEvent::PopClass);
                    }
                    stack.push(WalkEvent::PopScope);
                    self.push_children(val, stack);
                    return;
                }
                if let Some(inner_fn) = extract_react_hoc_fn(val, self.source) {
                    self.push_def(
                        node,
                        inner_fn,
                        "default",
                        SymbolKind::Function,
                        None,
                        true,
                        true,
                    );
                    self.scopes.push("default".to_string());
                    self.fn_ranges
                        .push((inner_fn.start_byte(), inner_fn.end_byte()));
                    self.named_fn_depth += 1;
                    stack.push(WalkEvent::PopNamedFn);
                    stack.push(WalkEvent::PopFnRange);
                    self.class_stack.push(None);
                    stack.push(WalkEvent::PopClass);
                    stack.push(WalkEvent::PopScope);
                    self.push_children(inner_fn, stack);
                    return;
                }
                if let Some(target_ident) = extract_react_hoc_ident(val, self.source) {
                    self.push_local_alias("default", &target_ident);
                    stack.push(WalkEvent::Enter(val));
                    return;
                }
                if val.kind() == "object" {
                    self.defined_types
                        .entry(String::new())
                        .or_default()
                        .insert("default".to_string());
                    self.object_owners.insert(val.id(), "default".to_string());
                    self.scopes.push("default".to_string());
                    stack.push(WalkEvent::PopScope);
                    self.push_children(val, stack);
                    return;
                }
            }
        }

        self.push_children(node, stack);
    }

    fn record_export_clause(&mut self, clause: Node<'a>, source_hint: &str) {
        let mut cursor = clause.walk();
        for child in clause.named_children(&mut cursor) {
            if child.kind() != "export_specifier" || has_type_only_modifier(child, self.source) {
                continue;
            }
            let Some(name_node) = child.child_by_field_name("name") else {
                continue;
            };
            let orig = clean_property_name(node_text(name_node, self.source));
            if orig.is_empty() {
                continue;
            }
            let local = child
                .child_by_field_name("alias")
                .map(|n| clean_property_name(node_text(n, self.source)))
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| orig.clone());

            self.imports.push(RawImport {
                local_name: local.clone(),
                imported_name: Some(orig.clone()),
                source_hint: source_hint.to_string(),
                kind: ImportKind::Symbol,
                relative_dots: 0,
                module_scope: String::new(),
                is_reexport: true,
                is_aliased: local != orig,
            });
        }
    }

    fn record_import_statement(&mut self, node: Node<'a>) {
        if has_type_only_modifier(node, self.source) {
            return;
        }
        let Some(source_node) = node.child_by_field_name("source") else {
            return;
        };
        let source_hint = strip_js_quotes(node_text(source_node, self.source));
        if source_hint.is_empty() {
            return;
        }

        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() != "import_clause" {
                continue;
            }
            let mut c2 = child.walk();
            for part in child.named_children(&mut c2) {
                match part.kind() {
                    "identifier" => {
                        let local = node_text(part, self.source).trim().to_string();
                        if !local.is_empty() {
                            self.imports.push(RawImport {
                                local_name: local,
                                imported_name: Some("default".to_string()),
                                source_hint: source_hint.clone(),
                                kind: ImportKind::Symbol,
                                relative_dots: 0,
                                module_scope: String::new(),
                                is_reexport: false,
                                is_aliased: true,
                            });
                        }
                    }
                    "namespace_import" => {
                        if let Some(local) = find_first_ident(part, self.source) {
                            self.imports.push(RawImport {
                                local_name: local,
                                imported_name: None,
                                source_hint: source_hint.clone(),
                                kind: ImportKind::Module,
                                relative_dots: 0,
                                module_scope: String::new(),
                                is_reexport: false,
                                is_aliased: true,
                            });
                        }
                    }
                    "named_imports" => {
                        let mut c3 = part.walk();
                        for spec in part.named_children(&mut c3) {
                            if spec.kind() != "import_specifier"
                                || has_type_only_modifier(spec, self.source)
                            {
                                continue;
                            }
                            let Some(name_node) = spec.child_by_field_name("name") else {
                                continue;
                            };
                            let orig = clean_property_name(node_text(name_node, self.source));
                            if orig.is_empty() {
                                continue;
                            }
                            let local = spec
                                .child_by_field_name("alias")
                                .map(|n| node_text(n, self.source).trim().to_string())
                                .filter(|s| !s.is_empty())
                                .unwrap_or_else(|| orig.clone());
                            self.imports.push(RawImport {
                                local_name: local.clone(),
                                imported_name: Some(orig.clone()),
                                source_hint: source_hint.clone(),
                                kind: ImportKind::Symbol,
                                relative_dots: 0,
                                module_scope: String::new(),
                                is_reexport: false,
                                is_aliased: local != orig,
                            });
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn try_record_commonjs_require(&mut self, name_node: Node<'a>, val: Node<'a>) -> bool {
        // Case 1: `const x = require("./mod")` or `const { a, b: c } = require("./mod")`
        if let Some(source_hint) = extract_require_specifier(val, self.source) {
            match name_node.kind() {
                "identifier" => {
                    let local = node_text(name_node, self.source).trim().to_string();
                    if !local.is_empty() {
                        self.imports.push(RawImport {
                            local_name: local,
                            imported_name: None,
                            source_hint,
                            kind: ImportKind::Module,
                            relative_dots: 0,
                            module_scope: String::new(),
                            is_reexport: false,
                            is_aliased: true,
                        });
                    }
                    return true;
                }
                "object_pattern" => {
                    let mut cursor = name_node.walk();
                    for prop in name_node.named_children(&mut cursor) {
                        match prop.kind() {
                            "shorthand_property_identifier_pattern" => {
                                let name = node_text(prop, self.source).trim().to_string();
                                if !name.is_empty() {
                                    self.imports.push(RawImport {
                                        local_name: name.clone(),
                                        imported_name: Some(name),
                                        source_hint: source_hint.clone(),
                                        kind: ImportKind::Symbol,
                                        relative_dots: 0,
                                        module_scope: String::new(),
                                        is_reexport: false,
                                        is_aliased: false,
                                    });
                                }
                            }
                            "pair_pattern" => {
                                if let (Some(k), Some(v)) = (
                                    prop.child_by_field_name("key"),
                                    prop.child_by_field_name("value"),
                                ) {
                                    let orig = clean_property_name(node_text(k, self.source));
                                    let local_node = if v.kind() == "assignment_pattern" {
                                        v.child_by_field_name("left").unwrap_or(v)
                                    } else {
                                        v
                                    };
                                    if local_node.kind() == "identifier" {
                                        let local =
                                            node_text(local_node, self.source).trim().to_string();
                                        if !orig.is_empty() && !local.is_empty() {
                                            self.imports.push(RawImport {
                                                local_name: local.clone(),
                                                imported_name: Some(orig.clone()),
                                                source_hint: source_hint.clone(),
                                                kind: ImportKind::Symbol,
                                                relative_dots: 0,
                                                module_scope: String::new(),
                                                is_reexport: false,
                                                is_aliased: local != orig,
                                            });
                                        }
                                    }
                                }
                            }
                            "object_assignment_pattern" => {
                                if let Some(left) = prop.child_by_field_name("left") {
                                    let name = node_text(left, self.source).trim().to_string();
                                    if !name.is_empty() {
                                        self.imports.push(RawImport {
                                            local_name: name.clone(),
                                            imported_name: Some(name),
                                            source_hint: source_hint.clone(),
                                            kind: ImportKind::Symbol,
                                            relative_dots: 0,
                                            module_scope: String::new(),
                                            is_reexport: false,
                                            is_aliased: false,
                                        });
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    return true;
                }
                _ => return false,
            }
        }

        // Case 2: `const foo = require("./mod").bar`
        if val.kind() == "member_expression" && name_node.kind() == "identifier" {
            if let (Some(obj), Some(prop)) = (
                val.child_by_field_name("object"),
                val.child_by_field_name("property"),
            ) {
                if let Some(source_hint) = extract_require_specifier(obj, self.source) {
                    let local = node_text(name_node, self.source).trim().to_string();
                    let orig = clean_property_name(node_text(prop, self.source));
                    if !local.is_empty() && !orig.is_empty() {
                        self.imports.push(RawImport {
                            local_name: local.clone(),
                            imported_name: Some(orig.clone()),
                            source_hint,
                            kind: ImportKind::Symbol,
                            relative_dots: 0,
                            module_scope: String::new(),
                            is_reexport: false,
                            is_aliased: local != orig,
                        });
                        return true;
                    }
                }
            }
        }

        false
    }

    fn record_call_expression(&mut self, node: Node<'a>) {
        let Some(raw_func) = node.child_by_field_name("function") else {
            return;
        };
        let func = unwrap_callee(raw_func);

        let (callee_name, qualifier, raw_target, is_method_call, pos) = match func.kind() {
            "identifier" => {
                let name = node_text(func, self.source).trim().to_string();
                (name.clone(), None, name, false, func.start_position())
            }
            "super" => (
                "constructor".to_string(),
                Some("super".to_string()),
                "super".to_string(),
                true,
                func.start_position(),
            ),
            "member_expression" => {
                let Some(prop) = func.child_by_field_name("property") else {
                    return;
                };
                let name = clean_property_name(node_text(prop, self.source));
                let qual = func
                    .child_by_field_name("object")
                    .and_then(|o| extract_js_receiver_or_qualifier(o, self.source));
                let raw = match &qual {
                    Some(q) => format!("{q}.{name}"),
                    None => format!(".{name}"),
                };
                (name, qual, raw, true, prop.start_position())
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
        let Some(raw_ctor) = node.child_by_field_name("constructor") else {
            return;
        };
        let ctor = unwrap_expr(raw_ctor);

        let (callee_name, qualifier, raw_target, pos) = match ctor.kind() {
            "identifier" => {
                let name = node_text(ctor, self.source).trim().to_string();
                (name.clone(), None, name, ctor.start_position())
            }
            "member_expression" => {
                let Some(prop) = ctor.child_by_field_name("property") else {
                    return;
                };
                let name = clean_property_name(node_text(prop, self.source));
                let qual = ctor
                    .child_by_field_name("object")
                    .and_then(|o| extract_js_qualifier(o, self.source));
                let raw = match &qual {
                    Some(q) => format!("{q}.{name}"),
                    None => name.clone(),
                };
                (name, qual, raw, prop.start_position())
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
            is_method_call: false,
            is_constructor_call: true,
        });
    }

    fn record_jsx_component(&mut self, node: Node<'a>) {
        let Some(name_node) = node.child_by_field_name("name") else {
            return;
        };
        let (callee_name, qualifier, raw_target, pos) = match name_node.kind() {
            "identifier" => {
                let name = node_text(name_node, self.source).trim().to_string();
                // Lowercase ASCII JSX elements (`<div>`, `<span>`) are intrinsic HTML tags,
                // while uppercase (including Unicode), `$`, and `_` identifiers are components.
                if name.starts_with(|c: char| c.is_ascii_lowercase()) {
                    return;
                }
                (name.clone(), None, name, name_node.start_position())
            }
            "member_expression" => {
                let Some(prop) = name_node.child_by_field_name("property") else {
                    return;
                };
                let name = clean_property_name(node_text(prop, self.source));
                let qual = name_node
                    .child_by_field_name("object")
                    .and_then(|o| extract_js_qualifier(o, self.source));
                let raw = match &qual {
                    Some(q) => format!("{q}.{name}"),
                    None => name.clone(),
                };
                (name, qual, raw, prop.start_position())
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
            is_method_call: false,
            is_constructor_call: false,
        });
    }

    fn push_local_alias(&mut self, exported_name: &str, local_target: &str) {
        self.push_same_file_alias(exported_name, local_target, true);
    }

    fn push_same_file_alias(&mut self, local_name: &str, target_name: &str, is_reexport: bool) {
        self.imports.push(RawImport {
            local_name: local_name.to_string(),
            imported_name: Some(target_name.to_string()),
            source_hint: String::new(),
            kind: ImportKind::Symbol,
            relative_dots: 0,
            module_scope: String::new(),
            is_reexport,
            is_aliased: local_name != target_name,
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
        is_export_only: bool,
    ) {
        // Cap scope chain depth to prevent quadratic JSON growth on pathologically nested code.
        let qualified_name = if self.scopes.is_empty() {
            name.to_string()
        } else {
            let start = self.scopes.len().saturating_sub(MAX_QUALIFIED_SCOPES);
            format!("{}.{}", self.scopes[start..].join("."), name)
        };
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
            inner_self_name: extract_fn_expr_name(fn_node, self.source),
            in_anon_wrapper: self.named_fn_depth == 0 && !self.fn_ranges.is_empty(),
            is_main,
            start_byte: fn_node.start_byte(),
            end_byte: fn_node.end_byte(),
        });
    }
}

fn is_fn_value(node: Node<'_>) -> bool {
    matches!(
        node.kind(),
        "arrow_function" | "function_expression" | "generator_function"
    )
}

fn extract_fn_expr_name(val: Node<'_>, source: &str) -> Option<String> {
    if !matches!(val.kind(), "function_expression" | "generator_function") {
        return None;
    }
    val.child_by_field_name("name")
        .map(|n| node_text(n, source).trim().to_string())
        .filter(|s| !s.is_empty())
}

/// Unwraps React HOC wrappers like `memo(() => ...)` and `React.forwardRef((props, ref) => ...)`
/// (up to 2 layers deep, e.g. `memo(forwardRef(...))`) to locate the component function body.
fn extract_react_hoc_fn<'a>(mut node: Node<'a>, source: &str) -> Option<Node<'a>> {
    for _ in 0..2 {
        node = unwrap_expr(node);
        if node.kind() != "call_expression" {
            return None;
        }
        let func = unwrap_expr(node.child_by_field_name("function")?);
        let hoc_name = match func.kind() {
            "identifier" => node_text(func, source).trim().to_string(),
            "member_expression" => func
                .child_by_field_name("property")
                .map(|p| clean_property_name(node_text(p, source)))
                .unwrap_or_default(),
            _ => return None,
        };
        if !matches!(hoc_name.as_str(), "memo" | "forwardRef") {
            return None;
        }
        let args = node.child_by_field_name("arguments")?;
        let mut cursor = args.walk();
        let first_arg = unwrap_expr(args.named_children(&mut cursor).next()?);
        if is_fn_value(first_arg) {
            return Some(first_arg);
        }
        node = first_arg;
    }
    None
}

/// Unwraps React HOC wrappers around an existing component identifier (`memo(Foo)`, `memo(forwardRef(Foo))`).
fn extract_react_hoc_ident(mut node: Node<'_>, source: &str) -> Option<String> {
    for _ in 0..2 {
        node = unwrap_expr(node);
        if node.kind() != "call_expression" {
            return None;
        }
        let func = unwrap_expr(node.child_by_field_name("function")?);
        let hoc_name = match func.kind() {
            "identifier" => node_text(func, source).trim().to_string(),
            "member_expression" => func
                .child_by_field_name("property")
                .map(|p| clean_property_name(node_text(p, source)))
                .unwrap_or_default(),
            _ => return None,
        };
        if !matches!(hoc_name.as_str(), "memo" | "forwardRef") {
            return None;
        }
        let args = node.child_by_field_name("arguments")?;
        let mut cursor = args.walk();
        let first_arg = unwrap_expr(args.named_children(&mut cursor).next()?);
        if first_arg.kind() == "identifier" {
            let name = node_text(first_arg, source).trim();
            if !name.is_empty() {
                return Some(name.to_string());
            }
        }
        node = first_arg;
    }
    None
}

/// Unwraps a call expression's `function` child, handling tree-sitter-typescript parses where
/// unparenthesized `await f<T>()`, `!f<T>()`, `void f<T>()`, `!f!(x)`, or `a && f!(x)` attach
/// the operator inside the `function` field. Never peels operators through parentheses so
/// `(await f)<T>()` is not mistaken for a direct call to `f`.
fn unwrap_callee(mut node: Node<'_>) -> Node<'_> {
    let mut saw_parens = false;
    for _ in 0..16 {
        match node.kind() {
            "as_expression" | "satisfies_expression" | "non_null_expression" => {
                if let Some(inner) = node.named_child(0) {
                    node = inner;
                    continue;
                }
            }
            "instantiation_expression" => {
                if let Some(inner) = node
                    .child_by_field_name("expression")
                    .or_else(|| node.named_child(0))
                {
                    node = inner;
                    continue;
                }
            }
            "parenthesized_expression" => {
                saw_parens = true;
                if let Some(inner) = node.named_child(0) {
                    node = inner;
                    continue;
                }
            }
            "await_expression" | "unary_expression" if !saw_parens => {
                if let Some(inner) = node
                    .child_by_field_name("argument")
                    .or_else(|| node.named_child(0))
                {
                    node = inner;
                    continue;
                }
            }
            "binary_expression" if !saw_parens => {
                if let Some(right) = node.child_by_field_name("right") {
                    node = right;
                    continue;
                }
            }
            _ => {}
        }
        break;
    }
    node
}

fn unwrap_expr(mut node: Node<'_>) -> Node<'_> {
    loop {
        match node.kind() {
            "parenthesized_expression"
            | "as_expression"
            | "satisfies_expression"
            | "non_null_expression" => {
                if let Some(inner) = node.named_child(0) {
                    node = inner;
                    continue;
                }
            }
            "instantiation_expression" => {
                if let Some(inner) = node
                    .child_by_field_name("expression")
                    .or_else(|| node.named_child(0))
                {
                    node = inner;
                    continue;
                }
            }
            _ => {}
        }
        return node;
    }
}

fn is_inside_export_statement(node: Node<'_>) -> bool {
    node.parent()
        .is_some_and(|p| p.kind() == "export_statement")
}

fn is_default_exported(node: Node<'_>) -> bool {
    node.parent().is_some_and(|p| {
        p.kind() == "export_statement" && p.children(&mut p.walk()).any(|c| c.kind() == "default")
    })
}

fn has_default_token(node: Node<'_>, source: &str) -> bool {
    let mut cursor = node.walk();
    let found = node.children(&mut cursor).any(|c| {
        !c.is_named() && (c.kind() == "default" || node_text(c, source).trim() == "default")
    });
    found
}

fn has_star_token(node: Node<'_>, source: &str) -> bool {
    let mut cursor = node.walk();
    let found = node
        .children(&mut cursor)
        .any(|c| !c.is_named() && node_text(c, source).trim() == "*");
    found
}

fn has_type_only_modifier(node: Node<'_>, source: &str) -> bool {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if !child.is_named() && node_text(child, source).trim() == "type" {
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

fn find_first_ident(node: Node<'_>, source: &str) -> Option<String> {
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() == "identifier" {
            let text = node_text(child, source).trim();
            if !text.is_empty() {
                return Some(text.to_string());
            }
        }
    }
    None
}

fn extract_require_specifier(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "call_expression" {
        return None;
    }
    let func = node.child_by_field_name("function")?;
    if func.kind() != "identifier" || node_text(func, source).trim() != "require" {
        return None;
    }
    let args = node.child_by_field_name("arguments")?;
    let mut cursor = args.walk();
    let first_arg = args.named_children(&mut cursor).next()?;
    if first_arg.kind() != "string" {
        return None;
    }
    let spec = strip_js_quotes(node_text(first_arg, source));
    if spec.is_empty() {
        None
    } else {
        Some(spec)
    }
}

fn extract_class_base(class_node: Node<'_>, source: &str) -> Option<String> {
    let mut cursor = class_node.walk();
    for child in class_node.named_children(&mut cursor) {
        if child.kind() != "class_heritage" {
            continue;
        }
        let mut hc = child.walk();
        for part in child.named_children(&mut hc) {
            if part.kind() == "implements_clause" {
                continue;
            }
            if part.kind() == "extends_clause" {
                let mut ec = part.walk();
                for ext_child in part.named_children(&mut ec) {
                    if ext_child.kind() == "type_arguments" {
                        continue;
                    }
                    if let Some(base) = extract_js_qualifier(ext_child, source) {
                        return Some(base);
                    }
                }
            } else if let Some(base) = extract_js_qualifier(part, source) {
                return Some(base);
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
        "array" => return Some("Array".to_string()),
        "string" | "template_string" => return Some("String".to_string()),
        "number" => return Some("Number".to_string()),
        "regex" => return Some("RegExp".to_string()),
        _ => {}
    }
    extract_js_qualifier(curr, source)
}

/// Iteratively extracts a dotted qualifier (`this`, `super`, `foo`, `a.b.c`) from a JS/TS
/// expression node, returning `None` for call chains (`getObj().x`) or complex expressions.
fn extract_js_qualifier(root: Node<'_>, source: &str) -> Option<String> {
    let mut segs: Vec<String> = Vec::new();
    let mut curr = unwrap_expr(root);
    loop {
        match curr.kind() {
            "this" => {
                segs.push("this".to_string());
                break;
            }
            "super" => {
                segs.push("super".to_string());
                break;
            }
            "identifier" | "type_identifier" => {
                let text = node_text(curr, source).trim();
                if text.is_empty() {
                    return None;
                }
                segs.push(text.to_string());
                break;
            }
            "member_expression" | "nested_identifier" => {
                let prop = curr
                    .child_by_field_name("property")
                    .or_else(|| curr.named_child(1))?;
                let p_text = clean_property_name(node_text(prop, source));
                if p_text.is_empty() {
                    return None;
                }
                segs.push(p_text);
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

fn compact_member_path(node: Node<'_>, source: &str) -> Option<String> {
    extract_js_qualifier(node, source)
}

fn strip_js_quotes(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.len() >= 2 {
        let first = trimmed.as_bytes()[0];
        let last = trimmed.as_bytes()[trimmed.len() - 1];
        if (first == b'"' && last == b'"')
            || (first == b'\'' && last == b'\'')
            || (first == b'`' && last == b'`')
        {
            return trimmed[1..trimmed.len() - 1].to_string();
        }
    }
    trimmed.to_string()
}

fn clean_property_name(raw: &str) -> String {
    strip_js_quotes(raw).trim().to_string()
}
