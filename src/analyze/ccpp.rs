use crate::analyze::{
    define_type, format_signature, header, inner_children, node_text, qualify, strip_quotes, text,
    ExtractedFile, ImportKind, LanguageExtractor, RawCall, RawDef, RawHeld, RawImport, Slot,
};
use crate::schema::{Language, SymbolKind};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::ops::Range;
use tree_sitter::{Node, Tree};

pub struct CExtractor;
pub struct CppExtractor;

impl LanguageExtractor for CExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_c::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        extract_ccpp(path, source, tree, Language::C)
    }
}

impl LanguageExtractor for CppExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_cpp::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        extract_ccpp(path, source, tree, Language::Cpp)
    }
}

pub(crate) fn extract_ccpp(
    path: &str,
    source: &str,
    tree: &Tree,
    language: Language,
) -> ExtractedFile {
    let lower = path.to_ascii_lowercase();
    let mut ctx = ExtractCtx {
        source,
        is_header: [".h", ".hh", ".hpp", ".hxx"]
            .iter()
            .any(|ext| lower.ends_with(ext)),
        ..ExtractCtx::default()
    };
    ctx.walk_iterative(tree.root_node());
    for (name, of) in std::mem::take(&mut ctx.typedefs) {
        if let Some(fields) = ctx.type_fields.get(of).cloned() {
            ctx.type_fields.entry(name.to_string()).or_insert(fields);
        }
    }
    ExtractedFile {
        defs: ctx.defs,
        imports: ctx.imports,
        calls: ctx.calls,
        class_bases: ctx.class_bases,
        defined_types: ctx.defined_types,
        stored: ctx.stored,
        held: ctx.held,
        type_fields: ctx.type_fields,
        // C initializers are constant expressions, so file-scope calls in C are macros
        // (parser tables of `SHIFT(5)`); only C++ initializers run code.
        allow_module_entry: language == Language::Cpp,
        ..ExtractedFile::new(path, language, source)
    }
}

/// Lengths of the scope stacks, restored once the walk leaves the node that grew them.
#[derive(PartialEq)]
struct ScopeMarks {
    ns_scopes: usize,
    scopes: usize,
    class_stack: usize,
    fn_ranges: usize,
    fn_defs: usize,
    def_start: usize,
    block_end: usize,
    anon_ns_depth: usize,
}

enum WalkEvent<'a> {
    Enter(Node<'a>),
    Exit(ScopeMarks),
}

#[derive(Default)]
struct ExtractCtx<'a> {
    source: &'a str,
    is_header: bool,
    defs: Vec<RawDef>,
    imports: Vec<RawImport>,
    calls: Vec<RawCall>,
    class_bases: HashMap<String, Vec<String>>,
    defined_types: HashMap<String, HashSet<String>>,
    ns_scopes: Vec<String>,
    anon_ns_depth: usize,
    scopes: Vec<String>,
    class_stack: Vec<Option<String>>,
    fn_ranges: Vec<(usize, usize)>,
    /// Function definitions (not lambdas) the walk is inside, and where the innermost starts.
    fn_defs: usize,
    def_start: usize,
    /// End of the innermost block, or statement with a condition, that the walk is inside.
    block_end: usize,
    /// End byte of the latest file-scope initializer (`static T x = f();`) the walk entered.
    init_end: usize,
    stored: Vec<(Slot, RawCall)>,
    held: Vec<RawHeld>,
    type_fields: HashMap<String, Vec<String>>,
    /// The `(Command, command)` of `typedef struct command Command;`.
    typedefs: Vec<(&'a str, &'a str)>,
    /// What is known from the outside of the `{...}` lists not visited yet, by node id.
    lists: HashMap<usize, List<'a>>,
    /// The parameters and variables of functions, which are not functions themselves, and where
    /// the latest of each name ends.
    locals: HashMap<&'a str, usize>,
    /// The latest variable in `held` of each name.
    last_held: HashMap<&'a str, usize>,
}

/// What a `{...}` list initialises.
#[derive(Clone, Copy, Default)]
struct List<'a> {
    /// The variable or field that it is for.
    name: &'a str,
    /// The type at the bottom of it: `Command` for `Command c`, `Command c[2]`, `vector<Command>`.
    ty: Option<&'a str>,
    /// How many lists deep that type is.
    depth: usize,
}

impl<'a> ExtractCtx<'a> {
    fn marks(&self) -> ScopeMarks {
        ScopeMarks {
            ns_scopes: self.ns_scopes.len(),
            scopes: self.scopes.len(),
            class_stack: self.class_stack.len(),
            fn_ranges: self.fn_ranges.len(),
            fn_defs: self.fn_defs,
            def_start: self.def_start,
            block_end: self.block_end,
            anon_ns_depth: self.anon_ns_depth,
        }
    }

    /// Whether `node` lies in a recorded function definition. Error recovery can merge a
    /// preceding class into the `function_definition` before its declarator (not in the
    /// definition), but a definition nested in another one is always inside the outer.
    fn in_def(&self, node: Node<'_>) -> bool {
        self.fn_defs > 1 || (self.fn_defs > 0 && node.start_byte() >= self.def_start)
    }

    fn walk_iterative(&mut self, root: Node<'a>) {
        let mut cursor = root.walk();
        let mut stack = vec![WalkEvent::Enter(root)];
        let mut spilled = false;
        while let Some(event) = stack.pop() {
            let node = match event {
                WalkEvent::Enter(node) => node,
                WalkEvent::Exit(marks) => {
                    self.ns_scopes.truncate(marks.ns_scopes);
                    self.scopes.truncate(marks.scopes);
                    self.class_stack.truncate(marks.class_stack);
                    self.fn_ranges.truncate(marks.fn_ranges);
                    self.fn_defs = marks.fn_defs;
                    self.def_start = marks.def_start;
                    self.block_end = marks.block_end;
                    self.anon_ns_depth = marks.anon_ns_depth;
                    continue;
                }
            };
            let marks = self.marks();
            match node.kind() {
                "preproc_include" => {
                    self.record_include(node);
                    continue;
                }
                "using_declaration" => {
                    self.record_using_declaration(node);
                    continue;
                }
                "namespace_definition" => self.enter_namespace(node),
                "class_specifier" | "struct_specifier" | "union_specifier" => {
                    self.enter_class(node);
                }
                "function_definition" => self.enter_function(node),
                "declaration" => self.record_declaration(node),
                "assignment_expression" => self.record_assignment(node),
                "initializer_list" => self.record_list(node),
                "compound_literal_expression" => self.record_typed_list(node),
                "compound_statement" | "if_statement" | "for_statement" | "while_statement"
                | "switch_statement" => self.block_end = node.end_byte(),
                "parameter_declaration" | "optional_parameter_declaration" => {
                    let declarator = node.child_by_field_name("declarator");
                    if let Some((name, ..)) = declarator.and_then(declared_name) {
                        let end = self.fn_ranges.last().map_or(0, |&(_, end)| end);
                        self.declare_local(text(name, self.source), end);
                    }
                }
                "for_range_loop" => {
                    self.block_end = node.end_byte();
                    self.record_loop(node);
                }
                "type_definition" => self.record_typedef(node),
                "lambda_expression" => self.fn_ranges.push((node.start_byte(), node.end_byte())),
                "init_declarator"
                    if self.fn_ranges.is_empty()
                        && !spilled
                        && self.ns_scopes.is_empty()
                        && is_plain_variable(node)
                        && !is_local_or_misparsed(node) =>
                {
                    self.init_end = node.end_byte();
                }
                // Outside functions, only global-namespace initializers run code the `<module>`
                // caller can resolve; other call-like nodes are macro invocations
                // (`MODULE_LICENSE("GPL");`) or bodies of macro-wrapped functions.
                "call_expression" | "new_expression"
                    if !self.in_def(node) && node.start_byte() >= self.init_end => {}
                "call_expression" => self.record_call_expression(node),
                "new_expression" => {
                    self.record_typed_list(node);
                    self.record_new_expression(node);
                }
                "field_initializer" => self.record_base_initializer(node),
                _ => {}
            }
            if marks != self.marks() {
                stack.push(WalkEvent::Exit(marks));
            }
            // A stray `}` outside functions: recovery closed one early and its locals spilled out.
            spilled |= self.fn_defs == 0
                && !spilled
                && node.has_error()
                && node
                    .named_children(&mut cursor)
                    .any(|n| n.is_error() && self.source[n.byte_range()].starts_with('}'));
            let first_child = stack.len();
            stack.extend(inner_children(node, &mut cursor).map(WalkEvent::Enter));
            stack[first_child..].reverse();
        }
    }

    fn record_include(&mut self, node: Node<'a>) {
        // Only `"local.h"` (string_literal) is a project-local header; `<stdio.h>` (system_lib_string) is external.
        let Some(path_node) = node
            .child_by_field_name("path")
            .filter(|p| p.kind() == "string_literal")
        else {
            return;
        };
        let header = strip_quotes(node_text(path_node, self.source), &['"']);
        if !header.is_empty() {
            self.imports.push(glob_import(header, 1, String::new()));
        }
    }

    /// Handles both `using namespace foo::bar;` and `using foo::bar;`.
    fn record_using_declaration(&mut self, node: Node<'a>) {
        let mut cursor = node.walk();
        let target = node.named_children(&mut cursor).find(|c| {
            matches!(
                c.kind(),
                "qualified_identifier" | "identifier" | "nested_namespace_specifier"
            )
        });
        let scope = self.ns_scopes.join("::");
        let Some(target) = target else {
            // Fallback parse for `using namespace a::b;` if tree-sitter wraps differently.
            if let Some(rest) = text(node, self.source).strip_prefix("using namespace") {
                let ns = rest.trim().trim_end_matches(';').trim();
                let ns = ns.trim_start_matches("::");
                if !ns.is_empty() {
                    self.imports.push(glob_import(ns, 0, scope));
                }
            }
            return;
        };

        let path = extract_ccpp_qualified_text(target, self.source);
        if path.is_empty() {
            return;
        }
        let path = path.trim_start_matches("::");
        let is_namespace = node
            .children(&mut cursor)
            .any(|c| !c.is_named() && c.kind() == "namespace");
        if is_namespace {
            self.imports.push(glob_import(path, 0, scope));
        } else if let Some((prefix, leaf)) = path.rsplit_once("::") {
            if !prefix.is_empty() && !leaf.is_empty() {
                self.imports.push(RawImport {
                    local_name: leaf.to_string(),
                    imported_name: Some(leaf.to_string()),
                    kind: ImportKind::Symbol,
                    ..glob_import(prefix, 0, scope)
                });
            }
        }
    }

    fn enter_namespace(&mut self, node: Node<'a>) {
        let name = node
            .child_by_field_name("name")
            .map(|n| extract_ccpp_qualified_text(n, self.source))
            .unwrap_or_default();
        let before = self.ns_scopes.len();
        for seg in name.split("::").filter(|s| !s.is_empty()) {
            self.ns_scopes.push(seg.to_string());
            self.scopes.push(seg.to_string());
            let namespace = self.ns_scopes.join("::");
            define_type(&mut self.defined_types, "__ns__", &namespace);
        }
        // Anonymous namespace `namespace { ... }` gives internal linkage (translation-unit private).
        if self.ns_scopes.len() == before {
            self.anon_ns_depth += 1;
        }
    }

    fn enter_class(&mut self, node: Node<'a>) {
        // Ignore forward declarations (`class Foo;`) that have no `body`.
        if node.child_by_field_name("body").is_none() {
            return;
        }
        let name = node
            .child_by_field_name("name")
            .map(|n| last_segment(n, self.source))
            .filter(|s| !s.is_empty());
        self.class_stack.push(name.clone());
        let Some(name) = name else { return };
        self.record_fields(node, &name);

        define_type(&mut self.defined_types, &self.ns_scopes.join("::"), &name);

        // C++ base classes (`class Child : public Base, private Mixin { ... }`).
        let mut cursor = node.walk();
        for clause in node
            .named_children(&mut cursor)
            .filter(|c| c.kind() == "base_class_clause")
        {
            let mut inner = clause.walk();
            for base in clause.named_children(&mut inner).filter(|c| {
                matches!(
                    c.kind(),
                    "type_identifier" | "qualified_identifier" | "template_type"
                )
            }) {
                let base = last_segment(base, self.source).trim().to_string();
                if !base.is_empty() && base != name {
                    self.class_bases.entry(name.clone()).or_default().push(base);
                }
            }
        }
        self.scopes.push(name);
    }

    /// Records a function definition and enters its scopes; error-recovered nodes that are
    /// not real function definitions are left alone.
    fn enter_function(&mut self, node: Node<'a>) {
        let Some(decl) = node.child_by_field_name("declarator") else {
            return;
        };
        // A valid C/C++ function definition always has a `function_declarator` (`name(...)`);
        // error-recovered `class MY_API Widget : public Base { ... }` or `namespace foo { ... }`
        // nodes lack one and must not become phantom functions.
        let Some(name_node) = unwrap_c_declarator_name(decl) else {
            return;
        };
        let (name, prefix_segs) = match name_node.kind() {
            "qualified_identifier" => {
                let full = extract_ccpp_qualified_text(name_node, self.source);
                let mut segs: Vec<String> = full
                    .trim_start_matches("::")
                    .split("::")
                    .filter(|s| !s.is_empty())
                    .map(str::to_string)
                    .collect();
                let Some(name) = segs.pop() else { return };
                (name, segs)
            }
            // Operator and destructor names may legitimately contain `::` or comments.
            "field_identifier" | "destructor_name" | "operator_name" | "identifier" => {
                (text(name_node, self.source).to_string(), Vec::new())
            }
            _ => return,
        };
        if name.is_empty() {
            return;
        }
        let container = prefix_segs
            .last()
            .cloned()
            .or_else(|| self.class_stack.last().cloned().flatten());

        // If tree-sitter error-recovery merged a preceding `class`/`namespace` block (e.g. Qt
        // `Q_OBJECT`) into this `function_definition` via a direct `ERROR` child before `declarator`,
        // anchor the definition's span and signature at `decl` instead of `class View`.
        let mut cursor = node.walk();
        let has_error_before_decl = node
            .children(&mut cursor)
            .any(|ch| ch.is_error() && ch.end_byte() <= decl.start_byte());
        let span_node = if has_error_before_decl { decl } else { node };
        let is_static = node.named_children(&mut cursor).any(|child| {
            child.kind() == "storage_class_specifier" && text(child, self.source) == "static"
        });

        // In C/C++, `static` free functions and definitions inside anonymous namespaces in `.c`/`.cpp`
        // files have internal linkage (private to that translation unit), whereas `static inline`
        // functions in headers are visible to includers.
        let is_exported =
            self.is_header || (self.anon_ns_depth == 0 && (container.is_some() || !is_static));
        let is_main = name == "main" && self.ns_scopes.is_empty() && container.is_none();

        // Out-of-line `void Foo::bar() { ... }` bodies run inside `Foo`.
        let is_out_of_line = !prefix_segs.is_empty();
        self.scopes.extend(prefix_segs);
        let qualified_name = qualify(&self.scopes, "::", &name);

        // A constructor `try` block keeps the body on its `try_statement` child.
        let body = node.child_by_field_name("body").or_else(|| {
            let try_block = node
                .children(&mut cursor)
                .find(|ch| ch.kind() == "try_statement");
            try_block.and_then(|ch| ch.child_by_field_name("body"))
        });
        let sig_source = header(self.source, node, span_node, body);

        let start = span_node.start_position();
        let end = node.end_position();
        self.defs.push(RawDef {
            name: name.clone(),
            qualified_name,
            kind: if container.is_some() {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            },
            container: container.clone(),
            module_scope: self.ns_scopes.join("::"),
            lexical_parent_range: self.fn_ranges.last().copied(),
            line: start.row + 1,
            end_line: end.row + 1,
            col: start.column + 1,
            signature: format_signature(sig_source),
            is_exported,
            is_main,
            start_byte: span_node.start_byte(),
            end_byte: node.end_byte(),
            ..Default::default()
        });

        self.scopes.push(name);
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
        self.def_start = span_node.start_byte();
        self.fn_defs += 1;
        if is_out_of_line {
            self.class_stack.push(container);
        }
    }

    fn record_call_expression(&mut self, node: Node<'a>) {
        let Some(raw_func) = node.child_by_field_name("function") else {
            return;
        };
        let (func, is_pointer) = unwrap_c_pointer(raw_func);
        // `(*run)(x)` calls through a variable, never the function `run`.
        if is_pointer && matches!(func.kind(), "identifier" | "qualified_identifier") {
            let held = self.last_held(func).map(|held| held.slot.clone());
            return held.map_or((), |slot| self.push_slot_call(node, func, slot));
        }
        let (at, name, qualifier, raw_target, is_method_call) = match func.kind() {
            "identifier" => {
                let name = text(func, self.source).to_string();
                (func, name.clone(), None, name, false)
            }
            "qualified_identifier" => {
                let (name, qualifier, raw_target) = scoped_target(func, self.source);
                (func, name, qualifier, raw_target, false)
            }
            "field_expression" => {
                let Some(field) = func.child_by_field_name("field") else {
                    return;
                };
                let name = text(field, self.source).to_string();
                if name == "second" && matches!(self.slot(func), Some(Slot::Element(_))) {
                    // Or else a method of the element.
                    self.record_slot_call(node, func);
                }
                let qualifier = func
                    .child_by_field_name("argument")
                    .and_then(|arg| extract_c_receiver(arg, self.source));
                let raw_target = format!("{}.{name}", qualifier.as_deref().unwrap_or_default());
                (field, name, qualifier, raw_target, true)
            }
            _ => return self.record_slot_call(node, func),
        };
        if !name.is_empty() {
            let byte = node.start_byte();
            let call = RawCall::new(at, byte, name, qualifier, raw_target, is_method_call);
            self.calls.push(call);
        }
    }

    fn record_new_expression(&mut self, node: Node<'a>) {
        if let Some(ty_node) = node.child_by_field_name("type") {
            self.record_constructor_call(node, ty_node);
        }
    }

    /// `Derived() : Base(x), member_(x)`: only the class itself (delegating constructor) and its
    /// bases known from this file are constructor calls; a member initializer never is.
    fn record_base_initializer(&mut self, node: Node<'a>) {
        let (Some(class), Some(ty_node)) = (
            self.class_stack.last().cloned().flatten(),
            node.named_child(0),
        ) else {
            return;
        };
        let name = last_segment(ty_node, self.source);
        if name == class
            || self
                .class_bases
                .get(&class)
                .is_some_and(|b| b.contains(&name))
        {
            self.record_constructor_call(node, ty_node);
        }
    }

    fn record_constructor_call(&mut self, node: Node<'a>, ty_node: Node<'a>) {
        let (name, qualifier, raw_target) = scoped_target(ty_node, self.source);
        // A type with a missing leaf (`Foo::`) is not a constructor call.
        if name.is_empty() || name.ends_with("::") {
            return;
        }
        self.calls.push(RawCall {
            is_constructor_call: true,
            ..RawCall::new(
                ty_node,
                node.start_byte(),
                name,
                qualifier,
                raw_target,
                false,
            )
        });
    }

    /// `TABLE[i](x)`, `TABLE.at(key)(x)` and `it->second(x)`.
    fn record_slot_call(&mut self, node: Node<'a>, func: Node<'a>) {
        if let Some(slot) = self.slot(func) {
            self.push_slot_call(node, func, slot);
        }
    }

    fn push_slot_call(&mut self, node: Node<'a>, func: Node<'a>, slot: Slot) {
        let (byte, name) = (node.start_byte(), String::new());
        let mut call = RawCall::new(func, byte, name.clone(), None, name, false);
        call.slot = Some(Box::new(slot));
        self.calls.push(call);
    }

    /// The field or table that the expression `node` reads: `c->run`, `TABLE[i]`, `TABLE.at(key)`,
    /// `TABLE.find(key)`, and `it->second` of an iterator that was found in a table.
    fn slot(&self, node: Node<'a>) -> Option<Slot> {
        let node = unwrap_c_callee(node);
        let table = match node.kind() {
            "field_expression" => {
                let name = self.place_name(node)?;
                let object = unwrap_c_callee(node.child_by_field_name("argument")?);
                let entry = match object.kind() {
                    "identifier" if name == "second" => {
                        self.last_held(object).map(|held| held.slot.clone())
                    }
                    "call_expression" if name == "second" => self.slot(object),
                    _ => None,
                };
                let is_table = |slot: &Slot| matches!(slot, Slot::Element(_));
                let field = || Slot::Field(name.to_string());
                return Some(entry.filter(is_table).unwrap_or_else(field));
            }
            "subscript_expression" => self.place_name(node)?,
            "call_expression" => {
                let func = node.child_by_field_name("function")?;
                let method = func.child_by_field_name("field")?;
                if !matches!(text(method, self.source), "at" | "find") {
                    return None;
                }
                self.place_name(func.child_by_field_name("argument")?)?
            }
            _ => return None,
        };
        Some(Slot::Element(table.to_string()))
    }

    /// What the variable `name` holds, if it was read from a field or a table.
    fn last_held(&self, name: Node<'a>) -> Option<&RawHeld> {
        let held = &self.held[*self.last_held.get(text(name, self.source))?];
        held.range.contains(&name.start_byte()).then_some(held)
    }

    /// `table` for `table`, `x->table`, `ns::table` and `table[i]`.
    fn place_name(&self, mut node: Node<'a>) -> Option<&'a str> {
        loop {
            node = match node.kind() {
                "identifier" | "field_identifier" => return Some(text(node, self.source)),
                "field_expression" => node.child_by_field_name("field")?,
                "qualified_identifier" => node.child_by_field_name("name")?,
                "subscript_expression" => node.child_by_field_name("argument")?,
                _ => return None,
            };
        }
    }

    /// The type that a list for a variable of type `ty` ends in, and how many lists deep. `None`
    /// for `int` and the like, which hold no functions.
    fn listed_type(&self, mut ty: Node<'a>) -> Option<(&'a str, usize)> {
        let mut depth = 0;
        loop {
            ty = match ty.kind() {
                "type_identifier" => return Some((text(ty, self.source), depth)),
                // `void (*)(int)` has no name, but the table may hold functions.
                "type_descriptor" if ty.child_by_field_name("declarator").is_some() => {
                    let name = ty.child_by_field_name("type");
                    let name = name.filter(|name| name.kind() == "type_identifier");
                    return Some((name.map_or("", |name| text(name, self.source)), depth));
                }
                "type_descriptor" => ty.child_by_field_name("type")?,
                "qualified_identifier" | "struct_specifier" | "class_specifier" => {
                    ty.child_by_field_name("name")?
                }
                "template_type" => {
                    let name = ty.child_by_field_name("name")?;
                    let (lists, argument) = match text(name, self.source) {
                        "vector" | "list" | "deque" | "initializer_list" => (1, 0),
                        "array" => (2, 0),
                        map if map.ends_with("map") => (2, 1),
                        other => return Some((other, depth)),
                    };
                    depth += lists;
                    ty.child_by_field_name("arguments")?.named_child(argument)?
                }
                _ => return None,
            };
        }
    }

    fn record_typedef(&mut self, node: Node<'a>) {
        let Some(ty) = node.child_by_field_name("type") else {
            return;
        };
        let mut cursor = node.walk();
        for name in node.children_by_field_name("declarator", &mut cursor) {
            if name.kind() == "type_identifier" {
                let name = text(name, self.source);
                self.record_fields(ty, name);
                if ty.kind() == "struct_specifier" {
                    let of = self.listed_type(ty).map(|(of, _)| of);
                    self.typedefs.extend(of.map(|of| (name, of)));
                }
            }
        }
    }

    /// The fields of the struct or class `node`, which is called `name`.
    fn record_fields(&mut self, node: Node<'a>, name: &str) {
        let Some(body) = node.child_by_field_name("body") else {
            return;
        };
        let (mut cursor, mut inner) = (body.walk(), body.walk());
        let mut fields = Vec::new();
        for field in body.named_children(&mut cursor) {
            let is_static = |n: Node| text(n, self.source) == "static";
            if field.kind() != "field_declaration" || field.children(&mut inner).any(is_static) {
                continue;
            }
            // An anonymous `union {...};` has a place in the list too.
            let ty = field.child_by_field_name("type");
            let is_anonymous = |ty: Node| {
                matches!(ty.kind(), "struct_specifier" | "union_specifier")
                    && ty.child_by_field_name("name").is_none()
            };
            if ty.is_some_and(is_anonymous) && field.child_by_field_name("declarator").is_none() {
                fields.push(String::new());
            }
            let declarators = field.children_by_field_name("declarator", &mut inner);
            let names = declarators.filter_map(declared_name);
            let names = names.map(|(name, ..)| text(name, self.source));
            // An unnamed bit-field has none.
            fields.extend(names.filter(|name| !name.is_empty()).map(str::to_string));
        }
        // A type of the file wins over one of the same name inside a function.
        let known = self.type_fields.entry(name.to_string()).or_default();
        if known.is_empty() || self.fn_ranges.is_empty() {
            *known = fields;
        }
    }

    /// `Command commands[] = {...}` and `Handler run = c->run;`.
    fn record_declaration(&mut self, node: Node<'a>) {
        let Some(ty) = node.child_by_field_name("type") else {
            return;
        };
        let mut listed = self.listed_type(ty);
        if listed.is_none() && ty.child_by_field_name("body").is_some() {
            // `struct {...} commands[] = {...}`: the text of the type is its name.
            let name = text(ty, self.source);
            self.record_fields(ty, name);
            listed = Some((name, 0));
        }
        let mut cursor = node.walk();
        for init in node.children_by_field_name("declarator", &mut cursor) {
            let (declarator, value) = match init.kind() {
                "init_declarator" => (
                    init.child_by_field_name("declarator"),
                    init.child_by_field_name("value"),
                ),
                // `if (auto run = c->run)`.
                _ => (Some(init), node.child_by_field_name("value")),
            };
            let Some((name, arrays, is_function)) = declarator.and_then(declared_name) else {
                continue;
            };
            let name = text(name, self.source);
            self.declare_local(name, self.block_end);
            let Some(value) = value else { continue };
            if value.kind() == "initializer_list" {
                if listed.is_some() || is_function {
                    let (ty, depth) = listed.unzip();
                    let depth = arrays + depth.unwrap_or(0);
                    self.lists.insert(value.id(), List { name, ty, depth });
                }
            } else if !self.fn_ranges.is_empty() {
                if let Some(slot) = self.slot(value) {
                    self.hold(name, slot, value.end_byte()..self.block_end);
                }
            }
        }
    }

    /// `c->run = f`, `TABLE[i] = f` and `run = c->run`.
    fn record_assignment(&mut self, node: Node<'a>) {
        let (Some(left), Some(right)) = (
            node.child_by_field_name("left"),
            node.child_by_field_name("right"),
        ) else {
            return;
        };
        if left.kind() == "identifier" {
            let (name, start) = (text(left, self.source), node.end_byte());
            let declared = self.locals.get(name).filter(|&&end| start <= end);
            let end = declared.or(self.fn_ranges.last().map(|(_, end)| end));
            if let (Some(slot), Some(&end)) = (self.slot(right), end) {
                self.hold(name, slot, start..end);
            }
        } else if let Some(slot) = self.slot(left) {
            self.store(slot, right);
        }
    }

    /// `for (auto run : TABLE)` and `for (auto& [name, run] : TABLE)`.
    fn record_loop(&mut self, node: Node<'a>) {
        let (Some(mut name), Some(table)) = (
            node.child_by_field_name("declarator"),
            node.child_by_field_name("right"),
        ) else {
            return;
        };
        let mut cursor = node.walk();
        while matches!(
            name.kind(),
            "reference_declarator" | "structured_binding_declarator"
        ) {
            let names = name.named_children(&mut cursor).filter(|n| !n.is_extra());
            let Some(last) = names.last() else { return };
            name = last;
        }
        let name = text(name, self.source);
        self.declare_local(name, node.end_byte());
        if let Some(table) = self.place_name(table) {
            self.hold(name, Slot::Element(table.to_string()), node.byte_range());
        }
    }

    /// Inside a function, records that it has a variable `name` up to the byte `end`.
    fn declare_local(&mut self, name: &'a str, end: usize) {
        if !self.fn_ranges.is_empty() {
            let known = self.locals.entry(name).or_default();
            *known = end.max(*known);
        }
    }

    /// Records that the variable `name` is read from `slot`.
    fn hold(&mut self, name: &'a str, slot: Slot, range: Range<usize>) {
        // Generated code reads the same place again and again.
        let known = self.last_held.get(name).map(|&at| &self.held[at]);
        if known.is_some_and(|known| known.slot == slot && known.range.end >= range.end) {
            return;
        }
        self.last_held.insert(name, self.held.len());
        let name = name.to_string();
        self.held.push(RawHeld {
            name,
            slot,
            range,
            is_assigned: false,
        });
    }

    /// `(Command){...}` and `new Command{...}`.
    fn record_typed_list(&mut self, node: Node<'a>) {
        let value = node.child_by_field_name("value");
        let value = value.or(node.child_by_field_name("arguments"));
        let ty = node.child_by_field_name("type");
        let listed = ty.and_then(|ty| self.listed_type(ty));
        if let (Some(value), Some((ty, depth))) = (value, listed) {
            let (name, ty) = ("", Some(ty));
            self.lists.insert(value.id(), List { name, ty, depth });
        }
    }

    /// The functions in `{"exit", cmd_exit}`, `{.run = cmd_exit}` and the lists in `{{...}, {...}}`.
    fn record_list(&mut self, node: Node<'a>) {
        let known = self.lists.remove(&node.id());
        let is_designated = |n: Node| n.kind() == "initializer_pair";
        // Tables of numbers are long: only look at their first item.
        let mut cursor = node.walk();
        let first = node.named_children(&mut cursor).find(|n| !n.is_extra());
        if known.is_none() && !first.is_some_and(is_designated) {
            return;
        }
        let list = known.unwrap_or_default();
        let mut inner = node.walk();
        let items = node.named_children(&mut cursor);
        let items = items.filter(|item| !item.is_extra() && !item.is_error());
        for (at, item) in items.enumerate() {
            let designators = item.children_by_field_name("designator", &mut inner);
            let field = designators
                .last()
                .filter(|d| d.kind() == "field_designator");
            let field = field.and_then(|d| self.place_name(d.named_child(0)?));
            let value = item.child_by_field_name("value").unwrap_or(item);
            if value.kind() == "initializer_list" {
                let inside = match field {
                    Some(name) => List {
                        name,
                        ..List::default()
                    },
                    None => List {
                        ty: list.ty.filter(|_| list.depth > 0),
                        depth: list.depth.saturating_sub(1),
                        ..list
                    },
                };
                self.lists.insert(value.id(), inside);
            } else if let Some(field) = field {
                self.store(Slot::Field(field.to_string()), value);
            } else {
                if let Some(ty) = list.ty.filter(|_| list.depth == 0) {
                    self.store(Slot::Position(ty.to_string(), at), value);
                }
                self.store(Slot::Element(list.name.to_string()), value);
            }
        }
    }

    /// Records that `slot` holds `value` if that names something: `f`, `&f`, `(Handler)f` or
    /// `&Class::f`. The resolver finds out whether it is a function.
    fn store(&mut self, slot: Slot, value: Node<'a>) {
        let node = unwrap_c_callee(value);
        let name = text(node, self.source);
        let is_local = |&end: &usize| node.start_byte() < end;
        let (name, qualifier, target) = match node.kind() {
            "identifier" if self.locals.get(name).is_some_and(is_local) => return,
            "identifier" | "qualified_identifier" => scoped_target(node, self.source),
            _ => return,
        };
        let byte = node.start_byte();
        let function = RawCall::new(node, byte, name, qualifier, target, false);
        // Outside functions, the resolver does not know the namespace that the name is used in.
        let namespaces = if self.fn_ranges.is_empty() {
            self.ns_scopes.len()
        } else {
            0
        };
        for depth in 1..=namespaces {
            let mut function = function.clone();
            let scope = &self.ns_scopes[..depth];
            function.qualifier = Some(match &function.qualifier {
                Some(inner) => qualify(scope, "::", inner),
                None => scope.join("::"),
            });
            self.stored.push((slot.clone(), function));
        }
        self.stored.push((slot, function));
    }
}

/// The variable or field that `node` declares, how many arrays it is in, and whether it is a
/// pointer to a function (a function itself is neither): `run`, 1 and true for `(*run[2])(int)`.
fn declared_name(mut node: Node<'_>) -> Option<(Node<'_>, usize, bool)> {
    let (mut arrays, mut is_function) = (0, false);
    loop {
        let inner = node.child_by_field_name("declarator");
        node = match node.kind() {
            "identifier" | "field_identifier" => return Some((node, arrays, is_function)),
            "qualified_identifier" => node.child_by_field_name("name")?,
            "function_declarator" => {
                is_function = true;
                inner.filter(|d| d.kind() == "parenthesized_declarator")?
            }
            "array_declarator" => {
                arrays += 1;
                inner?
            }
            "pointer_declarator"
            | "reference_declarator"
            | "parenthesized_declarator"
            | "attributed_declarator" => {
                let is_part = |n: &Node| !n.is_extra() && n.kind() != "ms_call_modifier";
                inner.or_else(|| node.named_children(&mut node.walk()).find(is_part))?
            }
            _ => return None,
        };
    }
}

/// A plain variable `T x = ...;`, not `T a::x = ...;` (names resolve inside `a`, unlike
/// from the module caller) nor a function `f(...) { body }` that parsed as an initializer.
fn is_plain_variable(init: Node<'_>) -> bool {
    let mut decl = init.child_by_field_name("declarator");
    while let Some(n) = decl {
        decl = match n.kind() {
            "qualified_identifier" => return false,
            "pointer_declarator"
            | "reference_declarator"
            | "array_declarator"
            | "parenthesized_declarator" => {
                n.child_by_field_name("declarator").or(n.named_child(0))
            }
            // `f(...)` names a function; `(*fp)(int)` is a function-pointer variable.
            "function_declarator" => match n.child_by_field_name("declarator") {
                Some(d) if d.kind() == "parenthesized_declarator" => Some(d),
                _ => return false,
            },
            _ => return true,
        };
    }
    true
}

/// Whether `node` is a local variable, or sits in code error recovery gave up on (a macro-split
/// constructor or `#ifdef`-split body), rather than a real file-scope initializer.
fn is_local_or_misparsed(node: Node<'_>) -> bool {
    std::iter::successors(node.parent(), |n| n.parent()).any(|n| match n.kind() {
        "compound_statement" | "ERROR" => true,
        "declaration" => n.has_error(),
        _ => false,
    })
}

/// Returns the function's name node, provided the declarator chain contains a `function_declarator`.
fn unwrap_c_declarator_name(mut node: Node<'_>) -> Option<Node<'_>> {
    let mut saw_fn_decl = false;
    for _ in 0..24 {
        match node.kind() {
            "identifier"
            | "field_identifier"
            | "qualified_identifier"
            | "destructor_name"
            | "operator_name" => return saw_fn_decl.then_some(node),
            "function_declarator"
            | "pointer_declarator"
            | "reference_declarator"
            | "attributed_declarator"
            | "init_declarator" => {
                saw_fn_decl |= node.kind() == "function_declarator";
                let mut cursor = node.walk();
                node = node.child_by_field_name("declarator").or_else(|| {
                    node.named_children(&mut cursor).find(|ch| {
                        !matches!(
                            ch.kind(),
                            "parameter_list" | "type_qualifier" | "attribute_declaration"
                        )
                    })
                })?;
            }
            "parenthesized_declarator" => node = node.named_child(0)?,
            _ => return None,
        }
    }
    None
}

fn unwrap_c_callee(node: Node<'_>) -> Node<'_> {
    unwrap_c_pointer(node).0
}

/// What is left of `node` without parentheses, casts, `*` and `&`, and whether there was one of
/// the last two.
fn unwrap_c_pointer(mut node: Node<'_>) -> (Node<'_>, bool) {
    let mut is_pointer = false;
    for _ in 0..16 {
        let inner = match node.kind() {
            "parenthesized_expression" => node.named_child(0),
            "pointer_expression" => node.child_by_field_name("argument"),
            "cast_expression" => node.child_by_field_name("value"),
            "template_function" => template_name(node),
            _ => None,
        };
        let Some(inner) = inner else { break };
        is_pointer |= node.kind() == "pointer_expression";
        node = inner;
    }
    (node, is_pointer)
}

fn template_name(node: Node<'_>) -> Option<Node<'_>> {
    node.child_by_field_name("name")
        .or_else(|| node.named_child(0))
}

/// Splits a possibly `::`-qualified name into `(callee_name, qualifier, raw_target)`,
/// keeping a leading global `::` on the qualifier and raw target.
fn scoped_target(node: Node<'_>, source: &str) -> (String, Option<String>, String) {
    let full = extract_ccpp_qualified_text(node, source);
    let clean = full.trim_start_matches("::");
    let is_global = text(node, source).starts_with("::");
    let prefix = if is_global { "::" } else { "" };
    let raw_target = format!("{prefix}{clean}");
    match clean.rsplit_once("::") {
        Some((qual, leaf)) if !leaf.is_empty() => (
            leaf.to_string(),
            Some(format!("{prefix}{qual}")),
            raw_target,
        ),
        _ => (
            clean.to_string(),
            is_global.then(|| "::".to_string()),
            raw_target,
        ),
    }
}

fn extract_c_receiver(mut node: Node<'_>, source: &str) -> Option<String> {
    for _ in 0..16 {
        match node.kind() {
            "parenthesized_expression" => {
                node = node.named_child(0)?;
            }
            "this" => return Some("this".to_string()),
            "identifier" => {
                let name = text(node, source);
                return (!name.is_empty()).then(|| name.to_string());
            }
            _ => return None,
        }
    }
    None
}

fn extract_ccpp_qualified_text(node: Node<'_>, source: &str) -> String {
    // Strip template arguments (`ns::Foo<int>` -> `ns::Foo`) iteratively.
    let mut parts: Vec<String> = Vec::new();
    let mut curr = Some(node);
    for _ in 0..32 {
        let Some(n) = curr else { break };
        match n.kind() {
            "qualified_identifier" => {
                if let Some(name) = n.child_by_field_name("name") {
                    parts.push(extract_ccpp_leaf_text(name, source));
                }
                curr = n.child_by_field_name("scope");
            }
            "template_type" | "template_function" | "template_method" => curr = template_name(n),
            "nested_namespace_specifier" => {
                let raw = node_text(n, source)
                    .split("::")
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .collect::<Vec<_>>()
                    .join("::");
                if !raw.is_empty() {
                    parts.push(raw);
                }
                break;
            }
            _ => {
                let leaf = extract_ccpp_leaf_text(n, source);
                if !leaf.is_empty() {
                    parts.push(leaf);
                }
                break;
            }
        }
    }
    parts.reverse();
    parts.join("::")
}

fn extract_ccpp_leaf_text(node: Node<'_>, source: &str) -> String {
    let named = match node.kind() {
        "template_type" | "template_function" | "template_method" => template_name(node),
        _ => Some(node),
    };
    named.map_or_else(String::new, |n| {
        let full = text(n, source);
        // The `name` of `a::b::c` is the nested `b::c`: drop spaces around its `::`.
        match n.kind() {
            "qualified_identifier" => full
                .split("::")
                .map(str::trim)
                .collect::<Vec<_>>()
                .join("::"),
            _ => full.to_string(),
        }
    })
}

/// The last `::` segment of a (possibly qualified or templated) name.
fn last_segment(node: Node<'_>, source: &str) -> String {
    let full = extract_ccpp_qualified_text(node, source);
    full.rsplit("::").next().unwrap_or_default().to_string()
}

fn glob_import(source_hint: &str, relative_dots: usize, module_scope: String) -> RawImport {
    RawImport {
        local_name: "*".to_string(),
        source_hint: source_hint.to_string(),
        kind: ImportKind::Glob,
        relative_dots,
        module_scope,
        ..Default::default()
    }
}
