use crate::analyze::{
    define_type, inner_children, name_of, named_child_of_kind, named_children, node_text, qualify,
    strip_quotes, text, ExtractedFile, ImportKind, LanguageExtractor, RawCall, RawDef, RawHeld,
    RawImport, Slot,
};
use crate::schema::{Language, SymbolKind};
use rustc_hash::FxHashMap as HashMap;
use tree_sitter::{Node, Tree, TreeCursor};

pub struct GoExtractor;

#[rustfmt::skip]
const PRIMITIVE_TYPES: [&str; 21] = [
    "bool", "byte", "complex64", "complex128", "error", "float32", "float64", "int", "int8",
    "int16", "int32", "int64", "rune", "string", "uint", "uint8", "uint16", "uint32", "uint64",
    "uintptr", "any",
];

/// How many of the latest fields and tables that a variable was read from are known.
const MAX_SLOTS: usize = 8;

const TABLE_TYPES: [&str; 4] = [
    "slice_type",
    "array_type",
    "implicit_length_array_type",
    "map_type",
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
            out: ExtractedFile::new(path, Language::Go, source),
            cursor: root.walk(),
            stack: vec![Walk::Enter(root)],
            scopes: Vec::new(),
            recv_stack: Vec::new(),
            fn_ranges: Vec::new(),
            block_ends: Vec::new(),
            locals: HashMap::default(),
            table_types: table_types(root, source),
            literals: HashMap::default(),
        };
        while let Some(event) = ctx.stack.pop() {
            match event {
                Walk::Enter(node) => ctx.handle_node(node),
                Walk::Leave {
                    scopes,
                    recvs,
                    fn_ranges,
                } => {
                    ctx.scopes.truncate(scopes);
                    ctx.recv_stack.truncate(recvs);
                    ctx.fn_ranges.truncate(fn_ranges);
                }
            }
        }
        ctx.out
    }
}

enum Walk<'a> {
    Enter(Node<'a>),
    /// Closes a function frame opened by `enter_fn`: restores the stack lengths recorded then.
    Leave {
        scopes: usize,
        recvs: usize,
        fn_ranges: usize,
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
    /// Where the blocks entered so far end. The ones that are over are dropped by `block_end`.
    block_ends: Vec<usize>,
    /// The parameters and variables around here by name, the innermost last.
    locals: HashMap<&'a str, Vec<Local>>,
    /// The slices, arrays and maps that the file declares as types: `type commands []Command`.
    table_types: HashMap<&'a str, Node<'a>>,
    /// What is known from the outside of the `{...}` literals not visited yet, by node id: the name
    /// of the variable or field they are for, and their type.
    literals: HashMap<usize, (&'a str, Option<Node<'a>>)>,
}

/// A parameter or variable, which hides the function of its name.
struct Local {
    /// The bytes in which the name means it: from after its declaration.
    range: std::ops::Range<usize>,
    /// The fields and tables it was read from.
    slots: Vec<Slot>,
    /// It may be a function literal, which has a definition of its own.
    is_function: bool,
}

impl<'a> ExtractCtx<'a> {
    fn current_recv(&self) -> Option<&Recv> {
        self.recv_stack.last().and_then(|r| r.as_ref())
    }

    fn push_children(&mut self, node: Node<'a>) {
        let base = self.stack.len();
        let children = inner_children(node, &mut self.cursor);
        self.stack.extend(children.map(Walk::Enter));
        self.stack[base..].reverse();
    }

    /// Descends into a function body. Whatever the caller pushes onto `scopes` and `recv_stack`
    /// afterwards is popped again on `Leave`; closures push neither and inherit both.
    fn enter_fn(&mut self, node: Node<'a>) {
        self.stack.push(Walk::Leave {
            scopes: self.scopes.len(),
            recvs: self.recv_stack.len(),
            fn_ranges: self.fn_ranges.len(),
        });
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
        self.block_ends.push(node.end_byte());
        // The parameters in function types are none.
        let lists = parts(node).filter(|part| part.kind() == "parameter_list");
        lists.flat_map(parts).for_each(|p| self.declare_names(p));
        self.push_children(node);
    }

    fn handle_node(&mut self, node: Node<'a>) {
        match node.kind() {
            "package_clause" => {
                let ident = named_child_of_kind(node, "package_identifier");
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
            "short_var_declaration" | "var_spec" | "assignment_statement" => {
                if self.handle_assignment(node) {
                    return;
                }
            }
            "func_literal" => return self.enter_fn(node),
            "type_spec" => self.record_type_spec(node),
            "call_expression" => self.record_call_expression(node),
            "type_conversion_expression" => self.record_generic_conversion_call(node),
            // `[]struct{...}{{"exit", exit}}` finds its type by where that is.
            "struct_type" => {
                let (fields, _) = self.fields(node);
                let place = node.start_byte().to_string();
                self.out.type_fields.insert(place, fields);
            }
            "composite_literal" => {
                let (name, _) = self.literals.remove(&node.id()).unwrap_or_default();
                if let Some(body) = last_child(node) {
                    self.literals.insert(body.id(), (name, node.child(0)));
                }
            }
            "literal_value" => return self.handle_literal(node),
            "const_spec" => self.declare_names(node),
            "for_statement" => {
                self.block_ends.push(node.end_byte());
                self.record_range(node);
            }
            "type_switch_statement" => {
                self.block_ends.push(node.end_byte());
                if let Some(alias) = node.child_by_field_name("alias") {
                    self.declare_names(alias);
                }
            }
            "receive_statement" if node.child(1).is_some_and(|op| op.kind() == ":=") => {
                node.child(0)
                    .into_iter()
                    .for_each(|list| self.declare_names(list));
            }
            "block"
            | "if_statement"
            | "expression_switch_statement"
            | "expression_case"
            | "type_case"
            | "communication_case"
            | "default_case" => self.block_ends.push(node.end_byte()),
            _ => {}
        }
        self.push_children(node);
    }

    fn record_import_spec(&mut self, node: Node<'a>) {
        let Some(path) = node
            .child_by_field_name("path")
            .map(|p| strip_quotes(node_text(p, self.source), &['"', '`']))
            .filter(|p| !p.is_empty())
        else {
            return;
        };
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
            is_aliased,
            ..Default::default()
        });
    }

    fn record_type_spec(&mut self, node: Node<'a>) {
        let Some(name) = name_of(node, self.source) else {
            return;
        };
        if self.fn_ranges.is_empty() {
            define_type(&mut self.out.defined_types, "", name);
        }

        let ty = node.child_by_field_name("type");
        let Some(struct_type) = ty.filter(|t| t.kind() == "struct_type") else {
            return;
        };
        let (fields, mut bases) = self.fields(struct_type);
        bases.retain(|base| base != name);
        if !bases.is_empty() {
            let known = self.out.class_bases.entry(name.to_string());
            known.or_default().extend(bases);
        }
        // Types inside functions are not known by their name.
        if self.fn_ranges.is_empty() {
            self.out.type_fields.insert(name.to_string(), fields);
        }
    }

    /// The fields of a struct in order, and the types it embeds (`struct { Base; *Logger }`), so
    /// promoted methods resolve.
    fn fields(&self, struct_type: Node<'a>) -> (Vec<String>, Vec<String>) {
        let (mut fields, mut bases) = (Vec::new(), Vec::new());
        let list = named_child_of_kind(struct_type, "field_declaration_list");
        for field in list.into_iter().flat_map(parts) {
            let names = parts(field).filter(|part| part.kind() == "field_identifier");
            let known = fields.len();
            fields.extend(names.map(|n| text(n, self.source).to_string()));
            let base = field.child_by_field_name("type");
            let base = base.filter(|_| fields.len() == known);
            if let Some(base) = base.and_then(|t| go_type_name(t, self.source, true)) {
                fields.push(last_segment(&base).to_string());
                bases.push(base);
            }
        }
        (fields, bases)
    }

    fn handle_func_decl(&mut self, node: Node<'a>) {
        let Some(name) = name_of(node, self.source) else {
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
            define_type(&mut self.out.defined_types, "", ty);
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
        self.enter_fn(node);
        self.scopes.push(scope);
        self.recv_stack.push(recv);
    }

    /// `c.run = f`, `table[key] = f`, `run, ok := table[key]`, and the literals that are given a
    /// name. Returns whether the children were pushed.
    fn handle_assignment(&mut self, node: Node<'a>) -> bool {
        let (mut targets, mut values) = (Vec::new(), Vec::new());
        for part in parts(node) {
            match part.kind() {
                "identifier" => targets.push(part),
                "expression_list" if targets.is_empty() => targets.extend(parts(part)),
                "expression_list" => values.extend(parts(part)),
                _ => {}
            }
        }
        let is_new = node.kind() != "assignment_statement";
        if let ([name], [value], true) = (&targets[..], &values[..], is_new) {
            if self.handle_var_func_literal(node, *name, *value) {
                return true;
            }
        }
        // One value for more names is `run, ok := table[key]`.
        if values.len() != 1 && values.len() != targets.len() {
            values.clear();
        }
        let mut values = values.into_iter();
        for target in targets {
            let value = values.next();
            if is_new {
                let is_function = value.is_some_and(|value| self.is_same_function(target, value));
                self.declare(target, node.end_byte(), is_function);
            }
            let Some(value) = value else {
                continue;
            };
            let name = self.place_name(target).unwrap_or_default();
            if self.name_literal(value, name, None) {
                continue;
            }
            if let Some(slot) = self.slot(target) {
                let function = self.stored_function(value);
                self.out.stored.extend(function.map(|f| (slot, f)));
            } else if value.kind() == "identifier" {
                let other = self.local(text(value, self.source), value.start_byte());
                for slot in other.map_or(Vec::new(), |other| other.slots.clone()) {
                    self.hold(target, slot, node.end_byte());
                }
            } else if let Some(slot) = self.slot(value) {
                self.hold(target, slot, node.end_byte());
            }
        }
        false
    }

    /// Matches a single `f := func(...) { ... }` or `var f = func(...) { ... }`.
    fn handle_var_func_literal(
        &mut self,
        node: Node<'a>,
        name_node: Node<'a>,
        val: Node<'a>,
    ) -> bool {
        if name_node.kind() != "identifier" || val.kind() != "func_literal" {
            return false;
        }
        let name = text(name_node, self.source);
        if name.is_empty() || name == "_" {
            return false;
        }
        let container = self.current_recv().map(|(_, ty)| ty.clone());
        self.push_def(node, val, name, SymbolKind::Function, container);
        self.declare(name_node, val.start_byte(), true);
        self.enter_fn(val);
        self.scopes.push(name.to_string());
        true
    }

    fn record_call_expression(&mut self, node: Node<'a>) {
        if let Some(callee) = node.child(0) {
            let func = unwrap_go_callee(callee);
            let is_indexed = callee.kind() == "index_expression";
            let call = self.call(node, func);
            self.push_call(call, is_indexed);
            if func.kind() == "identifier" && !is_indexed {
                self.record_held(node, func);
            }
        }
    }

    /// In `tree-sitter-go`, single-argument generic calls (`pkg.Identity[int](42)`, `Fn[T](x)`)
    /// parse as `type_conversion_expression(type: generic_type(...), operand: ...)`.
    fn record_generic_conversion_call(&mut self, node: Node<'a>) {
        let ty = node.child(0);
        if let Some(generic) = ty.filter(|t| t.kind() == "generic_type") {
            let call = self.call(node, unwrap_go_callee(generic));
            self.push_call(call, true);
        }
    }

    /// `indexed` calls are recorded twice: `table[key](x)` looks the same as `f[int](x)`. The
    /// resolver drops the first one if no function is stored in a table of that name.
    fn push_call(&mut self, call: Option<RawCall>, indexed: bool) {
        let table = call.clone().filter(|_| indexed).map(|mut call| {
            call.slot = Some(Box::new(Slot::Element(call.callee_name.clone())));
            call
        });
        self.out.calls.extend(table);
        self.out.calls.extend(call);
    }

    /// The call `node` of `func`, which is `f`, `x.f` or, as a type, `pkg.f`.
    fn call(&self, node: Node<'a>, func: Node<'a>) -> Option<RawCall> {
        let (name_node, operand) = match func.kind() {
            "identifier" | "type_identifier" => (func, None),
            "selector_expression" | "qualified_type" => (last_child(func)?, func.child(0)),
            _ => return None,
        };
        let name = text(name_node, self.source);
        let is_method_call = name_node.id() != func.id();
        // `string(x)` is a conversion to a builtin type.
        if name.is_empty() || (!is_method_call && PRIMITIVE_TYPES.contains(&name)) {
            return None;
        }
        let qualifier = operand.and_then(|o| extract_go_qualifier(o, self.source));
        let raw_target = match is_method_call {
            true => format!("{}.{name}", qualifier.as_deref().unwrap_or("")),
            false => name.to_string(),
        };
        // `s.helper()` on the current method's receiver variable resolves via `self`.
        let receiver = self.current_recv().and_then(|(var, _)| var.as_deref());
        let qualifier = match qualifier {
            Some(q) if receiver == Some(&q) => Some("self".into()),
            q => q,
        };
        Some(RawCall::new(
            name_node,
            node.start_byte(),
            name.to_string(),
            qualifier,
            raw_target,
            is_method_call,
        ))
    }

    /// Where the innermost block around `at` ends, if it is inside a function.
    fn block_end(&mut self, at: usize) -> Option<usize> {
        while self.block_ends.pop_if(|end| *end <= at).is_some() {}
        self.block_ends.last().copied()
    }

    /// Notes the parameter or variable `name`, which can be used from `start` on. Those of the
    /// package are not noted: they are no functions either way.
    fn declare(&mut self, name: Node<'a>, start: usize, is_function: bool) {
        if let Some(end) = self.block_end(name.start_byte()) {
            let name = text(name, self.source);
            self.local(name, start);
            let same = self.locals.entry(name).or_default();
            same.push(Local {
                range: start..end,
                slots: Vec::new(),
                is_function,
            });
        }
    }

    /// Notes the names directly in `node`: a parameter, a constant or a list.
    fn declare_names(&mut self, node: Node<'a>) {
        let names = parts(node).filter(|part| part.kind() == "identifier");
        names.for_each(|name| self.declare(name, name.end_byte(), false));
    }

    /// Whether `target := value` is `f := f` of a function.
    fn is_same_function(&mut self, target: Node<'a>, value: Node<'a>) -> bool {
        let name = text(value, self.source);
        let local = self.local(name, value.start_byte());
        local.is_none_or(|local| local.is_function) && name == text(target, self.source)
    }

    /// The local variable that `name` means at `at`. Forgets those that ended before.
    fn local(&mut self, name: &str, at: usize) -> Option<&mut Local> {
        let same = self.locals.get_mut(name)?;
        while same.pop_if(|local| local.range.end <= at).is_some() {}
        let mut same = same.iter_mut().rev();
        same.find(|local| local.range.contains(&at))
    }

    /// Notes that the variable `name` is read from `slot`, as is known from `at` on.
    fn hold(&mut self, name: Node<'a>, slot: Slot, at: usize) {
        let name = text(name, self.source);
        if let Some(local) = self.local(name, at) {
            if !local.slots.contains(&slot) {
                if local.slots.len() == MAX_SLOTS {
                    local.slots.remove(0);
                }
                local.slots.push(slot);
            }
            return;
        }
        // A variable of the package.
        self.locals.entry(name).or_default().push(Local {
            range: at..usize::MAX,
            slots: vec![slot],
            is_function: false,
        });
    }

    /// Records what the called variable holds: instead of the function of its name, or for a
    /// variable of the package as further calls: it may be a function literal with that name.
    fn record_held(&mut self, node: Node<'a>, func: Node<'a>) {
        let (name, at) = (text(func, self.source), node.start_byte());
        let Some(local) = self.local(name, at) else {
            return;
        };
        let is_global = local.range.end == usize::MAX;
        for slot in local.slots.clone() {
            if is_global {
                let call = self.call(node, func).map(|call| RawCall {
                    slot: Some(Box::new(slot)),
                    ..call
                });
                self.out.calls.extend(call);
            } else {
                let (name, range) = (name.to_string(), at..at + 1);
                self.out.held.push(RawHeld {
                    name,
                    slot,
                    range,
                    is_assigned: false,
                });
            }
        }
    }

    /// `c` for `a.b.c` and `a.b.c[key]`, and the name of a plain variable.
    fn place_name(&self, node: Node<'a>) -> Option<&'a str> {
        let place = unwrap_go_callee(node);
        let name = match place.kind() {
            "identifier" => place,
            "selector_expression" => last_child(place)?,
            _ => return None,
        };
        Some(text(name, self.source))
    }

    /// The field or table that the expression `node` reads: `c.run`, `table[key]`.
    fn slot(&self, node: Node<'a>) -> Option<Slot> {
        let slot = match node.kind() {
            "selector_expression" => Slot::Field,
            "index_expression" => Slot::Element,
            _ => return None,
        };
        Some(slot(self.place_name(node)?.to_string()))
    }

    /// `for _, run := range table`: the second name is the element.
    fn record_range(&mut self, node: Node<'a>) {
        let Some(clause) = named_child_of_kind(node, "range_clause") else {
            return;
        };
        let names = clause.child_by_field_name("left");
        let names: Vec<_> = names.into_iter().flat_map(parts).collect();
        for &name in &names {
            self.declare(name, clause.end_byte(), false);
        }
        let table = clause.child_by_field_name("right");
        let table = table.and_then(|table| self.place_name(table));
        if let (Some(table), [_, element]) = (table, &names[..]) {
            let table = Slot::Element(table.to_string());
            self.hold(*element, table, clause.end_byte());
        }
    }

    /// Whether `value` is a literal, `T{...}`, `&T{...}` or a bare `{...}` of type `elided`. If so,
    /// it is noted to be for the variable or field `name`.
    fn name_literal(&mut self, value: Node<'a>, name: &'a str, elided: Option<Node<'a>>) -> bool {
        let literal = match value.kind() {
            "unary_expression" => last_child(value).unwrap_or(value),
            _ => value,
        };
        let is_literal = matches!(literal.kind(), "literal_value" | "composite_literal");
        if is_literal {
            self.literals.insert(literal.id(), (name, elided));
        }
        is_literal
    }

    /// The functions in the `{...}` of `Command{"exit", exit}`, `Command{run: exit}`,
    /// `[]Command{{"exit", exit}}` and `map[string]func(){"exit": exit}`.
    fn handle_literal(&mut self, node: Node<'a>) {
        let (table, mut ty) = self.literals.remove(&node.id()).unwrap_or_default();
        if let Some(pointer) = ty.filter(|ty| ty.kind() == "pointer_type") {
            ty = pointer.named_child(0);
        }
        let named = ty.and_then(|ty| self.table_types.get(text(ty, self.source)));
        let ty = named.copied().or(ty);
        let kind = ty.map_or("", |ty| ty.kind());
        let is_table = TABLE_TYPES.contains(&kind);
        let element = ty.filter(|_| is_table).and_then(last_child);
        // Generated tables are huge, so this goes straight to what is in the elements. Each of them
        // has a node in it, but comments have none.
        let items: Vec<_> = inner_children(node, &mut self.cursor).collect();
        let base = self.stack.len();
        for (at, item) in items.into_iter().enumerate() {
            let (key, value) = match item.kind() {
                "literal_element" => (None, item.child(0)),
                "keyed_element" => {
                    let mut parts = inner_children(item, &mut self.cursor);
                    let mut part = || parts.next().and_then(|part| part.child(0));
                    (part(), part())
                }
                _ => (None, Some(item)),
            };
            let is_inner = |n: &Node| n.child_count() > 0 && !n.kind().ends_with("string_literal");
            self.stack.extend(key.filter(is_inner).map(Walk::Enter));
            // Numbers have no children, and neither do most other values that are no names.
            let Some(value) = value.filter(|v| is_inner(v) || v.kind() == "identifier") else {
                continue;
            };
            self.stack.push(Walk::Enter(value));
            let field = key
                .filter(|key| !is_table && key.kind() == "identifier")
                .map(|key| text(key, self.source));
            let Some(function) = self.stored_function(value) else {
                self.name_literal(value, field.unwrap_or(table), element);
                continue;
            };
            let slot = match field {
                Some(field) => Slot::Field(field.to_string()),
                None if is_table || key.is_some() => Slot::Element(table.to_string()),
                None => match (kind, ty) {
                    ("struct_type", Some(ty)) => Slot::Position(ty.start_byte().to_string(), at),
                    (_, Some(ty)) => {
                        let name = go_type_name(ty, self.source, true).unwrap_or_default();
                        Slot::Position(last_segment(&name).to_string(), at)
                    }
                    _ => continue,
                },
            };
            self.out.stored.push((slot, function));
        }
        self.stack[base..].reverse();
    }

    /// What `value` names, `exit`, `s.exit` or `pkg.Exit`, as if it was called. The resolver finds
    /// out whether it is a function.
    fn stored_function(&mut self, value: Node<'a>) -> Option<RawCall> {
        let is_name = matches!(value.kind(), "identifier" | "selector_expression");
        if !is_name {
            return None;
        }
        let local = self.local(text(value, self.source), value.start_byte());
        if local.is_some_and(|local| !local.is_function) {
            return None;
        }
        self.call(value, value)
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
        let qualified_name = qualify(&self.scopes, ".", name);

        self.out.defs.push(RawDef {
            name: name.to_string(),
            qualified_name,
            container,
            lexical_parent_range: self.fn_ranges.last().copied(),
            kind,
            // Closures are only exported at package level.
            is_exported: is_go_exported(name)
                && (fn_node.kind() != "func_literal" || self.fn_ranges.is_empty()),
            is_main: fn_node.kind() == "function_declaration"
                && name == "main"
                && self.scopes.is_empty(),
            ..RawDef::of_function(self.source, span_node, fn_node)
        });
    }
}

fn table_types<'a>(root: Node<'a>, source: &'a str) -> HashMap<&'a str, Node<'a>> {
    let types = named_children(root).into_iter();
    let types = types.filter(|node| node.kind() == "type_declaration");
    let types = types.flat_map(named_children).filter_map(|spec| {
        let ty = last_child(spec).filter(|ty| TABLE_TYPES.contains(&ty.kind()))?;
        Some((name_of(spec, source)?, ty))
    });
    types.collect()
}

/// `Command` for `pkg.Command`.
fn last_segment(path: &str) -> &str {
    path.rsplit('.').next().unwrap_or(path)
}

fn last_child(node: Node<'_>) -> Option<Node<'_>> {
    node.child(node.child_count().checked_sub(1)?)
}

/// The named children of `node` without comments.
fn parts(node: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    named_children(node).into_iter().filter(|n| !n.is_extra())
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
        let Some(inner) = inner else { break };
        node = inner;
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
            "identifier" | "package_identifier" => {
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
    let param = named_child_of_kind(recv_list, "parameter_declaration")?;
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

pub(crate) fn is_go_exported(name: &str) -> bool {
    name.chars().next().is_some_and(char::is_uppercase)
}
