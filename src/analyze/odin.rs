use crate::analyze::{
    define_type, format_signature, inner_children, named_child_of_kind, named_children, qualify,
    text, ExtractedFile, ImportKind, LanguageExtractor, RawCall, RawDef, RawHeld, RawImport, Slot,
};
use crate::schema::Language;
use rustc_hash::FxHashMap as HashMap;
use std::ops::Range;
use tree_sitter::{Node, Tree, TreeCursor};

pub struct OdinExtractor;

/// Key in `defined_types` of the names that only their own file may use.
pub const FILE_PRIVATE: &str = "__file_private__";
/// Key in `defined_types` for the procedures a file marks `@(builtin)`.
pub const BUILTIN: &str = "__builtin__";

impl LanguageExtractor for OdinExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_odin::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        let root = tree.root_node();
        let mut ctx = ExtractCtx {
            source,
            out: ExtractedFile::new(path, Language::Odin, source),
            cursor: root.walk(),
            stack: vec![Walk::Enter(root)],
            scopes: Vec::new(),
            fn_ranges: Vec::new(),
            receivers: HashMap::default(),
            block_ends: Vec::new(),
            locals: HashMap::default(),
            literals: HashMap::default(),
            private_tag: None,
            private_block: (0, 0, false),
        };
        while let Some(event) = ctx.stack.pop() {
            match event {
                Walk::Enter(node) => ctx.handle_node(node),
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
    /// Closes a procedure frame opened by `enter_fn`: restores the stack lengths recorded then.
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
    /// Names of the enclosing named procedures, for qualified names.
    scopes: Vec<String>,
    /// Byte ranges of the enclosing procedure bodies, named or anonymous.
    fn_ranges: Vec<(usize, usize)>,
    /// Receivers of the calls not visited yet, by call node id.
    receivers: HashMap<usize, Option<Node<'a>>>,
    /// Where the enclosing blocks end, and maybe some that have ended already.
    block_ends: Vec<usize>,
    /// The parameters and variables seen in procedures, and where the last of each name is in
    /// scope: there the name does not mean a procedure.
    locals: HashMap<&'a str, Range<usize>>,
    /// What is known from the outside of the `{...}` literals not visited yet, by node id: the name
    /// of the variable or field they are for, and their type.
    literals: HashMap<usize, (&'a str, Option<Node<'a>>)>,
    /// The `#+private` tag of the file: `Some(true)` for `#+private file`.
    private_tag: Option<bool>,
    /// Byte range of the latest `@(private) foreign` block, whose procedures are private too.
    private_block: (usize, usize, bool),
}

impl<'a> ExtractCtx<'a> {
    fn push_children(&mut self, node: Node<'a>) {
        let base = self.stack.len();
        let children = inner_children(node, &mut self.cursor);
        self.stack.extend(children.map(Walk::Enter));
        self.stack[base..].reverse();
    }

    /// Descends into a procedure literal. Whatever the caller pushes onto `scopes` afterwards is
    /// popped again on `Leave`.
    fn enter_fn(&mut self, proc_node: Node<'a>) {
        self.stack.push(Walk::Leave {
            scopes: self.scopes.len(),
            fn_ranges: self.fn_ranges.len(),
        });
        self.fn_ranges
            .push((proc_node.start_byte(), proc_node.end_byte()));
        let parameters = named_child_of_kind(proc_node, "parameters");
        for parameter in parameters.into_iter().flat_map(parts) {
            let names = parts(parameter).take_while(|n| n.kind() == "identifier");
            names.for_each(|name| self.declare_local(name, proc_node.byte_range()));
        }
        self.push_children(proc_node);
    }

    fn handle_node(&mut self, node: Node<'a>) {
        match node.kind() {
            "package_declaration" => {
                let name = named_child_of_kind(node, "identifier").map(|n| text(n, self.source));
                self.out.package_name = name.filter(|n| !n.is_empty()).map(str::to_string);
                return;
            }
            "import_declaration" => return self.record_import(node),
            "procedure_declaration" => return self.handle_proc_decl(node),
            "overloaded_procedure_declaration" => return self.handle_proc_group(node),
            // `f := proc() {...}`: file scope is a variable declaration, a body an assignment.
            "variable_declaration" | "assignment_statement" if self.handle_proc_var(node) => return,
            "const_declaration" => self.record_constant(node),
            "bit_field_declaration"
            | "enum_declaration"
            | "struct_declaration"
            | "union_declaration" => {
                if let Some(name) = named_child_of_kind(node, "identifier") {
                    self.declare_type(name);
                    if node.kind() == "struct_declaration" && self.fn_ranges.is_empty() {
                        self.record_fields(node, name);
                    }
                }
            }
            "struct" | "map" => self.record_literal(node),
            "for_statement" => {
                self.enter_block(node);
                self.record_loop(node);
            }
            "block" | "if_statement" | "switch_statement" | "switch_case" => self.enter_block(node),
            // `#+private` and `#+private file` hide everything the file declares.
            "build_tag" if text(node, self.source).starts_with("#+private") => {
                self.private_tag =
                    Some(text(node, self.source).split_whitespace().nth(1) == Some("file"));
            }
            "foreign_block" if self.attribute(node, "private").is_some() => {
                let scope = self.attribute(node, "private").flatten();
                self.private_block = (node.start_byte(), node.end_byte(), scope == Some("file"));
            }
            "procedure" => return self.enter_fn(node),
            "call_expression" => self.record_call(node),
            "member_expression" | "selector_call_expression" => self.note_receiver(node),
            _ => {}
        }
        if matches!(
            node.kind(),
            "assignment_statement"
                | "const_declaration"
                | "const_type_declaration"
                | "var_declaration"
                | "variable_declaration"
        ) {
            self.record_stored(node);
        }
        self.push_children(node);
    }

    fn record_import(&mut self, node: Node<'a>) {
        // `foreign import lib "system:foo"` links a library; it binds no package name.
        if node
            .children(&mut self.cursor)
            .any(|c| c.kind() == "foreign")
        {
            return;
        }
        let Some(path) =
            named_child_of_kind(node, "string").map(|s| text(s, self.source).trim_matches('"'))
        else {
            return;
        };
        let alias = node
            .child_by_field_name("alias")
            .map(|a| text(a, self.source));
        let name = alias.unwrap_or_else(|| path.rsplit(['/', ':']).next().unwrap_or(path));
        if name == "_" || !name.starts_with(|c: char| c.is_alphabetic() || c == '_') {
            return;
        }
        self.out.imports.push(RawImport {
            local_name: name.to_string(),
            source_hint: path.to_string(),
            is_aliased: alias.is_some(),
            ..Default::default()
        });
    }

    /// `name :: proc(...) {...}`, including bodiless `name :: proc(...) ---` in foreign blocks.
    fn handle_proc_decl(&mut self, node: Node<'a>) {
        let (Some(name), Some(proc_node)) = (
            named_child_of_kind(node, "identifier"),
            named_child_of_kind(node, "procedure"),
        ) else {
            return self.push_children(node);
        };
        // `Callback :: proc(x: int)` has neither a body nor `---`: it is a procedure type. The
        // grammar may nest the body in the return type (`-> proc() {...}`), so look at the end.
        // `builtin` and `intrinsics` declare the compiler's procedures without `---`, and a
        // declaration cut off by a syntax error is a procedure that lost its body.
        let decl_text = text(node, self.source);
        let compiler = matches!(
            self.out.package_name.as_deref(),
            Some("builtin" | "intrinsics")
        );
        let cut_off = node.has_error() || node.next_sibling().is_some_and(|n| n.is_error());
        let has_body = decl_text.ends_with('}') || decl_text.ends_with("---");
        if !has_body && !compiler && !cut_off {
            self.declare_type(name);
            return self.push_children(node);
        }
        self.define_proc(node, name, proc_node);
    }

    /// `f := proc(...) {...}` with exactly one name and one procedure literal.
    fn handle_proc_var(&mut self, node: Node<'a>) -> bool {
        match name_and_value(node) {
            Some((name, value)) if value.kind() == "procedure" => {
                self.define_proc(node, name, value);
                true
            }
            _ => false,
        }
    }

    /// Package-level constants: `T :: distinct int` and `T :: u32` declare types, and
    /// `name :: target` or `name :: pkg.target` aliases a procedure or a type. The resolver tells
    /// which, so an alias is kept as a symbol import.
    fn record_constant(&mut self, node: Node<'a>) {
        let Some(name) =
            named_child_of_kind(node, "identifier").filter(|_| self.fn_ranges.is_empty())
        else {
            return;
        };
        if child_where(node, |k| k.ends_with("type")).is_some() {
            return self.declare_type(name);
        }
        let Some((_, value)) = name_and_value(node) else {
            return;
        };
        let target = match value.kind() {
            "identifier" => Some(("", value)),
            "member_expression" if value.named_child_count() == 2 => value
                .named_child(0)
                .zip(value.named_child(1))
                .filter(|(pkg, member)| pkg.kind() == member.kind() && pkg.kind() == "identifier")
                .map(|(pkg, member)| (text(pkg, self.source), member)),
            _ => None,
        };
        match target {
            Some(("", target)) if is_builtin_type(text(target, self.source)) => {
                self.declare_type(name)
            }
            Some((pkg, target)) => self.out.imports.push(RawImport {
                local_name: text(name, self.source).to_string(),
                imported_name: Some(text(target, self.source).to_string()),
                // The local name of the package's import, or empty for this package.
                source_hint: pkg.to_string(),
                kind: ImportKind::Symbol,
                // Whether other packages can see the alias.
                is_reexport: self.privacy(node).is_none(),
                is_aliased: true,
                ..Default::default()
            }),
            None => {}
        }
    }

    /// Package-level types, so the resolver can tell `T(x)` conversions from calls.
    fn declare_type(&mut self, name: Node<'a>) {
        if self.fn_ranges.is_empty() {
            define_type(&mut self.out.defined_types, "", text(name, self.source));
        }
    }

    fn define_proc(&mut self, decl: Node<'a>, name_node: Node<'a>, proc_node: Node<'a>) {
        // The signature ends where the body (or the `---` of a foreign declaration) begins.
        let body = child_where(proc_node, |k| matches!(k, "block" | "uninitialized"));
        let header_end = body.map_or(decl.end_byte(), |body| body.start_byte());
        let is_main = decl.kind() == "procedure_declaration"
            && self.fn_ranges.is_empty()
            && text(name_node, self.source) == "main"
            && self.out.package_name.as_deref() == Some("main");
        self.push_def(decl, name_node, header_end, is_main);
        self.enter_fn(proc_node);
        self.scopes.push(text(name_node, self.source).to_string());
    }

    /// `add :: proc{add_int, add_float}`: a node whose calls are its members.
    fn handle_proc_group(&mut self, node: Node<'a>) {
        let Some(name_node) = named_child_of_kind(node, "identifier") else {
            return self.push_children(node);
        };
        self.push_def(node, name_node, node.end_byte(), false);
        for member in named_children(node)
            .into_iter()
            .filter(|c| c.id() != name_node.id() && c.kind() != "attributes")
        {
            match member.kind() {
                "identifier" => self.push_call(member, member, None, false),
                "member_expression" => self.record_member_call(member),
                _ => {}
            }
        }
    }

    fn push_def(&mut self, decl: Node<'a>, name_node: Node<'a>, header_end: usize, is_main: bool) {
        let name = text(name_node, self.source);
        let qualified_name = qualify(&self.scopes, ".", name);
        let header = self.source.get(name_node.start_byte()..header_end);
        let pos = name_node.start_position();
        let privacy = self.privacy(decl);
        if privacy == Some(true) && self.fn_ranges.is_empty() {
            // Sibling files of the package must not see it; the resolver reads this set.
            define_type(&mut self.out.defined_types, FILE_PRIVATE, name);
        }
        if self.attribute(decl, "builtin").is_some() {
            define_type(&mut self.out.defined_types, BUILTIN, name);
        }
        self.out.defs.push(RawDef {
            name: name.to_string(),
            qualified_name,
            lexical_parent_range: self.fn_ranges.last().copied(),
            line: pos.row + 1,
            end_line: decl.end_position().row + 1,
            col: pos.column + 1,
            signature: format_signature(header.unwrap_or("")),
            // `@(private)` and `@(private="file")` both hide a declaration from other packages.
            is_exported: self.fn_ranges.is_empty() && privacy.is_none(),
            is_main,
            start_byte: decl.start_byte(),
            end_byte: decl.end_byte(),
            ..Default::default()
        });
    }

    /// How far a declaration is hidden from other code: `None` when it is public, `Some(true)`
    /// when only its own file may use it, `Some(false)` for its package (`@(private)`).
    fn privacy(&self, decl: Node<'_>) -> Option<bool> {
        let (start, end, file_only) = self.private_block;
        let in_private_block = start <= decl.start_byte() && decl.end_byte() <= end;
        match self.attribute(decl, "private") {
            Some(scope) => Some(scope == Some("file")),
            None if in_private_block => Some(file_only),
            None => self.private_tag,
        }
    }

    /// `name` among the attributes of `decl`, with its value if it has one:
    /// `Some(Some("file"))` for `private` in `@(private="file")`.
    fn attribute(&self, decl: Node<'_>, name: &str) -> Option<Option<&'a str>> {
        let attrs = decl.named_child(0).filter(|c| c.kind() == "attributes")?;
        named_children(attrs).into_iter().find_map(|attr| {
            let parts = named_children(attr);
            let at = (parts.iter())
                .position(|a| a.kind() == "identifier" && text(*a, self.source) == name)?;
            let value = parts.get(at + 1).filter(|v| v.kind() == "string");
            Some(value.map(|v| text(*v, self.source).trim_matches(['"', '`'])))
        })
    }

    fn record_call(&mut self, node: Node<'a>) {
        // `#force_inline f(x)` has the tag as a first `function` child.
        let Some(func) = node
            .children_by_field_name("function", &mut self.cursor)
            .last()
        else {
            return;
        };
        if func.kind() != "identifier" {
            return self.record_slot_call(node, func);
        }
        let name = text(func, self.source);
        if let Some(receiver) = self.receivers.remove(&node.id()) {
            let qualifier = receiver.and_then(|r| self.qualifier(r));
            self.push_call(node, func, qualifier, true);
        } else if !is_builtin_type(name) {
            // Conversions such as `u32(x)` are not calls.
            self.push_call(node, func, None, false);
        }
    }

    /// `TABLE[key](x)` and `(c.run)(x)`.
    fn record_slot_call(&mut self, node: Node<'a>, func: Node<'a>) {
        let Some(slot) = self.slot(func) else {
            return;
        };
        let (Slot::Field(name) | Slot::Element(name) | Slot::Position(name, _)) = &slot;
        let (byte, name) = (node.start_byte(), name.clone());
        let mut call = RawCall::new(func, byte, name.clone(), None, name, false);
        call.slot = Some(Box::new(slot));
        self.out.calls.push(call);
    }

    /// The field or table that the expression `node` reads: `c.run`, `TABLE[key]`.
    fn slot(&self, mut node: Node<'a>) -> Option<Slot> {
        while node.kind() == "parenthesized_expression" {
            node = parts(node).next()?;
        }
        let is_field = node.kind() == "member_expression";
        if !is_field && node.kind() != "index_expression" {
            return None;
        }
        let of = parts(node).next()?;
        if !is_field {
            return Some(Slot::Element(self.place_name(of)?.to_string()));
        }
        // `pkg.f` is no field.
        let name = self.place_name(node).filter(|_| !self.is_import(of))?;
        Some(Slot::Field(name.to_string()))
    }

    fn is_import(&self, node: Node<'a>) -> bool {
        let name = text(node, self.source);
        let mut packages = (self.out.imports.iter()).filter(|imp| imp.kind == ImportKind::Module);
        packages.any(|imp| imp.local_name == name) && !self.is_local(node)
    }

    fn is_local(&self, name: Node<'a>) -> bool {
        let scope = self.locals.get(text(name, self.source));
        scope.is_some_and(|scope| scope.contains(&name.start_byte()))
    }

    fn declare_local(&mut self, name: Node<'a>, scope: Range<usize>) {
        let last = self.locals.entry(text(name, self.source)).or_default();
        if last.end <= scope.start {
            last.start = scope.start;
        }
        last.end = last.end.max(scope.end);
    }

    /// `c` for `a.b.c`, and the name of a plain variable.
    fn place_name(&self, node: Node<'a>) -> Option<&'a str> {
        let name = match node.kind() {
            "member_expression" => parts(node).nth(1)?,
            _ => node,
        };
        (name.kind() == "identifier").then(|| text(name, self.source))
    }

    fn enter_block(&mut self, node: Node<'a>) {
        self.block_ends.retain(|&end| end > node.start_byte());
        self.block_ends.push(node.end_byte());
    }

    fn record_fields(&mut self, node: Node<'a>, name: Node<'a>) {
        let fields = parts(node).filter(|f| f.kind() == "field").flat_map(parts);
        let fields = fields.filter(|n| n.kind() == "identifier");
        let fields = fields.map(|n| text(n, self.source).to_string()).collect();
        let name = text(name, self.source).to_string();
        self.out.type_fields.insert(name, fields);
    }

    /// `c.run = f`, `TABLE[key] = f`, `run := c.run`, and the literals that are given a name.
    fn record_stored(&mut self, node: Node<'a>) {
        let (mut targets, mut values, mut declared) = (Vec::new(), Vec::new(), None);
        let (mut assigned, mut is_new) = (false, node.kind() == "var_declaration");
        for part in node.children(&mut node.walk()).filter(|n| !n.is_extra()) {
            match part.kind() {
                "=" | ":" | "::" => assigned = true,
                ":=" => (assigned, is_new) = (true, true),
                "type" => declared = Some(part),
                "attributes" | "tag" | "," => {}
                _ if assigned => values.push(part),
                _ => targets.push(part),
            }
        }
        let start = node.end_byte();
        let block = self.block_ends.iter().rfind(|&&end| end >= start);
        let scope = self.fn_ranges.last().map(|(_, end)| end);
        let end = if is_new { block } else { scope };
        let end = end.map_or(self.source.len(), |&end| end);
        if is_new && scope.is_some() {
            targets
                .iter()
                .for_each(|&name| self.declare_local(name, start..end));
        }
        // One value for more names is `run, ok := TABLE[key]`.
        if values.len() != 1 && values.len() != targets.len() {
            return;
        }
        for (target, value) in targets.into_iter().zip(values) {
            if matches!(value.kind(), "struct" | "map") {
                let name = self.place_name(target).unwrap_or_default();
                self.literals.insert(value.id(), (name, declared));
            } else if let Some(slot) = self.slot(target) {
                self.store(slot, value);
            } else if let Some(slot) = self.slot(value) {
                // `f :: pkg.f` is an alias, not a variable.
                if !node.kind().starts_with("const") {
                    let is_assigned = !is_new && !self.is_local(target);
                    self.hold(target, slot, start..end, is_assigned);
                }
            }
        }
    }

    /// `for run in TABLE`: every name of the loop may be the element.
    fn record_loop(&mut self, node: Node<'a>) {
        let mut parts: Vec<_> = parts(node).filter(|part| part.kind() != "block").collect();
        let table = parts.pop().and_then(|table| self.place_name(table));
        for part in parts {
            let name = part.child_by_field_name("argument").unwrap_or(part);
            self.declare_local(name, node.byte_range());
            if let Some(table) = table {
                let table = Slot::Element(table.to_string());
                self.hold(name, table, node.byte_range(), false);
            }
        }
    }

    fn hold(&mut self, name: Node<'a>, slot: Slot, range: Range<usize>, is_assigned: bool) {
        let name = text(name, self.source).to_string();
        self.out.held.push(RawHeld {
            name,
            slot,
            range,
            is_assigned,
        });
    }

    /// The procedures in `Command{"exit", exit}`, `{run = exit}`, `[]Command{{"exit", exit}}` and
    /// `map[string]Handler{"exit" = exit}`.
    fn record_literal(&mut self, node: Node<'a>) {
        let (table, declared) = self.literals.remove(&node.id()).unwrap_or_default();
        let (mut ty, mut element) = (None, None);
        let mut items: Vec<Vec<Node>> = Vec::new();
        for part in parts(node) {
            match part.kind() {
                "type" => element = Some(part),
                "struct_field" => items.push(parts(part).collect()),
                // The elements of a `map` are its children, key and value in turn.
                _ if node.kind() == "map" => match items.last_mut() {
                    Some(item) if item.len() == 1 => item.push(part),
                    _ => items.push(vec![part]),
                },
                // `Box(int){...}` has the type argument as a second one.
                "identifier" => ty = ty.or(Some(part)),
                _ => {}
            }
        }
        // Without a type of its own, the literal has the one it was declared with.
        if let (None, None, Some(declared)) = (ty, element, declared) {
            match declared.named_child(0) {
                Some(list) if matches!(list.kind(), "array_type" | "map_type") => {
                    element = named_children(list).pop();
                }
                _ => ty = Some(declared),
            }
        }
        for (at, item) in items.into_iter().enumerate() {
            let (key, value) = match item[..] {
                [value] => (None, value),
                [key, value] => (Some(key), value),
                _ => continue,
            };
            let field = key.filter(|key| element.is_none() && key.kind() == "identifier");
            if matches!(value.kind(), "struct" | "map") {
                let name = field.map_or(table, |field| text(field, self.source));
                self.literals.insert(value.id(), (name, element));
            } else if let Some(field) = field {
                self.store(Slot::Field(text(field, self.source).to_string()), value);
            } else if let (None, None, Some(ty)) = (key, element, ty) {
                let ty = last_name(ty, self.source).to_string();
                self.store(Slot::Position(ty, at), value);
            } else if !table.is_empty() {
                self.store(Slot::Element(table.to_string()), value);
            }
        }
    }

    /// Records that `slot` holds `value` if that names something, `exit` or `pkg.exit`. The
    /// resolver finds out whether it is a procedure.
    fn store(&mut self, slot: Slot, value: Node<'a>) {
        let (name, qualifier) = match value.kind() {
            "identifier" if !self.is_local(value) => (value, None),
            "member_expression" => {
                let mut parts = parts(value);
                let (Some(package), Some(name)) = (parts.next(), parts.next()) else {
                    return;
                };
                (name, self.qualifier(package))
            }
            _ => return,
        };
        let function = self.call(value, name, qualifier, name.id() != value.id());
        self.out.stored.push((slot, function));
    }

    /// `pkg.f(x)` is `member_expression(pkg, call_expression(f))` and `obj->f(x)` is
    /// `selector_call_expression(obj, call_expression(f))`. A node's parent is found by walking
    /// down from the root, so the receiver is handed to the call from here instead. The left
    /// side of `->` is always a value, never a package, so it gets no qualifier.
    fn note_receiver(&mut self, node: Node<'a>) {
        let last = (node.named_child_count() as u32).checked_sub(1);
        let call = last.and_then(|i| node.named_child(i));
        let receiver = last.and_then(|i| node.named_child(i.checked_sub(1)?));
        if let (Some(mut call), Some(receiver)) = (call, receiver) {
            // In `pkg.f(a)(b)` the member is the innermost call, `f(a)`.
            let callee = |call: Node<'a>| call.child_by_field_name("function");
            while let Some(inner) = callee(call).filter(|f| f.kind() == "call_expression") {
                call = inner;
            }
            if call.kind() == "call_expression" {
                let is_value = node.kind() == "selector_call_expression";
                self.receivers
                    .insert(call.id(), (!is_value).then_some(receiver));
            }
        }
    }

    /// `m.other` inside a proc group.
    fn record_member_call(&mut self, member: Node<'a>) {
        let (Some(recv), Some(name)) = (
            member.named_child(0),
            member.named_child(1).filter(|n| n.kind() == "identifier"),
        ) else {
            return;
        };
        let qualifier = self.qualifier(recv);
        self.push_call(member, name, qualifier, true);
    }

    /// `a.b.c` from a left-nested chain of `member_expression`s; `None` for anything else.
    fn qualifier(&self, mut node: Node<'_>) -> Option<String> {
        let mut segs: Vec<&str> = Vec::new();
        for _ in 0..32 {
            match node.kind() {
                "identifier" => {
                    segs.push(text(node, self.source));
                    segs.reverse();
                    return Some(segs.join("."));
                }
                "member_expression" if node.named_child_count() == 2 => {
                    let field = node.named_child(1).filter(|f| f.kind() == "identifier")?;
                    segs.push(text(field, self.source));
                    node = node.named_child(0)?;
                }
                _ => return None,
            }
        }
        None
    }

    fn push_call(
        &mut self,
        call: Node<'a>,
        name_node: Node<'a>,
        qualifier: Option<String>,
        is_method_call: bool,
    ) {
        let call = self.call(call, name_node, qualifier, is_method_call);
        self.out.calls.push(call);
    }

    /// `name_node` is the callee's name: it gives both `callee_name` and the call position.
    fn call(
        &self,
        call: Node<'a>,
        name_node: Node<'a>,
        qualifier: Option<String>,
        is_method_call: bool,
    ) -> RawCall {
        let callee_name = text(name_node, self.source);
        let raw_target = match (&qualifier, is_method_call) {
            (Some(q), _) => format!("{q}.{callee_name}"),
            (None, true) => format!(".{callee_name}"),
            (None, false) => callee_name.to_string(),
        };
        RawCall::new(
            name_node,
            call.start_byte(),
            callee_name.to_string(),
            qualifier,
            raw_target,
            is_method_call,
        )
    }
}

/// The named children of `node` without comments.
fn parts(node: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    named_children(node).into_iter().filter(|n| !n.is_extra())
}

/// The last word of a type or a path: `Command` for `pkg.Command`.
fn last_name<'s>(node: Node<'_>, source: &'s str) -> &'s str {
    let text = text(node, source);
    text.rsplit('.').next().unwrap_or(text).trim()
}

/// `(name, value)` of a declaration with exactly one identifier and one value, not counting its
/// attributes and tags (`f := #force_inline proc() {}`).
fn name_and_value(node: Node<'_>) -> Option<(Node<'_>, Node<'_>)> {
    let mut cursor = node.walk();
    let parts = node.named_children(&mut cursor);
    let mut parts = parts.filter(|c| !matches!(c.kind(), "attributes" | "tag"));
    let (name, value) = (parts.next()?, parts.next()?);
    (parts.next().is_none() && name.kind() == "identifier").then_some((name, value))
}

fn child_where<'t>(node: Node<'t>, kind: impl Fn(&str) -> bool) -> Option<Node<'t>> {
    node.named_children(&mut node.walk())
        .find(|c| kind(c.kind()))
}

/// Built-in types, whose `T(x)` calls are conversions: `u32`, `f64le`, `cstring`, `rawptr`...
fn is_builtin_type(name: &str) -> bool {
    let name = name
        .strip_suffix("le")
        .or(name.strip_suffix("be"))
        .unwrap_or(name);
    #[rustfmt::skip]
    let is_builtin = matches!(name,
        "bool" | "b8" | "b16" | "b32" | "b64" | "byte" | "i8" | "i16" | "i32" | "i64" | "i128"
        | "u8" | "u16" | "u32" | "u64" | "u128" | "f16" | "f32" | "f64" | "int" | "uint"
        | "uintptr" | "rune" | "string" | "cstring" | "string16" | "cstring16" | "rawptr"
        | "typeid" | "any" | "complex32" | "complex64" | "complex128" | "quaternion64"
        | "quaternion128" | "quaternion256");
    is_builtin
}
