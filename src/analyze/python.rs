use crate::analyze::{
    inner_children, name_of, named_children, qualify, text, ExtractedFile, ImportKind,
    LanguageExtractor, RawCall, RawDef, RawHeld, RawImport, Slot,
};
use crate::schema::{Language, SymbolKind};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use tree_sitter::{Node, Tree, TreeCursor};

/// `x.get()` is hardly ever a call of what some other object keeps in a field of that name.
#[rustfmt::skip]
const COMMON_METHODS: &[&str] = &[
    "add", "append", "close", "debug", "decode", "encode", "error", "get", "info", "insert",
    "items", "open", "pop", "read", "seek", "setdefault", "tell", "update", "warning", "write",
];

/// Receiver/target text is cut to this length in a call, so long method chains stay linear.
const MAX_TARGET_LEN: usize = 256;

pub struct PythonExtractor;

impl LanguageExtractor for PythonExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_python::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        let mut ctx = ExtractCtx {
            path,
            source,
            names: vec![HashMap::default()],
            ..Default::default()
        };
        ctx.walk(tree.root_node());
        let properties = &ctx.properties;
        let is_property = |f: &RawCall| f.is_method_call && properties.contains(&*f.callee_name);
        ctx.stored.retain(|(_, function)| !is_property(function));
        ExtractedFile {
            defs: ctx.defs,
            imports: ctx.imports,
            calls: ctx.calls,
            class_bases: ctx.class_bases,
            stored: ctx.stored,
            held: ctx.held,
            type_fields: ctx.type_fields,
            ..ExtractedFile::new(path, Language::Python, source)
        }
    }
}

enum Walk<'a> {
    Enter(Node<'a>),
    /// Pops the scope pushed by a class or function definition.
    Leave {
        is_class: bool,
    },
    /// Pops the names of a function or comprehension.
    LeaveNames,
}

#[derive(Clone, Default, PartialEq)]
struct Held {
    /// What a variable was read from, each from some byte on.
    reads: Vec<(usize, Slot)>,
    /// It was a function or an import before.
    is_assigned: bool,
}

#[derive(Default)]
struct ExtractCtx<'a> {
    path: &'a str,
    source: &'a str,
    defs: Vec<RawDef>,
    imports: Vec<RawImport>,
    calls: Vec<RawCall>,
    class_bases: HashMap<String, Vec<String>>,
    scopes: Vec<String>,
    class_stack: Vec<String>,
    fn_ranges: Vec<(usize, usize)>,
    stored: Vec<(Slot, RawCall)>,
    held: Vec<RawHeld>,
    type_fields: HashMap<String, Vec<String>>,
    /// The variables, functions and imports (`None`) so far in the file and the functions visited.
    names: Vec<HashMap<&'a str, Option<Held>>>,
    /// The table and the key (or `""`) that each literal not visited yet is for, by node id.
    literals: HashMap<usize, (String, &'a str)>,
    /// The methods that are read like fields: `self.name` does not mean the function.
    properties: HashSet<&'a str>,
}

impl<'a> ExtractCtx<'a> {
    fn walk(&mut self, root: Node<'a>) {
        let mut stack = vec![Walk::Enter(root)];
        let mut cursor = root.walk();
        while let Some(event) = stack.pop() {
            match event {
                Walk::Leave { is_class } => {
                    self.scopes.pop();
                    if is_class {
                        self.class_stack.pop();
                    } else {
                        self.fn_ranges.pop();
                    }
                }
                Walk::LeaveNames => drop(self.names.pop()),
                Walk::Enter(node) => self.visit(node, &mut stack, &mut cursor),
            }
        }
    }

    fn visit(&mut self, node: Node<'a>, stack: &mut Vec<Walk<'a>>, cursor: &mut TreeCursor<'a>) {
        match node.kind() {
            "class_definition" => {
                if let Some(name) = name_of(node, self.source) {
                    let bases = superclasses(node, self.source);
                    if !bases.is_empty() {
                        self.class_bases
                            .entry(name.to_string())
                            .or_default()
                            .extend(bases);
                    }
                    self.scopes.push(name.to_string());
                    self.class_stack.push(name.to_string());
                    stack.push(Walk::Leave { is_class: true });
                }
            }
            // From here on, the name means the function or variable of the file.
            "global_statement" | "nonlocal_statement" => {
                for name in parts(node) {
                    let name = text(name, self.source);
                    let known = match node.kind() {
                        "global_statement" => self.names[0].get(name),
                        _ => self.name(name),
                    };
                    let known = known.cloned().flatten();
                    self.scope().insert(name, known);
                }
            }
            "decorated_definition" => {
                let name = child(node, "definition").and_then(|f| name_of(f, self.source));
                let mut decorators = parts(node).filter(|n| n.kind() == "decorator");
                let is_property = decorators.any(|n| {
                    let name = n.named_child(0).map(|n| child(n, "function").unwrap_or(n));
                    let name = name.map_or("", |name| text(name, self.source));
                    name.ends_with("property") || name.ends_with(".setter")
                });
                self.properties.extend(name.filter(|_| is_property));
            }
            "function_definition" => {
                if let Some(name) = self.record_function(node) {
                    if !self.is_in_class_directly() {
                        self.scope().insert(name, None);
                    }
                    self.record_parameters(node, name);
                    self.scopes.push(name.to_string());
                    self.fn_ranges.push((node.start_byte(), node.end_byte()));
                    stack.extend([Walk::Leave { is_class: false }, Walk::LeaveNames]);
                }
            }
            "import_statement" | "import_from_statement" => return self.record_import(node),
            "call" => self.record_call(node),
            "assignment" | "named_expression" => self.record_assignment(node),
            "for_statement" => self.record_loop(node),
            kind if kind.ends_with("_comprehension") || kind == "generator_expression" => {
                self.names.push(HashMap::default());
                stack.push(Walk::LeaveNames);
                let clauses = parts(node).filter(|clause| clause.kind() == "for_in_clause");
                clauses.for_each(|clause| self.record_loop(clause));
            }
            "dictionary" | "list" | "tuple" | "set" | "expression_list" => self.record_items(node),
            _ => {}
        }
        let start = stack.len();
        stack.extend(inner_children(node, cursor).map(Walk::Enter));
        stack[start..].reverse();
    }

    fn record_function(&mut self, node: Node<'_>) -> Option<&'a str> {
        let name = name_of(node, self.source)?;
        let container = self.class_stack.last();
        let in_class_directly = self.is_in_class_directly();
        let qualified_name = qualify(&self.scopes, ".", name);

        self.defs.push(RawDef {
            name: name.to_string(),
            qualified_name,
            container: container.cloned(),
            lexical_parent_range: self.fn_ranges.last().copied(),
            kind: if in_class_directly {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            },
            is_exported: self.scopes.is_empty() && !name.starts_with('_'),
            is_main: self.scopes.is_empty() && name == "main",
            ..RawDef::of_function(self.source, node, node)
        });
        Some(name)
    }

    fn is_in_class_directly(&self) -> bool {
        !self.class_stack.is_empty() && self.scopes.last() == self.class_stack.last()
    }

    /// Handles both `import a.b as c` and `from .m import x as y, *`.
    fn record_import(&mut self, node: Node<'_>) {
        let source = self.source;
        let is_from = node.kind() == "import_from_statement";
        let module = node.child_by_field_name("module_name");
        let raw_module = module.map_or("", |m| text(m, source));
        let relative_dots = raw_module.chars().take_while(|&c| c == '.').count();
        let module_hint = &raw_module[relative_dots..];

        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if Some(child) == module {
                continue;
            }
            let (local_name, imported_name, source_hint, kind) = match (child.kind(), is_from) {
                ("dotted_name", true) => {
                    let name = text(child, source);
                    (name, Some(name), module_hint, ImportKind::Symbol)
                }
                ("dotted_name", false) => {
                    let path = text(child, source);
                    let local = path.split('.').next().unwrap_or(path);
                    (local, None, path, ImportKind::Module)
                }
                ("aliased_import", _) => {
                    let (Some(orig), Some(alias)) = (
                        child.child_by_field_name("name"),
                        child.child_by_field_name("alias"),
                    ) else {
                        continue;
                    };
                    let (orig, alias) = (text(orig, source), text(alias, source));
                    if is_from {
                        (alias, Some(orig), module_hint, ImportKind::Symbol)
                    } else {
                        (alias, None, orig, ImportKind::Module)
                    }
                }
                ("wildcard_import", _) => ("*", None, module_hint, ImportKind::Glob),
                _ => continue,
            };
            if local_name.is_empty() {
                continue;
            }
            self.scope().insert(local_name, None);
            self.imports.push(RawImport {
                local_name: local_name.to_string(),
                imported_name: imported_name.map(str::to_string),
                source_hint: source_hint.to_string(),
                kind,
                relative_dots,
                is_aliased: child.kind() == "aliased_import",
                ..Default::default()
            });
        }
    }

    fn record_call(&mut self, node: Node<'a>) {
        let Some(function) = node.child_by_field_name("function") else {
            return;
        };
        let (byte, name) = (node.start_byte(), text(function, self.source));
        let variable = (function.kind() == "identifier").then(|| self.variable(name));
        let held = variable.flatten().cloned().unwrap_or_default();
        for (_, slot) in held.reads.into_iter().filter(|(from, _)| *from <= byte) {
            self.held.push(RawHeld {
                name: name.to_string(),
                slot,
                range: byte..byte + 1,
                is_assigned: held.is_assigned,
            });
        }
        let call = self.call(node, function).or_else(|| {
            // `TABLE[key](x)` and `(c.run)(x)`: they name no function.
            let (slot, none) = (self.slot(function)?, String::new);
            let mut call = RawCall::new(function, byte, none(), None, none(), false);
            call.slot = Some(Box::new(slot));
            Some(call)
        });
        self.calls.extend(call);
        self.record_arguments(node, function);
    }

    /// The call of `function`, a name or an attribute, by `node`.
    fn call(&self, node: Node<'_>, function: Node<'_>) -> Option<RawCall> {
        let source = self.source;
        let raw_target = text(function, source);
        let (qualifier, name_node, is_method_call) = match function.kind() {
            "identifier" if raw_target != "super" => (None, function, false),
            "attribute" => {
                let attribute = function.child_by_field_name("attribute")?;
                let qualifier = function.child_by_field_name("object").map(|obj| {
                    if is_super_call(obj, source) {
                        "super"
                    } else {
                        text(obj, source)
                    }
                });
                // Truncate rather than drop: the resolver matches the qualifier's root against imports.
                let qualifier = qualifier.map(|q| &q[..q.floor_char_boundary(MAX_TARGET_LEN)]);
                (qualifier, attribute, true)
            }
            _ => return None,
        };
        let callee_name = text(name_node, source);
        if callee_name.is_empty() {
            return None;
        }

        // Over-long targets get the callee-name label (see `format_external_label`).
        let raw_target = if raw_target.len() > MAX_TARGET_LEN {
            callee_name
        } else {
            raw_target
        };
        Some(RawCall::new(
            name_node,
            node.start_byte(),
            callee_name.to_string(),
            qualifier.map(str::to_string),
            raw_target.to_string(),
            is_method_call,
        ))
    }

    /// The field or table that the expression `node` reads: `c.run`, `TABLE[key]`, or either of
    /// them in `TABLE.get(key) or default`. Not `module.run` and `Box[int]`.
    fn slot(&self, mut node: Node<'a>) -> Option<Slot> {
        while matches!(node.kind(), "parenthesized_expression" | "boolean_operator") {
            node = parts(node).next()?;
        }
        let of = |name| Some(text(child(node, name)?, self.source));
        let slot = match node.kind() {
            "attribute" if self.name(of("object")?.split('.').next()?) == Some(&None) => {
                return None
            }
            "attribute" => Slot::Field,
            "subscript" if is_type(of("value")?) => return None,
            "subscript" | "call" => Slot::Element,
            _ => return None,
        };
        Some(slot(self.place_name(node, true)?.to_string()))
    }

    /// `c` for `c`, `a.b.c`, `c[i]`, `x["c"]`, and what gives the elements of `c`: `c.get(key)`,
    /// `c.items()`, `list(c)`. Nothing is read from a variable that is not known to hold anything.
    fn place_name(&self, mut node: Node<'a>, is_read: bool) -> Option<&'a str> {
        loop {
            let (of, key) = match node.kind() {
                "identifier" => {
                    let name = text(node, self.source);
                    let is_empty = is_read
                        && self
                            .variable(name)
                            .is_some_and(|held| held.reads.is_empty());
                    return (!is_empty).then_some(name);
                }
                "attribute" => return Some(text(child(node, "attribute")?, self.source)),
                "subscript" => (child(node, "value")?, child(node, "subscript")),
                "call" => {
                    let function = child(node, "function")?;
                    let argument = || parts(child(node, "arguments")?).next();
                    let name = child(function, "attribute").unwrap_or(function);
                    match (text(name, self.source), child(function, "object")) {
                        ("get" | "items" | "values", Some(of)) => (of, argument()),
                        ("enumerate" | "list" | "reversed" | "sorted", None) => (argument()?, None),
                        _ => return None,
                    }
                }
                _ => return None,
            };
            if let Some(key) = key.and_then(|key| self.constant(key)) {
                return Some(key);
            }
            node = of;
        }
    }

    /// The text of a string without a prefix, so without interpolations.
    fn constant(&self, node: Node<'a>) -> Option<&'a str> {
        let quoted = (node.kind() == "string").then(|| text(node, self.source))?;
        Some(quoted.strip_prefix(['"', '\''])?.trim_matches(['"', '\'']))
    }

    fn scope(&mut self) -> &mut HashMap<&'a str, Option<Held>> {
        self.names.last_mut().expect("the names of the file")
    }

    fn name(&self, name: &str) -> Option<&Option<Held>> {
        self.names.iter().rev().find_map(|names| names.get(name))
    }

    fn variable(&self, name: &str) -> Option<&Held> {
        self.name(name)?.as_ref()
    }

    /// Notes that the variable `name` holds what is in `slot` from the byte `from` on, or anything:
    /// that is only of interest inside functions, where it hides other names.
    fn note(&mut self, name: &'a str, from: usize, slot: Option<Slot>) {
        if slot.is_some() || self.names.len() > 1 {
            // In the file it may be a class or something from `import *`.
            let is_local = self.names.len() > 1;
            let held = self.scope().entry(name);
            let held = held.or_insert(is_local.then(Held::default));
            if let Some(slot) = slot {
                let is_assigned = held.is_none();
                let held = held.get_or_insert_default();
                held.is_assigned |= is_assigned;
                held.reads.push((from, slot));
                // More would take longer to look up than they are worth.
                held.reads.drain(..held.reads.len().saturating_sub(8));
            }
        }
    }

    /// Notes the parameters of `function` as its variables, and those of `__init__` as the fields
    /// of its class.
    fn record_parameters(&mut self, function: Node<'a>, name: &str) {
        let parameters = child(function, "parameters").into_iter().flat_map(parts);
        let names = Vec::from_iter(parameters.filter_map(|mut name| {
            while name.kind() != "identifier" {
                name = child(name, "name").or_else(|| name.named_child(0))?;
            }
            Some(text(name, self.source))
        }));
        if name == "__init__" {
            *self.fields() = names.iter().skip(1).map(|name| field_name(name)).collect();
        }
        let variables = names.into_iter().map(|name| (name, Some(Held::default())));
        self.names.push(variables.collect());
    }

    /// The fields so far of the class whose body is being visited, a dataclass or named tuple. One
    /// inside a function does not replace the file's class of that name.
    fn fields(&mut self) -> &mut Vec<String> {
        let is_known = self.is_in_class_directly() && self.fn_ranges.is_empty();
        let class = self.class_stack.last().filter(|_| is_known).cloned();
        let fields = self.type_fields.entry(class.unwrap_or_default());
        fields.or_default()
    }

    /// `c.run = f`, `TABLE[key] = f`, `run, help = TABLE[key]`, `run := c.run`, and the literals
    /// that are given a name.
    fn record_assignment(&mut self, node: Node<'a>) {
        let Some(target) = child(node, "left").or_else(|| child(node, "name")) else {
            return;
        };
        let in_class = self.is_in_class_directly();
        let ty = child(node, "type").filter(|_| in_class);
        if ty.is_some_and(|ty| !text(ty, self.source).contains("ClassVar")) {
            let field = field_name(text(target, self.source));
            self.fields().push(field);
        }
        let Some(value) = child(node, "right").or_else(|| child(node, "value")) else {
            return;
        };
        let targets = targets(target);
        let values = match value.kind() {
            "expression_list" | "tuple" | "list" if targets.len() > 1 => parts(value).collect(),
            _ => vec![value; targets.len()],
        };
        // Not `first, *others = f, g, h`.
        let is_even = values.len() == targets.len();
        for (target, value) in targets.into_iter().zip(values).filter(|_| is_even) {
            let name = self.place_name(target, false).unwrap_or_default();
            if target.kind() == "subscript" {
                // `TABLE["exit"] = f` can be read as `TABLE[name]` too.
                let table = child(target, "value").and_then(|t| self.place_name(t, false));
                self.store(Slot::Element, table.unwrap_or_default(), name, value);
            } else if target.kind() == "attribute" || in_class {
                self.store(|name| Slot::Field(field_name(&name)), name, "", value);
            } else {
                let mut slot = self.slot(value);
                if is_literal(value) {
                    self.store(Slot::Element, name, "", value);
                    slot = Some(Slot::Element(name.to_string()));
                }
                self.note(name, node.end_byte(), slot);
            }
        }
    }

    /// `for run in TABLE`, `for name, run in TABLE.items()`, `for run in (f, g)` and the `for` of
    /// a comprehension: every name of the loop may be the element.
    fn record_loop(&mut self, node: Node<'a>) {
        let (Some(left), Some(right)) = (child(node, "left"), child(node, "right")) else {
            return;
        };
        let mut table = self.place_name(right, true).map(str::to_string);
        if is_literal(right) {
            // No other place has this name.
            let name = format!("{}:{}", self.path, right.start_byte());
            self.store(Slot::Element, &name, "", right);
            table = Some(name);
        }
        let from = child(node, "body").map_or(0, |body| body.start_byte());
        for name in targets(left) {
            let slot = table.clone().map(Slot::Element);
            let name = text(name, self.source);
            self.scope().remove(name);
            self.note(name, from, slot);
        }
    }

    /// The functions in `{"exit": exit}`, `[exit]` and `(("exit", exit),)`.
    fn record_items(&mut self, node: Node<'a>) {
        let (table, outer_key) = self.literals.remove(&node.id()).unwrap_or_default();
        if table.is_empty() && outer_key.is_empty() && node.kind() != "dictionary" {
            return;
        }
        for item in node.named_children(&mut node.walk()) {
            let pair = Some(item).filter(|item| item.kind() == "pair");
            let value = pair.and_then(|pair| child(pair, "value")).unwrap_or(item);
            let key = pair.and_then(|pair| self.constant(child(pair, "key")?));
            let key = key.unwrap_or(outer_key);
            self.store(Slot::Element, &table, key, value);
        }
    }

    /// The functions in `Command("exit", exit)`, `Command(run=exit)`, `TABLE.append(exit)` and
    /// `parser.set_defaults(func=exit)`.
    fn record_arguments(&mut self, node: Node<'a>, function: Node<'a>) {
        let mut path = text(function, self.source).rsplit('.');
        let name = path.next().unwrap_or_default();
        let is_class = name.trim_start_matches('_').starts_with(char::is_uppercase);
        let is_known = is_class || matches!(name, "append" | "set_defaults");
        let arguments = child(node, "arguments").filter(|_| is_known);
        for (at, argument) in arguments.into_iter().flat_map(parts).enumerate() {
            if name == "append" {
                let table = child(function, "object").and_then(|t| self.place_name(t, false));
                self.store(Slot::Element, table.unwrap_or_default(), "", argument);
            } else if let Some(value) = child(argument, "value") {
                let field = name_of(argument, self.source).unwrap_or_default();
                self.store(|name| Slot::Field(field_name(&name)), field, "", value);
            } else {
                self.store(|class| Slot::Position(class, at), name, "", argument);
            }
        }
    }

    /// Records that a place holds `value`, if that is a name but not a variable: the resolver finds
    /// out whether it is a function's. An element is found by the name of its table, for
    /// `TABLE[name]`, and by its key (or `""`), for `command["run"]`.
    fn store(&mut self, slot: impl Fn(String) -> Slot, name: &str, key: &'a str, value: Node<'a>) {
        if is_literal(value) {
            self.literals.insert(value.id(), (name.to_string(), key));
            return;
        }
        let is_function = |_: &RawCall| self.variable(text(value, self.source)).is_none();
        let Some(call) = self.call(value, value).filter(is_function) else {
            return;
        };
        for name in [name, key].into_iter().filter(|name| !name.is_empty()) {
            self.stored.push((slot(name.to_string()), call.clone()));
        }
    }
}

/// Empty for the fields that calls are not looked up in.
fn field_name(name: &str) -> String {
    let is_skipped = name.starts_with("__") || COMMON_METHODS.contains(&name);
    if is_skipped { "" } else { name }.to_string()
}

/// `list` and `models.Box`, but not `BOXES`.
fn is_type(path: &str) -> bool {
    let name = path.rsplit('.').next().unwrap_or(path);
    let is_class = name.starts_with(char::is_uppercase) && name.contains(char::is_lowercase);
    is_class || matches!(name, "dict" | "list" | "set" | "tuple")
}

fn child<'t>(node: Node<'t>, field: &str) -> Option<Node<'t>> {
    node.child_by_field_name(field)
}

/// The named children of `node` without comments.
fn parts(node: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    named_children(node).into_iter().filter(|n| !n.is_extra())
}

fn is_literal(node: Node<'_>) -> bool {
    let kind = node.kind();
    kind == "expression_list" || matches!(kind, "dictionary" | "list" | "tuple" | "set")
}

/// The names and places in `a, (b.c, *d)`, on the left of an assignment or a loop.
fn targets(node: Node<'_>) -> Vec<Node<'_>> {
    let (mut targets, mut left) = (Vec::new(), vec![node]);
    while let Some(node) = left.pop() {
        match node.kind() {
            "pattern_list" | "tuple_pattern" | "list_pattern" | "list_splat_pattern" => {
                left.extend(parts(node))
            }
            _ => targets.push(node),
        }
    }
    targets.reverse();
    targets
}

fn is_super_call(node: Node<'_>, source: &str) -> bool {
    node.kind() == "call"
        && node
            .child_by_field_name("function")
            .is_some_and(|f| f.kind() == "identifier" && text(f, source) == "super")
}

/// Preserves full base expression (e.g. `httpx.Client` vs `Base`) so external bases do not collide with local classes.
fn superclasses(class_node: Node<'_>, source: &str) -> Vec<String> {
    let Some(args) = class_node.child_by_field_name("superclasses") else {
        return Vec::new();
    };
    let mut cursor = args.walk();
    args.named_children(&mut cursor)
        .filter_map(|child| match child.kind() {
            "identifier" | "attribute" => Some(child),
            "subscript" => child.child_by_field_name("value"),
            _ => None,
        })
        .map(|base| text(base, source))
        .filter(|base| !base.is_empty() && *base != "object")
        .map(str::to_string)
        .collect()
}
