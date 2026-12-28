use crate::analyze::{
    define_type, field_text, format_signature, inner_children, join_dot, name_of,
    named_child_of_kind, named_children, qualify, text, ExtractedFile, ImportKind,
    LanguageExtractor, RawCall, RawDef, RawImport, Slot,
};
use crate::schema::{Language, SymbolKind};
use rustc_hash::FxHashMap as HashMap;
use std::ops::Range;
use std::sync::Arc;
use tree_sitter::{Node, Tree, TreeCursor};

/// Receivers nested or chained deeper than this have an unknown type, so long fluent chains
/// stay cheap.
const MAX_PATH: usize = 24;

/// Stands for "an element of" among the members of a `Path`.
pub const ELEMENT: &str = "[]";

/// Stands for "if it is not null" among the members of a `Path`.
pub const NON_NULL: &str = "!";

/// Stands for "or null" among the members of a `Path`.
pub const NULLABLE: &str = "?";

/// Key in `defined_types` of the interfaces among the types.
pub const INTERFACES: &str = "__interfaces__";
/// The same for the types whose `T?` is a `Nullable<T>`.
pub const VALUE_TYPES: &str = "__value_types__";

/// What only C# definitions carry.
#[derive(Debug, Clone)]
pub struct CsharpDef {
    /// The types of the parameters as written.
    pub params: Vec<String>,
    /// The names of those of a constructor.
    pub names: Vec<String>,
    /// The least and the most arguments that they take.
    pub args: (usize, usize),
    /// Whether the first parameter is the `this` of an extension method.
    pub extends: bool,
    pub type_params: usize,
    pub has_body: bool,
    /// `void IRepo.Save()`, which only calls through the interface reach.
    pub is_explicit: bool,
}

/// What only C# calls carry.
#[derive(Debug, Clone, Default)]
pub struct CsharpCall {
    /// Full name of the enclosing type (``Ns.Outer.Inner`1`` for `Inner<T>`), or the namespace
    /// outside of types.
    pub scope: Arc<str>,
    /// `None` for a plain `F()`.
    pub receiver: Option<Path>,
    pub args: Vec<Path>,
    /// Whether some argument is `name: value`.
    pub has_names: bool,
    /// How many type arguments are written out; none may mean that they are inferred.
    pub type_args: usize,
    /// For a method that is only named: the `x` of `x.Run = Exit`, or what `new` makes.
    pub group: Option<Path>,
    /// Where the function is kept, for `x.Run.Invoke()` and a variable that was read from there.
    pub place: Option<Place>,
}

/// A field, or a table by the name of the field that it is in, and the object that has the field.
/// That is `Root::Name` without members for a plain `Run`.
pub type Place = (Slot, Path);

/// An expression as far as its type can be read off: where it starts and the members followed
/// from there, type arguments included (`Get<Order>`).
#[derive(Debug, Clone)]
pub struct Path {
    pub root: Root,
    pub members: Vec<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Root {
    /// The first member is a name that is not a local: a field, property, type or namespace.
    Name,
    This,
    Base,
    /// An expression of this type, as written.
    Type(String),
    Unknown,
}

impl Path {
    fn new(root: Root) -> Self {
        let members = Vec::new();
        Self { root, members }
    }

    fn typed(ty: impl Into<String>) -> Self {
        Self::new(Root::Type(ty.into()))
    }

    fn then(mut self, member: &str) -> Self {
        if self.members.len() >= MAX_PATH {
            return Self::new(Root::Unknown);
        }
        if self.root != Root::Unknown {
            self.members.push(member.to_string());
        }
        self
    }
}

pub struct CsharpExtractor;

impl LanguageExtractor for CsharpExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_c_sharp::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        let root = tree.root_node();
        let mut ctx = ExtractCtx {
            source,
            out: ExtractedFile::new(path, Language::CSharp, source),
            cursor: root.walk(),
            stack: vec![Walk::Enter(root)],
            scope: "".into(),
            names: Vec::new(),
            fn_ranges: Vec::new(),
            vars: vec![HashMap::default()],
            conditions: Vec::new(),
            lambda_elements: HashMap::default(),
            element: None,
            extended: HashMap::default(),
            held: HashMap::default(),
            literals: HashMap::default(),
        };
        while let Some(event) = ctx.stack.pop() {
            match event {
                Walk::Enter(node) => ctx.handle_node(node),
                Walk::Leave {
                    scope,
                    names,
                    fn_ranges,
                    vars,
                } => {
                    ctx.scope = scope;
                    ctx.names.truncate(names);
                    ctx.fn_ranges.truncate(fn_ranges);
                    ctx.vars.truncate(vars);
                }
            }
        }
        ctx.out
    }
}

enum Walk<'a> {
    Enter(Node<'a>),
    /// Closes a frame opened by `open`: restores what was current then.
    Leave {
        scope: Arc<str>,
        names: usize,
        fn_ranges: usize,
        vars: usize,
    },
}

struct ExtractCtx<'a> {
    source: &'a str,
    out: ExtractedFile,
    cursor: TreeCursor<'a>,
    stack: Vec<Walk<'a>>,
    scope: Arc<str>,
    /// Names of the enclosing types and functions, for qualified names.
    names: Vec<String>,
    fn_ranges: Vec<(usize, usize)>,
    /// Parameters and locals of the enclosing functions, lambdas and primary constructors, and the
    /// fields of the enclosing types so far, with where a function in them is kept.
    vars: Vec<HashMap<&'a str, (Path, Option<Place>)>>,
    /// `a` of each enclosing `a?.b`, with the range of the `.b` that refers to it.
    conditions: Vec<(Range<usize>, Path, Node<'a>)>,
    /// By lambda: the receiver's elements, which the `x` of `xs.Select(x => ...)` stands for.
    lambda_elements: HashMap<usize, Path>,
    /// That of the lambda just entered, until its first parameter takes it.
    element: Option<Path>,
    /// By member of an `extension(Foo f) { ... }` block: `Foo`.
    extended: HashMap<usize, String>,
    /// The places that the variables not declared yet were read from, by name node.
    held: HashMap<usize, Place>,
    /// By `new(...)`, `{...}`, `[...]` or `Run = Exit` in one, not visited yet: the place it is
    /// for, and the type of the literal.
    literals: HashMap<usize, (Slot, Path)>,
}

impl<'a> ExtractCtx<'a> {
    fn push_children(&mut self, node: Node<'a>) {
        let base = self.stack.len();
        let children = inner_children(node, &mut self.cursor);
        self.stack.extend(children.map(Walk::Enter));
        self.stack[base..].reverse();
    }

    /// For what can hold the parameters of a lambda, `x` in `x => ...`.
    fn push_with_leaves(&mut self, node: Node<'a>) {
        let children = named_children(node).into_iter().rev();
        self.stack.extend(children.map(Walk::Enter));
    }

    /// Visits the children of `node` with variables of their own.
    fn open(&mut self, node: Node<'a>) {
        self.open_frame();
        self.push_children(node);
    }

    fn open_frame(&mut self) {
        self.stack.push(Walk::Leave {
            scope: self.scope.clone(),
            names: self.names.len(),
            fn_ranges: self.fn_ranges.len(),
            vars: self.vars.len(),
        });
        self.vars.push(HashMap::default());
    }

    fn handle_node(&mut self, node: Node<'a>) {
        match node.kind() {
            "attribute_list" | "global_attribute" => return,
            "using_directive" => return self.record_using(node),
            "namespace_declaration" | "file_scoped_namespace_declaration" => {
                self.open(node);
                let name = name_of(node, self.source).unwrap_or("");
                self.scope = join_dot(&self.scope, name).into();
                return;
            }
            "class_declaration"
            | "struct_declaration"
            | "record_declaration"
            | "interface_declaration"
            | "enum_declaration"
            | "union_declaration"
            | "delegate_declaration" => return self.handle_type(node),
            "global_statement" => self.out.is_script = true,
            "extension_declaration" => {
                let receiver = named_child_of_kind(node, "receiver_parameter");
                let ty = receiver.and_then(|receiver| type_in(receiver, "type"));
                let ty = ty.map_or(String::new(), |ty| self.global_name(ty));
                let body = named_child_of_kind(node, "extension_body");
                for member in body.map_or(Vec::new(), named_children) {
                    self.extended.insert(member.id(), ty.clone());
                }
            }
            "method_declaration"
            | "constructor_declaration"
            | "destructor_declaration"
            | "operator_declaration"
            | "conversion_operator_declaration"
            | "local_function_statement"
            | "property_declaration"
            | "indexer_declaration"
            | "event_declaration" => return self.handle_member(node),
            "field_declaration" | "event_field_declaration" => {
                if let Some(decl) = named_child_of_kind(node, "variable_declaration") {
                    for var in declarators(decl) {
                        self.member_type(name_of(var, self.source), decl, "type");
                    }
                }
            }
            "lambda_expression" | "anonymous_method_expression" => {
                self.element = self.lambda_elements.remove(&node.id());
                self.open_frame();
                return self.push_with_leaves(node);
            }
            "ERROR" => return self.push_with_leaves(node),
            "variable_declaration" => self.declare_locals(node),
            "parameter_list"
            | "parameter"
            | "receiver_parameter"
            | "declaration_expression"
            | "declaration_pattern"
            | "recursive_pattern"
            | "var_pattern"
            | "join_into_clause"
            | "catch_declaration" => self.declare_typed(node),
            "parenthesized_variable_designation" => {
                for name in named_children(node) {
                    self.declare(name, Path::new(Root::Unknown));
                }
            }
            "implicit_parameter" => {
                let path = self.element.take();
                self.declare(node, path.unwrap_or(Path::new(Root::Unknown)));
            }
            "foreach_statement" => {
                self.hold_elements(
                    node.child_by_field_name("left"),
                    node.child_by_field_name("right"),
                );
                self.declare_element(node);
            }
            "from_clause" | "join_clause" | "let_clause" => self.declare_element(node),
            "assignment_expression" | "with_initializer" => {
                if let [target, value] = parts(node)[..] {
                    self.record_assigned(node, target, value);
                }
            }
            "conditional_access_expression" => {
                if let (Some(condition), Some(rest)) = (node.named_child(0), node.named_child(1)) {
                    let path = self.path(condition, self.condition(node), 0).then(NON_NULL);
                    let ended = |(range, ..): &(Range<usize>, _, _)| range.end <= node.start_byte();
                    while self.conditions.last().is_some_and(ended) {
                        self.conditions.pop();
                    }
                    self.conditions.push((rest.byte_range(), path, condition));
                }
            }
            "with_expression" => {
                if let [object, changes @ ..] = &parts(node)[..] {
                    let place = (field(""), self.path(*object, self.condition(*object), 0));
                    let changes = changes.iter().map(|change| (change.id(), place.clone()));
                    self.literals.extend(changes);
                }
            }
            "invocation_expression" => self.record_invocation(node),
            "object_creation_expression" => {
                if let Some(ty) = node.child_by_field_name("type") {
                    self.record_new(node, ty, ty, node.child_by_field_name("arguments"));
                }
                self.record_literal(node);
            }
            "implicit_object_creation_expression"
            | "array_creation_expression"
            | "implicit_array_creation_expression" => self.record_literal(node),
            "initializer_expression" | "collection_expression" | "tuple_expression" => {
                self.record_elements(node)
            }
            "constructor_initializer" => {
                let target = node
                    .child(1)
                    .filter(|c| matches!(c.kind(), "base" | "this"));
                if let Some(at) = target {
                    let root = if at.kind() == "base" {
                        Root::Base
                    } else {
                        Root::This
                    };
                    let args = named_child_of_kind(node, "argument_list");
                    let call = self.call(node, at, Some(Path::new(root)), args, true);
                    self.out.calls.push(call);
                }
            }
            "primary_constructor_base_type" => {
                if let Some(ty) = node.child_by_field_name("type") {
                    self.record_new(node, ty, ty, named_child_of_kind(node, "argument_list"));
                }
            }
            _ => {}
        }
        self.push_children(node);
    }

    fn record_using(&mut self, node: Node<'a>) {
        let has = |keyword| node.children(&mut node.walk()).any(|c| c.kind() == keyword);
        let alias = name_of(node, self.source);
        let Some(target) = named_children(node).pop() else {
            return;
        };
        self.out.imports.push(RawImport {
            local_name: alias.unwrap_or_default().to_string(),
            source_hint: self.global_name(target),
            kind: match alias {
                Some(_) => ImportKind::Symbol,
                None if has("static") => ImportKind::Glob,
                None => ImportKind::Module,
            },
            is_reexport: has("global"),
            ..Default::default()
        });
    }

    /// The name of a type or namespace, `Grpc.Channel` for `global::Grpc.Channel` and
    /// `grpc.Channel` for `grpc::Channel`.
    fn global_name(&self, node: Node<'_>) -> String {
        let name = text(node, self.source);
        name.replace("global::", "").replace("::", ".")
    }

    fn handle_type(&mut self, node: Node<'a>) {
        let Some(name) = name_of(node, self.source) else {
            return self.push_children(node);
        };
        // `Result` and `Result<T>` are different types.
        let full = match self.type_params(node) {
            0 => join_dot(&self.scope, name),
            n => join_dot(&self.scope, &format!("{name}`{n}")),
        };
        define_type(&mut self.out.defined_types, "", &full);
        if node.kind() == "interface_declaration" {
            define_type(&mut self.out.defined_types, INTERFACES, &full);
        }
        let is_struct = node
            .children(&mut node.walk())
            .any(|c| c.kind() == "struct");
        if is_struct || node.kind() == "enum_declaration" {
            define_type(&mut self.out.defined_types, VALUE_TYPES, &full);
        }
        self.open(node);
        self.names.push(name.to_string());
        self.scope = full.into();
        if matches!(node.kind(), "enum_declaration" | "delegate_declaration") {
            return;
        }
        if let Some(params) = named_child_of_kind(node, "parameter_list") {
            let end = node.child_by_field_name("body");
            self.push_def(node, node.child_by_field_name("name"), name, end);
            for param in named_children(params) {
                // Only those of a record are members, the others at most keep a function.
                let name = name_of(param, self.source).map(|name| match node.kind() {
                    "record_declaration" => name.to_string(),
                    _ => format!("({name})"),
                });
                self.member_type(name.as_deref(), param, "type");
            }
        }
        let Some(list) = named_child_of_kind(node, "base_list") else {
            return;
        };
        let mut bases: Vec<String> = Vec::new();
        let mut last = None;
        for base in named_children(list) {
            if base.kind() == "argument_list" {
                // `class A(int x) : B(x)`
                if let Some(ty) = last {
                    self.record_new(list, ty, ty, Some(base));
                }
                continue;
            }
            last = Some(base);
            let ty = base.child_by_field_name("type").unwrap_or(base);
            bases.push(self.global_name(ty));
        }
        self.out.class_bases.insert(self.scope.to_string(), bases);
    }

    /// Methods, constructors, operators, properties with code, local functions...
    fn handle_member(&mut self, node: Node<'a>) {
        let name = name_of(node, self.source);
        let (name_node, name, type_field) = match node.kind() {
            "operator_declaration" => {
                let op = node.child_by_field_name("operator");
                let sign = op.map_or("", |op| text(op, self.source));
                (op, format!("operator {sign}"), "type")
            }
            "conversion_operator_declaration" => {
                let ty = field_text(node, "type", self.source).unwrap_or_default();
                let at = node.child_by_field_name("type");
                (at, format!("operator {ty}"), "type")
            }
            "indexer_declaration" => {
                self.member_type(Some(ELEMENT), node, "type");
                let mut children = node.children(&mut self.cursor);
                (
                    children.find(|c| c.kind() == "this"),
                    "this[]".into(),
                    "type",
                )
            }
            kind => {
                let name = name.unwrap_or_default();
                let name = match kind {
                    "destructor_declaration" => format!("~{name}"),
                    "constructor_declaration" if self.has_modifier(node, "static") => {
                        format!("static {name}")
                    }
                    _ => name.to_string(),
                };
                let type_field = match kind {
                    "method_declaration" => "returns",
                    _ => "type",
                };
                (node.child_by_field_name("name"), name, type_field)
            }
        };
        let is_local = node.kind() == "local_function_statement";
        if !is_local {
            self.member_type(Some(&name), node, type_field);
        }
        let accessors = node.child_by_field_name("accessors");
        let arrow = node.child_by_field_name("value");
        let arrow = arrow.filter(|v| v.kind() == "arrow_expression_clause");
        let has_code = |accessors: Node<'_>| {
            let mut accessors = named_children(accessors).into_iter();
            accessors.any(|a| a.child_by_field_name("body").is_some())
        };
        let is_property = matches!(
            node.kind(),
            "property_declaration" | "indexer_declaration" | "event_declaration"
        );
        if is_property && arrow.is_none() && !accessors.is_some_and(has_code) {
            // Only its initializer can call something, which happens in the constructor.
            if let (Some(ty), Some(value)) = (
                node.child_by_field_name("type"),
                node.child_by_field_name("value"),
            ) {
                self.record_target_typed(field(&name), ty, value);
            }
            return self.push_children(node);
        }
        let body = node.child_by_field_name("body").or(accessors).or(arrow);
        // `Foo Make() => new(...)`
        let result = body.filter(|b| b.kind() == "arrow_expression_clause");
        if let (Some(ty), Some(value)) = (
            node.child_by_field_name(type_field),
            result.and_then(|b| b.named_child(0)),
        ) {
            self.record_target_typed(field(&name), ty, value);
        }
        self.push_def(node, name_node, &name, body);
        self.open(node);
        self.names.push(name);
        self.fn_ranges.push((node.start_byte(), node.end_byte()));
    }

    /// Remembers the type that `node` declares in `field` for the member `name` of this type.
    /// A `~` marks one that is not certain: overloads can return different types, and an explicit
    /// interface member is not the one that calls on the type itself mean.
    fn member_type(&mut self, name: Option<&str>, node: Node<'_>, field: &str) {
        let ty = type_in(node, field).map(|ty| self.global_name(ty));
        let ty = ty.filter(|ty| ty != "void");
        if let (Some(name), Some(ty)) = (name, ty) {
            let members = match self.out.member_types.get_mut(&*self.scope) {
                Some(members) => members,
                None => (self.out.member_types)
                    .entry(self.scope.to_string())
                    .or_default(),
            };
            // A field has none, but can be one of thousands in its declaration.
            let is_explicit = node.kind() != "variable_declaration"
                && named_child_of_kind(node, "explicit_interface_specifier").is_some();
            match members.get_mut(name) {
                None if is_explicit => drop(members.insert(name.to_string(), format!("~{ty}"))),
                None => drop(members.insert(name.to_string(), ty)),
                Some(known) if !is_explicit && *known != ty => *known = format!("~{ty}"),
                _ => {}
            }
        }
    }

    fn has_modifier(&self, node: Node<'_>, modifier: &str) -> bool {
        let mut cursor = node.walk();
        let mut modifiers = node.named_children(&mut cursor);
        modifiers.any(|c| c.kind() == "modifier" && text(c, self.source) == modifier)
    }

    fn push_def(
        &mut self,
        node: Node<'a>,
        name_node: Option<Node<'a>>,
        name: &str,
        body: Option<Node<'a>>,
    ) {
        let Some(name_node) = name_node else {
            return;
        };
        let mut children = node.children(&mut self.cursor);
        let head = children.find(|c| {
            let kind = c.kind();
            !c.is_extra() && kind != "attribute_list" && kind != "#" && !kind.starts_with("preproc")
        });
        let start = head.unwrap_or(node).start_byte();
        drop(children);
        let end = body.map_or(node.end_byte(), |body| body.start_byte());
        let is_local = node.kind() == "local_function_statement";
        let params_list = named_child_of_kind(node, "parameter_list");
        let (mut params, mut args) =
            // Nothing can be called without a parameter list, whatever its name.
            params_list.map_or((Vec::new(), (1, 0)), |list| self.parameters(list));
        let extended = self.extended.remove(&node.id());
        let in_extension = extended.is_some();
        if let Some(receiver) = extended {
            params.insert(0, receiver);
            args = (args.0 + 1, args.1.saturating_add(1));
        }
        let list = params_list.filter(|_| type_name(&self.scope) == name);
        let names = parts(list.unwrap_or(name_node)).into_iter();
        let names = names.filter_map(|param| Some(name_of(param, self.source)?.to_string()));
        let first = params_list.and_then(|list| named_child_of_kind(list, "parameter"));
        let pos = name_node.start_position();
        self.out.defs.push(RawDef {
            name: name.to_string(),
            qualified_name: qualify(&self.names, ".", name),
            container: (!is_local).then(|| self.scope.to_string()),
            lexical_parent_range: self.fn_ranges.last().copied(),
            kind: if is_local {
                SymbolKind::Function
            } else {
                SymbolKind::Method
            },
            line: pos.row + 1,
            end_line: node.end_position().row + 1,
            col: pos.column + 1,
            signature: format_signature(self.source.get(start..end).unwrap_or("")),
            is_main: name == "Main" && !is_local && self.has_modifier(node, "static"),
            start_byte: node.start_byte(),
            end_byte: node.end_byte(),
            csharp: Some(CsharpDef {
                params,
                names: names.collect(),
                args,
                extends: in_extension
                    || first.is_some_and(|first| self.has_modifier(first, "this")),
                type_params: match node.kind() {
                    "method_declaration" | "local_function_statement" => self.type_params(node),
                    // Those of a primary constructor belong to its type.
                    _ => 0,
                },
                // The missing half of a `partial` method is generated, not overridden.
                has_body: body.is_some() || self.has_modifier(node, "partial"),
                is_explicit: named_child_of_kind(node, "explicit_interface_specifier").is_some(),
            }),
            ..Default::default()
        });
    }

    fn type_params(&self, node: Node<'_>) -> usize {
        let list = named_child_of_kind(node, "type_parameter_list");
        list.map_or(0, |list| list.named_child_count())
    }

    /// The types of the parameters, and the least and the most arguments they take.
    fn parameters(&self, list: Node<'_>) -> (Vec<String>, (usize, usize)) {
        let (mut types, mut min) = (Vec::new(), 0);
        for param in named_children(list) {
            if param.kind() == "parameter" {
                let ty = type_in(param, "type");
                types.push(ty.map_or(String::new(), |ty| self.global_name(ty)));
                let optional = param.children(&mut param.walk()).any(|c| c.kind() == "=");
                min += usize::from(!optional);
            }
        }
        // `params T[] rest` is not a `parameter` but fields of the list itself.
        let has_rest = list.child_by_field_name("name").is_some();
        let max = if has_rest { usize::MAX } else { types.len() };
        (types, (min, max))
    }

    fn declare(&mut self, name: Node<'a>, path: Path) {
        let place = self.held.remove(&name.id());
        let name = text(name, self.source);
        let place = place.or(self.in_type().then(|| (field(name), Path::new(Root::Name))));
        if let Some(vars) = self.vars.last_mut() {
            vars.insert(name, (path, place));
        }
    }

    /// `Foo x` in any of the nodes that have a `type` and a `name`. Without a type, or with
    /// `var`, the type of the variable is unknown.
    fn declare_typed(&mut self, node: Node<'a>) {
        if let Some(name) = node.child_by_field_name("name") {
            let ty = type_in(node, "type");
            let element = self.element.take().filter(|_| ty.is_none());
            self.declare(name, element.unwrap_or_else(|| self.declared(ty)));
        }
    }

    fn declared(&self, ty: Option<Node<'_>>) -> Path {
        match ty.filter(|ty| ty.kind() != "implicit_type") {
            Some(ty) => Path::typed(self.global_name(ty)),
            None => Path::new(Root::Unknown),
        }
    }

    /// Locals: `Foo x = ...` has the written type, `var x = ...` that of its value.
    fn declare_locals(&mut self, decl: Node<'a>) {
        let ty = type_in(decl, "type");
        for var in declarators(decl) {
            let value = named_children(var).pop();
            let value = value.filter(|v| Some(*v) != var.child_by_field_name("name"));
            let name = var.child_by_field_name("name");
            if let (Some(ty), Some(value)) = (ty, value) {
                let mut slot = field(text(name.unwrap_or(var), self.source));
                if !self.in_type() {
                    self.held
                        .extend(name.map(|n| n.id()).zip(self.place(value)));
                    slot = element(slot);
                }
                self.record_target_typed(slot, ty, value);
            }
            let path = match (ty, value) {
                (Some(ty), Some(value)) if ty.kind() == "implicit_type" => {
                    self.path(value, None, 0)
                }
                _ => self.declared(ty),
            };
            if let Some(name) = name {
                self.declare(name, path);
            }
        }
    }

    /// `foreach (var x in xs)`, `from x in xs`, `join x in xs on ...` and `let x = value`.
    fn declare_element(&mut self, node: Node<'a>) {
        let ty = type_in(node, "type");
        let name = (node.child_by_field_name("left")).or(node.child_by_field_name("name"));
        let Some(name) = name.filter(|n| n.kind() == "identifier") else {
            return;
        };
        let path = match (ty, name.next_named_sibling()) {
            (_, Some(value)) if node.kind() == "let_clause" => self.path(value, None, 0),
            (Some(ty), _) if ty.kind() != "implicit_type" => self.declared(Some(ty)),
            (_, Some(source)) => self.path(source, None, 0).then(ELEMENT),
            _ => Path::new(Root::Unknown),
        };
        self.declare(name, path);
    }

    /// The `a` that a `.b` at `node`, inside `a?.b`, refers to.
    fn condition(&self, node: Node<'_>) -> Option<&Path> {
        self.condition_at(node).map(|(_, path, _)| path)
    }

    fn condition_at(&self, node: Node<'_>) -> Option<&(Range<usize>, Path, Node<'a>)> {
        let at = node.start_byte();
        let mut enclosing = self.conditions.iter().rev();
        enclosing.find(|(range, ..)| range.contains(&at))
    }

    fn var(&self, name: &str) -> Option<&(Path, Option<Place>)> {
        self.vars.iter().rev().find_map(|vars| vars.get(name))
    }

    /// Reads the type of an expression off the source. `condition` is what a `.b` without a
    /// receiver belongs to.
    fn path(&self, node: Node<'_>, condition: Option<&Path>, depth: usize) -> Path {
        let unknown = Path::new(Root::Unknown);
        if depth > MAX_PATH {
            return unknown;
        }
        let inner = |node: Option<Node<'_>>| match node {
            Some(node) => self.path(node, condition, depth + 1),
            None => Path::new(Root::Unknown),
        };
        let field = |name| node.child_by_field_name(name);
        let source = self.source;
        match node.kind() {
            "this" => Path::new(Root::This),
            "base" => Path::new(Root::Base),
            "identifier" => match self.var(text(node, source)) {
                Some((path, _)) => path.clone(),
                None => Path::new(Root::Name).then(text(node, source)),
            },
            "generic_name" => Path::new(Root::Name).then(text(node, source)),
            "alias_qualified_name" => {
                let path = Path::new(Root::Name);
                let name = field_text(node, "name", source).unwrap_or_default();
                match field_text(node, "alias", source) {
                    Some("global") | None => path.then(name),
                    Some(alias) => path.then(alias).then(name),
                }
            }
            "member_access_expression" => {
                inner(field("expression")).then(name_of(node, source).unwrap_or_default())
            }
            "qualified_name" => {
                inner(field("qualifier")).then(name_of(node, source).unwrap_or_default())
            }
            "member_binding_expression" => match condition {
                Some(path) => path.clone().then(name_of(node, source).unwrap_or_default()),
                None => unknown,
            },
            "conditional_access_expression" => {
                let path = inner(node.named_child(0)).then(NON_NULL);
                let rest = node.named_child(1);
                rest.map_or(unknown, |rest| {
                    self.path(rest, Some(&path), depth + 1).then(NULLABLE)
                })
            }
            "invocation_expression" => match field("function") {
                // Calling a delegate: the variable's type says nothing about the result.
                Some(f) if f.kind() == "identifier" && self.var(text(f, source)).is_some() => {
                    unknown
                }
                Some(f) if text(f, source) == "nameof" => Path::typed("string"),
                function => inner(function),
            },
            "element_access_expression" => inner(field("expression")).then(ELEMENT),
            "object_creation_expression" | "cast_expression" => self.declared(field("type")),
            "as_expression" => self.declared(field("right")),
            "conditional_expression" => inner(field("consequence")),
            "binary_expression" if field("operator").is_some_and(|op| op.kind() == "??") => {
                // `count ?? 0` is not nullable any more.
                let right = inner(field("right"));
                match right.root {
                    Root::Type(_) => right,
                    _ => inner(field("left")).then(NON_NULL),
                }
            }
            "parenthesized_expression"
            | "await_expression"
            | "ref_expression"
            | "with_expression"
            | "postfix_unary_expression" => inner(node.named_child(0)),
            "predefined_type" => Path::typed(text(node, source)),
            "string_literal"
            | "verbatim_string_literal"
            | "raw_string_literal"
            | "interpolated_string_expression" => Path::typed("string"),
            "boolean_literal" | "is_expression" | "is_pattern_expression" => Path::typed("bool"),
            "character_literal" => Path::typed("char"),
            "integer_literal" | "real_literal" => Path::typed(number_type(text(node, source))),
            "default_expression" => self.declared(field("type")),
            "typeof_expression" => Path::typed("System.Type"),
            _ => unknown,
        }
    }

    fn record_invocation(&mut self, node: Node<'a>) {
        let Some(function) = node.child_by_field_name("function") else {
            return;
        };
        let args = node.child_by_field_name("arguments");
        // Where the function is kept if this calls a delegate.
        let mut place = None;
        let (name, receiver) = match function.kind() {
            "identifier" | "generic_name" => {
                let name = text(function, self.source);
                if name == "nameof" {
                    return;
                }
                // A call of a delegate leads nowhere, whatever members have its name.
                let delegate = self.var(name).map(|(_, held)| {
                    place = held.clone();
                    Path::typed("System.Delegate")
                });
                (Some(function), delegate)
            }
            "member_access_expression" => {
                let receiver = function.child_by_field_name("expression");
                let path = receiver.map(|r| self.path(r, self.condition(r), 0));
                match name_of(function, self.source) {
                    Some("Invoke") => place = receiver.and_then(|r| self.place(r)),
                    // `table.Add(key, Exit)` and `table.TryGetValue(key, out var run)`
                    Some(name) if name == "Add" || name.starts_with("Try") => {
                        let value = args.and_then(last).and_then(last);
                        let table = receiver.and_then(|r| self.place(r));
                        if value.is_some_and(|value| value.kind() == "declaration_expression") {
                            self.hold_elements(value, receiver);
                        } else if let (Some(value), Some((table, _)), Some(path)) =
                            (value, table, &path)
                        {
                            let item = path.clone().then(ELEMENT);
                            self.keep(&element(table), path, &item, value);
                        }
                    }
                    _ => {}
                }
                (function.child_by_field_name("name"), path)
            }
            "member_binding_expression" => {
                let path = self.condition(function).cloned();
                let path = path.unwrap_or(Path::new(Root::Unknown));
                if name_of(function, self.source) == Some("Invoke") {
                    let condition = self.condition_at(function);
                    place = condition.and_then(|&(_, _, condition)| self.place(condition));
                }
                (function.child_by_field_name("name"), Some(path))
            }
            _ => {
                // `TABLE[key](x)` and `(c.Run)(x)`
                if let Some(place) = self.place(function) {
                    let (name, target) = (String::new(), String::new());
                    let at = node.start_byte();
                    let mut call = RawCall::new(function, at, name, None, target, false);
                    call.slot = Some(Box::new(place.0.clone()));
                    call.csharp = Some(Box::new(CsharpCall {
                        scope: self.scope.clone(),
                        place: Some(place),
                        ..Default::default()
                    }));
                    self.out.calls.push(call);
                }
                return;
            }
        };
        let Some(name) = name else { return };
        if let (Some(args), Some(receiver)) = (args, &receiver) {
            for arg in named_children(args) {
                if let Some(lambda) = named_child_of_kind(arg, "lambda_expression") {
                    let element = receiver.clone().then(ELEMENT);
                    self.lambda_elements.insert(lambda.id(), element);
                }
            }
        }
        let mut call = self.call(node, name, receiver, args, false);
        if let Some(csharp) = &mut call.csharp {
            csharp.place = place;
        }
        self.out.calls.push(call);
    }

    /// The field, property or table that the expression `node` reads: `c.Run`, `table[key]`.
    fn place(&self, mut node: Node<'a>) -> Option<Place> {
        let (mut is_element, mut condition) = (false, None);
        for _ in 0..MAX_PATH {
            node = match node.kind() {
                "parenthesized_expression"
                | "postfix_unary_expression"
                | "binary_expression"
                | "as_expression" => node.named_child(0)?,
                "conditional_access_expression" => {
                    let object = node.named_child(0)?;
                    let outer = condition.as_ref().or(self.condition(object));
                    condition = Some(self.path(object, outer, 0));
                    node.named_child(1)?
                }
                "element_access_expression" => {
                    is_element = true;
                    node.child_by_field_name("expression")?
                }
                _ => break,
            }
        }
        let name = text(node, self.source);
        let condition = condition.as_ref().or(self.condition(node));
        let (slot, object) = match self.var(name) {
            _ if node.kind() != "identifier" => {
                let name = name_of(node, self.source)?;
                let object = match node.child_by_field_name("expression") {
                    Some(object) => self.path(object, condition, 0),
                    None => condition.cloned().unwrap_or(Path::new(Root::Unknown)),
                };
                (field(name), object)
            }
            Some((_, Some(held))) => held.clone(),
            Some(_) if !is_element => return None,
            _ => (field(name), Path::new(Root::Name)),
        };
        Some((if is_element { element(slot) } else { slot }, object))
    }

    /// Whether what is declared here is a member of a type, not a local.
    fn in_type(&self) -> bool {
        self.fn_ranges.is_empty() && !self.names.is_empty()
    }

    /// `run`, `var run` or `var (name, run)`: every name may be what is kept in `table`.
    fn hold_elements(&mut self, variables: Option<Node<'a>>, table: Option<Node<'a>>) {
        let Some((table, object)) = table.and_then(|table| self.place(table)) else {
            return;
        };
        let mut nodes = Vec::from_iter(variables);
        while let Some(node) = nodes.pop() {
            let place = (element(table.clone()), object.clone());
            self.held.insert(node.id(), place);
            nodes.extend(named_children(node));
        }
    }

    /// `c.Run = Exit`, `table[key] = Exit` and `c.Click += Exit`.
    fn record_assigned(&mut self, node: Node<'a>, target: Node<'a>, value: Node<'a>) {
        let (slot, object, ty) = if let Some((_, object)) = self.literals.remove(&node.id()) {
            let name = text(target, self.source);
            (field(name), object.clone(), object.then(name))
        } else if let Some((slot, object)) = self.place(target) {
            (slot, object, self.path(target, self.condition(target), 0))
        } else {
            return;
        };
        self.keep(&slot, &object, &ty, value);
    }

    /// `new Command("exit", Exit)`, `new() { ... }` and `new Command[] { ... }`.
    fn record_literal(&mut self, node: Node<'a>) {
        let known = self.literals.remove(&node.id());
        let (slot, ty) = known.unwrap_or((field(""), Path::new(Root::Unknown)));
        let ty = match node.child_by_field_name("type") {
            Some(ty) => Path::typed(self.global_name(ty)),
            None => ty,
        };
        for part in parts(node) {
            if part.kind() == "initializer_expression" {
                self.literals.insert(part.id(), (slot.clone(), ty.clone()));
            } else if part.kind() == "argument_list" {
                let args = parts(part);
                let count = args.len().to_string();
                for (at, arg) in args.into_iter().enumerate() {
                    let method = last(arg).and_then(|value| self.method(value, &ty));
                    let slot = match name_of(arg, self.source) {
                        _ if method.is_none() => continue,
                        Some(name) => Slot::Position(name.to_string(), 0),
                        None => Slot::Position(count.clone(), at),
                    };
                    self.out.stored.extend(method.map(|method| (slot, method)));
                }
            }
        }
    }

    /// The functions in `{ Exit }`, `{ ["exit"] = Exit }`, `{ { "exit", Exit } }`, `[Exit]` and
    /// `("exit", Exit)`.
    fn record_elements(&mut self, node: Node<'a>) {
        let Some((table, ty)) = self.literals.remove(&node.id()) else {
            return;
        };
        let item_type = ty.clone().then(ELEMENT);
        for item in parts(node) {
            let value = match item.kind() {
                "assignment_expression" => {
                    // Of the object, unless it is `["exit"] = Exit`.
                    let name = item.named_child(0).filter(|n| n.kind() == "identifier");
                    if name.is_some() {
                        self.literals.insert(item.id(), (table.clone(), ty.clone()));
                        continue;
                    }
                    last(item)
                }
                "collection_element" => last(item).and_then(last),
                "initializer_expression" | "argument" => last(item),
                _ => Some(item),
            };
            if let Some(value) = value {
                self.keep(&table, &ty, &item_type, value);
            }
        }
    }

    /// Records that `slot` of `object` holds the method `value`, or what is in the literal `value`
    /// of type `ty`.
    fn keep(&mut self, slot: &Slot, object: &Path, ty: &Path, value: Node<'a>) {
        if let Some(method) = self.method(value, object) {
            self.out.stored.push((slot.clone(), method));
        } else if value.child_count() > 0 {
            let place = (element(slot.clone()), ty.clone());
            self.literals.insert(value.id(), place);
        }
    }

    /// What `value` names, `Exit` or `x.Exit`, maybe as in `given ?? Exit`. The resolver finds out
    /// whether it is a method.
    fn method(&self, mut value: Node<'a>, object: &Path) -> Option<RawCall> {
        while matches!(value.kind(), "binary_expression" | "cast_expression") {
            value = last(value)?;
        }
        let name = match value.kind() {
            "identifier" | "generic_name" if self.var(text(value, self.source)).is_none() => value,
            "member_access_expression" => value.child_by_field_name("name")?,
            _ => return None,
        };
        let receiver = value.child_by_field_name("expression");
        let receiver = receiver.map(|node| self.path(node, self.condition(node), 0));
        let mut method = self.call(value, name, receiver, None, false);
        method.csharp.as_mut()?.group = Some(object.clone());
        Some(method)
    }

    /// `T x = new(...)`: a `new` that takes its type from the declaration of `slot`.
    fn record_target_typed(&mut self, slot: Slot, ty: Node<'a>, value: Node<'a>) {
        let path = Path::typed(self.global_name(ty));
        self.keep(&slot, &Path::new(Root::Name), &path, value);
        if value.kind() == "implicit_object_creation_expression" {
            let args = named_child_of_kind(value, "argument_list");
            self.record_new(value, value, ty, args);
        }
    }

    /// `new ty(args)`, reported at the type's name, or at `at` when that is not the type.
    fn record_new(&mut self, node: Node<'a>, at: Node<'a>, ty: Node<'a>, args: Option<Node<'a>>) {
        let mut name = at;
        while let Some(inner) = (name.kind() != "implicit_object_creation_expression")
            .then(|| name.child_by_field_name("name"))
            .flatten()
        {
            name = inner;
        }
        let path = Path::typed(self.global_name(ty));
        let call = self.call(node, name, Some(path), args, true);
        self.out.calls.push(call);
    }

    fn call(
        &self,
        node: Node<'a>,
        name: Node<'a>,
        receiver: Option<Path>,
        args: Option<Node<'a>>,
        is_constructor_call: bool,
    ) -> RawCall {
        let ident = named_child_of_kind(name, "identifier").unwrap_or(name);
        let (callee_name, target) = match &receiver {
            Some(Path {
                root: Root::Type(ty),
                ..
            }) if is_constructor_call => {
                let target = ty.split('<').next().unwrap_or(ty).trim_end_matches('?');
                (type_name(ty), target.to_string())
            }
            _ => {
                let callee = text(ident, self.source);
                let before = self.source.get(node.start_byte()..name.start_byte());
                // Only a short receiver ends up in a label.
                let before = before.filter(|b| b.len() <= 80).unwrap_or("");
                (callee, format!("{before}{callee}"))
            }
        };
        let is_method_call = receiver.is_some() && !is_constructor_call;
        let callee_name = callee_name.to_string();
        let mut call = RawCall::new(
            name,
            node.start_byte(),
            callee_name,
            None,
            target,
            is_method_call,
        );
        call.is_constructor_call = is_constructor_call;
        let args = args.map_or(Vec::new(), named_children);
        let name_of_arg = |arg: &Node<'_>| arg.child_by_field_name("name").is_some();
        let has_names = args.iter().any(name_of_arg);
        let args = args.into_iter();
        let args = args.filter(|arg| arg.kind() == "argument").map(|arg| {
            let value = named_children(arg).pop();
            // `name: value` may belong to any of the parameters.
            let value = value.filter(|_| !name_of_arg(&arg));
            value.map_or(Path::new(Root::Unknown), |value| {
                self.path(value, self.condition(value), 0)
            })
        });
        let args = args.collect();
        call.csharp = Some(Box::new(CsharpCall {
            scope: self.scope.clone(),
            receiver,
            args,
            has_names,
            type_args: named_child_of_kind(name, "type_argument_list")
                .filter(|_| !is_constructor_call)
                .map_or(0, |list| list.named_child_count()),
            ..Default::default()
        }));
        call
    }
}

fn field(name: &str) -> Slot {
    Slot::Field(name.to_string())
}

/// What is in the table that `slot` is.
fn element(slot: Slot) -> Slot {
    let (Slot::Field(name) | Slot::Element(name) | Slot::Position(name, _)) = slot;
    Slot::Element(name)
}

/// `Command` for `Cli.Command<T>?` and ``Cli.Command`1``.
fn type_name(ty: &str) -> &str {
    let ty = ty.split(['<', '`', '?']).next().unwrap_or(ty);
    ty.rsplit('.').next().unwrap_or(ty)
}

/// The type in `field` of `node`, without `ref` and `scoped`.
fn type_in<'t>(node: Node<'t>, field: &str) -> Option<Node<'t>> {
    let mut ty = node.child_by_field_name(field)?;
    while matches!(ty.kind(), "ref_type" | "scoped_type") {
        ty = ty.child_by_field_name("type")?;
    }
    Some(ty)
}

/// The last named child of `node` that is no comment.
fn last(node: Node<'_>) -> Option<Node<'_>> {
    let mut children = (0..node.named_child_count()).rev();
    children.find_map(|i| node.named_child(i as _).filter(|child| !child.is_extra()))
}

/// The named children of `node` without comments.
fn parts(node: Node<'_>) -> Vec<Node<'_>> {
    let mut parts = named_children(node);
    parts.retain(|part| !part.is_extra());
    parts
}

fn declarators(decl: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    let children = named_children(decl).into_iter();
    children.filter(|c| c.kind() == "variable_declarator")
}

/// The type of a number by its suffix.
fn number_type(literal: &str) -> &'static str {
    let literal = literal.to_ascii_lowercase();
    let is_hex = literal.starts_with("0x");
    match literal.trim_start_matches(|c: char| c != 'u' && c != 'l') {
        "ul" | "lu" => return "ulong",
        "u" => return "uint",
        "l" => return "long",
        _ => {}
    }
    match literal.as_bytes().last() {
        _ if is_hex => "int",
        Some(b'm') => "decimal",
        Some(b'f') => "float",
        _ if literal.contains(['.', 'e', 'd']) => "double",
        _ => "int",
    }
}
