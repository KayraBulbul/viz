use crate::analyze::{
    format_signature, line_count, node_text, ExtractedFile, ImportKind, LanguageExtractor, RawCall,
    RawDef, RawImport,
};
use crate::schema::{Language, SymbolKind};
use std::collections::HashMap;
use tree_sitter::{Node, Tree};

/// Enclosing scopes kept in a qualified name, so deep nesting does not make output quadratic.
const MAX_QUALIFIED_SCOPES: usize = 12;

/// Receiver/target text is cut to this length in a call, so long method chains stay linear.
const MAX_TARGET_LEN: usize = 256;

pub struct PythonExtractor;

impl LanguageExtractor for PythonExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_python::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        let mut ctx = ExtractCtx {
            source,
            ..Default::default()
        };
        ctx.walk(tree.root_node());
        ExtractedFile {
            path: path.to_string(),
            language: Language::Python,
            defs: ctx.defs,
            imports: ctx.imports,
            calls: ctx.calls,
            class_bases: ctx.class_bases,
            defined_types: HashMap::new(),
            declared_mods: Vec::new(),
            package_name: None,
            allow_module_entry: true,
            line_count: line_count(source),
        }
    }
}

enum Walk<'a> {
    Enter(Node<'a>),
    /// Pops the scope pushed by a class or function definition.
    Leave {
        is_class: bool,
    },
}

#[derive(Default)]
struct ExtractCtx<'a> {
    source: &'a str,
    defs: Vec<RawDef>,
    imports: Vec<RawImport>,
    calls: Vec<RawCall>,
    class_bases: HashMap<String, Vec<String>>,
    scopes: Vec<String>,
    class_stack: Vec<String>,
    fn_ranges: Vec<(usize, usize)>,
}

impl<'a> ExtractCtx<'a> {
    fn walk(&mut self, root: Node<'a>) {
        let mut stack = vec![Walk::Enter(root)];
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
                Walk::Enter(node) => self.visit(node, &mut stack),
            }
        }
    }

    fn visit(&mut self, node: Node<'a>, stack: &mut Vec<Walk<'a>>) {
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
            "function_definition" => {
                if let Some(name) = self.record_function(node) {
                    self.scopes.push(name.to_string());
                    self.fn_ranges.push((node.start_byte(), node.end_byte()));
                    stack.push(Walk::Leave { is_class: false });
                }
            }
            "import_statement" | "import_from_statement" => return self.record_import(node),
            "call" => self.record_call(node),
            _ => {}
        }
        let start = stack.len();
        let mut cursor = node.walk();
        stack.extend(node.children(&mut cursor).map(Walk::Enter));
        stack[start..].reverse();
    }

    fn record_function(&mut self, node: Node<'_>) -> Option<&'a str> {
        let name = name_of(node, self.source)?;
        let container = self.class_stack.last();
        let in_class_directly = container.is_some_and(|c| self.scopes.last() == Some(c));
        let qualified_name = if self.scopes.is_empty() {
            name.to_string()
        } else {
            let start = self.scopes.len().saturating_sub(MAX_QUALIFIED_SCOPES);
            format!("{}.{name}", self.scopes[start..].join("."))
        };
        let body_start = node
            .child_by_field_name("body")
            .map_or(node.end_byte(), |body| body.start_byte());
        let signature = self.source.get(node.start_byte()..body_start);
        let (start, end) = (node.start_position(), node.end_position());

        self.defs.push(RawDef {
            name: name.to_string(),
            qualified_name,
            container: container.cloned(),
            module_scope: String::new(),
            lexical_parent_range: self.fn_ranges.last().copied(),
            kind: if in_class_directly {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            },
            line: start.row + 1,
            end_line: end.row + 1,
            col: start.column + 1,
            signature: format_signature(signature.unwrap_or(""), false),
            is_exported: self.scopes.is_empty() && !name.starts_with('_'),
            is_export_only: false,
            inner_self_name: None,
            in_anon_wrapper: false,
            is_main: self.scopes.is_empty() && name == "main",
            start_byte: node.start_byte(),
            end_byte: node.end_byte(),
        });
        Some(name)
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
            self.imports.push(RawImport {
                local_name: local_name.to_string(),
                imported_name: imported_name.map(str::to_string),
                source_hint: source_hint.to_string(),
                kind,
                relative_dots,
                module_scope: String::new(),
                is_reexport: false,
                is_aliased: child.kind() == "aliased_import",
            });
        }
    }

    fn record_call(&mut self, node: Node<'_>) {
        let source = self.source;
        let Some(function) = node.child_by_field_name("function") else {
            return;
        };
        let raw_target = text(function, source);
        let (qualifier, name_node, is_method_call) = match function.kind() {
            "identifier" if raw_target != "super" => (None, function, false),
            "attribute" => {
                let Some(attribute) = function.child_by_field_name("attribute") else {
                    return;
                };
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
            _ => return,
        };
        let callee_name = text(name_node, source);
        if callee_name.is_empty() {
            return;
        }

        // Over-long targets are labeled by the callee name anyway (see `format_external_label`).
        let raw_target = if raw_target.len() > MAX_TARGET_LEN {
            callee_name
        } else {
            raw_target
        };
        let pos = name_node.start_position();
        self.calls.push(RawCall {
            callee_name: callee_name.to_string(),
            qualifier: qualifier.map(str::to_string),
            raw_target: raw_target.to_string(),
            line: pos.row + 1,
            col: pos.column + 1,
            byte: node.start_byte(),
            is_method_call,
            is_constructor_call: false,
        });
    }
}

fn text<'s>(node: Node<'_>, source: &'s str) -> &'s str {
    node_text(node, source).trim()
}

fn name_of<'s>(node: Node<'_>, source: &'s str) -> Option<&'s str> {
    let name = text(node.child_by_field_name("name")?, source);
    (!name.is_empty()).then_some(name)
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
