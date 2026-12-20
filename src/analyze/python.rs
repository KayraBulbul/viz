use crate::analyze::{
    format_signature, line_count, node_text, ExtractedFile, ImportKind, LanguageExtractor, RawCall,
    RawDef, RawImport,
};
use crate::schema::{Language, SymbolKind};
use std::collections::HashMap;
use tree_sitter::{Node, Tree};

pub struct PythonExtractor;

impl LanguageExtractor for PythonExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_python::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, tree: &Tree) -> ExtractedFile {
        let mut ctx = ExtractCtx {
            source,
            defs: Vec::new(),
            imports: Vec::new(),
            calls: Vec::new(),
            class_bases: HashMap::new(),
            scopes: Vec::new(),
            class_stack: Vec::new(),
            fn_ranges: Vec::new(),
        };
        ctx.walk_iterative(tree.root_node());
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

enum WalkEvent<'a> {
    Enter(Node<'a>),
    PopScope,
    PopClass,
    PopFnRange,
}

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
            "class_definition" => {
                let class_name = node
                    .child_by_field_name("name")
                    .map(|n| node_text(n, self.source).trim().to_string())
                    .filter(|s| !s.is_empty());
                if let Some(name) = class_name {
                    let bases = extract_superclasses(node, self.source);
                    if !bases.is_empty() {
                        self.class_bases
                            .entry(name.clone())
                            .or_default()
                            .extend(bases);
                    }
                    self.scopes.push(name.clone());
                    self.class_stack.push(name);
                    stack.push(WalkEvent::PopClass);
                    stack.push(WalkEvent::PopScope);
                }
                self.push_children(node, stack);
            }
            "function_definition" => {
                if let Some(name) = self.record_function(node) {
                    self.scopes.push(name);
                    self.fn_ranges.push((node.start_byte(), node.end_byte()));
                    stack.push(WalkEvent::PopFnRange);
                    stack.push(WalkEvent::PopScope);
                }
                self.push_children(node, stack);
            }
            "import_statement" => {
                self.record_import_statement(node);
            }
            "import_from_statement" => {
                self.record_import_from(node);
            }
            "call" => {
                self.record_call(node);
                self.push_children(node, stack);
            }
            _ => self.push_children(node, stack),
        }
    }

    fn record_function(&mut self, node: Node<'_>) -> Option<String> {
        let name_node = node.child_by_field_name("name")?;
        let name = node_text(name_node, self.source).trim().to_string();
        if name.is_empty() {
            return None;
        }

        let in_class_directly =
            !self.class_stack.is_empty() && self.scopes.last() == self.class_stack.last();
        let kind = if in_class_directly {
            SymbolKind::Method
        } else {
            SymbolKind::Function
        };
        let container = self.class_stack.last().cloned();

        let qualified_name = if self.scopes.is_empty() {
            name.clone()
        } else {
            format!("{}.{}", self.scopes.join("."), name)
        };

        let is_exported = self.scopes.is_empty() && !name.starts_with('_');
        let is_main = self.scopes.is_empty() && name == "main";

        let sig_source = match node.child_by_field_name("body") {
            Some(body) if body.start_byte() >= node.start_byte() => self
                .source
                .get(node.start_byte()..body.start_byte())
                .unwrap_or(""),
            _ => node_text(node, self.source),
        };

        let start = node.start_position();
        let end = node.end_position();
        self.defs.push(RawDef {
            name: name.clone(),
            qualified_name,
            container,
            module_scope: String::new(),
            lexical_parent_range: self.fn_ranges.last().copied(),
            kind,
            line: start.row + 1,
            end_line: end.row + 1,
            col: start.column + 1,
            signature: format_signature(sig_source, false),
            is_exported,
            is_export_only: false,
            inner_self_name: None,
            in_anon_wrapper: false,
            is_main,
            start_byte: node.start_byte(),
            end_byte: node.end_byte(),
        });

        Some(name)
    }

    fn record_import_statement(&mut self, node: Node<'_>) {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            match child.kind() {
                "dotted_name" => {
                    let mod_path = node_text(child, self.source).trim();
                    let local = mod_path.split('.').next().unwrap_or(mod_path);
                    if !local.is_empty() {
                        self.imports.push(RawImport {
                            local_name: local.to_string(),
                            imported_name: None,
                            source_hint: mod_path.to_string(),
                            kind: ImportKind::Module,
                            relative_dots: 0,
                            module_scope: String::new(),
                            is_reexport: false,
                            is_aliased: false,
                        });
                    }
                }
                "aliased_import" => {
                    let orig = child
                        .child_by_field_name("name")
                        .map(|n| node_text(n, self.source).trim().to_string());
                    let alias = child
                        .child_by_field_name("alias")
                        .map(|n| node_text(n, self.source).trim().to_string());
                    if let (Some(orig), Some(alias)) = (orig, alias) {
                        if !alias.is_empty() {
                            self.imports.push(RawImport {
                                local_name: alias,
                                imported_name: None,
                                source_hint: orig,
                                kind: ImportKind::Module,
                                relative_dots: 0,
                                module_scope: String::new(),
                                is_reexport: false,
                                is_aliased: true,
                            });
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn record_import_from(&mut self, node: Node<'_>) {
        let raw_module = node
            .child_by_field_name("module_name")
            .map(|n| node_text(n, self.source).trim().to_string())
            .unwrap_or_default();
        let relative_dots = raw_module.chars().take_while(|&c| c == '.').count();
        let module_hint = raw_module[relative_dots..].to_string();

        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if node
                .child_by_field_name("module_name")
                .is_some_and(|m| m.id() == child.id())
            {
                continue;
            }
            match child.kind() {
                "dotted_name" => {
                    let name = node_text(child, self.source).trim();
                    if !name.is_empty() {
                        self.imports.push(RawImport {
                            local_name: name.to_string(),
                            imported_name: Some(name.to_string()),
                            source_hint: module_hint.clone(),
                            kind: ImportKind::Symbol,
                            relative_dots,
                            module_scope: String::new(),
                            is_reexport: false,
                            is_aliased: false,
                        });
                    }
                }
                "aliased_import" => {
                    let orig = child
                        .child_by_field_name("name")
                        .map(|n| node_text(n, self.source).trim().to_string());
                    let alias = child
                        .child_by_field_name("alias")
                        .map(|n| node_text(n, self.source).trim().to_string());
                    if let (Some(orig), Some(alias)) = (orig, alias) {
                        if !alias.is_empty() {
                            self.imports.push(RawImport {
                                local_name: alias,
                                imported_name: Some(orig),
                                source_hint: module_hint.clone(),
                                kind: ImportKind::Symbol,
                                relative_dots,
                                module_scope: String::new(),
                                is_reexport: false,
                                is_aliased: true,
                            });
                        }
                    }
                }
                "wildcard_import" => {
                    self.imports.push(RawImport {
                        local_name: "*".to_string(),
                        imported_name: None,
                        source_hint: module_hint.clone(),
                        kind: ImportKind::Glob,
                        relative_dots,
                        module_scope: String::new(),
                        is_reexport: false,
                        is_aliased: false,
                    });
                }
                _ => {}
            }
        }
    }

    fn record_call(&mut self, node: Node<'_>) {
        let Some(func_node) = node.child_by_field_name("function") else {
            return;
        };
        let raw_target = node_text(func_node, self.source).trim().to_string();
        if raw_target.is_empty() {
            return;
        }

        let (qualifier, callee_name, is_method_call, pos) = match func_node.kind() {
            "identifier" => {
                if raw_target == "super" {
                    return;
                }
                (None, raw_target.clone(), false, func_node.start_position())
            }
            "attribute" => {
                let Some(attr) = func_node.child_by_field_name("attribute") else {
                    return;
                };
                let name = node_text(attr, self.source).trim().to_string();
                let obj = func_node.child_by_field_name("object").map(|o| {
                    if is_super_call(o, self.source) {
                        "super".to_string()
                    } else {
                        node_text(o, self.source).trim().to_string()
                    }
                });
                (obj, name, true, attr.start_position())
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
}

fn is_super_call(node: Node<'_>, source: &str) -> bool {
    node.kind() == "call"
        && node
            .child_by_field_name("function")
            .is_some_and(|f| f.kind() == "identifier" && node_text(f, source).trim() == "super")
}

/// Preserves full base expression (e.g. `httpx.Client` vs `Base`) so external bases do not collide with local classes.
fn extract_superclasses(class_node: Node<'_>, source: &str) -> Vec<String> {
    let mut bases = Vec::new();
    let Some(args) = class_node.child_by_field_name("superclasses") else {
        return bases;
    };
    let mut cursor = args.walk();
    for child in args.named_children(&mut cursor) {
        let base_expr = match child.kind() {
            "identifier" | "attribute" => Some(node_text(child, source).trim().to_string()),
            "subscript" => child
                .child_by_field_name("value")
                .map(|v| node_text(v, source).trim().to_string()),
            _ => None,
        };
        if let Some(expr) = base_expr {
            if !expr.is_empty() && expr != "object" {
                bases.push(expr);
            }
        }
    }
    bases
}
