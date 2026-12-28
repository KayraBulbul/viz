use crate::analyze::csharp::CsharpDef;
use crate::analyze::odin::{BUILTIN, FILE_PRIVATE};
use crate::analyze::{
    rust_crate_context, ExtractedFile, ImportKind, RawCall, RawDef, RawHeld, RawImport,
    RustCrateContext, RustWorkspaceInfo, Slot,
};
use crate::schema::{Confidence, Edge, Language, LanguageFamily, Node, SymbolKind};
use rayon::prelude::*;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::mem::forget;
use std::ops::Deref;
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock, RwLock};

mod ccpp;
mod csharp;
mod go;
mod jsts;
mod lua;
mod odin;
mod python;
mod rust;
mod rust_paths;
mod stored;

use {ccpp::*, csharp::*, go::*, jsts::*, lua::*, rust::*, rust_paths::*, stored::*};

const MAX_HEURISTIC_TARGETS: usize = 8;
const MAX_REEXPORT_DEPTH: usize = 4;

#[derive(Debug, Clone, PartialEq, Eq)]
struct SimpleModTarget {
    mod_path: String,
    exp_root: Option<String>,
    min_attr_seg: usize,
    has_inline_variant: bool,
}

#[derive(Debug, Clone)]
struct ReexportedModTarget {
    mod_path: String,
    exp_root: Option<String>,
    min_attr_seg: usize,
}

#[derive(Debug, Clone)]
struct RustPathAttrEntry {
    file_variants: Vec<String>,
    has_inline_variant: bool,
}

/// A definition as the resolution rules see it: the extracted one, with its place in the project
/// and what is known better there.
struct IndexedNode<'a> {
    def: &'a RawDef,
    file_idx: usize,
    file_path: &'a str,
    file_stem: &'a str,
    container: Option<&'a str>,
    module_scope: &'a str,
    kind: SymbolKind,
}

impl Deref for IndexedNode<'_> {
    type Target = RawDef;

    fn deref(&self) -> &RawDef {
        self.def
    }
}

impl IndexedNode<'_> {
    /// A method of the class or type `class`.
    fn is_method_of(&self, class: &str) -> bool {
        self.kind == SymbolKind::Method && self.container == Some(class)
    }

    /// Neither a method nor nested inside another definition.
    fn is_package_level(&self) -> bool {
        self.kind != SymbolKind::Method && self.lexical_parent_range.is_none()
    }
}

#[derive(Clone)]
enum ImportLookup {
    Matched(Vec<(usize, Confidence)>),
    ExternalImport,
    NotImported,
}

enum PyLookup {
    Found(Vec<usize>),
    ExternalReexport,
    NotFound,
}

type VisitKey = (usize, String, String);

type FileResult = (Vec<Edge>, Vec<Node>, Vec<usize>);
type EnclosingTable = [(usize, Option<usize>)];

/// Lookups over the definitions of one file.
struct FileIndex<'a> {
    /// Definition name -> node indices, in source order.
    names: HashMap<&'a str, Vec<usize>>,
    /// The (rare) definitions that carry an `inner_self_name`.
    self_named: Vec<usize>,
    /// The containers (classes, types) that own at least one definition.
    containers: HashSet<&'a str>,
    /// What a Lua file binds by reference: binding and path -> imports.
    lua_bindings: HashMap<(usize, &'a str), Vec<&'a RawImport>>,
    /// The variables that hold what was read from a field or a table, by name and in order. Each
    /// comes with where the last one up to it goes out of scope.
    held: HashMap<&'a str, Vec<(usize, &'a RawHeld)>>,
}

impl<'a> FileIndex<'a> {
    fn build(file: &'a ExtractedFile, nodes: &[usize], indexed: &[IndexedNode<'a>]) -> Self {
        let mut names: HashMap<&str, Vec<usize>> = HashMap::default();
        for (def, &i) in file.defs.iter().zip(nodes) {
            names.entry(def.name.as_str()).or_default().push(i);
        }
        let self_named = (nodes.iter().copied())
            .filter(|&i| indexed[i].inner_self_name.is_some())
            .collect();
        let containers = nodes.iter().filter_map(|&i| indexed[i].container).collect();
        let mut lua_bindings: HashMap<_, Vec<_>> = HashMap::default();
        if file.language.family() == LanguageFamily::Lua {
            for imp in &file.imports {
                let key = (imp.binding, imp.local_name.as_str());
                let bound = lua_bindings.entry(key).or_default();
                if bound.last() != Some(&imp) {
                    bound.push(imp);
                }
            }
        }
        let mut held: HashMap<&str, Vec<(usize, &RawHeld)>> = HashMap::default();
        let mut variables: Vec<&RawHeld> = file.held.iter().collect();
        variables.sort_by_key(|variable| variable.range.start);
        for variable in variables {
            let same = held.entry(&*variable.name).or_default();
            let last_end = same.last().map_or(0, |&(end, _)| end);
            same.push((last_end.max(variable.range.end), variable));
        }
        FileIndex {
            names,
            self_named,
            containers,
            lua_bindings,
            held,
        }
    }
}

/// Lookup tables that depend only on file paths and file-level facts, not on definitions.
#[derive(Default)]
struct PathIndexes {
    by_file_path: HashMap<String, usize>,
    by_module_path: HashMap<(LanguageFamily, String), Vec<usize>>,
    python_packages: HashSet<String>,
    go_packages: HashMap<PackageKey, Vec<usize>>,
    go_dir_files: HashMap<String, Vec<usize>>,
    ccpp: CcppFiles,
    odin_dir_files: HashMap<String, Vec<usize>>,
    odin_aliases: HashMap<(PackageKey, String), Vec<(usize, usize)>>,
    ccpp_known_namespaces: HashSet<String>,
    rust_contexts: Vec<Option<RustCrateContext>>,
    rust_aliased_names: HashSet<String>,
    rust_imported_names: HashSet<String>,
    rust_module_names: HashSet<String>,
}

impl PathIndexes {
    fn build(files: &[ExtractedFile], rust_ws: &RustWorkspaceInfo) -> Self {
        let mut ix = PathIndexes {
            by_file_path: (files.iter().enumerate())
                .map(|(i, file)| (file.path.clone(), i))
                .collect(),
            ccpp: CcppFiles::new(files.len()),
            ..Default::default()
        };
        for (file_idx, file) in files.iter().enumerate() {
            let path = file.path.as_str();
            let family = file.language.family();
            let norm_mod = normalize_module_path(path, family);
            if family == LanguageFamily::Lua {
                // The first `lua/` is the plugin's; a deeper one is part of the module's name.
                if let Some((_, spec)) = format!("/{norm_mod}").split_once("/lua/") {
                    let key = (family, join_slash(OTHER_LUA_DIRS, spec));
                    ix.by_module_path.entry(key).or_default().push(file_idx);
                }
            }
            if family == LanguageFamily::Rust {
                let leaf = |p: &str| p.rsplit('/').next().unwrap_or("").to_string();
                ix.rust_module_names.insert(leaf(strip_extension(path)));
                ix.rust_module_names.insert(leaf(&norm_mod));
            }
            ix.by_module_path
                .entry((family, norm_mod))
                .or_default()
                .push(file_idx);
            let mut rust_ctx = None;
            match family {
                LanguageFamily::Rust => {
                    let manifests = &rust_ws.manifest_dirs;
                    rust_ctx = Some(rust_crate_context(path, manifests, &ix.by_file_path));
                    let aliased = file.imports.iter().filter(|imp| imp.is_aliased);
                    ix.rust_aliased_names
                        .extend(aliased.map(|imp| imp.local_name.clone()));
                    let named = file
                        .imports
                        .iter()
                        .filter(|imp| imp.kind != ImportKind::Glob);
                    ix.rust_imported_names
                        .extend(named.map(|imp| imp.local_name.clone()));
                }
                LanguageFamily::Python => {
                    if path.rsplit('/').next() == Some("__init__.py") {
                        ix.python_packages.insert(parent_dir(path).to_string());
                    }
                }
                LanguageFamily::Odin => {
                    let key = go_package_key(file);
                    let aliases = file.imports.iter().enumerate();
                    for (i, imp) in aliases.filter(|(_, imp)| imp.kind == ImportKind::Symbol) {
                        let alias = (key.clone(), imp.local_name.clone());
                        ix.odin_aliases
                            .entry(alias)
                            .or_default()
                            .push((file_idx, i));
                    }
                    ix.go_packages.entry(key).or_default().push(file_idx);
                    if !path.ends_with("_test.odin") {
                        let dir = parent_dir(path).to_string();
                        ix.odin_dir_files.entry(dir).or_default().push(file_idx);
                    }
                }
                LanguageFamily::Go => {
                    let dir = parent_dir(path);
                    ix.go_packages
                        .entry(go_package_key(file))
                        .or_default()
                        .push(file_idx);
                    if !path.ends_with("_test.go") && file.package_name.as_deref() != Some("main") {
                        ix.go_dir_files
                            .entry(dir.to_string())
                            .or_default()
                            .push(file_idx);
                    }
                }
                LanguageFamily::CCpp => {
                    let p = Path::new(path);
                    let stem = p.file_stem().and_then(|s| s.to_str());
                    let name = p.file_name().and_then(|s| s.to_str());
                    for (map, key) in [
                        (&mut ix.ccpp.by_stem, Some(strip_extension(path))),
                        (&mut ix.ccpp.by_basename_stem, stem),
                        (&mut ix.ccpp.by_filename, name),
                    ] {
                        if let Some(key) = key {
                            map.entry(key.to_string()).or_default().push(file_idx);
                        }
                    }
                    let namespaces = declared_namespaces(file).map(str::to_string);
                    ix.ccpp_known_namespaces.extend(namespaces);
                }
                _ => {}
            }
            ix.rust_contexts.push(rust_ctx);
        }
        ix
    }
}

/// Files of one directory and `package` name share a namespace (Go and Odin).
type PackageKey = (LanguageFamily, String, String);

fn go_package_key(file: &ExtractedFile) -> PackageKey {
    let package = file.package_name.clone().unwrap_or_default();
    (
        file.language.family(),
        parent_dir(&file.path).to_string(),
        package,
    )
}

/// One table per language family, so lookups by `&str` need no `(family, String)` key.
#[derive(Default)]
struct ByFamily<T>([T; 8]);

// `ByFamily` holds one slot per `LanguageFamily` variant, indexed by discriminant.
const _: () = assert!(LanguageFamily::CSharp as usize == 7);

impl<T> ByFamily<T> {
    fn of(&self, family: LanguageFamily) -> &T {
        &self.0[family as usize]
    }

    fn of_mut(&mut self, family: LanguageFamily) -> &mut T {
        &mut self.0[family as usize]
    }
}

/// Node or file indices in index order, by name.
type NameIndex<'a> = ByFamily<HashMap<&'a str, Vec<usize>>>;

fn name_index<'a>(names: impl Iterator<Item = (LanguageFamily, &'a str, usize)>) -> NameIndex<'a> {
    let mut index = NameIndex::default();
    for (family, name, i) in names {
        index.of_mut(family).entry(name).or_default().push(i);
    }
    index
}

/// Nodes plus the definition-level indexes over them.
struct DefIndexes<'a> {
    nodes: Vec<Node>,
    indexed: Vec<IndexedNode<'a>>,
    file_nodes: Vec<Vec<usize>>,
    by_name: NameIndex<'a>,
    by_qualified: NameIndex<'a>,
    /// Methods by container, then name.
    by_container_and_name: MethodIndex<'a>,
    /// Files by the classes and types they declare or add members to.
    by_class_name: NameIndex<'a>,
}

type MethodIndex<'a> = ByFamily<HashMap<&'a str, HashMap<&'a str, Vec<usize>>>>;

impl<'a> DefIndexes<'a> {
    fn build(files: &'a [ExtractedFile], paths: &PathIndexes) -> Self {
        let includes = IncludeIndex::new(files, paths);
        let per_file: Vec<Vec<_>> = (files.par_iter().enumerate())
            .map(|(file_idx, file)| index_file(file_idx, file, paths, &includes))
            .collect();
        let count = per_file.iter().map(Vec::len).sum();
        let (mut nodes, mut indexed) = (Vec::with_capacity(count), Vec::with_capacity(count));
        let mut file_nodes: Vec<Vec<usize>> = Vec::with_capacity(files.len());
        for defs in per_file {
            file_nodes.push((nodes.len()..nodes.len() + defs.len()).collect());
            for (node, info) in defs {
                nodes.push(node);
                indexed.push(info);
            }
        }

        let family = |file_idx: usize| files[file_idx].language.family();
        let defs =
            || (indexed.iter().enumerate()).map(|(i, info)| (family(info.file_idx), info, i));
        let by_name = || name_index(defs().map(|(family, info, i)| (family, &*info.def.name, i)));
        let by_qualified = || {
            let top_level = defs().filter(|(_, info, _)| info.lexical_parent_range.is_none());
            name_index(top_level.map(|(family, info, i)| (family, &*info.def.qualified_name, i)))
        };
        let by_container_and_name = || {
            let mut methods = MethodIndex::default();
            for (family, info, i) in defs().filter(|(_, info, _)| info.kind == SymbolKind::Method) {
                if let Some(container) = info.container {
                    let methods = methods.of_mut(family).entry(container).or_default();
                    methods.entry(&*info.def.name).or_default().push(i);
                }
            }
            methods
        };
        let by_class_name = || {
            name_index(files.iter().enumerate().flat_map(|(file_idx, file)| {
                let methods = file_nodes[file_idx].iter().map(|&i| &indexed[i]);
                let methods = methods.filter(|info| info.kind == SymbolKind::Method);
                let mut classes: HashSet<&str> =
                    methods.filter_map(|info| info.container).collect();
                classes.extend(file.class_bases.keys().map(String::as_str));
                classes.extend(types_in(file, "").filter(|&ty| ty != "default"));
                (classes.into_iter()).map(move |class| (family(file_idx), class, file_idx))
            }))
        };
        let ((by_name, by_qualified), (by_container_and_name, by_class_name)) = rayon::join(
            || rayon::join(by_name, by_qualified),
            || rayon::join(by_container_and_name, by_class_name),
        );
        DefIndexes {
            nodes,
            indexed,
            file_nodes,
            by_name,
            by_qualified,
            by_container_and_name,
            by_class_name,
        }
    }

    /// Adds a synthetic `<module>` node to each file whose top-level calls need a caller.
    /// Returns the index of that node per file.
    fn add_module_nodes(
        &mut self,
        files: &'a [ExtractedFile],
        module_defs: &'a [RawDef; 2],
        enclosing: &[Vec<(usize, Option<usize>)>],
    ) -> Vec<Option<usize>> {
        let mut module_nodes = vec![None; files.len()];
        for (file_idx, file) in files.iter().enumerate() {
            let family = file.language.family();
            // An initializer like `(c.long)(0)` need not be a call at all.
            let enclosed = |call: &RawCall| {
                find_enclosing_def(&enclosing[file_idx], call.byte).is_some()
                    || call.slot.is_some() && !file.is_script
            };
            if !file.allow_module_entry || file.calls.iter().all(enclosed) {
                continue;
            }
            let qualified_name = format!("{}::<module>", file.path);
            module_nodes[file_idx] = Some(self.indexed.len());
            self.nodes.push(Node {
                id: format!("{qualified_name}:1"),
                name: "<module>".to_string(),
                qualified_name,
                kind: SymbolKind::Function,
                file: Some(file.path.clone()),
                line: 1,
                end_line: file.line_count,
                col: 1,
                signature: format!("<module {}>", file.path),
                is_entry_point: false,
                external: false,
            });
            self.indexed.push(IndexedNode {
                def: &module_defs[usize::from(file.is_script)],
                file_idx,
                file_path: &file.path,
                file_stem: module_stem(&file.path, family),
                container: None,
                module_scope: "",
                kind: SymbolKind::Function,
            });
        }
        module_nodes
    }
}

/// The nodes of the definitions of one file. Their ids start with its path, so they only have to
/// be told apart from each other.
fn index_file<'a>(
    file_idx: usize,
    file: &'a ExtractedFile,
    paths: &PathIndexes,
    includes: &IncludeIndex,
) -> Vec<(Node, IndexedNode<'a>)> {
    let family = file.language.family();
    let file_stem = module_stem(&file.path, family);
    let mut used_ids = HashSet::default();
    let index = |def: &'a RawDef| {
        let (kind, container, module_scope) = if family == LanguageFamily::CCpp {
            reclassify_ccpp_def(def, file_idx, &paths.ccpp_known_namespaces, includes)
        } else {
            (def.kind, def.container.as_deref(), &*def.module_scope)
        };
        let node = Node {
            id: make_unique_id(&file.path, def, &mut used_ids),
            name: def.name.clone(),
            qualified_name: def.qualified_name.clone(),
            kind,
            file: Some(file.path.clone()),
            line: def.line,
            end_line: def.end_line,
            col: def.col,
            signature: def.signature.clone(),
            is_entry_point: false,
            external: false,
        };
        let info = IndexedNode {
            def,
            file_idx,
            file_path: &file.path,
            file_stem,
            container,
            module_scope,
            kind,
        };
        (node, info)
    };
    file.defs.iter().map(index).collect()
}

/// Reclassifies a C++ out-of-line namespace function (`void app::outer() {}`) as a free function
/// ONLY when the full qualified prefix is a known declared `namespace` (and not a class declared
/// in the same file). Otherwise it stays a `Method` so macro-decorated classes keep their container.
fn reclassify_ccpp_def<'a>(
    def: &'a RawDef,
    file_idx: usize,
    known: &HashSet<String>,
    includes: &IncludeIndex,
) -> (SymbolKind, Option<&'a str>, &'a str) {
    let unchanged = (def.kind, def.container.as_deref(), &*def.module_scope);
    let (SymbolKind::Method, Some(class)) = (def.kind, def.container.as_deref()) else {
        return unchanged;
    };
    let qual_prefix = def.qualified_name.rsplit_once("::").map_or("", |(p, _)| p);
    let is_ctor_or_dtor = def.name == class || def.name.strip_prefix('~') == Some(class);
    if !qual_prefix.is_empty() && known.contains(qual_prefix) && !is_ctor_or_dtor {
        let class_scope = qual_prefix.rsplit_once("::").map_or("", |(ns, _)| ns);
        if !includes.declares_class(file_idx, class_scope, class) {
            return (SymbolKind::Function, None, qual_prefix);
        }
    }
    // Out-of-line method `void app::Widget::draw()` inherits its enclosing namespace (`app`)
    // for unqualified lookups inside the method body.
    let mut scope = unchanged.2;
    let mut cur = qual_prefix
        .strip_suffix(class)
        .and_then(|p| p.strip_suffix("::"));
    while let Some(ns) = cur.filter(|ns| !ns.is_empty()) {
        if known.contains(ns) {
            if ns.len() > scope.len() {
                scope = ns;
            }
            break;
        }
        cur = Some(ns.rsplit_once("::").map_or("", |(p, _)| p));
    }
    (def.kind, def.container.as_deref(), scope)
}

/// The types, classes and objects `file` declares directly in `scope` (`""` is the top level).
fn types_in<'f>(file: &'f ExtractedFile, scope: &str) -> impl Iterator<Item = &'f str> {
    let types = file.defined_types.get(scope);
    types.into_iter().flatten().map(String::as_str)
}

fn declares_type_in(file: &ExtractedFile, scope: &str, name: &str) -> bool {
    let types = file.defined_types.get(scope);
    types.is_some_and(|types| types.contains(name))
}

/// The C/C++ namespaces `file` declares; the extractor stores them in `defined_types` under a
/// reserved key.
fn declared_namespaces(file: &ExtractedFile) -> impl Iterator<Item = &str> {
    types_in(file, "__ns__")
}

/// Whether `file` declares the Odin procedure or Lua local `name` visible to that file only; the
/// extractors store these in `defined_types` under a reserved key.
fn declares_file_private(file: &ExtractedFile, name: &str) -> bool {
    declares_type_in(file, FILE_PRIVATE, name)
}

/// Whether `file` marks the Odin procedure `name` as `@(builtin)`.
fn declares_odin_builtin(file: &ExtractedFile, name: &str) -> bool {
    declares_type_in(file, BUILTIN, name)
}

fn external_node(call: &RawCall, id: String, label: String) -> Node {
    Node {
        id,
        name: call.callee_name.clone(),
        qualified_name: label.clone(),
        kind: SymbolKind::External,
        file: None,
        line: 0,
        end_line: 0,
        col: 0,
        signature: label,
        is_entry_point: false,
        external: true,
    }
}

/// Resolves every call of one file into deduplicated edges, the external nodes they need, and
/// the project nodes that were called by a different node (for entry-point detection).
fn resolve_file_calls(
    ctx: &ResolverCtx,
    file_idx: usize,
    enclosing: &EnclosingTable,
    module_node: Option<usize>,
) -> FileResult {
    let file = &ctx.files[file_idx];
    let indexed = ctx.indexed;
    let mut edges: Vec<Edge> = Vec::new();
    let mut externals: Vec<Node> = Vec::new();
    let mut called: Vec<usize> = Vec::new();
    let mut seen_edges: HashSet<(usize, usize, usize, usize)> = HashSet::default();
    let mut seen_external: HashMap<String, usize> = HashMap::default();
    let mut found_at = None;
    for call in &file.calls {
        if call.slot.is_none() && ctx.is_odin_conversion(file, call) {
            continue;
        }
        let Some(caller_key) = find_enclosing_def(enclosing, call.byte).or(module_node) else {
            continue;
        };
        let site = ctx.call_site(file_idx, call, Some(caller_key));
        let (resolved, known_external_import) = ctx.resolve_call(&site);
        // `(c.long)(x)` and `f[int](x)` look the same as calls through a field or a table.
        if resolved.is_empty() && call.slot.is_some() {
            continue;
        }
        // Go records `table[key](x)` as both, the table first.
        let place = Some((call.line, call.col));
        if resolved.is_empty() && !known_external_import && found_at == place {
            continue;
        }
        if call.slot.is_some() {
            found_at = place;
        }
        let mut push = |callee_key: usize, callee_id: &str, confidence| {
            if seen_edges.insert((caller_key, callee_key, call.line, call.col)) {
                if callee_key != caller_key && callee_key < indexed.len() {
                    called.push(callee_key);
                }
                edges.push(Edge {
                    caller_id: ctx.nodes[caller_key].id.clone(),
                    callee_id: callee_id.to_string(),
                    file: file.path.clone(),
                    line: call.line,
                    col: call.col,
                    confidence,
                });
            }
        };

        if resolved.is_empty() {
            let label = format_external_label(call, known_external_import);
            let ext_id = format!("ext::{label}");
            // Externals are keyed past the project nodes so they never collide with them.
            let ext_key = *seen_external.entry(ext_id.clone()).or_insert_with(|| {
                externals.push(external_node(call, ext_id.clone(), label));
                indexed.len() + externals.len() - 1
            });
            push(ext_key, &ext_id, Confidence::External);
        } else {
            for (target_idx, confidence) in resolved {
                push(target_idx, &ctx.nodes[target_idx].id, confidence);
            }
        }
    }
    edges.sort_unstable_by(by_place);
    (edges, externals, called)
}

/// The order of the edges in the output. No two are equal: they are deduplicated per caller.
fn by_place(a: &Edge, b: &Edge) -> Ordering {
    fn key(e: &Edge) -> (&str, &str, usize, usize, &str) {
        (&e.caller_id, &e.file, e.line, e.col, &e.callee_id)
    }
    key(a).cmp(&key(b))
}

/// Nodes called by nothing (or `main`), falling back to exported nodes, then to all of them;
/// ordered `main` first, then exported, then by position.
fn entry_point_indices(indexed: &[IndexedNode], has_incoming: &[bool]) -> Vec<usize> {
    let all = 0..indexed.len();
    let mut entries: Vec<usize> = (all.clone())
        .filter(|&i| indexed[i].is_main || !has_incoming[i])
        .collect();
    if entries.is_empty() {
        entries = all.clone().filter(|&i| indexed[i].is_exported).collect();
    }
    if entries.is_empty() {
        entries = all.collect();
    }
    entries.sort_by(|&a, &b| {
        let (ia, ib) = (&indexed[a], &indexed[b]);
        ib.is_main
            .cmp(&ia.is_main)
            .then_with(|| ib.is_exported.cmp(&ia.is_exported))
            .then_with(|| ia.file_path.cmp(ib.file_path))
            .then_with(|| ia.line.cmp(&ib.line))
            .then_with(|| ia.col.cmp(&ib.col))
    });
    entries
}

pub fn resolve_graph(
    files: &[ExtractedFile],
    rust_ws: &RustWorkspaceInfo,
) -> (Vec<Node>, Vec<Edge>, Vec<String>) {
    let mut paths = PathIndexes::build(files, rust_ws);
    infer_rust_explicit_roots(
        files,
        &mut paths.rust_contexts,
        &paths.by_file_path,
        &paths.by_module_path,
    );
    let (rust_path_attr_map, rust_path_attr_names) = build_rust_path_attrs(files, &paths);
    // What the code outside any function belongs to. A script's top level is where it starts;
    // elsewhere initializers only run before the real `main`, which must stay the first entry point.
    let module_defs = [false, true].map(|is_main| RawDef {
        line: 1,
        col: 1,
        is_exported: true,
        is_main,
        end_byte: usize::MAX,
        ..Default::default()
    });
    let mut defs = DefIndexes::build(files, &paths);

    let enclosing: Vec<Vec<(usize, Option<usize>)>> = defs
        .file_nodes
        .par_iter()
        .map(|nodes| enclosing_table(nodes, &defs.indexed))
        .collect();
    let module_nodes = defs.add_module_nodes(files, &module_defs, &enclosing);
    let file_indexes: Vec<FileIndex> = (files.par_iter().zip(&defs.file_nodes))
        .map(|(file, nodes)| FileIndex::build(file, nodes, &defs.indexed))
        .collect();

    let rust_memos = RustMemos::default();
    let csharp = CsharpTypes::build(files, defs.by_class_name.of(LanguageFamily::CSharp));
    let by_type_fields = name_index(files.iter().enumerate().flat_map(|(file_idx, file)| {
        let types = file.type_fields.keys();
        types.map(move |ty| (file.language.family(), ty.as_str(), file_idx))
    }));
    let go_files = files.iter().enumerate();
    let go_files = go_files.filter(|(_, file)| file.language == Language::Go);
    let by_go_field = name_index(go_files.flat_map(|(file_idx, file)| {
        let fields = file.type_fields.values().flatten();
        fields.map(move |field| (LanguageFamily::Go, field.as_str(), file_idx))
    }));
    let stored = OnceLock::new();
    // One context per pool thread, so each thread's depth-0 memo cache lives across all its files.
    let make_ctx = || ResolverCtx {
        files,
        nodes: &defs.nodes,
        indexed: &defs.indexed,
        file_nodes: &defs.file_nodes,
        file_indexes: &file_indexes,
        by_name: &defs.by_name,
        by_qualified: &defs.by_qualified,
        by_container_and_name: &defs.by_container_and_name,
        by_module_path: &paths.by_module_path,
        by_file_path: &paths.by_file_path,
        by_class_name: &defs.by_class_name,
        python_packages: &paths.python_packages,
        go_packages: &paths.go_packages,
        go_dir_files: &paths.go_dir_files,
        odin_dir_files: &paths.odin_dir_files,
        odin_aliases: &paths.odin_aliases,
        go_modules: &rust_ws.go_modules,
        includes: IncludeIndex::new(files, &paths),
        rust_contexts: &paths.rust_contexts,
        rust_aliased_names: &paths.rust_aliased_names,
        rust_imported_names: &paths.rust_imported_names,
        rust_module_names: &paths.rust_module_names,
        rust_crates: &rust_ws.crate_srcs,
        rust_path_attr_map: &rust_path_attr_map,
        rust_path_attr_names: &rust_path_attr_names,
        rust_memos: &rust_memos,
        csharp: &csharp,
        csharp_overrides: RefCell::default(),
        external_import_cache: RefCell::new(HashMap::default()),
        import_lookups: RefCell::default(),
        by_type_fields: &by_type_fields,
        fields_by_position: RefCell::default(),
        by_go_field: &by_go_field,
        go_visible_fields: RefCell::default(),
        stored: &stored,
    };
    let workers: Vec<Mutex<ResolverCtx>> = (0..rayon::current_num_threads().max(1))
        .map(|_| Mutex::new(make_ctx()))
        .collect();
    // A thread only ever locks its own slot, so this never blocks.
    let worker = || {
        let slot = rayon::current_thread_index().unwrap_or(0) % workers.len();
        workers[slot].lock().unwrap()
    };
    let stored_by_file: Vec<Vec<(Slot, usize)>> = (0..files.len())
        .into_par_iter()
        .map(|file_idx| worker().functions_stored_by(file_idx, &enclosing[file_idx]))
        .collect();
    let mut functions = StoredFunctions::default();
    for (file_idx, found) in stored_by_file.into_iter().enumerate() {
        let places = functions.of_mut(files[file_idx].language.family());
        for (slot, target) in found {
            let shared = worker().shared_key(file_idx, &slot);
            let functions = places.entry(slot).or_default();
            functions.extend([(file_idx, target), (shared, target)]);
        }
    }
    let places = functions.0.iter_mut().flat_map(HashMap::values_mut);
    places.for_each(|functions| {
        functions.sort_unstable();
        functions.dedup();
    });
    let _ = stored.set(functions);
    let per_file: Vec<FileResult> = (0..files.len())
        .into_par_iter()
        .map(|file_idx| {
            let ctx = worker();
            resolve_file_calls(&ctx, file_idx, &enclosing[file_idx], module_nodes[file_idx])
        })
        .collect();

    let mut external_nodes: BTreeMap<String, Node> = BTreeMap::new();
    let count = per_file.iter().map(|(edges, ..)| edges.len()).sum();
    let mut edges: Vec<Edge> = Vec::with_capacity(count);
    let mut has_incoming = vec![false; defs.indexed.len()];
    for (file_edges, file_externals, called) in per_file {
        edges.extend(file_edges);
        for idx in called {
            has_incoming[idx] = true;
        }
        for node in file_externals {
            external_nodes.entry(node.id.clone()).or_insert(node);
        }
    }

    // Nearly in order already, which makes this cheap: files are, and so are the edges of each.
    edges.par_sort_by(by_place);

    // Freeing millions of small strings takes longer than exiting with them still allocated.
    forget(workers);
    forget((file_indexes, csharp));
    let mut nodes = std::mem::take(&mut defs.nodes);
    let mut entry_points = Vec::new();
    for idx in entry_point_indices(&defs.indexed, &has_incoming) {
        nodes[idx].is_entry_point = true;
        entry_points.push(nodes[idx].id.clone());
    }
    nodes.extend(external_nodes.into_values());
    forget((
        defs,
        paths,
        enclosing,
        rust_memos,
        by_type_fields,
        by_go_field,
        stored,
    ));
    (nodes, edges, entry_points)
}

/// Matches for a call, and whether the callee is a known external import.
type Resolution = (Vec<(usize, Confidence)>, bool);

/// Everything the resolution rules need to know about one call site.
struct CallSite<'c> {
    file_idx: usize,
    file: &'c ExtractedFile,
    family: LanguageFamily,
    call: &'c RawCall,
    container: Option<&'c str>,
    mod_scope: &'c str,
}

/// Like `tag_matches`, but `None` when there are no hits so rules can be chained.
fn some_tagged(hits: Vec<usize>, confidence: Confidence) -> Option<Vec<(usize, Confidence)>> {
    (!hits.is_empty()).then(|| tag_matches(hits, confidence))
}

fn exact(hits: Vec<usize>) -> Option<Resolution> {
    some_tagged(hits, Confidence::Exact).map(|matches| (matches, false))
}

fn external_import() -> Resolution {
    (Vec::new(), true)
}

fn import_resolution(lookup: ImportLookup) -> Option<Resolution> {
    match lookup {
        ImportLookup::Matched(matches) => Some((matches, false)),
        ImportLookup::ExternalImport => Some(external_import()),
        ImportLookup::NotImported => None,
    }
}

/// Name-only guesses are trusted only when at most `MAX_HEURISTIC_TARGETS` definitions
/// qualify; with more the call is too ambiguous. Stops reading candidates early.
fn capped_heuristic(candidates: impl Iterator<Item = usize>) -> Vec<(usize, Confidence)> {
    let hits: Vec<usize> = candidates.take(MAX_HEURISTIC_TARGETS + 1).collect();
    if hits.len() > MAX_HEURISTIC_TARGETS {
        return Vec::new();
    }
    tag_matches(hits, Confidence::Heuristic)
}

fn heuristic(hits: Vec<(usize, Confidence)>) -> Option<Resolution> {
    (!hits.is_empty()).then_some((hits, false))
}

struct ResolverCtx<'a> {
    files: &'a [ExtractedFile],
    nodes: &'a [Node],
    indexed: &'a [IndexedNode<'a>],
    file_nodes: &'a [Vec<usize>],
    file_indexes: &'a [FileIndex<'a>],
    by_name: &'a NameIndex<'a>,
    by_qualified: &'a NameIndex<'a>,
    by_container_and_name: &'a MethodIndex<'a>,
    by_module_path: &'a HashMap<(LanguageFamily, String), Vec<usize>>,
    by_file_path: &'a HashMap<String, usize>,
    by_class_name: &'a NameIndex<'a>,
    python_packages: &'a HashSet<String>,
    go_packages: &'a HashMap<PackageKey, Vec<usize>>,
    go_dir_files: &'a HashMap<String, Vec<usize>>,
    odin_dir_files: &'a HashMap<String, Vec<usize>>,
    odin_aliases: &'a HashMap<(PackageKey, String), Vec<(usize, usize)>>,
    go_modules: &'a [(String, String)],
    includes: IncludeIndex<'a>,
    rust_contexts: &'a [Option<RustCrateContext>],
    rust_aliased_names: &'a HashSet<String>,
    /// The names Rust `use` declarations bind (globs bind none) and the last segments of module
    /// paths, `#[path]` modules included: a name in neither can be neither a re-exported module
    /// nor an external import.
    rust_imported_names: &'a HashSet<String>,
    rust_module_names: &'a HashSet<String>,
    rust_crates: &'a HashMap<String, String>,
    /// Precomputed `(file_idx, inline_scope, mod_name) -> RustPathAttrEntry` for Rust `mod`
    /// declarations with `#[path = "..."]` / `#[cfg_attr(..., path = "...")]` attributes.
    rust_path_attr_map: &'a HashMap<VisitKey, RustPathAttrEntry>,
    /// Set of module names that have any `#[path]` declaration anywhere in the project (O(1) fast gate).
    rust_path_attr_names: &'a HashSet<String>,
    /// Memo tables that depend on their key alone, shared by all threads.
    rust_memos: &'a RustMemos,
    /// Memoizes `(file_idx, scope, sym) -> bool` for `scope_has_external_named_import` at depth 0.
    external_import_cache: RefCell<HashMap<VisitKey, bool>>,
    /// Memoizes what a call resolves to through the imports of its file: by binding and path in
    /// Lua, by module scope and path in Rust and Python.
    import_lookups: RefCell<HashMap<(usize, usize, String), ImportLookup>>,
    csharp: &'a CsharpTypes<'a>,
    /// Memoizes what implements or overrides a C# method.
    csharp_overrides: RefCell<HashMap<usize, Vec<usize>>>,
    /// Files by the types whose fields they list.
    by_type_fields: &'a NameIndex<'a>,
    /// Memoizes what the field at a position of a type is called.
    fields_by_position: RefCell<HashMap<(LanguageFamily, String, usize), Vec<Slot>>>,
    /// Files by the names of the struct fields they declare.
    by_go_field: &'a NameIndex<'a>,
    /// Memoizes whether a Go file may see a struct with a field of that name.
    go_visible_fields: RefCell<HashMap<(usize, String), bool>>,
    /// Empty while the functions that belong in it are being resolved.
    stored: &'a OnceLock<StoredFunctions>,
}

impl<'a> ResolverCtx<'a> {
    /// `call` in file `file_idx`, made by the definition `caller` if it is inside one.
    fn call_site(&self, file_idx: usize, call: &'a RawCall, caller: Option<usize>) -> CallSite<'a> {
        let file = &self.files[file_idx];
        let caller = caller.map(|i| &self.indexed[i]);
        CallSite {
            file_idx,
            file,
            family: file.language.family(),
            call,
            container: caller.and_then(|c| c.container),
            mod_scope: caller.map_or("", |c| c.module_scope),
        }
    }

    /// Project-wide definitions called `name`.
    fn named(&self, family: LanguageFamily, name: &str) -> &'a [usize] {
        let found = self.by_name.of(family).get(name);
        found.map_or(&[], Vec::as_slice)
    }

    /// Project-wide top-level definitions with this exact qualified name.
    fn qualified(&self, family: LanguageFamily, qualified_name: &str) -> &'a [usize] {
        let found = self.by_qualified.of(family).get(qualified_name);
        found.map_or(&[], Vec::as_slice)
    }

    /// Project-wide methods called `name` on the type or class `container`.
    fn methods_named(&self, family: LanguageFamily, container: &str, name: &str) -> &'a [usize] {
        let methods = self.by_container_and_name.of(family).get(container);
        let found = methods.and_then(|methods| methods.get(name));
        found.map_or(&[], Vec::as_slice)
    }

    /// Files whose normalized module path is `module_path`.
    fn module_files(&self, family: LanguageFamily, module_path: &str) -> &'a [usize] {
        let found = self.by_module_path.get(&(family, module_path.to_string()));
        found.map_or(&[], Vec::as_slice)
    }

    /// Files that declare a class or type called `class_name`.
    fn class_files(&self, family: LanguageFamily, class_name: &str) -> &'a [usize] {
        let found = self.by_class_name.of(family).get(class_name);
        found.map_or(&[], Vec::as_slice)
    }

    /// Definitions called `name` in file `fidx`, in source order.
    fn named_in(&self, fidx: usize, name: &str) -> &'a [usize] {
        self.file_indexes[fidx]
            .names
            .get(name)
            .map_or(&[], Vec::as_slice)
    }

    /// Definitions called `name` in any of `files` (ascending): walks whichever is shorter, the
    /// files or the project-wide definitions of that name.
    fn named_in_files<'s>(
        &'s self,
        family: LanguageFamily,
        files: &'s [usize],
        name: &'s str,
    ) -> impl Iterator<Item = usize> + 's {
        let all = self.named(family, name);
        let (all, per_file) = if all.len() < files.len() {
            (all, &[][..])
        } else {
            (&[][..], files)
        };
        let in_files = |i: &usize| files.binary_search(&self.indexed[*i].file_idx).is_ok();
        let from_files = per_file.iter().flat_map(|&f| self.named_in(f, name));
        (all.iter().copied().filter(in_files)).chain(from_files.copied())
    }

    /// Methods called `name` of class `class` defined in file `fidx`, in source order.
    fn methods_in<'s>(
        &'s self,
        fidx: usize,
        name: &str,
        class: &'s str,
    ) -> impl Iterator<Item = usize> + 's {
        let indexed = self.indexed;
        let methods = self.named_in(fidx, name).iter().copied();
        methods.filter(move |&i| indexed[i].is_method_of(class))
    }

    /// Package-level definitions called `name` in file `fidx`: no methods, nothing nested.
    fn package_level_named(&self, fidx: usize, name: &str) -> impl Iterator<Item = usize> + 'a {
        let indexed = self.indexed;
        let defs = self.named_in(fidx, name).iter().copied();
        defs.filter(move |&i| indexed[i].is_package_level())
    }

    /// Rust crate directory of file `fidx` ("" when unknown).
    fn crate_dir(&self, fidx: usize) -> &str {
        let ctx = self.rust_contexts[fidx].as_ref();
        ctx.map_or("", |c| c.crate_dir.as_str())
    }

    /// Crate directory of the file defining `info`, if that file is known.
    fn node_crate_dir(&self, info: &IndexedNode) -> Option<&str> {
        let fidx = self.by_file_path.get(info.file_path)?;
        Some(self.crate_dir(*fidx))
    }

    /// Files of the Go package (same directory and package name) `file` belongs to.
    fn go_package_files(&self, file: &ExtractedFile) -> &'a [usize] {
        let files = self.go_packages.get(&go_package_key(file));
        files.map_or(&[], Vec::as_slice)
    }

    /// Project-wide candidates must be reachable from the call: C/C++ ones through headers, Lua
    /// ones without being a local of another file or of a function.
    fn visible_from(&self, i: usize, site: &CallSite) -> bool {
        let info = &self.indexed[i];
        info.file_idx == site.file_idx
            || match site.family {
                LanguageFamily::CCpp => info.is_exported,
                LanguageFamily::Lua => info.is_exported && info.lexical_parent_range.is_none(),
                _ => true,
            }
    }

    /// Resolves one call: through where its function is stored, what is known of its name, or
    /// project-wide guesses.
    fn resolve_call(&self, site: &CallSite<'a>) -> Resolution {
        if let Some(call) = &site.call.csharp {
            let found = self.resolve_csharp_call(site, call);
            return self.or_stored_in_csharp(site, call, found);
        }
        if let Some(found) = self.resolve_stored_call(site) {
            return found;
        }
        // `self.f()` may have been guessed from the methods of other classes.
        let qual = site.call.qualifier.as_deref();
        let is_self = matches!(qual, Some("self" | "cls" | "this"));
        let is_guess = |hits: &[(usize, Confidence)]| {
            hits.is_empty() || is_self && hits.iter().all(|&(_, c)| c == Confidence::Heuristic)
        };
        let found = match self.resolve_known(site) {
            Some((hits, external)) if external || !is_guess(&hits) => return (hits, external),
            Some(found) => found,
            None => self.resolve_project_wide(site),
        };
        self.or_stored_in_field(site, found.0)
    }

    /// The language-independent ladder: receiver rules, explicit paths, same-file scope, imports
    /// and builtins.
    fn resolve_known(&self, site: &CallSite<'a>) -> Option<Resolution> {
        if let Some(call) = &site.call.csharp {
            return Some(self.resolve_csharp_call(site, call));
        }
        self.resolve_receiver_call(site)
            .or_else(|| self.resolve_explicit_path(site))
            .or_else(|| self.or_lua_bindings(site, self.resolve_in_same_file(site)?))
            .or_else(|| import_resolution(self.resolve_via_imports(site)))
            .or_else(|| is_builtin_call(site).then(external_import))
            .or_else(|| self.resolve_rust_unimported_path(site))
    }

    /// `self.f()` / `Self::f()` / `super.f()`, and every Rust `.method()` call.
    fn resolve_receiver_call(&self, site: &CallSite) -> Option<Resolution> {
        let call = site.call;
        let qual = call.qualifier.as_deref();
        let is_self = match qual {
            Some("self" | "cls" | "this") => call.is_method_call,
            Some("Self") => !call.is_method_call,
            _ => false,
        };
        let hits = if is_self {
            self.resolve_self_call(site)
        } else if call.is_method_call && qual == Some("super") {
            self.resolve_super_method(site)
        } else if call.is_method_call && site.family == LanguageFamily::Rust {
            self.heuristic_method_fallback(site)
        } else {
            return None;
        };
        Some((hits, false))
    }

    /// Explicit stdlib / module paths: C++ `std::` and `::f()`, Rust `std::`, `crate::`, `self::`.
    fn resolve_explicit_path(&self, site: &CallSite) -> Option<Resolution> {
        let call = site.call;
        let qual = call.qualifier.as_deref().filter(|_| !call.is_method_call)?;
        match site.family {
            LanguageFamily::CCpp if qual == "::" => Some(self.resolve_ccpp_global_call(site)),
            LanguageFamily::CCpp => {
                let clean = qual.strip_prefix("::").unwrap_or(qual);
                let is_std = clean == "std" || clean.starts_with("std::");
                is_std.then(external_import)
            }
            LanguageFamily::Rust if is_rust_stdlib_path(qual) => Some(external_import()),
            LanguageFamily::Rust if is_rust_relative_or_crate_path(qual) => {
                let (matches, confidence) = self.resolve_rust_module_path(
                    site.file_idx,
                    qual,
                    &call.callee_name,
                    site.mod_scope,
                );
                Some((tag_matches(matches, confidence), false))
            }
            _ => None,
        }
    }

    /// Definitions reachable without an import: lexical scope, class members, same package.
    fn resolve_in_same_file(&self, site: &CallSite) -> Option<Resolution> {
        let call = site.call;
        if call.qualifier.is_none() && !call.is_method_call {
            return self.resolve_unqualified_in_file(site);
        }
        let qual = call.qualifier.as_deref()?;
        if site.family == LanguageFamily::JsTs && call.is_constructor_call {
            return None;
        }
        exact(self.same_file_qualified(site, qual))
    }

    fn resolve_unqualified_in_file(&self, site: &CallSite) -> Option<Resolution> {
        let (file_idx, family, call) = (site.file_idx, site.family, site.call);
        let name = call.callee_name.as_str();
        if call.is_constructor_call {
            let ctors = match family {
                LanguageFamily::JsTs => self.same_file_jsts_constructor(file_idx, name),
                LanguageFamily::CCpp => self.same_file_ccpp_constructor(file_idx, name),
                _ => Vec::new(),
            };
            if let Some(found) = exact(ctors) {
                return Some(found);
            }
            // A same-file function of that name (`function Ctor` next to `Ctor.make = ...`) is
            // still the constructor.
            if family == LanguageFamily::JsTs
                && self.file_declares_type(file_idx, name)
                && !(self.same_file_in_scope(site))
                    .iter()
                    .any(|&i| self.indexed[i].qualified_name == *name)
            {
                return Some((Vec::new(), false));
            }
        }
        if family == LanguageFamily::CCpp && !call.is_constructor_call {
            // Inside a class method, members and base classes win over enclosing and global free
            // functions; then each enclosing namespace is searched in this file and its headers.
            if let Some(container) = site.container {
                let members = exact(self.resolve_ccpp_member_call(file_idx, name, container));
                let bases = || exact(self.resolve_in_bases(file_idx, family, container, name));
                if let Some(found) = members.or_else(bases) {
                    return Some(found);
                }
            }
            if let Some(found) = import_resolution(self.resolve_ccpp_unqualified_in_scopes(site)) {
                return Some(found);
            }
            if let Some(found) = exact(self.same_file_ccpp_constructor(file_idx, name)) {
                return Some(found);
            }
        } else if let Some(found) = exact(self.same_file_in_scope(site)) {
            return Some(found);
        }
        let others = match family {
            // All files in the same directory and `package` share one namespace.
            LanguageFamily::Go | LanguageFamily::Odin => {
                self.same_go_package_fn(file_idx, site.file, name)
            }
            LanguageFamily::JsTs if !call.is_constructor_call && is_upper_callee(call) => {
                self.same_file_jsts_component_class(file_idx, name)
            }
            LanguageFamily::Python => self.same_file_constructor(file_idx, name),
            _ => Vec::new(),
        };
        exact(others)
    }

    /// Rust local child module / inline module / workspace crate paths used without a `use`.
    fn resolve_rust_unimported_path(&self, site: &CallSite) -> Option<Resolution> {
        let call = site.call;
        let qual = call.qualifier.as_deref().filter(|_| !call.is_method_call)?;
        if site.family != LanguageFamily::Rust {
            return None;
        }
        let mut visited = HashSet::default();
        let (hits, confidence) = self.resolve_rust_unprefixed_path(
            site.file_idx,
            qual,
            &call.callee_name,
            site.mod_scope,
            0,
            &mut visited,
        );
        some_tagged(hits, confidence).map(|matches| (matches, false))
    }

    /// Last resort: project-wide guesses by name. Everything found here is `Heuristic`.
    fn resolve_project_wide(&self, site: &CallSite) -> Resolution {
        let (call, family) = (site.call, site.family);
        let name = call.callee_name.as_str();
        let qual = call.qualifier.as_deref();
        if call.is_constructor_call && matches!(family, LanguageFamily::JsTs | LanguageFamily::CCpp)
        {
            let ctor_name = if family == LanguageFamily::JsTs {
                "constructor"
            } else {
                name
            };
            let ctors = self.methods_named(family, name, ctor_name);
            return (capped_heuristic(ctors.iter().copied()), false);
        }
        if let Some(qual) = qual {
            let hits = self.qualified_project_matches(site, qual);
            if let Some(found) = some_tagged(hits, Confidence::Heuristic) {
                return (found, false);
            }
        }
        if call.is_method_call {
            return (self.heuristic_method_fallback(site), false);
        }
        if qual.is_some() {
            return (Vec::new(), false);
        }
        let free_fns = self.named(family, name).iter().copied().filter(|&i| {
            let info = &self.indexed[i];
            info.is_package_level() && !info.is_export_only && self.visible_from(i, site)
        });
        let hits = capped_heuristic(free_fns);
        if let Some(found) = heuristic(hits) {
            return found;
        }
        if family == LanguageFamily::Python {
            // Project-wide class constructor.
            let ctors = self.methods_named(family, name, "__init__");
            return (capped_heuristic(ctors.iter().copied()), false);
        }
        (Vec::new(), false)
    }

    /// Single-segment `Type::method` / `Class.method` / `module.fn` matches anywhere in the project.
    fn qualified_project_matches(&self, site: &CallSite, qual: &str) -> Vec<usize> {
        let (call, family) = (site.call, site.family);
        let name = call.callee_name.as_str();
        let plain = !qual.contains("::") && !qual.contains('.');
        if family == LanguageFamily::Lua && is_own_lua_table(site.file, qual) {
            return Vec::new();
        }
        let mut hits: Vec<usize> = Vec::new();
        if plain {
            for sep in ["::", "."] {
                hits.extend(self.qualified(family, &format!("{qual}{sep}{name}")));
            }
            hits.extend(self.methods_named(family, qual, name));
            hits.retain(|&i| self.visible_from(i, site));
        }
        if !call.is_method_call && family != LanguageFamily::Rust {
            let free_fns = self.named(family, name).iter().copied().filter(|&i| {
                let info = &self.indexed[i];
                info.is_package_level()
                    && if plain {
                        info.file_stem == qual
                    } else {
                        path_matches_hint(info.file_path, qual, family)
                    }
                    && self.visible_from(i, site)
            });
            // Candidates are in index order, so only the first few can survive `tag_matches`.
            hits.extend(free_fns.take(MAX_HEURISTIC_TARGETS));
        }
        hits
    }

    /// Any method of that name in the project.
    fn heuristic_method_fallback(&self, site: &CallSite) -> Vec<(usize, Confidence)> {
        let named = self
            .named(site.family, &site.call.callee_name)
            .iter()
            .copied();
        let hits = capped_heuristic(named.filter(|&i| self.indexed[i].kind == SymbolKind::Method));
        if site.family == LanguageFamily::Lua {
            return self.likely_lua_methods(site, hits);
        }
        hits
    }

    fn resolve_self_call(&self, site: &CallSite) -> Vec<(usize, Confidence)> {
        if let Some(container) = site.container {
            if let Some(hits) = self.self_call_in_container(site, container) {
                return hits;
            }
        }
        if site.family != LanguageFamily::Rust {
            return self.heuristic_method_fallback(site);
        }
        // Rust `self.method()` / `Self::method()` stays inside the same crate (prevents derived
        // `Self::default()` / `self.clone()` in crate X from linking to crate Y).
        let crate_dir = self.crate_dir(site.file_idx);
        let named = self
            .named(site.family, &site.call.callee_name)
            .iter()
            .copied();
        capped_heuristic(named.filter(|&i| {
            let info = &self.indexed[i];
            info.kind == SymbolKind::Method && self.node_crate_dir(info) == Some(crate_dir)
        }))
    }

    /// Methods of `container` (or its bases) that `self.f()` inside `container` can refer to.
    fn self_call_in_container(
        &self,
        site: &CallSite,
        container: &str,
    ) -> Option<Vec<(usize, Confidence)>> {
        let (file_idx, family, call) = (site.file_idx, site.family, site.call);
        let name = call.callee_name.as_str();
        // Same file, same container, same module scope.
        let same_scope = self.named_in(file_idx, name).iter().copied().filter(|&i| {
            let info = &self.indexed[i];
            (info.kind == SymbolKind::Method || info.is_export_only)
                && info.container == Some(container)
                && info.module_scope == site.mod_scope
        });
        if let Some(hits) = some_tagged(same_scope.collect(), Confidence::Exact) {
            return Some(hits);
        }
        if family == LanguageFamily::JsTs && container == "module.exports" {
            if let Some(hits) = self.jsts_exported_symbol(file_idx, name) {
                return Some(tag_matches(hits, Confidence::Exact));
            }
        }
        let siblings = match family {
            LanguageFamily::Rust => return self.rust_self_call_in_container(site, container),
            LanguageFamily::Go => self.go_sibling_methods(site, container),
            LanguageFamily::CCpp => self.resolve_ccpp_member_call(file_idx, name, container),
            _ => Vec::new(),
        };
        if let Some(hits) = some_tagged(siblings, Confidence::Exact) {
            return Some(hits);
        }
        if family == LanguageFamily::Lua {
            return None;
        }
        some_tagged(
            self.resolve_in_bases(file_idx, family, container, name),
            Confidence::Exact,
        )
    }

    /// Rust: other inline modules of the same file, then split `impl` blocks of the same crate.
    fn rust_self_call_in_container(
        &self,
        site: &CallSite,
        container: &str,
    ) -> Option<Vec<(usize, Confidence)>> {
        let (file, name) = (site.file, site.call.callee_name.as_str());
        // If the caller's scope declares the type, match non-declaring scopes (`"" -> mod imp`);
        // if it does NOT (`mod imp`), match the nearest declaring ancestor scope (`""`) or other
        // non-declaring scopes, while excluding rival mock scopes.
        let declares = |scope: &str| declares_type_in(file, scope, container);
        let caller_declares = declares(site.mod_scope);
        let home_scope = find_rust_type_home_scope(file, site.mod_scope, container);
        let other_scope = self
            .named_in(site.file_idx, name)
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.kind == SymbolKind::Method
                    && info.container == Some(container)
                    && info.module_scope != site.mod_scope
                    && (!declares(info.module_scope)
                        || (!caller_declares && home_scope.as_deref() == Some(info.module_scope)))
            });
        if let Some(hits) = some_tagged(other_scope.collect(), Confidence::Heuristic) {
            return Some(hits);
        }
        // Split impl blocks across files in the SAME Cargo crate.
        let crate_dir = self.crate_dir(site.file_idx);
        let cross_file = self
            .methods_named(site.family, container, name)
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.file_path != file.path
                    && info.module_scope.is_empty()
                    && self.node_crate_dir(info) == Some(crate_dir)
            });
        some_tagged(cross_file.collect(), Confidence::Heuristic)
    }

    fn resolve_super_method(&self, site: &CallSite) -> Vec<(usize, Confidence)> {
        let Some(container) = site.container else {
            return Vec::new();
        };
        let name = &site.call.callee_name;
        tag_matches(
            self.resolve_in_bases(site.file_idx, site.family, container, name),
            Confidence::Exact,
        )
    }

    /// Methods called `method_name` on the base classes of `start_class` (nearest definitions only).
    fn resolve_in_bases(
        &self,
        origin_file_idx: usize,
        family: LanguageFamily,
        start_class: &str,
        method_name: &str,
    ) -> Vec<usize> {
        let mut visited: HashSet<(usize, String)> = HashSet::default();
        visited.insert((origin_file_idx, start_class.to_string()));

        let mut queue: Vec<(usize, String)> = Vec::new();
        self.enqueue_bases(origin_file_idx, family, start_class, &mut queue);

        let mut results: BTreeSet<usize> = BTreeSet::new();
        while let Some(item) = queue.pop() {
            if !visited.insert(item.clone()) {
                continue;
            }
            let (cls_file_idx, cls_name) = item;
            let local: Vec<usize> = self
                .methods_in(cls_file_idx, method_name, &cls_name)
                .collect();
            if local.is_empty() {
                self.enqueue_bases(cls_file_idx, family, &cls_name, &mut queue);
            } else {
                results.extend(local);
            }
        }
        results.into_iter().collect()
    }

    /// Files whose `class_bases` can tell us the bases of `class_name`: this file, or for C++ and
    /// Go (out-of-line methods, split-file structs) a paired header or sibling file.
    fn base_sources(
        &self,
        file_idx: usize,
        family: LanguageFamily,
        class_name: &str,
    ) -> Vec<(usize, &'a Vec<String>)> {
        let file = &self.files[file_idx];
        if let Some(bases) = file.class_bases.get(class_name) {
            return vec![(file_idx, bases)];
        }
        let candidates = match family {
            LanguageFamily::CCpp => self.ccpp_included_files(file_idx),
            LanguageFamily::Go => self.go_package_files(file),
            _ => &[],
        };
        let bases_in = |&f: &usize| Some((f, self.files[f].class_bases.get(class_name)?));
        let declaring = self.class_files(family, class_name).iter();
        let declaring = declaring.filter(|f| candidates.binary_search(f).is_ok());
        declaring.filter_map(bases_in).collect()
    }

    /// Pushes the `(file, class)` pairs of `class_name`'s base classes onto `queue`.
    fn enqueue_bases(
        &self,
        file_idx: usize,
        family: LanguageFamily,
        class_name: &str,
        queue: &mut Vec<(usize, String)>,
    ) {
        for (src_fidx, base_exprs) in self.base_sources(file_idx, family, class_name) {
            for expr in base_exprs {
                match family {
                    LanguageFamily::Go => self.enqueue_go_base(src_fidx, expr, queue),
                    LanguageFamily::CCpp => {
                        let headers = self.ccpp_included_files(src_fidx);
                        for &f in self.class_files(family, expr) {
                            if f == src_fidx || headers.binary_search(&f).is_ok() {
                                queue.push((f, expr.clone()));
                            }
                        }
                    }
                    _ => self.enqueue_imported_base(src_fidx, family, class_name, expr, queue),
                }
            }
        }
    }

    /// Base class `expr` (`Base` or `mod.Base`) of a Python/JS/TS class, found in this file or
    /// through the imports of the file that declares the subclass.
    fn enqueue_imported_base(
        &self,
        src_fidx: usize,
        family: LanguageFamily,
        class_name: &str,
        expr: &str,
        queue: &mut Vec<(usize, String)>,
    ) {
        let src_file = &self.files[src_fidx];
        let is_jsts = family == LanguageFamily::JsTs;
        // JS/TS re-exports are resolved by the importing side, never through the import itself.
        let usable = |imp: &&RawImport| !(is_jsts && imp.is_reexport);
        let find_class = |target: usize, cls: &str, visited: &mut HashSet<VisitKey>| {
            if is_jsts {
                self.resolve_jsts_class_in_file(target, cls, false, 0, visited)
            } else {
                self.resolve_python_class_in_file(target, cls, 0, visited)
            }
        };
        if let Some((mod_prefix, base_cls)) = expr.rsplit_once('.') {
            let root_mod = mod_prefix.split('.').next().unwrap_or(mod_prefix);
            for imp in src_file
                .imports
                .iter()
                .filter(usable)
                .filter(|i| i.local_name == root_mod)
            {
                let targets = if is_jsts {
                    self.files_matching_jsts_import(src_fidx, src_file, imp)
                } else {
                    self.files_matching_import_module(src_fidx, src_file, imp, mod_prefix, family)
                };
                let mut visited = HashSet::default();
                for target in targets {
                    queue.extend(find_class(target, base_cls, &mut visited));
                }
            }
            return;
        }
        if self.file_has_class(src_fidx, expr) {
            queue.push((src_fidx, expr.to_string()));
            return;
        }
        let mut found_import = false;
        for imp in src_file
            .imports
            .iter()
            .filter(usable)
            .filter(|i| i.local_name == expr)
        {
            found_import = true;
            let imported = imp.imported_name.as_deref().unwrap_or(expr);
            let (module_names, symbol_names) = (["default", expr], [imported]);
            let names: &[&str] = if is_jsts && imp.kind == ImportKind::Module {
                &module_names
            } else {
                &symbol_names
            };
            let targets = if is_jsts {
                self.files_matching_jsts_import(src_fidx, src_file, imp)
            } else {
                self.files_matching_import(src_fidx, src_file, imp, family)
            };
            let mut visited = HashSet::default();
            for target in targets {
                for name in names {
                    let hits = find_class(target, name, &mut visited);
                    if !hits.is_empty() {
                        queue.extend(hits);
                        break;
                    }
                }
            }
        }
        if !found_import {
            // O(1) lookup via `by_class_name`: avoids scanning all files for `Exception`, `ABC`, etc.
            for &fidx in self.class_files(family, expr) {
                if !(fidx == src_fidx && expr == class_name) {
                    queue.push((fidx, expr.to_string()));
                }
            }
        }
    }

    fn file_has_class(&self, file_idx: usize, class_name: &str) -> bool {
        self.file_declares_type(file_idx, class_name)
            || self.file_indexes[file_idx].containers.contains(class_name)
    }

    /// Whether the file declares a class, object or namespace of that name, as opposed to
    /// only having members assigned to it (`Ctor.make = ...`).
    fn file_declares_type(&self, file_idx: usize, class_name: &str) -> bool {
        let file = &self.files[file_idx];
        file.class_bases.contains_key(class_name) || declares_type_in(file, "", class_name)
    }

    fn same_file_in_scope(&self, site: &CallSite) -> Vec<usize> {
        let (file_idx, call, mod_scope) = (site.file_idx, site.call, site.mod_scope);
        if site.family == LanguageFamily::CCpp && !mod_scope.is_empty() {
            let mut scopes = ccpp_scope_chain(mod_scope);
            return scopes
                .find_map(|scope| {
                    let hits = self.same_file_in_exact_scope(file_idx, call, scope);
                    (!hits.is_empty()).then_some(hits)
                })
                .unwrap_or_default();
        }
        self.same_file_in_exact_scope(file_idx, call, mod_scope)
    }

    fn same_file_in_exact_scope(
        &self,
        file_idx: usize,
        call: &RawCall,
        target_mod_scope: &str,
    ) -> Vec<usize> {
        let covers = |(start, end): (usize, usize)| start <= call.byte && call.byte < end;
        // Of `(span, node)` pairs, the nodes with the narrowest span.
        let innermost = |matches: Vec<(usize, usize)>| {
            let min_span = matches.iter().map(|&(span, _)| span).min();
            let narrowest = matches.iter().filter(|&&(span, _)| Some(span) == min_span);
            narrowest.map(|&(_, i)| i).collect::<Vec<usize>>()
        };

        // A named function expression calling itself by its inner name wins over everything.
        let self_expr_matches: Vec<(usize, usize)> =
            (self.file_indexes[file_idx].self_named.iter())
                .map(|&i| (i, &self.indexed[i]))
                .filter(|(_, info)| {
                    info.module_scope == target_mod_scope
                        && info.inner_self_name.as_deref() == Some(call.callee_name.as_str())
                        && covers((info.start_byte, info.end_byte))
                })
                .map(|(i, info)| (info.end_byte - info.start_byte, i))
                .collect();
        if !self_expr_matches.is_empty() {
            return innermost(self_expr_matches);
        }

        let mut nested_matches: Vec<(usize, usize)> = Vec::new();
        let mut top_matches = Vec::new();
        for &i in self.named_in(file_idx, &call.callee_name) {
            let info = &self.indexed[i];
            if info.module_scope != target_mod_scope
                || info.kind == SymbolKind::Method
                || info.is_export_only
            {
                continue;
            }
            match info.lexical_parent_range {
                Some(parent) if covers(parent) => nested_matches.push((parent.1 - parent.0, i)),
                Some(_) => {}
                None => top_matches.push(i),
            }
        }
        if nested_matches.is_empty() {
            top_matches
        } else {
            innermost(nested_matches)
        }
    }

    fn same_file_constructor(&self, file_idx: usize, class_name: &str) -> Vec<usize> {
        let direct: Vec<usize> = self.methods_in(file_idx, "__init__", class_name).collect();
        if !direct.is_empty() || !self.file_has_class(file_idx, class_name) {
            return direct;
        }
        self.resolve_in_bases(file_idx, LanguageFamily::Python, class_name, "__init__")
    }

    /// Same-file definitions of `qual.callee()`: class members, namespaced functions, aliases and
    /// inherited methods.
    fn same_file_qualified(&self, site: &CallSite, qual: &str) -> Vec<usize> {
        let (file_idx, family) = (site.file_idx, site.family);
        let callee_name = site.call.callee_name.as_str();
        if family == LanguageFamily::JsTs && matches!(qual, "exports" | "module.exports") {
            if let Some(hits) = self.jsts_exported_symbol(file_idx, callee_name) {
                return hits;
            }
        }
        let is_qualified_name = |qualified_name: &str| {
            let rest = qualified_name.strip_prefix(qual);
            rest.and_then(|r| r.strip_prefix("::").or_else(|| r.strip_prefix('.')))
                == Some(callee_name)
        };
        let candidates = self.named_in(file_idx, callee_name).iter().copied();
        let direct: Vec<usize> = candidates
            .filter(|&i| {
                let info = &self.indexed[i];
                info.module_scope == site.mod_scope
                    && (info.is_method_of(qual)
                        || (info.lexical_parent_range.is_none()
                            && is_qualified_name(&info.qualified_name)))
            })
            .collect();
        if !direct.is_empty() {
            return direct;
        }
        let inheriting = matches!(family, LanguageFamily::Python | LanguageFamily::JsTs);
        if inheriting && self.file_has_class(file_idx, qual) {
            return self.resolve_in_bases(file_idx, family, qual, callee_name);
        }
        Vec::new()
    }

    fn resolve_via_imports(&self, site: &CallSite) -> ImportLookup {
        match site.family {
            LanguageFamily::Rust | LanguageFamily::Python | LanguageFamily::JsTs => {
                let call = site.call;
                let qualifier = call.qualifier.as_deref().unwrap_or("-");
                let path = [site.mod_scope, qualifier, &call.callee_name].join(" ");
                let kind = usize::from(call.is_method_call);
                let kind = kind + 2 * usize::from(call.is_constructor_call);
                let key = (site.file_idx, kind, path);
                if let Some(lookup) = self.import_lookups.borrow().get(&key) {
                    return lookup.clone();
                }
                let lookup = match site.family {
                    LanguageFamily::Python => self.resolve_python_imports(site),
                    LanguageFamily::JsTs => self.resolve_jsts_imports(site),
                    _ => self.resolve_rust_imports_in_scope(site.file_idx, call, site.mod_scope),
                };
                self.import_lookups.borrow_mut().insert(key, lookup.clone());
                lookup
            }
            LanguageFamily::Go => self.resolve_go_imports(site),
            LanguageFamily::Lua => self.resolve_lua_imports(site),
            LanguageFamily::CCpp => self.resolve_ccpp_imports(site),
            LanguageFamily::Odin => self.resolve_odin_imports(site),
            LanguageFamily::CSharp => ImportLookup::NotImported,
        }
    }
}

/// Accumulated state of scanning a file's imports for one call.
#[derive(Default)]
struct ImportScan {
    /// Some import that could provide the callee names an external package.
    external: bool,
    /// Some such import leads into the project.
    project: bool,
    exact: BTreeSet<usize>,
}

impl ImportScan {
    /// Hits win; otherwise the callee is external only if no import led into the project.
    fn finish(self) -> ImportLookup {
        if !self.exact.is_empty() {
            let hits = self.exact.into_iter().collect();
            ImportLookup::Matched(tag_matches(hits, Confidence::Exact))
        } else if self.external && !self.project {
            ImportLookup::ExternalImport
        } else {
            ImportLookup::NotImported
        }
    }
}

/// The built-in globals and standard library functions that stay External unless locally
/// defined or imported.
fn is_builtin_call(site: &CallSite) -> bool {
    let call = site.call;
    let name = call.callee_name.as_str();
    let free_call = !call.is_method_call;
    match (site.family, call.qualifier.as_deref()) {
        (LanguageFamily::JsTs, Some(qual)) => is_jsts_builtin_global(qual),
        (LanguageFamily::JsTs, None) => free_call && is_jsts_builtin_fn(name),
        (LanguageFamily::Lua, Some(qual)) => is_lua_builtin_global(qual),
        (LanguageFamily::Lua, None) => free_call && is_lua_builtin_fn(name),
        (LanguageFamily::Go, None) => free_call && is_go_builtin_fn(name),
        // Nothing but imports, the package and the implicit base packages is in scope.
        (LanguageFamily::Odin, None) => free_call,
        (LanguageFamily::CCpp, None) => {
            free_call && !call.is_constructor_call && is_c_stdlib_fn(name)
        }
        _ => false,
    }
}

fn seg_count(path: &str) -> usize {
    path.split('/').filter(|s| !s.is_empty()).count()
}

fn join_colons(a: &str, b: &str) -> String {
    match (a.is_empty(), b.is_empty()) {
        (true, true) => String::new(),
        (true, false) => b.to_string(),
        (false, true) => a.to_string(),
        (false, false) => format!("{a}::{b}"),
    }
}

fn join_slash(a: &str, b: &str) -> String {
    match (a.is_empty(), b.is_empty()) {
        (true, true) => String::new(),
        (true, false) => b.to_string(),
        (false, true) => a.to_string(),
        (false, false) => format!("{a}/{b}"),
    }
}

fn parent_dir(path: &str) -> &str {
    match path.rsplit_once('/') {
        Some((dir, _)) => dir,
        None => "",
    }
}

fn normalize_module_path(file_path: &str, family: LanguageFamily) -> String {
    let without_ext = strip_extension(file_path);
    let mut segs: Vec<&str> = without_ext.split('/').filter(|s| !s.is_empty()).collect();
    let strip_last = matches!(
        (family, segs.last().copied()),
        (LanguageFamily::Rust, Some("mod" | "lib" | "main"))
            | (LanguageFamily::Python, Some("__init__"))
            | (LanguageFamily::JsTs, Some("index"))
            | (LanguageFamily::Lua, Some("init"))
    );
    if strip_last {
        segs.pop();
    }
    segs.join("/")
}

fn path_matches_hint(file_path: &str, hint: &str, family: LanguageFamily) -> bool {
    let cleaned = hint
        .trim_start_matches("crate::")
        .trim_start_matches("self::")
        .trim_start_matches("super::")
        .trim_start_matches("./")
        .trim_start_matches("../");
    if cleaned.is_empty() || is_rust_stdlib_path(cleaned) {
        return false;
    }
    let hint_segments: Vec<&str> = cleaned
        .split("::")
        .flat_map(|s| s.split(['.', '/']))
        .filter(|s| !s.is_empty())
        .collect();
    if hint_segments.is_empty() {
        return false;
    }

    let normalized = normalize_module_path(file_path, family);
    let path_segments: Vec<&str> = normalized.split('/').filter(|s| !s.is_empty()).collect();
    if path_segments.len() < hint_segments.len() {
        return false;
    }
    let offset = path_segments.len() - hint_segments.len();
    path_segments[offset..] == hint_segments[..]
}

fn strip_extension(path: &str) -> &str {
    match path.rfind('.') {
        Some(dot) => match path.rfind('/') {
            Some(slash) if dot < slash => path,
            _ => &path[..dot],
        },
        None => path,
    }
}

fn module_stem(file_path: &str, family: LanguageFamily) -> &str {
    let path = Path::new(file_path);
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or(file_path);
    let use_parent = matches!(
        (family, stem),
        (LanguageFamily::Rust, "mod" | "lib" | "main")
            | (LanguageFamily::Python, "__init__")
            | (LanguageFamily::JsTs, "index")
            | (LanguageFamily::Lua, "init")
    );
    if use_parent {
        if let Some(parent_name) = path
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|n| n.to_str())
        {
            return parent_name;
        }
    }
    stem
}

/// Builds, for one file, a sorted `(byte, innermost definition from that byte on)` table so the
/// definition enclosing a call is a binary search instead of a scan over every definition.
/// "Innermost" is the shortest covering range; ties go to the earlier definition.
fn enclosing_table(nodes: &[usize], indexed: &[IndexedNode]) -> Vec<(usize, Option<usize>)> {
    let mut events: Vec<(usize, bool, (usize, usize))> = Vec::new();
    for (pos, &i) in nodes.iter().enumerate() {
        let (start, end) = (indexed[i].start_byte, indexed[i].end_byte);
        if start < end {
            events.push((start, true, (end - start, pos)));
            events.push((end, false, (end - start, pos)));
        }
    }
    events.sort_unstable();
    let mut active: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut table: Vec<(usize, Option<usize>)> = Vec::new();
    for (byte, is_start, key) in events {
        if is_start {
            active.insert(key);
        } else {
            active.remove(&key);
        }
        let innermost = active.first().map(|&(_, pos)| nodes[pos]);
        match table.last_mut() {
            Some(last) if last.0 == byte => last.1 = innermost,
            _ => table.push((byte, innermost)),
        }
    }
    table
}

fn find_enclosing_def(table: &[(usize, Option<usize>)], byte: usize) -> Option<usize> {
    let after = table.partition_point(|&(start, _)| start <= byte);
    table[..after].last().and_then(|&(_, def)| def)
}

fn make_unique_id(file_path: &str, def: &RawDef, used: &mut HashSet<String>) -> String {
    let base = format!("{}::{}:{}", file_path, def.qualified_name, def.line);
    if used.insert(base.clone()) {
        return base;
    }
    let with_col = format!("{base}:{}", def.col);
    if used.insert(with_col.clone()) {
        return with_col;
    }
    let mut n = 2usize;
    loop {
        let candidate = format!("{with_col}#{n}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
        n += 1;
    }
}

fn tag_matches(mut indices: Vec<usize>, single_confidence: Confidence) -> Vec<(usize, Confidence)> {
    indices.sort_unstable();
    indices.dedup();
    let conf = if indices.len() == 1 {
        single_confidence
    } else {
        Confidence::Heuristic
    };
    indices
        .into_iter()
        .take(MAX_HEURISTIC_TARGETS)
        .map(|i| (i, conf))
        .collect()
}

fn format_external_label(call: &RawCall, known_external_import: bool) -> String {
    if call.is_method_call && !known_external_import {
        return format!(".{}", call.callee_name);
    }
    let compact: String = call
        .raw_target
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    if compact.is_empty() || compact.len() > 80 {
        call.callee_name.clone()
    } else {
        compact
    }
}
