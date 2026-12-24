use crate::analyze::{
    rust_crate_context, ExtractedFile, ImportKind, RawCall, RawDef, RawImport, RustCrateContext,
    RustWorkspaceInfo,
};
use crate::schema::{Confidence, Edge, LanguageFamily, Node, SymbolKind};
use rayon::prelude::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::Mutex;

mod ccpp;
mod go;
mod jsts;
mod lua;
mod python;
mod rust;

use {ccpp::*, go::*, jsts::*, lua::*, python::*, rust::*};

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

#[derive(Debug, Clone)]
struct IndexedNode {
    id: String,
    file_path: String,
    file_stem: String,
    qualified_name: String,
    container: Option<String>,
    module_scope: String,
    lexical_parent_range: Option<(usize, usize)>,
    kind: SymbolKind,
    line: usize,
    col: usize,
    is_exported: bool,
    is_export_only: bool,
    inner_self_name: Option<String>,
    in_anon_wrapper: bool,
    is_main: bool,
    start_byte: usize,
    end_byte: usize,
}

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

/// Lookup tables that depend only on file paths and file-level facts, not on definitions.
#[derive(Default)]
struct PathIndexes {
    by_file_path: HashMap<String, usize>,
    by_module_path: HashMap<(LanguageFamily, String), Vec<usize>>,
    python_packages: HashSet<String>,
    go_packages: HashMap<(String, String), Vec<usize>>,
    go_dir_files: HashMap<String, Vec<usize>>,
    ccpp_by_stem: HashMap<String, Vec<usize>>,
    ccpp_by_basename_stem: HashMap<String, Vec<usize>>,
    ccpp_by_filename: HashMap<String, Vec<usize>>,
    ccpp_known_namespaces: HashSet<String>,
    rust_contexts: Vec<Option<RustCrateContext>>,
    rust_aliased_names: HashSet<String>,
}

impl PathIndexes {
    fn build(files: &[ExtractedFile], rust_ws: &RustWorkspaceInfo) -> Self {
        let mut ix = PathIndexes {
            by_file_path: (files.iter().enumerate())
                .map(|(i, file)| (file.path.clone(), i))
                .collect(),
            ..Default::default()
        };
        for (file_idx, file) in files.iter().enumerate() {
            let path = file.path.as_str();
            let family = file.language.family();
            let norm_mod = normalize_module_path(path, family);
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
                }
                LanguageFamily::Python => {
                    if path.rsplit('/').next() == Some("__init__.py") {
                        ix.python_packages.insert(parent_dir(path).to_string());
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
                        (&mut ix.ccpp_by_stem, Some(strip_extension(path))),
                        (&mut ix.ccpp_by_basename_stem, stem),
                        (&mut ix.ccpp_by_filename, name),
                    ] {
                        if let Some(key) = key {
                            map.entry(key.to_string()).or_default().push(file_idx);
                        }
                    }
                    let namespaces = file.defined_types.get("__ns__");
                    ix.ccpp_known_namespaces
                        .extend(namespaces.into_iter().flatten().cloned());
                }
                _ => {}
            }
            ix.rust_contexts.push(rust_ctx);
        }
        ix
    }
}

fn go_package_key(file: &ExtractedFile) -> (String, String) {
    let package = file.package_name.clone().unwrap_or_default();
    (parent_dir(&file.path).to_string(), package)
}

/// One table per language family, so lookups by `&str` need no `(family, String)` key.
#[derive(Default)]
struct ByFamily<T>([T; 6]);

// `ByFamily` holds one slot per `LanguageFamily` variant, indexed by discriminant.
const _: () = assert!(LanguageFamily::CCpp as usize == 5);

impl<T> ByFamily<T> {
    fn of(&self, family: LanguageFamily) -> &T {
        &self.0[family as usize]
    }

    fn of_mut(&mut self, family: LanguageFamily) -> &mut T {
        &mut self.0[family as usize]
    }
}

/// Node or file indices in index order, by name.
type NameIndex = ByFamily<HashMap<String, Vec<usize>>>;

/// Nodes plus the definition-level indexes built while creating them.
#[derive(Default)]
struct DefIndexes {
    nodes: Vec<Node>,
    indexed: Vec<IndexedNode>,
    file_nodes: Vec<Vec<usize>>,
    by_name: NameIndex,
    by_qualified: NameIndex,
    /// Methods by container, then name.
    by_container_and_name: ByFamily<HashMap<String, HashMap<String, Vec<usize>>>>,
    /// Files by the classes and types they declare or add members to.
    by_class_name: NameIndex,
}

impl DefIndexes {
    fn build(files: &[ExtractedFile], paths: &PathIndexes) -> Self {
        let mut ix = DefIndexes {
            file_nodes: vec![Vec::new(); files.len()],
            ..Default::default()
        };
        let mut used_ids: HashSet<String> = HashSet::new();
        for (file_idx, file) in files.iter().enumerate() {
            let family = file.language.family();
            let stem = module_stem(&file.path, family);
            let mut classes: HashSet<&str> = file.class_bases.keys().map(String::as_str).collect();
            for def in &file.defs {
                let (kind, container, module_scope) = if family == LanguageFamily::CCpp {
                    reclassify_ccpp_def(def, file_idx, files, paths)
                } else {
                    (def.kind, def.container.as_deref(), def.module_scope.clone())
                };
                let id = make_unique_id(&file.path, def, &mut used_ids);
                let idx = ix.indexed.len();
                ix.nodes.push(Node {
                    id: id.clone(),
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
                });
                ix.indexed.push(IndexedNode {
                    id,
                    file_path: file.path.clone(),
                    file_stem: stem.clone(),
                    qualified_name: def.qualified_name.clone(),
                    container: container.map(str::to_string),
                    module_scope,
                    lexical_parent_range: def.lexical_parent_range,
                    kind,
                    line: def.line,
                    col: def.col,
                    is_exported: def.is_exported,
                    is_export_only: def.is_export_only,
                    inner_self_name: def.inner_self_name.clone(),
                    in_anon_wrapper: def.in_anon_wrapper,
                    is_main: def.is_main,
                    start_byte: def.start_byte,
                    end_byte: def.end_byte,
                });
                ix.file_nodes[file_idx].push(idx);
                let by_name = ix.by_name.of_mut(family);
                by_name.entry(def.name.clone()).or_default().push(idx);
                if def.lexical_parent_range.is_none() {
                    let by_qualified = ix.by_qualified.of_mut(family);
                    let key = def.qualified_name.clone();
                    by_qualified.entry(key).or_default().push(idx);
                }
                if let (Some(container), SymbolKind::Method) = (container, kind) {
                    classes.insert(container);
                    let methods = ix.by_container_and_name.of_mut(family);
                    let methods = methods.entry(container.to_string()).or_default();
                    methods.entry(def.name.clone()).or_default().push(idx);
                }
            }
            let top_types = file.defined_types.get("").into_iter().flatten();
            classes.extend(top_types.filter(|ty| *ty != "default").map(String::as_str));
            let by_class = ix.by_class_name.of_mut(family);
            for class in classes {
                by_class
                    .entry(class.to_string())
                    .or_default()
                    .push(file_idx);
            }
        }
        ix
    }

    /// Adds a synthetic `<module>` entry node to each file whose top-level calls need a caller.
    /// Returns the node id per file.
    fn add_module_nodes(
        &mut self,
        files: &[ExtractedFile],
        enclosing: &[Vec<(usize, Option<usize>)>],
    ) -> Vec<Option<String>> {
        let mut ids = vec![None; files.len()];
        for (file_idx, file) in files.iter().enumerate() {
            let enclosed =
                |call: &RawCall| find_enclosing_def(&enclosing[file_idx], call.byte).is_some();
            if !file.allow_module_entry || file.calls.iter().all(enclosed) {
                continue;
            }
            let id = format!("{}::<module>:1", file.path);
            let qualified_name = format!("{}::<module>", file.path);
            self.nodes.push(Node {
                id: id.clone(),
                name: "<module>".to_string(),
                qualified_name: qualified_name.clone(),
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
                id: id.clone(),
                file_path: file.path.clone(),
                file_stem: module_stem(&file.path, file.language.family()),
                qualified_name,
                container: None,
                module_scope: String::new(),
                lexical_parent_range: None,
                kind: SymbolKind::Function,
                line: 1,
                col: 1,
                is_exported: true,
                is_export_only: false,
                inner_self_name: None,
                in_anon_wrapper: false,
                // A script's top level is where it starts; elsewhere initializers only run
                // before the real `main`, which must stay the first entry point.
                is_main: matches!(
                    file.language.family(),
                    LanguageFamily::Python | LanguageFamily::JsTs | LanguageFamily::Lua
                ),
                start_byte: 0,
                end_byte: usize::MAX,
            });
            ids[file_idx] = Some(id);
        }
        ids
    }
}

/// Reclassifies a C++ out-of-line namespace function (`void app::outer() {}`) as a free function
/// ONLY when the full qualified prefix is a known declared `namespace` (and not a class declared
/// in the same file). Otherwise it stays a `Method` so macro-decorated classes keep their container.
fn reclassify_ccpp_def<'a>(
    def: &'a RawDef,
    file_idx: usize,
    files: &[ExtractedFile],
    paths: &PathIndexes,
) -> (SymbolKind, Option<&'a str>, String) {
    let unchanged = (def.kind, def.container.as_deref(), def.module_scope.clone());
    let (SymbolKind::Method, Some(class)) = (def.kind, def.container.as_deref()) else {
        return unchanged;
    };
    let known = &paths.ccpp_known_namespaces;
    let qual_prefix = def.qualified_name.rsplit_once("::").map_or("", |(p, _)| p);
    let is_ctor_or_dtor = def.name == class || def.name.strip_prefix('~') == Some(class);
    if !qual_prefix.is_empty() && known.contains(qual_prefix) && !is_ctor_or_dtor {
        let class_scope = qual_prefix.rsplit_once("::").map_or("", |(ns, _)| ns);
        let declared_here = ccpp_file_or_headers_declare_class(
            file_idx,
            class_scope,
            class,
            files,
            &paths.by_file_path,
            &paths.ccpp_by_stem,
            &paths.ccpp_by_basename_stem,
            &paths.ccpp_by_filename,
        );
        if !declared_here {
            return (SymbolKind::Function, None, qual_prefix.to_string());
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
                scope = ns.to_string();
            }
            break;
        }
        cur = Some(ns.rsplit_once("::").map_or("", |(p, _)| p));
    }
    (def.kind, def.container.as_deref(), scope)
}

/// `a == target` or `a` lies below the directory `target`.
fn path_covers(norm: &str, target: &str) -> bool {
    norm.strip_prefix(target)
        .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
}

/// Whether a `#[path = ".."]` target relative to the crate root's module directory leads to the
/// module `norm_file_mod`, either directly or through a nested declaration inside the target dir.
fn rust_path_attr_owns_file(
    files: &[ExtractedFile],
    by_module_path: &HashMap<(LanguageFamily, String), Vec<usize>>,
    root_dir: &str,
    attr_path: &str,
    norm_file_mod: &str,
) -> bool {
    let target = resolve_relative_rust_path_attr(root_dir, attr_path);
    if path_covers(norm_file_mod, &target) {
        return true;
    }
    let Some((parent, _)) = target.rsplit_once('/') else {
        return false;
    };
    let below_root = root_dir.is_empty() || parent.starts_with(&format!("{root_dir}/"));
    if parent == root_dir || !below_root {
        return false;
    }
    let Some(child) = (norm_file_mod.strip_prefix(parent)).and_then(|r| r.strip_prefix('/')) else {
        return false;
    };
    let child = child.split('/').next().unwrap_or("");
    let target_files = by_module_path.get(&(LanguageFamily::Rust, target.clone()));
    target_files.is_some_and(|fs| {
        let declared = fs.iter().flat_map(|&f| &files[f].declared_mods);
        declared.filter(|d| d.module_scope.is_empty()).any(|d| {
            d.name == child
                || d.path_attrs.iter().any(|a| {
                    path_covers(norm_file_mod, &resolve_relative_rust_path_attr(parent, a))
                })
        })
    })
}

/// When a crate directory holds both `lib.rs` and `main.rs`, binds each submodule file to the
/// root that exclusively declares its top-level module so `main.rs`'s `#[path]` or items never
/// leak into `lib.rs` modules (and vice versa).
fn infer_rust_explicit_roots(
    files: &[ExtractedFile],
    rust_contexts: &mut [Option<RustCrateContext>],
    by_file_path: &HashMap<String, usize>,
    by_module_path: &HashMap<(LanguageFamily, String), Vec<usize>>,
) {
    for (file_idx, file) in files.iter().enumerate() {
        let Some(rctx) = rust_contexts[file_idx].as_ref() else {
            continue;
        };
        if rctx.explicit_root_file.is_some() || rctx.is_crate_root_file {
            continue;
        }
        let lib_path = join_slash(&rctx.crate_dir, "lib.rs");
        let main_path = join_slash(&rctx.crate_dir, "main.rs");
        let (Some(&lib_fidx), Some(&main_fidx)) =
            (by_file_path.get(&lib_path), by_file_path.get(&main_path))
        else {
            continue;
        };
        let rel = match rctx.crate_dir.as_str() {
            "" => Some(file.path.as_str()),
            dir => (file.path.strip_prefix(dir)).and_then(|r| r.strip_prefix('/')),
        };
        let top_seg = rel.and_then(|r| r.split('/').next()).unwrap_or("");
        let top_mod = top_seg.strip_suffix(".rs").unwrap_or(top_seg);
        if rel.is_none() || top_mod.is_empty() {
            continue;
        }
        let norm_file_mod = normalize_module_path(&file.path, LanguageFamily::Rust);
        let root_owns_file = |root_fidx: usize| -> bool {
            let root = rust_contexts[root_fidx].as_ref();
            let root_dir = root.map_or("", |c| c.child_mod_dir.as_str());
            let declared = files[root_fidx].declared_mods.iter();
            let mut declares = declared.filter(|dm| dm.module_scope.is_empty());
            declares.any(|dm| {
                (dm.name == top_mod && !dm.has_unconditional_path_attr)
                    || dm.path_attrs.iter().any(|attr| {
                        rust_path_attr_owns_file(
                            files,
                            by_module_path,
                            root_dir,
                            attr,
                            &norm_file_mod,
                        )
                    })
            })
        };
        let root = match (root_owns_file(lib_fidx), root_owns_file(main_fidx)) {
            (true, false) => lib_path,
            (false, true) => main_path,
            _ => continue,
        };
        if let Some(rc) = rust_contexts[file_idx].as_mut() {
            rc.explicit_root_file = Some(root);
        }
    }
}

/// Resolves the `#[path]` / `#[cfg_attr(..., path = "...")]` variants of one `mod` declaration
/// (`mod_scope`, `mod_name`) in `file` to existing module paths.
fn rust_path_attr_entry(
    file: &ExtractedFile,
    rctx: &RustCrateContext,
    mod_scope: &str,
    mod_name: &str,
    exists: &dyn Fn(&str) -> bool,
) -> Option<RustPathAttrEntry> {
    let file_parent = parent_dir(&file.path);
    let scope_dir = join_slash(&rctx.child_mod_dir, &mod_scope.replace("::", "/"));
    let (primary_dir, secondary_dir) = if file_parent == scope_dir {
        (scope_dir.as_str(), None)
    } else if mod_scope.is_empty() {
        (file_parent, Some(scope_dir.as_str()))
    } else {
        (scope_dir.as_str(), Some(file_parent))
    };

    let mut variants: Vec<String> = Vec::new();
    let mut saw_any_path_attr = false;
    let mut include_default_fallback = false;
    let mut has_inline_variant = false;
    let decls = (file.declared_mods.iter())
        .filter(|dm| dm.module_scope == mod_scope && dm.name == mod_name);
    for dm in decls {
        if dm.is_inline {
            has_inline_variant = true;
        } else if dm.path_attrs.is_empty() {
            include_default_fallback |= saw_any_path_attr || dm.is_cfg_gated;
        } else {
            saw_any_path_attr = true;
            include_default_fallback |= !dm.has_unconditional_path_attr;
            for attr_path in &dm.path_attrs {
                let dirs = std::iter::once(primary_dir).chain(secondary_dir);
                let found = dirs
                    .map(|dir| resolve_relative_rust_path_attr(dir, attr_path))
                    .find(|candidate| exists(candidate));
                if let Some(candidate) = found.filter(|c| !variants.contains(c)) {
                    variants.push(candidate);
                }
            }
        }
    }
    if saw_any_path_attr && include_default_fallback {
        let default_mod = join_slash(&scope_dir, mod_name);
        if exists(&default_mod) && !variants.contains(&default_mod) {
            variants.push(default_mod);
        }
    }
    (!variants.is_empty() || has_inline_variant).then_some(RustPathAttrEntry {
        file_variants: variants,
        has_inline_variant,
    })
}

/// Precomputes all `mod` declarations carrying path attributes so lookups in
/// `resolve_rust_absolute_path` and `resolve_rust_simple_mod_targets` are O(1).
fn build_rust_path_attrs(
    files: &[ExtractedFile],
    paths: &PathIndexes,
) -> (HashMap<VisitKey, RustPathAttrEntry>, HashSet<String>) {
    let exists = |module_path: &str| {
        rust_mod_exists_in(&paths.by_module_path, &paths.by_file_path, module_path)
    };
    let mut map = HashMap::new();
    let mut names = HashSet::new();
    for (file_idx, file) in files.iter().enumerate() {
        let Some(rctx) = paths.rust_contexts[file_idx].as_ref() else {
            continue;
        };
        let with_attrs = file
            .declared_mods
            .iter()
            .filter(|dm| !dm.path_attrs.is_empty());
        let keys: HashSet<(&str, &str)> = with_attrs
            .map(|dm| (dm.module_scope.as_str(), dm.name.as_str()))
            .collect();
        for (mod_scope, mod_name) in keys {
            if let Some(entry) = rust_path_attr_entry(file, rctx, mod_scope, mod_name, &exists) {
                names.insert(mod_name.to_string());
                map.insert(
                    (file_idx, mod_scope.to_string(), mod_name.to_string()),
                    entry,
                );
            }
        }
    }
    (map, names)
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
    module_id: Option<&str>,
) -> FileResult {
    let file = &ctx.files[file_idx];
    let indexed = ctx.indexed;
    let mut edges: Vec<Edge> = Vec::new();
    let mut externals: Vec<Node> = Vec::new();
    let mut called: Vec<usize> = Vec::new();
    let mut seen_edges: HashSet<(usize, usize, usize, usize)> = HashSet::new();
    let mut seen_external: HashMap<String, usize> = HashMap::new();
    for call in &file.calls {
        let (caller_key, caller_id, caller_container, caller_mod_scope) =
            match find_enclosing_def(enclosing, call.byte) {
                Some(idx) => {
                    let info = &indexed[idx];
                    let container = info.container.as_deref();
                    (idx, info.id.as_str(), container, info.module_scope.as_str())
                }
                None => match module_id {
                    Some(id) => (usize::MAX, id, None, ""),
                    None => continue,
                },
            };

        let (resolved, known_external_import) =
            ctx.resolve_call(file_idx, file, call, caller_container, caller_mod_scope);
        let mut push = |callee_key: usize, callee_id: &str, confidence| {
            if seen_edges.insert((caller_key, callee_key, call.line, call.col)) {
                if callee_key != caller_key && callee_key < indexed.len() {
                    called.push(callee_key);
                }
                edges.push(Edge {
                    caller_id: caller_id.to_string(),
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
                push(target_idx, &indexed[target_idx].id, confidence);
            }
        }
    }
    (edges, externals, called)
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
            .then_with(|| ia.file_path.cmp(&ib.file_path))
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
    let mut defs = DefIndexes::build(files, &paths);

    let file_names: Vec<HashMap<&str, Vec<usize>>> = files
        .par_iter()
        .zip(&defs.file_nodes)
        .map(|(file, nodes)| {
            let mut names: HashMap<&str, Vec<usize>> = HashMap::new();
            for (def, &i) in file.defs.iter().zip(nodes) {
                names.entry(def.name.as_str()).or_default().push(i);
            }
            names
        })
        .collect();
    let self_named: Vec<Vec<usize>> = (defs.file_nodes.iter())
        .map(|nodes| {
            let has_self_name = |&&i: &&usize| defs.indexed[i].inner_self_name.is_some();
            nodes.iter().filter(has_self_name).copied().collect()
        })
        .collect();
    let enclosing: Vec<Vec<(usize, Option<usize>)>> = defs
        .file_nodes
        .par_iter()
        .map(|nodes| enclosing_table(nodes, &defs.indexed))
        .collect();
    let module_ids = defs.add_module_nodes(files, &enclosing);
    let file_containers: Vec<HashSet<&str>> = (defs.file_nodes.iter())
        .map(|nodes| {
            let containers = nodes
                .iter()
                .filter_map(|&i| defs.indexed[i].container.as_deref());
            containers.collect()
        })
        .collect();

    // One context per pool thread, so each thread's memo caches live across all its files.
    let make_ctx = || ResolverCtx {
        files,
        indexed: &defs.indexed,
        file_nodes: &defs.file_nodes,
        file_names: &file_names,
        self_named: &self_named,
        file_containers: &file_containers,
        by_name: &defs.by_name,
        by_qualified: &defs.by_qualified,
        by_container_and_name: &defs.by_container_and_name,
        by_module_path: &paths.by_module_path,
        by_file_path: &paths.by_file_path,
        by_class_name: &defs.by_class_name,
        python_packages: &paths.python_packages,
        go_packages: &paths.go_packages,
        go_dir_files: &paths.go_dir_files,
        go_modules: &rust_ws.go_modules,
        ccpp_by_stem: &paths.ccpp_by_stem,
        ccpp_by_basename_stem: &paths.ccpp_by_basename_stem,
        ccpp_by_filename: &paths.ccpp_by_filename,
        rust_contexts: &paths.rust_contexts,
        rust_aliased_names: &paths.rust_aliased_names,
        rust_crates: &rust_ws.crate_srcs,
        rust_path_attr_map: &rust_path_attr_map,
        rust_path_attr_names: &rust_path_attr_names,
        reexported_mod_cache: RefCell::new(HashMap::new()),
        external_import_cache: RefCell::new(HashMap::new()),
        ccpp_includes_cache: RefCell::new(HashMap::new()),
    };
    let workers: Vec<Mutex<ResolverCtx>> = (0..rayon::current_num_threads().max(1))
        .map(|_| Mutex::new(make_ctx()))
        .collect();
    let per_file: Vec<FileResult> = (0..files.len())
        .into_par_iter()
        .map(|file_idx| {
            // A thread only ever locks its own slot, so this never blocks.
            let slot = rayon::current_thread_index().unwrap_or(0) % workers.len();
            let ctx = workers[slot].lock().unwrap();
            let module_id = module_ids[file_idx].as_deref();
            resolve_file_calls(&ctx, file_idx, &enclosing[file_idx], module_id)
        })
        .collect();

    let mut external_nodes: BTreeMap<String, Node> = BTreeMap::new();
    let mut edges: Vec<Edge> = Vec::new();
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

    // Sort keys are unique (edges are deduplicated per caller), so an unstable sort is exact.
    fn sort_key(e: &Edge) -> (&str, &str, usize, usize, &str) {
        (&e.caller_id, &e.file, e.line, e.col, &e.callee_id)
    }
    edges.par_sort_unstable_by(|a, b| sort_key(a).cmp(&sort_key(b)));

    let mut nodes = std::mem::take(&mut defs.nodes);
    let mut entry_points = Vec::new();
    for idx in entry_point_indices(&defs.indexed, &has_incoming) {
        nodes[idx].is_entry_point = true;
        entry_points.push(nodes[idx].id.clone());
    }
    nodes.extend(external_nodes.into_values());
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

fn external_import() -> Option<Resolution> {
    Some((Vec::new(), true))
}

fn import_resolution(lookup: ImportLookup) -> Option<Resolution> {
    match lookup {
        ImportLookup::Matched(matches) => Some((matches, false)),
        ImportLookup::ExternalImport => external_import(),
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
    indexed: &'a [IndexedNode],
    file_nodes: &'a [Vec<usize>],
    /// Per file: definition name -> node indices, in `file_nodes` order.
    file_names: &'a [HashMap<&'a str, Vec<usize>>],
    /// Per file: the (rare) definitions that carry an `inner_self_name`.
    self_named: &'a [Vec<usize>],
    /// Per file: the containers (classes, types) that own at least one definition.
    file_containers: &'a [HashSet<&'a str>],
    by_name: &'a NameIndex,
    by_qualified: &'a NameIndex,
    by_container_and_name: &'a ByFamily<HashMap<String, HashMap<String, Vec<usize>>>>,
    by_module_path: &'a HashMap<(LanguageFamily, String), Vec<usize>>,
    by_file_path: &'a HashMap<String, usize>,
    by_class_name: &'a NameIndex,
    python_packages: &'a HashSet<String>,
    go_packages: &'a HashMap<(String, String), Vec<usize>>,
    go_dir_files: &'a HashMap<String, Vec<usize>>,
    go_modules: &'a [(String, String)],
    ccpp_by_stem: &'a HashMap<String, Vec<usize>>,
    ccpp_by_basename_stem: &'a HashMap<String, Vec<usize>>,
    ccpp_by_filename: &'a HashMap<String, Vec<usize>>,
    rust_contexts: &'a [Option<RustCrateContext>],
    rust_aliased_names: &'a HashSet<String>,
    rust_crates: &'a HashMap<String, String>,
    /// Precomputed `(file_idx, inline_scope, mod_name) -> RustPathAttrEntry` for Rust `mod`
    /// declarations with `#[path = "..."]` / `#[cfg_attr(..., path = "...")]` attributes.
    rust_path_attr_map: &'a HashMap<VisitKey, RustPathAttrEntry>,
    /// Set of module names that have any `#[path]` declaration anywhere in the project (O(1) fast gate).
    rust_path_attr_names: &'a HashSet<String>,
    /// Memoizes `(file_idx, inline_scope, mod_name) -> Vec<ReexportedModTarget>` for Rust
    /// module re-exports reached via named or chained glob imports.
    reexported_mod_cache: RefCell<HashMap<VisitKey, Vec<ReexportedModTarget>>>,
    /// Memoizes `(file_idx, scope, sym) -> bool` for `scope_has_external_named_import` at depth 0.
    external_import_cache: RefCell<HashMap<VisitKey, bool>>,
    /// Memoizes reachable header/impl files per C/C++ file to avoid repeated include-graph BFS.
    ccpp_includes_cache: RefCell<HashMap<usize, Vec<usize>>>,
}

impl<'a> ResolverCtx<'a> {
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
        self.file_names[fidx].get(name).map_or(&[], Vec::as_slice)
    }

    /// Rust crate directory of file `fidx` ("" when unknown).
    fn crate_dir(&self, fidx: usize) -> &str {
        let ctx = self.rust_contexts[fidx].as_ref();
        ctx.map_or("", |c| c.crate_dir.as_str())
    }

    /// Crate directory of the file defining `info`, if that file is known.
    fn node_crate_dir(&self, info: &IndexedNode) -> Option<&str> {
        let fidx = self.by_file_path.get(&info.file_path)?;
        Some(self.crate_dir(*fidx))
    }

    /// Files of the Go package (same directory and package name) `file` belongs to.
    fn go_package_files(&self, file: &ExtractedFile) -> &'a [usize] {
        let files = self.go_packages.get(&go_package_key(file));
        files.map_or(&[], Vec::as_slice)
    }

    /// C/C++ project-wide candidates are visible only through headers or from the same file.
    fn visible_from(&self, i: usize, site: &CallSite) -> bool {
        let info = &self.indexed[i];
        site.family != LanguageFamily::CCpp || info.is_exported || info.file_path == site.file.path
    }

    /// Resolves one call through the language-independent ladder: receiver rules, explicit
    /// paths, same-file scope, imports, builtins, then project-wide guesses.
    fn resolve_call(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
        caller_container: Option<&str>,
        caller_mod_scope: &str,
    ) -> Resolution {
        let site = CallSite {
            file_idx,
            file,
            family: file.language.family(),
            call,
            container: caller_container,
            mod_scope: caller_mod_scope,
        };
        self.resolve_receiver_call(&site)
            .or_else(|| self.resolve_explicit_path(&site))
            .or_else(|| self.resolve_in_same_file(&site))
            .or_else(|| {
                let (file, family) = (site.file, site.family);
                let lookup = self.resolve_via_imports(file_idx, file, family, call, site.mod_scope);
                import_resolution(lookup)
            })
            .or_else(|| is_builtin_call(&site).then(|| (Vec::new(), true)))
            .or_else(|| self.resolve_rust_unimported_path(&site))
            .unwrap_or_else(|| self.resolve_project_wide(&site))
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
            self.heuristic_method_fallback(site.family, &call.callee_name)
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
                is_std.then(|| (Vec::new(), true))
            }
            LanguageFamily::Rust if is_rust_stdlib_path(qual) => external_import(),
            LanguageFamily::Rust if is_rust_relative_or_crate_path(qual) => {
                let mut visited = HashSet::new();
                let (matches, confidence) = self.resolve_rust_module_path(
                    site.file_idx,
                    site.file,
                    qual,
                    &call.callee_name,
                    site.mod_scope,
                    0,
                    &mut visited,
                );
                Some((tag_matches(matches, confidence), false))
            }
            _ => None,
        }
    }

    /// Explicit global-scope call (`::reset()`, `::close(fd)`, `::W(1)`): skips class members and
    /// enclosing namespaces and searches only global free functions and global constructors.
    fn resolve_ccpp_global_call(&self, site: &CallSite) -> Resolution {
        let (call, file_idx) = (site.call, site.file_idx);
        let name = call.callee_name.as_str();
        let reachable = self.ccpp_included_files(file_idx);
        if !call.is_constructor_call {
            if let Some(found) = exact(self.same_file_in_exact_scope(file_idx, call, "")) {
                return found;
            }
            let header_fns = reachable.iter().flat_map(|&f| self.named_in(f, name));
            let header_fns = header_fns.copied().filter(|&i| {
                let info = &self.indexed[i];
                info.is_exported
                    && info.kind != SymbolKind::Method
                    && info.lexical_parent_range.is_none()
                    && info.module_scope.is_empty()
            });
            if let Some(found) = exact(header_fns.collect()) {
                return found;
            }
        }
        // Global-scope constructor (`::W(1)` or `new ::W(1)`) in this file or its headers.
        let ctors = std::iter::once(file_idx).chain(reachable.iter().copied());
        let ctors = ctors.flat_map(|f| self.named_in(f, name).iter().map(move |&i| (f, i)));
        let ctors = ctors.filter(|&(f, i)| {
            let info = &self.indexed[i];
            info.kind == SymbolKind::Method
                && info.container.as_deref() == Some(name)
                && info.module_scope.is_empty()
                && (info.is_exported || f == file_idx)
        });
        if let Some(found) = exact(ctors.map(|(_, i)| i).collect()) {
            return found;
        }
        // Heuristic fallback for global definitions declared in a header whose `.cpp`
        // implementation isn't directly paired (`::engine_reset()`).
        if !is_c_stdlib_fn(name) {
            let globals = self.named(LanguageFamily::CCpp, name).iter().copied();
            let hits = capped_heuristic(globals.filter(|&i| {
                let info = &self.indexed[i];
                let is_ctor =
                    info.kind == SymbolKind::Method && info.container.as_deref() == Some(name);
                let wanted =
                    is_ctor || (!call.is_constructor_call && info.kind != SymbolKind::Method);
                wanted
                    && info.is_exported
                    && info.lexical_parent_range.is_none()
                    && info.module_scope.is_empty()
            }));
            if let Some(found) = heuristic(hits) {
                return found;
            }
        }
        (Vec::new(), true)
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
        let name = &call.callee_name;
        exact(self.same_file_qualified(site.file_idx, site.family, qual, name, site.mod_scope))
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
                && !(self.same_file_in_scope(file_idx, family, call, site.mod_scope))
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
            let scoped =
                self.resolve_ccpp_unqualified_in_scopes(file_idx, site.file, call, site.mod_scope);
            if let Some(found) = import_resolution(scoped) {
                return Some(found);
            }
            if let Some(found) = exact(self.same_file_ccpp_constructor(file_idx, name)) {
                return Some(found);
            }
        } else if let Some(found) =
            exact(self.same_file_in_scope(file_idx, family, call, site.mod_scope))
        {
            return Some(found);
        }
        let others = match family {
            // All `.go` files in the same directory and `package` share one namespace.
            LanguageFamily::Go => self.same_go_package_fn(file_idx, site.file, name),
            LanguageFamily::JsTs
                if !call.is_constructor_call
                    && name.starts_with(|c: char| c.is_ascii_uppercase()) =>
            {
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
        let mut visited = HashSet::new();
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
            return (self.heuristic_method_fallback(family, name), false);
        }
        if qual.is_some() {
            return (Vec::new(), false);
        }
        let free_fns = self.named(family, name).iter().copied().filter(|&i| {
            let info = &self.indexed[i];
            info.kind != SymbolKind::Method
                && info.lexical_parent_range.is_none()
                && !info.is_export_only
                && self.visible_from(i, site)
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
                info.kind != SymbolKind::Method
                    && info.lexical_parent_range.is_none()
                    && if plain {
                        info.file_stem == qual
                    } else {
                        path_matches_hint(&info.file_path, qual, family)
                    }
                    && self.visible_from(i, site)
            });
            // Candidates are in index order, so only the first few can survive `tag_matches`.
            hits.extend(free_fns.take(MAX_HEURISTIC_TARGETS));
        }
        hits
    }

    fn heuristic_method_fallback(
        &self,
        family: LanguageFamily,
        callee_name: &str,
    ) -> Vec<(usize, Confidence)> {
        let named = self.named(family, callee_name).iter().copied();
        capped_heuristic(named.filter(|&i| self.indexed[i].kind == SymbolKind::Method))
    }

    fn resolve_self_call(&self, site: &CallSite) -> Vec<(usize, Confidence)> {
        if let Some(container) = site.container {
            if let Some(hits) = self.self_call_in_container(site, container) {
                return hits;
            }
        }
        if site.family != LanguageFamily::Rust {
            return self.heuristic_method_fallback(site.family, &site.call.callee_name);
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
                && info.container.as_deref() == Some(container)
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

    /// Methods of `container` declared in other files of the same Go package.
    fn go_sibling_methods(&self, site: &CallSite, container: &str) -> Vec<usize> {
        let name = site.call.callee_name.as_str();
        let others = self
            .go_package_files(site.file)
            .iter()
            .filter(|&&f| f != site.file_idx);
        let methods = others.flat_map(|&f| self.named_in(f, name));
        let is_method_of = |&&i: &&usize| {
            let info = &self.indexed[i];
            info.kind == SymbolKind::Method && info.container.as_deref() == Some(container)
        };
        methods.filter(is_method_of).copied().collect()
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
        let declares = |scope: &str| {
            let types = file.defined_types.get(scope);
            types.is_some_and(|types| types.contains(container))
        };
        let caller_declares = declares(site.mod_scope);
        let home_scope = find_rust_type_home_scope(file, site.mod_scope, container);
        let other_scope = self
            .named_in(site.file_idx, name)
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.kind == SymbolKind::Method
                    && info.container.as_deref() == Some(container)
                    && info.module_scope != site.mod_scope
                    && (!declares(&info.module_scope)
                        || (!caller_declares
                            && home_scope.as_deref() == Some(info.module_scope.as_str())))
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

    fn jsts_exported_symbol(&self, file_idx: usize, name: &str) -> Option<Vec<usize>> {
        let mut visited = HashSet::new();
        let found =
            self.resolve_jsts_symbol_in_file(file_idx, name, false, false, false, 0, &mut visited);
        match found {
            PyLookup::Found(hits) => Some(hits),
            _ => None,
        }
    }

    /// Methods called `method_name` on the base classes of `start_class` (nearest definitions only).
    fn resolve_in_bases(
        &self,
        origin_file_idx: usize,
        family: LanguageFamily,
        start_class: &str,
        method_name: &str,
    ) -> Vec<usize> {
        let mut visited: HashSet<(usize, String)> = HashSet::new();
        visited.insert((origin_file_idx, start_class.to_string()));

        let mut queue: Vec<(usize, String)> = Vec::new();
        self.enqueue_bases(origin_file_idx, family, start_class, &mut queue);

        let mut results: BTreeSet<usize> = BTreeSet::new();
        while let Some(item) = queue.pop() {
            if !visited.insert(item.clone()) {
                continue;
            }
            let (cls_file_idx, cls_name) = item;
            let local: Vec<usize> = (self.named_in(cls_file_idx, method_name).iter().copied())
                .filter(|&i| {
                    let info = &self.indexed[i];
                    info.kind == SymbolKind::Method
                        && info.container.as_deref() == Some(cls_name.as_str())
                })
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
            LanguageFamily::Go => self.go_package_files(file).to_vec(),
            _ => Vec::new(),
        };
        let bases_in = |f: usize| Some((f, self.files[f].class_bases.get(class_name)?));
        candidates.into_iter().filter_map(bases_in).collect()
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
                        let headers = self.ccpp_included_files(src_fidx).into_iter();
                        let files =
                            std::iter::once(src_fidx).chain(headers.filter(|&f| f != src_fidx));
                        for f in files.filter(|&f| self.file_has_class(f, expr)) {
                            queue.push((f, expr.clone()));
                        }
                    }
                    _ => self.enqueue_imported_base(src_fidx, family, class_name, expr, queue),
                }
            }
        }
    }

    fn enqueue_go_base(&self, src_fidx: usize, expr: &str, queue: &mut Vec<(usize, String)>) {
        let src_file = &self.files[src_fidx];
        let Some((pkg_alias, base_cls)) = expr.rsplit_once('.') else {
            for &f in self.go_package_files(src_file) {
                if self.file_has_class(f, expr) {
                    queue.push((f, expr.to_string()));
                }
            }
            return;
        };
        for imp in src_file
            .imports
            .iter()
            .filter(|imp| imp.kind == ImportKind::Module)
        {
            let targets = self
                .go_import_matches_alias(imp, pkg_alias)
                .unwrap_or_default();
            for target in targets
                .into_iter()
                .filter(|&t| self.file_has_class(t, base_cls))
            {
                queue.push((target, base_cls.to_string()));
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
                let mut visited = HashSet::new();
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
            let mut visited = HashSet::new();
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
            || self.file_containers[file_idx].contains(class_name)
    }

    /// Whether the file declares a class, object or namespace of that name, as opposed to
    /// only having members assigned to it (`Ctor.make = ...`).
    fn file_declares_type(&self, file_idx: usize, class_name: &str) -> bool {
        let file = &self.files[file_idx];
        let top_level = file.defined_types.get("");
        file.class_bases.contains_key(class_name)
            || top_level.is_some_and(|types| types.contains(class_name))
    }

    fn same_file_in_scope(
        &self,
        file_idx: usize,
        family: LanguageFamily,
        call: &RawCall,
        caller_mod_scope: &str,
    ) -> Vec<usize> {
        if family == LanguageFamily::CCpp && !caller_mod_scope.is_empty() {
            let mut scopes = ccpp_enclosing_scopes(caller_mod_scope).into_iter();
            return scopes
                .find_map(|scope| {
                    let hits = self.same_file_in_exact_scope(file_idx, call, &scope);
                    (!hits.is_empty()).then_some(hits)
                })
                .unwrap_or_default();
        }
        self.same_file_in_exact_scope(file_idx, call, caller_mod_scope)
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
        let self_expr_matches: Vec<(usize, usize)> = (self.self_named[file_idx].iter())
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
        let inits = self.named_in(file_idx, "__init__").iter().copied();
        let direct: Vec<usize> = inits
            .filter(|&i| {
                let info = &self.indexed[i];
                info.kind == SymbolKind::Method && info.container.as_deref() == Some(class_name)
            })
            .collect();
        if !direct.is_empty() || !self.file_has_class(file_idx, class_name) {
            return direct;
        }
        self.resolve_in_bases(file_idx, LanguageFamily::Python, class_name, "__init__")
    }

    fn same_file_qualified(
        &self,
        file_idx: usize,
        family: LanguageFamily,
        qual: &str,
        callee_name: &str,
        caller_mod_scope: &str,
    ) -> Vec<usize> {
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
                info.module_scope == caller_mod_scope
                    && ((info.kind == SymbolKind::Method
                        && info.container.as_deref() == Some(qual))
                        || (info.lexical_parent_range.is_none()
                            && is_qualified_name(&info.qualified_name)))
            })
            .collect();
        if !direct.is_empty() {
            return direct;
        }
        if family == LanguageFamily::Lua {
            // `M.f = local_fn` style aliases: `qual.callee_name` points at a local function.
            let aliases = self.files[file_idx].imports.iter().filter(|imp| {
                let alias = imp
                    .local_name
                    .strip_prefix(qual)
                    .and_then(|r| r.strip_prefix('.'));
                imp.is_reexport && imp.source_hint.is_empty() && alias == Some(callee_name)
            });
            let targets = aliases.filter_map(|imp| imp.imported_name.as_deref());
            let aliased: Vec<usize> = targets
                .flat_map(|target| self.named_in(file_idx, target))
                .copied()
                .filter(|&i| {
                    let info = &self.indexed[i];
                    info.kind != SymbolKind::Method && info.lexical_parent_range.is_none()
                })
                .collect();
            if !aliased.is_empty() {
                return aliased;
            }
        }
        let inheriting = matches!(family, LanguageFamily::Python | LanguageFamily::JsTs);
        if inheriting && self.file_has_class(file_idx, qual) {
            return self.resolve_in_bases(file_idx, family, qual, callee_name);
        }
        Vec::new()
    }

    fn resolve_via_imports(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        family: LanguageFamily,
        call: &RawCall,
        caller_mod_scope: &str,
    ) -> ImportLookup {
        match family {
            LanguageFamily::Rust => {
                self.resolve_rust_imports_in_scope(file_idx, file, call, caller_mod_scope)
            }
            LanguageFamily::JsTs => self.resolve_jsts_imports(file_idx, file, call),
            LanguageFamily::Go => self.resolve_go_imports(file_idx, file, call),
            LanguageFamily::Lua => self.resolve_lua_imports(file_idx, file, call),
            LanguageFamily::CCpp => {
                self.resolve_ccpp_imports(file_idx, file, call, caller_mod_scope)
            }
            LanguageFamily::Python => self.resolve_python_imports(file_idx, file, call),
        }
    }

    fn resolve_python_imports(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
    ) -> ImportLookup {
        let family = LanguageFamily::Python;
        let unqualified = call.qualifier.is_none() && !call.is_method_call;
        let mut scan = ImportScan::default();
        let mut glob_visited: HashSet<VisitKey> = HashSet::new();

        for imp in &file.imports {
            if unqualified && imp.kind == ImportKind::Glob {
                for target in self.files_matching_import(file_idx, file, imp, family) {
                    let name = &call.callee_name;
                    let found =
                        self.resolve_python_symbol_in_file(target, name, 0, &mut glob_visited);
                    if let PyLookup::Found(hits) = found {
                        scan.exact.extend(hits);
                    }
                }
            } else if unqualified {
                if imp.local_name == call.callee_name {
                    self.scan_python_direct_import(file_idx, file, imp, call, &mut scan);
                }
            } else if let Some(qual) = call.qualifier.as_deref() {
                if self.scan_python_qualified_import(file_idx, file, imp, call, qual, &mut scan) {
                    return ImportLookup::ExternalImport;
                }
            }
        }

        if !scan.exact.is_empty() {
            let hits = scan.exact.into_iter().collect();
            ImportLookup::Matched(tag_matches(hits, Confidence::Exact))
        } else if scan.external && !scan.project {
            ImportLookup::ExternalImport
        } else {
            ImportLookup::NotImported
        }
    }

    /// `from pkg import name` / `import name` used as a bare call `name()`.
    fn scan_python_direct_import(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        call: &RawCall,
        scan: &mut ImportScan,
    ) {
        let target_name = imp.imported_name.as_deref().unwrap_or(&call.callee_name);
        let targets = self.files_matching_import(file_idx, file, imp, LanguageFamily::Python);
        if targets.is_empty() {
            scan.external = true;
            return;
        }
        let (resolved, external_reexport) =
            self.python_symbols_in(&targets, target_name, &mut scan.exact);
        scan.project |= resolved;
        scan.external |= external_reexport && scan.exact.is_empty();
    }

    /// `mod.f()` / `Class.f()` through an import of `mod` / `Class`. Returns `true` when the
    /// call is known to go to an external re-export and nothing else can match.
    fn scan_python_qualified_import(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        call: &RawCall,
        qual: &str,
        scan: &mut ImportScan,
    ) -> bool {
        let family = LanguageFamily::Python;
        let root_qual = qual.split("::").next().and_then(|s| s.split('.').next());
        if root_qual != Some(imp.local_name.as_str()) {
            return false;
        }
        let imported_sym = imp.imported_name.as_deref().unwrap_or(&imp.local_name);
        let exact_mod_files = self.files_matching_import_module(file_idx, file, imp, qual, family);
        let base_files = self.files_matching_import(file_idx, file, imp, family);
        let class_part = qual.rsplit_once('.');
        let parent_mod_files = class_part
            .map(|(m, _)| self.files_matching_import_module(file_idx, file, imp, m, family))
            .unwrap_or_default();

        if exact_mod_files.is_empty() && base_files.is_empty() && parent_mod_files.is_empty() {
            scan.external = true;
            return false;
        }
        scan.project = true;

        let name = &call.callee_name;
        if imp.kind == ImportKind::Symbol && qual == imp.local_name {
            self.collect_python_class_methods(&base_files, imported_sym, name, &mut scan.exact);
        }
        if scan.exact.is_empty() {
            let (_, external_reexport) =
                self.python_symbols_in(&exact_mod_files, name, &mut scan.exact);
            if external_reexport && scan.exact.is_empty() {
                return true;
            }
        }
        if let (true, Some((_, class_part))) = (scan.exact.is_empty(), class_part) {
            self.collect_python_class_methods(&parent_mod_files, class_part, name, &mut scan.exact);
        }
        false
    }

    /// Looks `name` up in each of `targets`, adding hits to `exact`. Returns whether any target
    /// resolved (found or definitely absent) and whether any was an external re-export.
    fn python_symbols_in(
        &self,
        targets: &[usize],
        name: &str,
        exact: &mut BTreeSet<usize>,
    ) -> (bool, bool) {
        let mut visited = HashSet::new();
        let (mut resolved, mut external_reexport) = (false, false);
        for &target in targets {
            match self.resolve_python_symbol_in_file(target, name, 0, &mut visited) {
                PyLookup::Found(hits) => {
                    resolved = true;
                    exact.extend(hits);
                }
                PyLookup::ExternalReexport => external_reexport = true,
                PyLookup::NotFound => resolved = true,
            }
        }
        (resolved, external_reexport)
    }

    /// Adds method `method` of class `class_name`, as found in each of `targets`, to `exact`.
    fn collect_python_class_methods(
        &self,
        targets: &[usize],
        class_name: &str,
        method: &str,
        exact: &mut BTreeSet<usize>,
    ) {
        let mut visited = HashSet::new();
        for &target in targets {
            let classes = self.resolve_python_class_in_file(target, class_name, 0, &mut visited);
            for (cls_fidx, cls_name) in classes {
                self.collect_python_class_method(cls_fidx, &cls_name, method, exact);
            }
        }
    }

    fn files_matching_import(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        family: LanguageFamily,
    ) -> Vec<usize> {
        self.import_target_files(importing_fidx, file, imp, None, family)
    }

    fn files_matching_import_module(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        qual: &str,
        family: LanguageFamily,
    ) -> Vec<usize> {
        self.import_target_files(importing_fidx, file, imp, Some(qual), family)
    }

    fn import_target_files(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        qual: Option<&str>,
        family: LanguageFamily,
    ) -> Vec<usize> {
        let Some(expected) = resolve_import_module_path(file, imp, qual) else {
            return Vec::new();
        };
        let exact_only = imp.relative_dots > 0;
        self.lookup_module_candidates(importing_fidx, &file.path, &expected, family, exact_only)
    }

    /// O(1) lookup trying exact relative path, or for absolute imports walking non-package
    /// ancestor roots (and `<ancestor>/src/`) nearest-first while excluding the importing file itself.
    fn lookup_module_candidates(
        &self,
        importing_fidx: usize,
        importing_file: &str,
        expected: &str,
        family: LanguageFamily,
        exact_only: bool,
    ) -> Vec<usize> {
        let candidates =
            candidate_module_paths(importing_file, expected, exact_only, self.python_packages);
        for candidate in candidates {
            // Looked up with the owned key to avoid copying the candidate again.
            let files = self.by_module_path.get(&(family, candidate));
            let files = files.into_iter().flatten().copied();
            let hits: Vec<usize> = files
                .filter(|&fidx| exact_only || fidx != importing_fidx)
                .collect();
            if !hits.is_empty() {
                return hits;
            }
        }
        Vec::new()
    }
}

/// Accumulated state of scanning a file's imports for one call.
#[derive(Default)]
struct ImportScan {
    external: bool,
    project: bool,
    exact: BTreeSet<usize>,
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
        (LanguageFamily::CCpp, None) => {
            free_call && !call.is_constructor_call && is_c_stdlib_fn(name)
        }
        _ => false,
    }
}

/// Generates candidate module paths for a Python/module import.
/// Skips ancestor directories that contain `__init__.py` (they are packages, not `sys.path` roots),
/// and tries `<ancestor>/src/<expected>` at each non-package ancestor.
fn candidate_module_paths(
    importing_file: &str,
    expected: &str,
    exact_only: bool,
    python_packages: &HashSet<String>,
) -> Vec<String> {
    if exact_only {
        return vec![expected.to_string()];
    }
    let mut out: Vec<String> = Vec::new();
    let mut dir = parent_dir(importing_file);
    loop {
        if !python_packages.contains(dir) {
            let (direct, via_src) = if dir.is_empty() {
                (expected.to_string(), format!("src/{expected}"))
            } else {
                (format!("{dir}/{expected}"), format!("{dir}/src/{expected}"))
            };
            for candidate in [direct, via_src] {
                if !out.contains(&candidate) {
                    out.push(candidate);
                }
            }
        }
        if dir.is_empty() {
            return out;
        }
        dir = parent_dir(dir);
    }
}

fn resolve_import_module_path(
    file: &ExtractedFile,
    imp: &RawImport,
    qual: Option<&str>,
) -> Option<String> {
    let relative =
        |subpath: &str| resolve_relative_python_module(&file.path, imp.relative_dots, subpath);
    let Some(qual) = qual else {
        if imp.relative_dots > 0 {
            return relative(&imp.source_hint);
        }
        let cleaned = imp.source_hint.trim().replace('.', "/");
        return (!cleaned.is_empty()).then_some(cleaned);
    };
    if imp.kind != ImportKind::Module {
        if qual != imp.local_name {
            return None;
        }
        let sym = imp.imported_name.as_deref().unwrap_or(&imp.local_name);
        let combined = match imp.source_hint.as_str() {
            "" => sym.to_string(),
            hint => format!("{hint}.{sym}"),
        };
        if imp.relative_dots > 0 {
            return relative(&combined);
        }
        return Some(combined.replace('.', "/"));
    }
    if imp.relative_dots > 0 {
        return if qual == imp.local_name {
            relative(&imp.source_hint)
        } else {
            None
        };
    }
    // `qual` is the imported name itself or a dotted path below it.
    let below = qual.strip_prefix(imp.local_name.as_str())?;
    let below = below
        .strip_prefix('.')
        .or_else(|| below.is_empty().then_some(""))?;
    if !imp.is_aliased {
        // Unaliased `import pkg.helpers` or `import pkg`: `pkg.helpers` maps literally to `pkg/helpers`.
        return Some(qual.replace('.', "/"));
    }
    // `import pkg.helpers as h`: `h` -> `pkg/helpers`, `h.sub` -> `pkg/helpers/sub`.
    let base = imp.source_hint.replace('.', "/");
    Some(if below.is_empty() {
        base
    } else {
        format!("{base}/{}", below.replace('.', "/"))
    })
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

fn module_stem(file_path: &str, family: LanguageFamily) -> String {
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
            return parent_name.to_string();
        }
    }
    stem.to_string()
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
