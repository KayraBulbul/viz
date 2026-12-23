use crate::analyze::{
    rust_crate_context, ExtractedFile, ImportKind, RawCall, RawDef, RawImport, RustCrateContext,
    RustWorkspaceInfo,
};
use crate::schema::{Confidence, Edge, LanguageFamily, Node, SymbolKind};
use rayon::prelude::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;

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

pub fn resolve_graph(
    files: &[ExtractedFile],
    rust_ws: &RustWorkspaceInfo,
) -> (Vec<Node>, Vec<Edge>, Vec<String>) {
    let mut nodes: Vec<Node> = Vec::new();
    let mut indexed: Vec<IndexedNode> = Vec::new();
    let mut file_nodes: Vec<Vec<usize>> = vec![Vec::new(); files.len()];
    let mut by_name: HashMap<(LanguageFamily, String), Vec<usize>> = HashMap::new();
    let mut by_qualified: HashMap<(LanguageFamily, String), Vec<usize>> = HashMap::new();
    let mut by_container_and_name: HashMap<(LanguageFamily, String, String), Vec<usize>> =
        HashMap::new();
    let mut by_module_path: HashMap<(LanguageFamily, String), Vec<usize>> = HashMap::new();
    let mut by_file_path: HashMap<String, usize> = HashMap::with_capacity(files.len());
    let mut by_class_name: HashMap<(LanguageFamily, String), Vec<usize>> = HashMap::new();
    let mut python_packages: HashSet<String> = HashSet::new();
    let mut go_packages: HashMap<(String, String), Vec<usize>> = HashMap::new();
    let mut go_dir_files: HashMap<String, Vec<usize>> = HashMap::new();
    let mut ccpp_by_stem: HashMap<String, Vec<usize>> = HashMap::new();
    let mut ccpp_by_basename_stem: HashMap<String, Vec<usize>> = HashMap::new();
    let mut ccpp_by_filename: HashMap<String, Vec<usize>> = HashMap::new();
    let mut ccpp_known_namespaces: HashSet<String> = HashSet::new();
    let mut rust_contexts: Vec<Option<RustCrateContext>> = Vec::with_capacity(files.len());
    let mut rust_aliased_names: HashSet<String> = HashSet::new();
    let mut used_ids: HashSet<String> = HashSet::new();

    for (file_idx, file) in files.iter().enumerate() {
        by_file_path.insert(file.path.clone(), file_idx);
        let family = file.language.family();
        if family == LanguageFamily::Rust {
            for imp in &file.imports {
                if imp.is_aliased {
                    rust_aliased_names.insert(imp.local_name.clone());
                }
            }
        } else if family == LanguageFamily::CCpp {
            let full_stem = strip_extension(&file.path).to_string();
            ccpp_by_stem.entry(full_stem).or_default().push(file_idx);
            if let Some(base_stem) = Path::new(&file.path).file_stem().and_then(|s| s.to_str()) {
                ccpp_by_basename_stem
                    .entry(base_stem.to_string())
                    .or_default()
                    .push(file_idx);
            }
            if let Some(fname) = Path::new(&file.path).file_name().and_then(|s| s.to_str()) {
                ccpp_by_filename
                    .entry(fname.to_string())
                    .or_default()
                    .push(file_idx);
            }
            if let Some(namespaces) = file.defined_types.get("__ns__") {
                for ns in namespaces {
                    ccpp_known_namespaces.insert(ns.clone());
                }
            }
        }
    }

    for (file_idx, file) in files.iter().enumerate() {
        let family = file.language.family();

        if family == LanguageFamily::Python
            && (file.path == "__init__.py" || file.path.ends_with("/__init__.py"))
        {
            let pkg_dir = file
                .path
                .strip_suffix("/__init__.py")
                .unwrap_or("")
                .to_string();
            python_packages.insert(pkg_dir);
        }

        if family == LanguageFamily::Go {
            let dir = parent_dir(&file.path).to_string();
            let pkg = file.package_name.clone().unwrap_or_default();
            go_packages
                .entry((dir.clone(), pkg))
                .or_default()
                .push(file_idx);
            if !file.path.ends_with("_test.go") && file.package_name.as_deref() != Some("main") {
                go_dir_files.entry(dir).or_default().push(file_idx);
            }
        }

        let rust_ctx = if family == LanguageFamily::Rust {
            Some(rust_crate_context(
                &file.path,
                &rust_ws.manifest_dirs,
                &by_file_path,
            ))
        } else {
            None
        };
        rust_contexts.push(rust_ctx);

        let norm_mod = normalize_module_path(&file.path, family);
        by_module_path
            .entry((family, norm_mod))
            .or_default()
            .push(file_idx);

        let mut classes_in_file: HashSet<String> = HashSet::new();
        for cls in file.class_bases.keys() {
            classes_in_file.insert(cls.clone());
        }

        let stem = module_stem(&file.path, family);
        for def in &file.defs {
            // Reclassify C++ out-of-line namespace functions (`void app::outer() {}`) ONLY when
            // the full qualified prefix is a known declared `namespace` (and not a class declared
            // in the same file). Otherwise keep `Method` so macro-decorated classes keep their container.
            let mut def_kind = def.kind;
            let mut def_container = def.container.clone();
            let mut def_mod_scope = def.module_scope.clone();
            if family == LanguageFamily::CCpp && def_kind == SymbolKind::Method {
                if let Some(ref cont) = def_container {
                    let qual_prefix = def
                        .qualified_name
                        .rsplit_once("::")
                        .map(|(p, _)| p)
                        .unwrap_or("");
                    let expected_class_scope = qual_prefix
                        .rsplit_once("::")
                        .map(|(ns, _)| ns)
                        .unwrap_or("");
                    let is_local_or_included_class = ccpp_file_or_headers_declare_class(
                        file_idx,
                        expected_class_scope,
                        cont,
                        files,
                        &by_file_path,
                        &ccpp_by_stem,
                        &ccpp_by_basename_stem,
                        &ccpp_by_filename,
                    );
                    if !qual_prefix.is_empty()
                        && ccpp_known_namespaces.contains(qual_prefix)
                        && !is_local_or_included_class
                        && def.name != *cont
                        && def.name != format!("~{cont}")
                    {
                        def_kind = SymbolKind::Function;
                        def_container = None;
                        def_mod_scope = qual_prefix.to_string();
                    } else if let Some(ns_cand) = qual_prefix.strip_suffix(&format!("::{cont}")) {
                        // Out-of-line method `void app::Widget::draw()` inherits its enclosing
                        // namespace (`app`) for unqualified lookups inside the method body.
                        let mut cur = ns_cand;
                        while !cur.is_empty() {
                            if ccpp_known_namespaces.contains(cur) {
                                if cur.len() > def_mod_scope.len() {
                                    def_mod_scope = cur.to_string();
                                }
                                break;
                            }
                            cur = cur.rsplit_once("::").map(|(p, _)| p).unwrap_or("");
                        }
                    }
                }
            }

            let id = make_unique_id(&file.path, def, &mut used_ids);
            let idx = indexed.len();
            nodes.push(Node {
                id: id.clone(),
                name: def.name.clone(),
                qualified_name: def.qualified_name.clone(),
                kind: def_kind,
                file: Some(file.path.clone()),
                line: def.line,
                end_line: def.end_line,
                col: def.col,
                signature: def.signature.clone(),
                is_entry_point: false,
                external: false,
            });
            indexed.push(IndexedNode {
                id,
                file_path: file.path.clone(),
                file_stem: stem.clone(),
                qualified_name: def.qualified_name.clone(),
                container: def_container.clone(),
                module_scope: def_mod_scope,
                lexical_parent_range: def.lexical_parent_range,
                kind: def_kind,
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
            file_nodes[file_idx].push(idx);
            by_name
                .entry((family, def.name.clone()))
                .or_default()
                .push(idx);
            if def.lexical_parent_range.is_none() {
                by_qualified
                    .entry((family, def.qualified_name.clone()))
                    .or_default()
                    .push(idx);
            }
            if let Some(ref container) = def_container {
                if def_kind == SymbolKind::Method {
                    classes_in_file.insert(container.clone());
                    by_container_and_name
                        .entry((family, container.clone(), def.name.clone()))
                        .or_default()
                        .push(idx);
                }
            }
        }

        if let Some(top_types) = file.defined_types.get("") {
            for ty in top_types {
                if ty != "default" {
                    classes_in_file.insert(ty.clone());
                }
            }
        }
        for cls in classes_in_file {
            by_class_name
                .entry((family, cls))
                .or_default()
                .push(file_idx);
        }
    }

    let file_names: Vec<HashMap<&str, Vec<usize>>> = files
        .par_iter()
        .zip(&file_nodes)
        .map(|(file, nodes)| {
            let mut names: HashMap<&str, Vec<usize>> = HashMap::new();
            for (def, &i) in file.defs.iter().zip(nodes) {
                names.entry(def.name.as_str()).or_default().push(i);
            }
            names
        })
        .collect();
    let self_named: Vec<Vec<usize>> = file_nodes
        .iter()
        .map(|nodes| {
            let has_self_name = |&&i: &&usize| indexed[i].inner_self_name.is_some();
            nodes.iter().filter(has_self_name).copied().collect()
        })
        .collect();
    let enclosing: Vec<Vec<(usize, Option<usize>)>> = file_nodes
        .par_iter()
        .map(|nodes| enclosing_table(nodes, &indexed))
        .collect();

    // Synthetic module entry nodes for scripting languages with top-level calls.
    let mut module_node_ids: Vec<Option<String>> = vec![None; files.len()];
    for (file_idx, file) in files.iter().enumerate() {
        if !file.allow_module_entry {
            continue;
        }
        let has_top_level_call = file
            .calls
            .iter()
            .any(|call| find_enclosing_def(&enclosing[file_idx], call.byte).is_none());
        if has_top_level_call {
            let id = format!("{}::<module>:1", file.path);
            let family = file.language.family();
            nodes.push(Node {
                id: id.clone(),
                name: "<module>".to_string(),
                qualified_name: format!("{}::<module>", file.path),
                kind: SymbolKind::Function,
                file: Some(file.path.clone()),
                line: 1,
                end_line: file.line_count,
                col: 1,
                signature: format!("<module {}>", file.path),
                is_entry_point: false,
                external: false,
            });
            indexed.push(IndexedNode {
                id: id.clone(),
                file_path: file.path.clone(),
                file_stem: module_stem(&file.path, family),
                qualified_name: format!("{}::<module>", file.path),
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
                is_main: true,
                start_byte: 0,
                end_byte: usize::MAX,
            });
            module_node_ids[file_idx] = Some(id);
        }
    }

    // Infer `explicit_root_file` for Rust submodules when both `<crate_dir>/lib.rs` and
    // `<crate_dir>/main.rs` exist: if a top-level module name is declared exclusively in one
    // crate root, bind its submodules to that root so `main.rs`'s `#[path]` or items never leak
    // into `lib.rs` modules (and vice versa).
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
        let rel = if rctx.crate_dir.is_empty() {
            file.path.as_str()
        } else if let Some(stripped) = file.path.strip_prefix(&format!("{}/", rctx.crate_dir)) {
            stripped
        } else {
            continue;
        };
        let top_seg = rel.split('/').next().unwrap_or("");
        let top_mod = top_seg.strip_suffix(".rs").unwrap_or(top_seg);
        if top_mod.is_empty() {
            continue;
        }
        let norm_file_mod = normalize_module_path(&file.path, LanguageFamily::Rust);
        let root_owns_file = |root_fidx: usize| -> bool {
            let root_dir = rust_contexts[root_fidx]
                .as_ref()
                .map(|c| c.child_mod_dir.as_str())
                .unwrap_or("");
            files[root_fidx].declared_mods.iter().any(|dm| {
                if !dm.module_scope.is_empty() {
                    return false;
                }
                if dm.name == top_mod && !dm.has_unconditional_path_attr {
                    return true;
                }
                dm.path_attrs.iter().any(|attr_path| {
                    let target = resolve_relative_rust_path_attr(root_dir, attr_path);
                    norm_file_mod == target
                        || norm_file_mod.starts_with(&format!("{target}/"))
                        || target.rsplit_once('/').is_some_and(|(p, _)| {
                            p != root_dir
                                && (root_dir.is_empty() || p.starts_with(&format!("{root_dir}/")))
                                && norm_file_mod
                                    .strip_prefix(&format!("{p}/"))
                                    .and_then(|r| r.split('/').next())
                                    .is_some_and(|child| {
                                        by_module_path
                                            .get(&(LanguageFamily::Rust, target.clone()))
                                            .is_some_and(|fs| {
                                                fs.iter().any(|&f| {
                                                    files[f].declared_mods.iter().any(|d| {
                                                        d.module_scope.is_empty()
                                                            && (d.name == child
                                                                || d.path_attrs.iter().any(|a| {
                                                                    let t =
                                                                        resolve_relative_rust_path_attr(
                                                                            p, a,
                                                                        );
                                                                    norm_file_mod == t
                                                                        || norm_file_mod
                                                                            .starts_with(&format!(
                                                                                "{t}/"
                                                                            ))
                                                                }))
                                                    })
                                                })
                                            })
                                    })
                        })
                })
            })
        };
        let in_lib = root_owns_file(lib_fidx);
        let in_main = root_owns_file(main_fidx);
        if in_lib && !in_main {
            if let Some(rc) = rust_contexts[file_idx].as_mut() {
                rc.explicit_root_file = Some(lib_path);
            }
        } else if in_main && !in_lib {
            if let Some(rc) = rust_contexts[file_idx].as_mut() {
                rc.explicit_root_file = Some(main_path);
            }
        }
    }

    // Precompute all `#[path]` / `#[cfg_attr(..., path = "...")]` module declarations so lookups
    // in `resolve_rust_absolute_path` and `resolve_rust_simple_mod_targets` are O(1).
    let mut rust_path_attr_map: HashMap<VisitKey, RustPathAttrEntry> = HashMap::new();
    let mut rust_path_attr_names: HashSet<String> = HashSet::new();
    for (file_idx, file) in files.iter().enumerate() {
        let Some(rctx) = rust_contexts[file_idx].as_ref() else {
            continue;
        };
        if file.declared_mods.iter().all(|dm| dm.path_attrs.is_empty()) {
            continue;
        }
        let file_parent = Path::new(&file.path)
            .parent()
            .and_then(|p| p.to_str())
            .unwrap_or("");
        let mut mod_keys: HashSet<(String, String)> = HashSet::new();
        for dm in &file.declared_mods {
            if !dm.path_attrs.is_empty() {
                mod_keys.insert((dm.module_scope.clone(), dm.name.clone()));
            }
        }
        for (mod_scope, mod_name) in mod_keys {
            let scope_dir = join_slash(&rctx.child_mod_dir, &mod_scope.replace("::", "/"));
            let (primary_dir, secondary_dir) = if mod_scope.is_empty() && file_parent != scope_dir {
                (file_parent, Some(scope_dir.as_str()))
            } else if file_parent != scope_dir {
                (scope_dir.as_str(), Some(file_parent))
            } else {
                (scope_dir.as_str(), None)
            };

            let mut results = Vec::new();
            let mut saw_any_path_attr = false;
            let mut include_default_fallback = false;
            let mut has_inline_variant = false;
            for dm in &file.declared_mods {
                if dm.module_scope != mod_scope || dm.name != mod_name {
                    continue;
                }
                if dm.is_inline {
                    has_inline_variant = true;
                    continue;
                }
                if dm.path_attrs.is_empty() {
                    if saw_any_path_attr || dm.is_cfg_gated {
                        include_default_fallback = true;
                    }
                    continue;
                }
                saw_any_path_attr = true;
                if !dm.has_unconditional_path_attr {
                    include_default_fallback = true;
                }
                for attr_path in &dm.path_attrs {
                    let cand1 = resolve_relative_rust_path_attr(primary_dir, attr_path);
                    if rust_mod_exists_in(&by_module_path, &by_file_path, &cand1) {
                        if !results.contains(&cand1) {
                            results.push(cand1);
                        }
                        continue;
                    }
                    if let Some(sec) = secondary_dir {
                        let cand2 = resolve_relative_rust_path_attr(sec, attr_path);
                        if rust_mod_exists_in(&by_module_path, &by_file_path, &cand2)
                            && !results.contains(&cand2)
                        {
                            results.push(cand2);
                        }
                    }
                }
            }
            if saw_any_path_attr && include_default_fallback {
                let default_mod = join_slash(&scope_dir, &mod_name);
                if rust_mod_exists_in(&by_module_path, &by_file_path, &default_mod)
                    && !results.contains(&default_mod)
                {
                    results.push(default_mod);
                }
            }
            if !results.is_empty() || has_inline_variant {
                rust_path_attr_names.insert(mod_name.clone());
                rust_path_attr_map.insert(
                    (file_idx, mod_scope, mod_name),
                    RustPathAttrEntry {
                        file_variants: results,
                        has_inline_variant,
                    },
                );
            }
        }
    }

    // Each worker thread gets its own context so the memo caches need no locking.
    let make_ctx = || ResolverCtx {
        files,
        indexed: &indexed,
        file_nodes: &file_nodes,
        file_names: &file_names,
        self_named: &self_named,
        by_name: &by_name,
        by_qualified: &by_qualified,
        by_container_and_name: &by_container_and_name,
        by_module_path: &by_module_path,
        by_file_path: &by_file_path,
        by_class_name: &by_class_name,
        python_packages: &python_packages,
        go_packages: &go_packages,
        go_dir_files: &go_dir_files,
        go_modules: &rust_ws.go_modules,
        ccpp_by_stem: &ccpp_by_stem,
        ccpp_by_basename_stem: &ccpp_by_basename_stem,
        ccpp_by_filename: &ccpp_by_filename,
        rust_contexts: &rust_contexts,
        rust_aliased_names: &rust_aliased_names,
        rust_crates: &rust_ws.crate_srcs,
        rust_path_attr_map: &rust_path_attr_map,
        rust_path_attr_names: &rust_path_attr_names,
        reexported_mod_cache: RefCell::new(HashMap::new()),
        external_import_cache: RefCell::new(HashMap::new()),
        ccpp_includes_cache: RefCell::new(HashMap::new()),
    };

    let per_file: Vec<(Vec<Edge>, Vec<Node>, Vec<usize>)> = files
        .par_iter()
        .enumerate()
        .map_init(make_ctx, |ctx, (file_idx, file)| {
            let mut edges: Vec<Edge> = Vec::new();
            let mut externals: Vec<Node> = Vec::new();
            // Project nodes called by a different node (used for entry-point detection).
            let mut called: Vec<usize> = Vec::new();
            let mut seen_edges: HashSet<(usize, usize, usize, usize)> = HashSet::new();
            let mut seen_external: HashMap<String, usize> = HashMap::new();
            for call in &file.calls {
                let enclosing_idx = find_enclosing_def(&enclosing[file_idx], call.byte);
                let (caller_key, caller_id, caller_container, caller_mod_scope) =
                    match enclosing_idx {
                        Some(idx) => (
                            idx,
                            &indexed[idx].id,
                            indexed[idx].container.as_deref(),
                            indexed[idx].module_scope.as_str(),
                        ),
                        None => match &module_node_ids[file_idx] {
                            Some(mod_id) => (usize::MAX, mod_id, None, ""),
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
                            caller_id: caller_id.clone(),
                            callee_id: callee_id.to_string(),
                            file: file.path.clone(),
                            line: call.line,
                            col: call.col,
                            confidence,
                        });
                    }
                };

                if resolved.is_empty() {
                    let ext_label = format_external_label(call, known_external_import);
                    let ext_id = format!("ext::{ext_label}");
                    // Externals are keyed past the project nodes so they never collide with them.
                    let next_key = indexed.len() + externals.len();
                    let ext_key = *seen_external.entry(ext_id.clone()).or_insert(next_key);
                    if ext_key == next_key {
                        externals.push(Node {
                            id: ext_id.clone(),
                            name: call.callee_name.clone(),
                            qualified_name: ext_label.clone(),
                            kind: SymbolKind::External,
                            file: None,
                            line: 0,
                            end_line: 0,
                            col: 0,
                            signature: ext_label,
                            is_entry_point: false,
                            external: true,
                        });
                    }
                    push(ext_key, &ext_id, Confidence::External);
                } else {
                    for (target_idx, confidence) in resolved {
                        push(target_idx, &indexed[target_idx].id, confidence);
                    }
                }
            }
            (edges, externals, called)
        })
        .collect();

    let mut external_nodes: BTreeMap<String, Node> = BTreeMap::new();
    let mut edges: Vec<Edge> = Vec::new();
    let mut has_incoming = vec![false; indexed.len()];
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

    // Entry-point detection over non-external project nodes.
    let mut entry_indices: Vec<usize> = Vec::new();
    for (idx, info) in indexed.iter().enumerate() {
        if info.is_main || !has_incoming[idx] {
            entry_indices.push(idx);
        }
    }

    if entry_indices.is_empty() && !indexed.is_empty() {
        let exported: Vec<usize> = indexed
            .iter()
            .enumerate()
            .filter(|(_, info)| info.is_exported)
            .map(|(i, _)| i)
            .collect();
        if !exported.is_empty() {
            entry_indices = exported;
        } else {
            entry_indices = (0..indexed.len()).collect();
        }
    }

    entry_indices.sort_by(|&a, &b| {
        let ia = &indexed[a];
        let ib = &indexed[b];
        ib.is_main
            .cmp(&ia.is_main)
            .then_with(|| ib.is_exported.cmp(&ia.is_exported))
            .then_with(|| ia.file_path.cmp(&ib.file_path))
            .then_with(|| ia.line.cmp(&ib.line))
            .then_with(|| ia.col.cmp(&ib.col))
    });

    let mut entry_points: Vec<String> = Vec::with_capacity(entry_indices.len());
    for idx in entry_indices {
        nodes[idx].is_entry_point = true;
        entry_points.push(nodes[idx].id.clone());
    }

    nodes.extend(external_nodes.into_values());

    (nodes, edges, entry_points)
}

struct ResolverCtx<'a> {
    files: &'a [ExtractedFile],
    indexed: &'a [IndexedNode],
    file_nodes: &'a [Vec<usize>],
    /// Per file: definition name -> node indices, in `file_nodes` order.
    file_names: &'a [HashMap<&'a str, Vec<usize>>],
    /// Per file: the (rare) definitions that carry an `inner_self_name`.
    self_named: &'a [Vec<usize>],
    by_name: &'a HashMap<(LanguageFamily, String), Vec<usize>>,
    by_qualified: &'a HashMap<(LanguageFamily, String), Vec<usize>>,
    by_container_and_name: &'a HashMap<(LanguageFamily, String, String), Vec<usize>>,
    by_module_path: &'a HashMap<(LanguageFamily, String), Vec<usize>>,
    by_file_path: &'a HashMap<String, usize>,
    by_class_name: &'a HashMap<(LanguageFamily, String), Vec<usize>>,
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
        let found = self.by_name.get(&(family, name.to_string()));
        found.map_or(&[], Vec::as_slice)
    }

    /// Project-wide top-level definitions with this exact qualified name.
    fn qualified(&self, family: LanguageFamily, qualified_name: &str) -> &'a [usize] {
        let found = self.by_qualified.get(&(family, qualified_name.to_string()));
        found.map_or(&[], Vec::as_slice)
    }

    /// Project-wide methods called `name` on the type or class `container`.
    fn methods_named(&self, family: LanguageFamily, container: &str, name: &str) -> &'a [usize] {
        let key = (family, container.to_string(), name.to_string());
        self.by_container_and_name
            .get(&key)
            .map_or(&[], Vec::as_slice)
    }

    /// Files whose normalized module path is `module_path`.
    fn module_files(&self, family: LanguageFamily, module_path: &str) -> &'a [usize] {
        let found = self.by_module_path.get(&(family, module_path.to_string()));
        found.map_or(&[], Vec::as_slice)
    }

    /// Files that declare a class or type called `class_name`.
    fn class_files(&self, family: LanguageFamily, class_name: &str) -> &'a [usize] {
        let found = self.by_class_name.get(&(family, class_name.to_string()));
        found.map_or(&[], Vec::as_slice)
    }

    /// Definitions called `name` in file `fidx`, in source order.
    fn named_in(&self, fidx: usize, name: &str) -> &'a [usize] {
        self.file_names[fidx].get(name).map_or(&[], Vec::as_slice)
    }

    fn resolve_call(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
        caller_container: Option<&str>,
        caller_mod_scope: &str,
    ) -> (Vec<(usize, Confidence)>, bool) {
        let family = file.language.family();

        // 1. Receiver `self`/`Self`/`cls`/`this` or `super()` calls.
        if let Some(qual) = call.qualifier.as_deref() {
            let is_self_receiver = (call.is_method_call && matches!(qual, "self" | "cls" | "this"))
                || (!call.is_method_call && qual == "Self");
            if is_self_receiver {
                return (
                    self.resolve_self_call(
                        file_idx,
                        family,
                        call,
                        caller_container,
                        caller_mod_scope,
                    ),
                    false,
                );
            }
            if call.is_method_call && qual == "super" {
                return (
                    self.resolve_super_method(file_idx, family, call, caller_container),
                    false,
                );
            }
        }

        // In Rust, `.method()` is ALWAYS a receiver method call.
        if family == LanguageFamily::Rust && call.is_method_call {
            return (
                self.heuristic_method_fallback(family, &call.callee_name),
                false,
            );
        }

        // 2. Explicit stdlib/module paths (Rust `std::`/`self::`/`super::`/`crate::`, C++ `std::`/`::f()`).
        if family == LanguageFamily::CCpp && !call.is_method_call {
            if let Some(qual) = call.qualifier.as_deref() {
                if qual == "::" {
                    // Explicit global-scope call (`::reset()`, `::close(fd)`, `::W(1)`): skip
                    // class members and enclosing namespaces; search ONLY global free functions
                    // and global constructors in same file and included headers, then fall back
                    // heuristically to project-wide global free functions / constructors.
                    let reachable = self.ccpp_included_files(file_idx);
                    if !call.is_constructor_call {
                        let same_global = self.same_file_in_exact_scope(file_idx, call, "");
                        if !same_global.is_empty() {
                            return (tag_matches(same_global, Confidence::Exact), false);
                        }
                        let mut hdr_global = Vec::new();
                        for &other_fidx in &reachable {
                            for &i in self.named_in(other_fidx, &call.callee_name) {
                                let info = &self.indexed[i];
                                if info.is_exported
                                    && info.kind != SymbolKind::Method
                                    && info.lexical_parent_range.is_none()
                                    && info.module_scope.is_empty()
                                {
                                    hdr_global.push(i);
                                }
                            }
                        }
                        if !hdr_global.is_empty() {
                            return (tag_matches(hdr_global, Confidence::Exact), false);
                        }
                    }
                    // Global-scope constructor (`::W(1)` or `new ::W(1)`) in same file / headers.
                    let mut ctor_hits = Vec::new();
                    for &fidx in std::iter::once(&file_idx).chain(reachable.iter()) {
                        for &i in self.named_in(fidx, &call.callee_name) {
                            let info = &self.indexed[i];
                            if info.kind == SymbolKind::Method
                                && info.container.as_deref() == Some(call.callee_name.as_str())
                                && info.module_scope.is_empty()
                                && (info.is_exported || fidx == file_idx)
                            {
                                ctor_hits.push(i);
                            }
                        }
                    }
                    if !ctor_hits.is_empty() {
                        return (tag_matches(ctor_hits, Confidence::Exact), false);
                    }
                    // Heuristic fallback for global-scope project definitions declared in a header
                    // whose `.cpp` implementation isn't directly paired (`::engine_reset()`).
                    if !is_c_stdlib_fn(&call.callee_name) {
                        if let Some(cands) = self
                            .by_name
                            .get(&(LanguageFamily::CCpp, call.callee_name.clone()))
                        {
                            let global_cands: Vec<usize> = cands
                                .iter()
                                .copied()
                                .filter(|&i| {
                                    let info = &self.indexed[i];
                                    if !info.is_exported
                                        || info.lexical_parent_range.is_some()
                                        || !info.module_scope.is_empty()
                                    {
                                        return false;
                                    }
                                    let is_ctor = info.kind == SymbolKind::Method
                                        && info.container.as_deref()
                                            == Some(call.callee_name.as_str());
                                    if call.is_constructor_call {
                                        is_ctor
                                    } else {
                                        info.kind != SymbolKind::Method || is_ctor
                                    }
                                })
                                .collect();
                            if !global_cands.is_empty() && global_cands.len() <= 8 {
                                return (tag_matches(global_cands, Confidence::Heuristic), false);
                            }
                        }
                    }
                    return (Vec::new(), true);
                }
                let clean_q = qual.strip_prefix("::").unwrap_or(qual);
                if clean_q == "std" || clean_q.starts_with("std::") {
                    return (Vec::new(), true);
                }
            }
        }
        if family == LanguageFamily::Rust && !call.is_method_call {
            if let Some(qual) = call.qualifier.as_deref() {
                if is_rust_stdlib_path(qual) {
                    return (Vec::new(), true);
                }
                if is_rust_relative_or_crate_path(qual) {
                    let mut visited = HashSet::new();
                    let (matches, conf) = self.resolve_rust_module_path(
                        file_idx,
                        file,
                        qual,
                        &call.callee_name,
                        caller_mod_scope,
                        0,
                        &mut visited,
                    );
                    return (tag_matches(matches, conf), false);
                }
            }
        }

        // 3. Same-file lexical scope match.
        if call.qualifier.is_none() && !call.is_method_call {
            if family == LanguageFamily::JsTs && call.is_constructor_call {
                let ctor = self.same_file_jsts_constructor(file_idx, &call.callee_name);
                if !ctor.is_empty() {
                    return (tag_matches(ctor, Confidence::Exact), false);
                }
                if self.file_has_class(file_idx, &call.callee_name) {
                    return (Vec::new(), false);
                }
            }
            if family == LanguageFamily::CCpp && call.is_constructor_call {
                let ctor = self.same_file_ccpp_constructor(file_idx, &call.callee_name);
                if !ctor.is_empty() {
                    return (tag_matches(ctor, Confidence::Exact), false);
                }
            }
            // In C++, unqualified calls inside a class method check class members and base classes
            // BEFORE enclosing/global free functions, then search each enclosing namespace across
            // both the same file and included headers before moving outward to parent/global scope.
            if family == LanguageFamily::CCpp && !call.is_constructor_call {
                if let Some(container) = caller_container {
                    let member_hits =
                        self.resolve_ccpp_member_call(file_idx, &call.callee_name, container);
                    if !member_hits.is_empty() {
                        return (tag_matches(member_hits, Confidence::Exact), false);
                    }
                    let base_hits = self.resolve_in_bases(
                        file_idx,
                        LanguageFamily::CCpp,
                        container,
                        &call.callee_name,
                    );
                    if !base_hits.is_empty() {
                        return (tag_matches(base_hits, Confidence::Exact), false);
                    }
                }
                match self.resolve_ccpp_unqualified_in_scopes(
                    file_idx,
                    file,
                    call,
                    caller_mod_scope,
                ) {
                    ImportLookup::Matched(hits) => return (hits, false),
                    ImportLookup::ExternalImport => return (Vec::new(), true),
                    ImportLookup::NotImported => {}
                }
                let ctor = self.same_file_ccpp_constructor(file_idx, &call.callee_name);
                if !ctor.is_empty() {
                    return (tag_matches(ctor, Confidence::Exact), false);
                }
            } else {
                let same_file = self.same_file_in_scope(file_idx, family, call, caller_mod_scope);
                if !same_file.is_empty() {
                    return (tag_matches(same_file, Confidence::Exact), false);
                }
            }
            // In Go, all `.go` files in the same directory and `package` share one namespace.
            if family == LanguageFamily::Go {
                let pkg_hits = self.same_go_package_fn(file_idx, file, &call.callee_name);
                if !pkg_hits.is_empty() {
                    return (tag_matches(pkg_hits, Confidence::Exact), false);
                }
            }
            if family == LanguageFamily::JsTs
                && !call.is_constructor_call
                && call
                    .callee_name
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_uppercase())
            {
                let comp = self.same_file_jsts_component_class(file_idx, &call.callee_name);
                if !comp.is_empty() {
                    return (tag_matches(comp, Confidence::Exact), false);
                }
            }
            if family == LanguageFamily::Python {
                let ctor = self.same_file_constructor(file_idx, &call.callee_name);
                if !ctor.is_empty() {
                    return (tag_matches(ctor, Confidence::Exact), false);
                }
            }
        } else if let Some(qual) = call.qualifier.as_deref() {
            if !(family == LanguageFamily::JsTs && call.is_constructor_call) {
                let same_file_container = self.same_file_qualified(
                    file_idx,
                    family,
                    qual,
                    &call.callee_name,
                    caller_mod_scope,
                );
                if !same_file_container.is_empty() {
                    return (tag_matches(same_file_container, Confidence::Exact), false);
                }
            }
        }

        // 4. Import-guided cross-file resolution.
        match self.resolve_via_imports(file_idx, file, family, call, caller_mod_scope) {
            ImportLookup::Matched(matches) => {
                return (matches, false);
            }
            ImportLookup::ExternalImport => {
                return (Vec::new(), true);
            }
            ImportLookup::NotImported => {}
        }

        // 4b. Built-in globals and standard library functions stay External unless locally defined or imported.
        if family == LanguageFamily::JsTs {
            if let Some(qual) = call.qualifier.as_deref() {
                if is_jsts_builtin_global(qual) {
                    return (Vec::new(), true);
                }
            } else if !call.is_method_call && is_jsts_builtin_fn(&call.callee_name) {
                return (Vec::new(), true);
            }
        } else if family == LanguageFamily::Go {
            if call.qualifier.is_none()
                && !call.is_method_call
                && is_go_builtin_fn(&call.callee_name)
            {
                return (Vec::new(), true);
            }
        } else if family == LanguageFamily::Lua {
            if let Some(qual) = call.qualifier.as_deref() {
                if is_lua_builtin_global(qual) {
                    return (Vec::new(), true);
                }
            } else if !call.is_method_call && is_lua_builtin_fn(&call.callee_name) {
                return (Vec::new(), true);
            }
        } else if family == LanguageFamily::CCpp
            && call.qualifier.is_none()
            && !call.is_method_call
            && !call.is_constructor_call
            && is_c_stdlib_fn(&call.callee_name)
        {
            return (Vec::new(), true);
        }

        // 5. Rust local child module / inline module / workspace crate qualified calls (no `use`).
        if family == LanguageFamily::Rust && !call.is_method_call {
            if let Some(qual) = call.qualifier.as_deref() {
                let mut visited = HashSet::new();
                let (rust_hits, conf) = self.resolve_rust_unprefixed_path(
                    file_idx,
                    qual,
                    &call.callee_name,
                    caller_mod_scope,
                    0,
                    &mut visited,
                );
                if !rust_hits.is_empty() {
                    return (tag_matches(rust_hits, conf), false);
                }
            }
        }

        // 6. Same-language qualified project match (single-segment Type::method or Class.method).
        if family == LanguageFamily::JsTs && call.is_constructor_call {
            if let Some(list) = self.by_container_and_name.get(&(
                LanguageFamily::JsTs,
                call.callee_name.clone(),
                "constructor".to_string(),
            )) {
                if !list.is_empty() && list.len() <= MAX_HEURISTIC_TARGETS {
                    return (tag_matches(list.clone(), Confidence::Heuristic), false);
                }
            }
            return (Vec::new(), false);
        }
        if family == LanguageFamily::CCpp && call.is_constructor_call {
            if let Some(list) = self.by_container_and_name.get(&(
                LanguageFamily::CCpp,
                call.callee_name.clone(),
                call.callee_name.clone(),
            )) {
                if !list.is_empty() && list.len() <= MAX_HEURISTIC_TARGETS {
                    return (tag_matches(list.clone(), Confidence::Heuristic), false);
                }
            }
            return (Vec::new(), false);
        }

        if let Some(qual) = call.qualifier.as_deref() {
            let mut qual_matches: BTreeSet<usize> = BTreeSet::new();

            if !qual.contains("::") && !qual.contains('.') {
                for sep in ["::", "."] {
                    let key = format!("{qual}{sep}{}", call.callee_name);
                    qual_matches.extend(self.qualified(family, &key));
                }
                qual_matches.extend(self.methods_named(family, qual, &call.callee_name));
            }

            if !call.is_method_call && family != LanguageFamily::Rust {
                if let Some(candidates) = self.by_name.get(&(family, call.callee_name.clone())) {
                    for &idx in candidates {
                        let info = &self.indexed[idx];
                        if info.kind != SymbolKind::Method && info.lexical_parent_range.is_none() {
                            if !qual.contains("::") && !qual.contains('.') {
                                if info.file_stem == qual {
                                    qual_matches.insert(idx);
                                }
                            } else if path_matches_hint(&info.file_path, qual, family) {
                                qual_matches.insert(idx);
                            }
                        }
                    }
                }
            }

            if !qual_matches.is_empty() {
                let vec: Vec<usize> = qual_matches
                    .into_iter()
                    .filter(|&i| {
                        family != LanguageFamily::CCpp
                            || self.indexed[i].is_exported
                            || self.indexed[i].file_path == file.path
                    })
                    .collect();
                if !vec.is_empty() {
                    // Name-only unimported qualified lookup across the project is always Heuristic.
                    return (tag_matches(vec, Confidence::Heuristic), false);
                }
            }
        }

        // 7. Same-language project-wide heuristic fallback by symbol name and kind.
        if call.is_method_call {
            return (
                self.heuristic_method_fallback(family, &call.callee_name),
                false,
            );
        }

        if call.qualifier.is_none() {
            if let Some(candidates) = self.by_name.get(&(family, call.callee_name.clone())) {
                let filtered: Vec<usize> = candidates
                    .iter()
                    .copied()
                    .filter(|&i| {
                        let info = &self.indexed[i];
                        info.kind != SymbolKind::Method
                            && info.lexical_parent_range.is_none()
                            && !info.is_export_only
                            && (family != LanguageFamily::CCpp
                                || info.is_exported
                                || info.file_path == file.path)
                    })
                    .collect();
                if !filtered.is_empty() && filtered.len() <= MAX_HEURISTIC_TARGETS {
                    return (
                        filtered
                            .into_iter()
                            .map(|i| (i, Confidence::Heuristic))
                            .collect(),
                        false,
                    );
                }
            }
        }

        // 8. Python project-wide class constructor heuristic fallback.
        if family == LanguageFamily::Python && call.qualifier.is_none() {
            if let Some(ctors) = self.by_container_and_name.get(&(
                family,
                call.callee_name.clone(),
                "__init__".to_string(),
            )) {
                if !ctors.is_empty() && ctors.len() <= MAX_HEURISTIC_TARGETS {
                    return (
                        ctors
                            .iter()
                            .copied()
                            .map(|i| (i, Confidence::Heuristic))
                            .collect(),
                        false,
                    );
                }
            }
        }

        (Vec::new(), false)
    }

    fn heuristic_method_fallback(
        &self,
        family: LanguageFamily,
        callee_name: &str,
    ) -> Vec<(usize, Confidence)> {
        let is_method = |&&i: &&usize| self.indexed[i].kind == SymbolKind::Method;
        let methods: Vec<&usize> = self
            .named(family, callee_name)
            .iter()
            .filter(is_method)
            .collect();
        if methods.len() > MAX_HEURISTIC_TARGETS {
            return Vec::new();
        }
        methods
            .into_iter()
            .map(|&i| (i, Confidence::Heuristic))
            .collect()
    }

    fn resolve_self_call(
        &self,
        file_idx: usize,
        family: LanguageFamily,
        call: &RawCall,
        caller_container: Option<&str>,
        caller_mod_scope: &str,
    ) -> Vec<(usize, Confidence)> {
        if let Some(container) = caller_container {
            // 1a. Same file, same container, SAME module scope -> Exact.
            let same_scope: Vec<usize> = self
                .named_in(file_idx, &call.callee_name)
                .iter()
                .copied()
                .filter(|&i| {
                    let info = &self.indexed[i];
                    (info.kind == SymbolKind::Method || info.is_export_only)
                        && info.container.as_deref() == Some(container)
                        && info.module_scope == caller_mod_scope
                })
                .collect();
            if !same_scope.is_empty() {
                return tag_matches(same_scope, Confidence::Exact);
            }
            if family == LanguageFamily::JsTs && container == "module.exports" {
                let mut visited = HashSet::new();
                if let PyLookup::Found(hits) = self.resolve_jsts_symbol_in_file(
                    file_idx,
                    &call.callee_name,
                    false,
                    false,
                    false,
                    0,
                    &mut visited,
                ) {
                    return tag_matches(hits, Confidence::Exact);
                }
            }

            // 1a-bis (Rust): Same file, same container in another inline module.
            // If caller's scope declares the type, match non-declaring scopes (`"" -> mod imp`);
            // if caller's scope does NOT declare the type (`mod imp`), match the nearest declaring
            // ancestor scope (`""`) or other non-declaring scopes, while excluding rival mock scopes.
            if family == LanguageFamily::Rust {
                let file = &self.files[file_idx];
                let caller_declares_type = file
                    .defined_types
                    .get(caller_mod_scope)
                    .is_some_and(|types| types.contains(container));
                let home_scope = find_rust_type_home_scope(file, caller_mod_scope, container);
                let same_file_other_scope: Vec<usize> = self
                    .named_in(file_idx, &call.callee_name)
                    .iter()
                    .copied()
                    .filter(|&i| {
                        let info = &self.indexed[i];
                        if info.kind != SymbolKind::Method
                            || info.container.as_deref() != Some(container)
                            || info.module_scope == caller_mod_scope
                        {
                            return false;
                        }
                        let cand_declares = file
                            .defined_types
                            .get(&info.module_scope)
                            .is_some_and(|types| types.contains(container));
                        if caller_declares_type {
                            !cand_declares
                        } else {
                            !cand_declares
                                || home_scope.as_deref() == Some(info.module_scope.as_str())
                        }
                    })
                    .collect();
                if !same_file_other_scope.is_empty() {
                    return tag_matches(same_file_other_scope, Confidence::Heuristic);
                }

                // 1b. Split impl blocks across files in the SAME Cargo crate -> Heuristic.
                let caller_crate_dir = self.rust_contexts[file_idx]
                    .as_ref()
                    .map(|c| c.crate_dir.as_str())
                    .unwrap_or("");
                if let Some(cross_file) = self.by_container_and_name.get(&(
                    family,
                    container.to_string(),
                    call.callee_name.clone(),
                )) {
                    let methods: Vec<usize> = cross_file
                        .iter()
                        .copied()
                        .filter(|&i| {
                            let info = &self.indexed[i];
                            if info.kind != SymbolKind::Method
                                || info.file_path == self.files[file_idx].path
                            {
                                return false;
                            }
                            if let Some(&other_fidx) = self.by_file_path.get(&info.file_path) {
                                let other_crate = self.rust_contexts[other_fidx]
                                    .as_ref()
                                    .map(|c| c.crate_dir.as_str())
                                    .unwrap_or("");
                                return other_crate == caller_crate_dir
                                    && info.module_scope.is_empty();
                            }
                            false
                        })
                        .collect();
                    if !methods.is_empty() {
                        return tag_matches(methods, Confidence::Heuristic);
                    }
                }
            }

            if family == LanguageFamily::Go {
                let file = &self.files[file_idx];
                let pkg_key = (
                    parent_dir(&file.path).to_string(),
                    file.package_name.clone().unwrap_or_default(),
                );
                if let Some(pkg_files) = self.go_packages.get(&pkg_key) {
                    let mut same_pkg: Vec<usize> = Vec::new();
                    for &other_fidx in pkg_files {
                        if other_fidx == file_idx {
                            continue;
                        }
                        for &i in self.named_in(other_fidx, &call.callee_name) {
                            let info = &self.indexed[i];
                            if info.kind == SymbolKind::Method
                                && info.container.as_deref() == Some(container)
                            {
                                same_pkg.push(i);
                            }
                        }
                    }
                    if !same_pkg.is_empty() {
                        return tag_matches(same_pkg, Confidence::Exact);
                    }
                }
            }

            if family == LanguageFamily::CCpp {
                let ccpp_hits =
                    self.resolve_ccpp_member_call(file_idx, &call.callee_name, container);
                if !ccpp_hits.is_empty() {
                    return tag_matches(ccpp_hits, Confidence::Exact);
                }
            }

            if matches!(
                family,
                LanguageFamily::Python
                    | LanguageFamily::JsTs
                    | LanguageFamily::Go
                    | LanguageFamily::CCpp
            ) {
                let base_matches =
                    self.resolve_in_bases(file_idx, family, container, &call.callee_name);
                if !base_matches.is_empty() {
                    return tag_matches(base_matches, Confidence::Exact);
                }
            }
        }

        // For Rust, `self.method()` / `Self::method()` fallback stays inside the same crate
        // (prevents derived `Self::default()` / `self.clone()` in crate X linking to crate Y).
        if family == LanguageFamily::Rust {
            let caller_crate_dir = self.rust_contexts[file_idx]
                .as_ref()
                .map(|c| c.crate_dir.as_str())
                .unwrap_or("");
            if let Some(candidates) = self.by_name.get(&(family, call.callee_name.clone())) {
                let methods: Vec<usize> = candidates
                    .iter()
                    .copied()
                    .filter(|&i| {
                        let info = &self.indexed[i];
                        if info.kind != SymbolKind::Method {
                            return false;
                        }
                        if let Some(&other_fidx) = self.by_file_path.get(&info.file_path) {
                            let other_crate = self.rust_contexts[other_fidx]
                                .as_ref()
                                .map(|c| c.crate_dir.as_str())
                                .unwrap_or("");
                            return other_crate == caller_crate_dir;
                        }
                        false
                    })
                    .collect();
                if !methods.is_empty() && methods.len() <= MAX_HEURISTIC_TARGETS {
                    return methods
                        .into_iter()
                        .map(|i| (i, Confidence::Heuristic))
                        .collect();
                }
            }
            return Vec::new();
        }

        self.heuristic_method_fallback(family, &call.callee_name)
    }

    fn resolve_super_method(
        &self,
        file_idx: usize,
        family: LanguageFamily,
        call: &RawCall,
        caller_container: Option<&str>,
    ) -> Vec<(usize, Confidence)> {
        let Some(container) = caller_container else {
            return Vec::new();
        };
        let base_matches = self.resolve_in_bases(file_idx, family, container, &call.callee_name);
        if !base_matches.is_empty() {
            return tag_matches(base_matches, Confidence::Exact);
        }
        Vec::new()
    }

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
        while let Some((cls_file_idx, cls_name)) = queue.pop() {
            if !visited.insert((cls_file_idx, cls_name.clone())) {
                continue;
            }
            let local: Vec<usize> = self
                .named_in(cls_file_idx, method_name)
                .iter()
                .copied()
                .filter(|&i| {
                    let info = &self.indexed[i];
                    info.kind == SymbolKind::Method
                        && info.container.as_deref() == Some(cls_name.as_str())
                })
                .collect();
            if !local.is_empty() {
                results.extend(local);
            } else {
                self.enqueue_bases(cls_file_idx, family, &cls_name, &mut queue);
            }
        }
        results.into_iter().collect()
    }

    fn enqueue_bases(
        &self,
        file_idx: usize,
        family: LanguageFamily,
        class_name: &str,
        queue: &mut Vec<(usize, String)>,
    ) {
        let file = &self.files[file_idx];
        // For C++ out-of-line methods (`widget.cpp`) and Go split-file structs (`handlers.go`),
        // the class/struct definition (and its bases) may live in a paired header or sibling file.
        let mut base_sources: Vec<(usize, &Vec<String>)> = Vec::new();
        if let Some(bases) = file.class_bases.get(class_name) {
            base_sources.push((file_idx, bases));
        } else if family == LanguageFamily::CCpp {
            for other_fidx in self.ccpp_included_files(file_idx) {
                if let Some(bases) = self.files[other_fidx].class_bases.get(class_name) {
                    base_sources.push((other_fidx, bases));
                }
            }
        } else if family == LanguageFamily::Go {
            let pkg_key = (
                parent_dir(&file.path).to_string(),
                file.package_name.clone().unwrap_or_default(),
            );
            if let Some(pkg_files) = self.go_packages.get(&pkg_key) {
                for &other_fidx in pkg_files {
                    if let Some(bases) = self.files[other_fidx].class_bases.get(class_name) {
                        base_sources.push((other_fidx, bases));
                    }
                }
            }
        }

        for (src_fidx, base_exprs) in base_sources {
            let src_file = &self.files[src_fidx];
            for expr in base_exprs {
                if family == LanguageFamily::Go {
                    if let Some((pkg_alias, base_cls)) = expr.rsplit_once('.') {
                        for imp in &src_file.imports {
                            if imp.kind != ImportKind::Module {
                                continue;
                            }
                            if let Some(target_files) = self.go_import_matches_alias(imp, pkg_alias)
                            {
                                for target_fidx in target_files {
                                    if self.file_has_class(target_fidx, base_cls) {
                                        queue.push((target_fidx, base_cls.to_string()));
                                    }
                                }
                            }
                        }
                    } else {
                        let pkg_key = (
                            parent_dir(&src_file.path).to_string(),
                            src_file.package_name.clone().unwrap_or_default(),
                        );
                        if let Some(pkg_files) = self.go_packages.get(&pkg_key) {
                            for &other_fidx in pkg_files {
                                if self.file_has_class(other_fidx, expr) {
                                    queue.push((other_fidx, expr.clone()));
                                }
                            }
                        }
                    }
                    continue;
                }

                if family == LanguageFamily::CCpp {
                    if self.file_has_class(src_fidx, expr) {
                        queue.push((src_fidx, expr.clone()));
                    }
                    for other_fidx in self.ccpp_included_files(src_fidx) {
                        if other_fidx != src_fidx && self.file_has_class(other_fidx, expr) {
                            queue.push((other_fidx, expr.clone()));
                        }
                    }
                    continue;
                }

                if family == LanguageFamily::JsTs {
                    if let Some((mod_prefix, base_cls)) = expr.rsplit_once('.') {
                        let root_mod = mod_prefix.split('.').next().unwrap_or(mod_prefix);
                        for imp in &src_file.imports {
                            if imp.is_reexport || imp.local_name != root_mod {
                                continue;
                            }
                            let mut visited = HashSet::new();
                            for target_fidx in
                                self.files_matching_jsts_import(src_fidx, src_file, imp)
                            {
                                for found in self.resolve_jsts_class_in_file(
                                    target_fidx,
                                    base_cls,
                                    false,
                                    0,
                                    &mut visited,
                                ) {
                                    queue.push(found);
                                }
                            }
                        }
                    } else {
                        if self.file_has_class(src_fidx, expr) {
                            queue.push((src_fidx, expr.clone()));
                            continue;
                        }
                        let mut found_import = false;
                        for imp in &src_file.imports {
                            if !imp.is_reexport && imp.local_name == *expr {
                                found_import = true;
                                let target_names: Vec<&str> = if imp.kind == ImportKind::Module {
                                    vec!["default", expr.as_str()]
                                } else {
                                    vec![imp.imported_name.as_deref().unwrap_or(expr.as_str())]
                                };
                                let mut visited = HashSet::new();
                                for target_fidx in
                                    self.files_matching_jsts_import(src_fidx, src_file, imp)
                                {
                                    for target_cls in &target_names {
                                        let hits = self.resolve_jsts_class_in_file(
                                            target_fidx,
                                            target_cls,
                                            false,
                                            0,
                                            &mut visited,
                                        );
                                        if !hits.is_empty() {
                                            queue.extend(hits);
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        if !found_import {
                            for &fidx in self.class_files(family, expr) {
                                if !(fidx == src_fidx && expr == class_name) {
                                    queue.push((fidx, expr.clone()));
                                }
                            }
                        }
                    }
                    continue;
                }

                if let Some((mod_prefix, base_cls)) = expr.rsplit_once('.') {
                    let root_mod = mod_prefix.split('.').next().unwrap_or(mod_prefix);
                    for imp in &src_file.imports {
                        if imp.local_name != root_mod {
                            continue;
                        }
                        let mut visited = HashSet::new();
                        for target_fidx in self.files_matching_import_module(
                            src_fidx, src_file, imp, mod_prefix, family,
                        ) {
                            for found in self.resolve_python_class_in_file(
                                target_fidx,
                                base_cls,
                                0,
                                &mut visited,
                            ) {
                                queue.push(found);
                            }
                        }
                    }
                } else {
                    if self.file_has_class(src_fidx, expr) {
                        queue.push((src_fidx, expr.clone()));
                        continue;
                    }
                    let mut found_import = false;
                    for imp in &src_file.imports {
                        if imp.local_name == *expr {
                            found_import = true;
                            let target_cls = imp.imported_name.as_deref().unwrap_or(expr);
                            let mut visited = HashSet::new();
                            for target_fidx in
                                self.files_matching_import(src_fidx, src_file, imp, family)
                            {
                                for found in self.resolve_python_class_in_file(
                                    target_fidx,
                                    target_cls,
                                    0,
                                    &mut visited,
                                ) {
                                    queue.push(found);
                                }
                            }
                        }
                    }
                    if !found_import {
                        // O(1) lookup via `by_class_name`: avoids scanning all files for `Exception`, `ABC`, etc.
                        for &fidx in self.class_files(family, expr) {
                            if !(fidx == src_fidx && expr == class_name) {
                                queue.push((fidx, expr.clone()));
                            }
                        }
                    }
                }
            }
        }
    }

    fn file_has_class(&self, file_idx: usize, class_name: &str) -> bool {
        self.files[file_idx].class_bases.contains_key(class_name)
            || self.files[file_idx]
                .defined_types
                .get("")
                .is_some_and(|s| s.contains(class_name))
            || self.file_nodes[file_idx]
                .iter()
                .any(|&i| self.indexed[i].container.as_deref() == Some(class_name))
    }

    fn same_file_in_scope(
        &self,
        file_idx: usize,
        family: LanguageFamily,
        call: &RawCall,
        caller_mod_scope: &str,
    ) -> Vec<usize> {
        if family == LanguageFamily::CCpp && !caller_mod_scope.is_empty() {
            for scope in ccpp_enclosing_scopes(caller_mod_scope) {
                let hits = self.same_file_in_exact_scope(file_idx, call, &scope);
                if !hits.is_empty() {
                    return hits;
                }
            }
            return Vec::new();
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
        let innermost = |matches: Vec<(usize, usize)>| {
            let min_span = matches.iter().map(|&(span, _)| span).min();
            let narrowest = matches.iter().filter(|&&(span, _)| Some(span) == min_span);
            narrowest.map(|&(_, i)| i).collect::<Vec<usize>>()
        };

        // A named function expression calling itself by its inner name wins over everything.
        let mut self_expr_matches: Vec<(usize, usize)> = Vec::new();
        for &i in &self.self_named[file_idx] {
            let info = &self.indexed[i];
            if info.module_scope == target_mod_scope
                && info.inner_self_name.as_deref() == Some(call.callee_name.as_str())
                && covers((info.start_byte, info.end_byte))
            {
                self_expr_matches.push((info.end_byte - info.start_byte, i));
            }
        }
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
        let direct: Vec<usize> = self
            .named_in(file_idx, "__init__")
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.kind == SymbolKind::Method && info.container.as_deref() == Some(class_name)
            })
            .collect();
        if !direct.is_empty() {
            return direct;
        }
        if self.file_has_class(file_idx, class_name) {
            return self.resolve_in_bases(file_idx, LanguageFamily::Python, class_name, "__init__");
        }
        Vec::new()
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
            let mut visited = HashSet::new();
            if let PyLookup::Found(hits) = self.resolve_jsts_symbol_in_file(
                file_idx,
                callee_name,
                false,
                false,
                false,
                0,
                &mut visited,
            ) {
                return hits;
            }
        }
        let direct: Vec<usize> = self
            .named_in(file_idx, callee_name)
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.module_scope == caller_mod_scope
                    && ((info.kind == SymbolKind::Method
                        && info.container.as_deref() == Some(qual))
                        || (info.lexical_parent_range.is_none()
                            && (info.qualified_name == format!("{qual}::{callee_name}")
                                || info.qualified_name == format!("{qual}.{callee_name}"))))
            })
            .collect();
        if !direct.is_empty() {
            return direct;
        }
        if family == LanguageFamily::Lua {
            let alias_key = format!("{qual}.{callee_name}");
            let mut aliased = Vec::new();
            for imp in &self.files[file_idx].imports {
                if imp.is_reexport && imp.source_hint.is_empty() && imp.local_name == alias_key {
                    if let Some(ref target_ident) = imp.imported_name {
                        for &i in self.named_in(file_idx, target_ident) {
                            let info = &self.indexed[i];
                            if info.kind != SymbolKind::Method
                                && info.lexical_parent_range.is_none()
                            {
                                aliased.push(i);
                            }
                        }
                    }
                }
            }
            if !aliased.is_empty() {
                return aliased;
            }
        }
        if matches!(family, LanguageFamily::Python | LanguageFamily::JsTs)
            && self.file_has_class(file_idx, qual)
        {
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
        if family == LanguageFamily::Rust {
            return self.resolve_rust_imports_in_scope(file_idx, file, call, caller_mod_scope);
        }
        if family == LanguageFamily::JsTs {
            return self.resolve_jsts_imports(file_idx, file, call);
        }
        if family == LanguageFamily::Go {
            return self.resolve_go_imports(file_idx, file, call);
        }
        if family == LanguageFamily::Lua {
            return self.resolve_lua_imports(file_idx, file, call);
        }
        if family == LanguageFamily::CCpp {
            return self.resolve_ccpp_imports(file_idx, file, call, caller_mod_scope);
        }

        let mut matched_external_import = false;
        let mut matched_project_import = false;
        let mut exact_matches: BTreeSet<usize> = BTreeSet::new();
        let mut glob_visited: HashSet<VisitKey> = HashSet::new();

        for imp in &file.imports {
            if imp.kind == ImportKind::Glob && call.qualifier.is_none() && !call.is_method_call {
                for target_fidx in self.files_matching_import(file_idx, file, imp, family) {
                    if let PyLookup::Found(hits) = self.resolve_python_symbol_in_file(
                        target_fidx,
                        &call.callee_name,
                        0,
                        &mut glob_visited,
                    ) {
                        exact_matches.extend(hits);
                    }
                }
                continue;
            }

            if call.qualifier.is_none()
                && !call.is_method_call
                && imp.local_name == call.callee_name
            {
                let target_name = imp.imported_name.as_deref().unwrap_or(&call.callee_name);

                let target_files = self.files_matching_import(file_idx, file, imp, family);
                if target_files.is_empty() {
                    matched_external_import = true;
                    continue;
                }
                let mut visited = HashSet::new();
                let mut saw_external_reexport = false;
                for target_fidx in target_files {
                    match self.resolve_python_symbol_in_file(
                        target_fidx,
                        target_name,
                        0,
                        &mut visited,
                    ) {
                        PyLookup::Found(hits) => {
                            matched_project_import = true;
                            exact_matches.extend(hits);
                        }
                        PyLookup::ExternalReexport => {
                            saw_external_reexport = true;
                        }
                        PyLookup::NotFound => {
                            matched_project_import = true;
                        }
                    }
                }
                if saw_external_reexport && exact_matches.is_empty() {
                    matched_external_import = true;
                }
            } else if let Some(qual) = call.qualifier.as_deref() {
                let root_qual = qual.split("::").next().and_then(|s| s.split('.').next());
                if root_qual != Some(imp.local_name.as_str()) {
                    continue;
                }

                let imported_sym = imp.imported_name.as_deref().unwrap_or(&imp.local_name);
                let exact_mod_files =
                    self.files_matching_import_module(file_idx, file, imp, qual, family);
                let base_files = self.files_matching_import(file_idx, file, imp, family);
                let parent_mod_files = qual
                    .rsplit_once('.')
                    .map(|(m, _)| self.files_matching_import_module(file_idx, file, imp, m, family))
                    .unwrap_or_default();

                let in_project = !exact_mod_files.is_empty()
                    || !base_files.is_empty()
                    || !parent_mod_files.is_empty();
                if !in_project {
                    matched_external_import = true;
                    continue;
                }
                matched_project_import = true;

                if imp.kind == ImportKind::Symbol && qual == imp.local_name {
                    let mut visited = HashSet::new();
                    for &target_fidx in &base_files {
                        for (cls_fidx, cls_name) in self.resolve_python_class_in_file(
                            target_fidx,
                            imported_sym,
                            0,
                            &mut visited,
                        ) {
                            self.collect_python_class_method(
                                cls_fidx,
                                &cls_name,
                                &call.callee_name,
                                &mut exact_matches,
                            );
                        }
                    }
                }

                if exact_matches.is_empty() {
                    let mut visited = HashSet::new();
                    let mut saw_external_reexport = false;
                    for &target_fidx in &exact_mod_files {
                        match self.resolve_python_symbol_in_file(
                            target_fidx,
                            &call.callee_name,
                            0,
                            &mut visited,
                        ) {
                            PyLookup::Found(hits) => exact_matches.extend(hits),
                            PyLookup::ExternalReexport => saw_external_reexport = true,
                            PyLookup::NotFound => {}
                        }
                    }
                    if saw_external_reexport && exact_matches.is_empty() {
                        return ImportLookup::ExternalImport;
                    }
                }

                if exact_matches.is_empty() {
                    if let Some((_, class_part)) = qual.rsplit_once('.') {
                        let mut visited = HashSet::new();
                        for &target_fidx in &parent_mod_files {
                            for (cls_fidx, cls_name) in self.resolve_python_class_in_file(
                                target_fidx,
                                class_part,
                                0,
                                &mut visited,
                            ) {
                                self.collect_python_class_method(
                                    cls_fidx,
                                    &cls_name,
                                    &call.callee_name,
                                    &mut exact_matches,
                                );
                            }
                        }
                    }
                }
            }
        }

        if !exact_matches.is_empty() {
            ImportLookup::Matched(tag_matches(
                exact_matches.into_iter().collect(),
                Confidence::Exact,
            ))
        } else if matched_external_import && !matched_project_import {
            ImportLookup::ExternalImport
        } else {
            ImportLookup::NotImported
        }
    }

    fn files_matching_import(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        family: LanguageFamily,
    ) -> Vec<usize> {
        let Some(expected) = resolve_import_module_path(file, imp, None) else {
            return Vec::new();
        };
        self.lookup_module_candidates(
            importing_fidx,
            &file.path,
            &expected,
            family,
            imp.relative_dots > 0,
        )
    }

    fn files_matching_import_module(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        qual: &str,
        family: LanguageFamily,
    ) -> Vec<usize> {
        let Some(expected) = resolve_import_module_path(file, imp, Some(qual)) else {
            return Vec::new();
        };
        self.lookup_module_candidates(
            importing_fidx,
            &file.path,
            &expected,
            family,
            imp.relative_dots > 0,
        )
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
        for candidate in
            candidate_module_paths(importing_file, expected, exact_only, self.python_packages)
        {
            if let Some(files) = self.by_module_path.get(&(family, candidate)) {
                let filtered: Vec<usize> = if exact_only {
                    files.clone()
                } else {
                    files
                        .iter()
                        .copied()
                        .filter(|&fidx| fidx != importing_fidx)
                        .collect()
                };
                if !filtered.is_empty() {
                    return filtered;
                }
            }
        }
        Vec::new()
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
    let mut out = Vec::new();
    let mut dir_parts: Vec<&str> = importing_file
        .split('/')
        .filter(|s| !s.is_empty())
        .collect();
    dir_parts.pop(); // drop filename

    loop {
        let dir_str = dir_parts.join("/");
        if !python_packages.contains(&dir_str) {
            let direct = if dir_str.is_empty() {
                expected.to_string()
            } else {
                format!("{dir_str}/{expected}")
            };
            if !out.contains(&direct) {
                out.push(direct);
            }
            let via_src = if dir_str.is_empty() {
                format!("src/{expected}")
            } else {
                format!("{dir_str}/src/{expected}")
            };
            if !out.contains(&via_src) {
                out.push(via_src);
            }
        }
        if dir_parts.is_empty() {
            break;
        }
        dir_parts.pop();
    }

    out
}

fn resolve_import_module_path(
    file: &ExtractedFile,
    imp: &RawImport,
    qual: Option<&str>,
) -> Option<String> {
    match qual {
        None => {
            if imp.relative_dots > 0 {
                return resolve_relative_python_module(
                    &file.path,
                    imp.relative_dots,
                    &imp.source_hint,
                );
            }
            let cleaned = imp.source_hint.trim().replace('.', "/");
            if cleaned.is_empty() {
                None
            } else {
                Some(cleaned)
            }
        }
        Some(q) => {
            if imp.kind == ImportKind::Module {
                if imp.relative_dots > 0 {
                    if q != imp.local_name {
                        return None;
                    }
                    return resolve_relative_python_module(
                        &file.path,
                        imp.relative_dots,
                        &imp.source_hint,
                    );
                }
                if imp.is_aliased {
                    // `import pkg.helpers as h`: `h` -> `pkg/helpers`, `h.sub` -> `pkg/helpers/sub`.
                    if q == imp.local_name {
                        return Some(imp.source_hint.replace('.', "/"));
                    }
                    if let Some(rest) = q.strip_prefix(&format!("{}.", imp.local_name)) {
                        return Some(format!(
                            "{}/{}",
                            imp.source_hint.replace('.', "/"),
                            rest.replace('.', "/")
                        ));
                    }
                    return None;
                }
                // Unaliased `import pkg.helpers` or `import pkg`:
                // `pkg` maps literally to `pkg` (pkg/__init__.py), `pkg.helpers` maps literally to `pkg/helpers`.
                if q == imp.local_name || q.starts_with(&format!("{}.", imp.local_name)) {
                    return Some(q.replace('.', "/"));
                }
                None
            } else {
                if q != imp.local_name {
                    return None;
                }
                let sym = imp.imported_name.as_deref().unwrap_or(&imp.local_name);
                if imp.relative_dots > 0 {
                    let combined = if imp.source_hint.is_empty() {
                        sym.to_string()
                    } else {
                        format!("{}.{}", imp.source_hint, sym)
                    };
                    return resolve_relative_python_module(
                        &file.path,
                        imp.relative_dots,
                        &combined,
                    );
                }
                let combined = if imp.source_hint.is_empty() {
                    sym.to_string()
                } else {
                    format!("{}.{}", imp.source_hint, sym)
                };
                Some(combined.replace('.', "/"))
            }
        }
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
