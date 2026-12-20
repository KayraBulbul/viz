use crate::analyze::{
    rust_crate_context, ExtractedFile, ImportKind, RawCall, RawDef, RawImport, RustCrateContext,
    RustWorkspaceInfo,
};
use crate::schema::{Confidence, Edge, LanguageFamily, Node, SymbolKind};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;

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
    name: String,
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
                name: def.name.clone(),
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

    // Synthetic module entry nodes for scripting languages with top-level calls.
    let mut module_node_ids: Vec<Option<String>> = vec![None; files.len()];
    for (file_idx, file) in files.iter().enumerate() {
        if !file.allow_module_entry {
            continue;
        }
        let has_top_level_call = file
            .calls
            .iter()
            .any(|call| find_enclosing_def(&file_nodes[file_idx], &indexed, call.byte).is_none());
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
                name: "<module>".to_string(),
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

    let ctx = ResolverCtx {
        files,
        indexed: &indexed,
        file_nodes: &file_nodes,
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

    let mut external_nodes: BTreeMap<String, Node> = BTreeMap::new();
    let mut edges: Vec<Edge> = Vec::new();
    let mut seen_edges: HashSet<(String, String, usize, usize)> = HashSet::new();

    for (file_idx, file) in files.iter().enumerate() {
        for call in &file.calls {
            let enclosing_idx = find_enclosing_def(&file_nodes[file_idx], &indexed, call.byte);
            let (caller_id, caller_container, caller_mod_scope) = match enclosing_idx {
                Some(idx) => (
                    indexed[idx].id.clone(),
                    indexed[idx].container.as_deref(),
                    indexed[idx].module_scope.as_str(),
                ),
                None => match &module_node_ids[file_idx] {
                    Some(mod_id) => (mod_id.clone(), None, ""),
                    None => continue,
                },
            };

            let (resolved, known_external_import) =
                ctx.resolve_call(file_idx, file, call, caller_container, caller_mod_scope);

            if resolved.is_empty() {
                let ext_label = format_external_label(call, known_external_import);
                let ext_id = format!("ext::{ext_label}");
                external_nodes
                    .entry(ext_id.clone())
                    .or_insert_with(|| Node {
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

                let key = (caller_id.clone(), ext_id.clone(), call.line, call.col);
                if seen_edges.insert(key) {
                    edges.push(Edge {
                        caller_id,
                        callee_id: ext_id,
                        file: file.path.clone(),
                        line: call.line,
                        col: call.col,
                        confidence: Confidence::External,
                    });
                }
            } else {
                for (target_idx, confidence) in resolved {
                    let callee_id = indexed[target_idx].id.clone();
                    let key = (caller_id.clone(), callee_id.clone(), call.line, call.col);
                    if seen_edges.insert(key) {
                        edges.push(Edge {
                            caller_id: caller_id.clone(),
                            callee_id,
                            file: file.path.clone(),
                            line: call.line,
                            col: call.col,
                            confidence,
                        });
                    }
                }
            }
        }
    }

    edges.sort_by(|a, b| {
        a.caller_id
            .cmp(&b.caller_id)
            .then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.col.cmp(&b.col))
            .then_with(|| a.callee_id.cmp(&b.callee_id))
    });

    // Entry-point detection over non-external project nodes.
    let mut has_incoming: HashSet<&str> = HashSet::new();
    for edge in &edges {
        if edge.caller_id != edge.callee_id {
            has_incoming.insert(edge.callee_id.as_str());
        }
    }

    let mut entry_indices: Vec<usize> = Vec::new();
    for (idx, info) in indexed.iter().enumerate() {
        if info.is_main || !has_incoming.contains(info.id.as_str()) {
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
                            for &i in &self.file_nodes[other_fidx] {
                                let info = &self.indexed[i];
                                if info.name == call.callee_name
                                    && info.is_exported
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
                        for &i in &self.file_nodes[fidx] {
                            let info = &self.indexed[i];
                            if info.name == call.callee_name
                                && info.kind == SymbolKind::Method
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
                    if let Some(list) = self.by_qualified.get(&(family, key)) {
                        qual_matches.extend(list.iter().copied());
                    }
                }
                if let Some(list) = self.by_container_and_name.get(&(
                    family,
                    qual.to_string(),
                    call.callee_name.clone(),
                )) {
                    qual_matches.extend(list.iter().copied());
                }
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
        if let Some(candidates) = self.by_name.get(&(family, callee_name.to_string())) {
            let methods: Vec<usize> = candidates
                .iter()
                .copied()
                .filter(|&i| self.indexed[i].kind == SymbolKind::Method)
                .collect();
            if !methods.is_empty() && methods.len() <= MAX_HEURISTIC_TARGETS {
                return methods
                    .into_iter()
                    .map(|i| (i, Confidence::Heuristic))
                    .collect();
            }
        }
        Vec::new()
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
            let same_scope: Vec<usize> = self.file_nodes[file_idx]
                .iter()
                .copied()
                .filter(|&i| {
                    let info = &self.indexed[i];
                    info.name == call.callee_name
                        && (info.kind == SymbolKind::Method || info.is_export_only)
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
                let same_file_other_scope: Vec<usize> = self.file_nodes[file_idx]
                    .iter()
                    .copied()
                    .filter(|&i| {
                        let info = &self.indexed[i];
                        if info.name != call.callee_name
                            || info.kind != SymbolKind::Method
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
                        for &i in &self.file_nodes[other_fidx] {
                            let info = &self.indexed[i];
                            if info.name == call.callee_name
                                && info.kind == SymbolKind::Method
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
            let local: Vec<usize> = self.file_nodes[cls_file_idx]
                .iter()
                .copied()
                .filter(|&i| {
                    let info = &self.indexed[i];
                    info.name == method_name
                        && info.kind == SymbolKind::Method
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
                            if let Some(fidxs) = self.by_class_name.get(&(family, expr.clone())) {
                                for &fidx in fidxs {
                                    if !(fidx == src_fidx && expr == class_name) {
                                        queue.push((fidx, expr.clone()));
                                    }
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
                        if let Some(fidxs) = self.by_class_name.get(&(family, expr.clone())) {
                            for &fidx in fidxs {
                                if !(fidx == src_fidx && expr == class_name) {
                                    queue.push((fidx, expr.clone()));
                                }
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

    fn is_known_rust_crate_path(&self, qual: &str) -> bool {
        let stripped = qual.strip_prefix("::").unwrap_or(qual);
        let first = stripped.split("::").next().unwrap_or(stripped);
        self.rust_crates.contains_key(first)
    }

    fn resolve_rust_unprefixed_path(
        &self,
        file_idx: usize,
        qual: &str,
        callee_name: &str,
        caller_mod_scope: &str,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> (Vec<usize>, Confidence) {
        let global_only = qual.starts_with("::");
        let clean_qual = qual.strip_prefix("::").unwrap_or(qual);

        if !global_only {
            let (first_seg, rest_segs) = match clean_qual.split_once("::") {
                Some((f, r)) => (f, r),
                None => (clean_qual, ""),
            };
            // Check `#[path]` / `#[cfg_attr(..., path = "...")]` declarations FIRST when present
            // (including hybrid inline + `#[path]` cfg alternatives) so expanded file paths are
            // never re-expanded and inline alternatives do not hide `#[path]` variants.
            if let Some(entry) = self.rust_path_attr_entry(file_idx, caller_mod_scope, first_seg) {
                let total_variants =
                    entry.file_variants.len() + usize::from(entry.has_inline_variant);
                let is_multi = total_variants > 1;
                let mut exact_attr = Vec::new();
                let mut heur_attr = Vec::new();
                if entry.has_inline_variant {
                    let (hits, conf) = self.find_in_same_file_rust_scope(
                        file_idx,
                        caller_mod_scope,
                        clean_qual,
                        callee_name,
                        depth,
                        visited,
                    );
                    if !is_multi && conf == Confidence::Exact {
                        exact_attr.extend(hits);
                    } else {
                        heur_attr.extend(hits);
                    }
                }
                for attr_mod in &entry.file_variants {
                    let var_segs = attr_mod.split('/').filter(|s| !s.is_empty()).count();
                    let full = join_slash(attr_mod, &rest_segs.replace("::", "/"));
                    let (hits, conf) = self.resolve_rust_absolute_path_from(
                        &full,
                        callee_name,
                        None,
                        var_segs,
                        depth,
                        visited,
                    );
                    if !is_multi && conf == Confidence::Exact {
                        exact_attr.extend(hits);
                    } else {
                        heur_attr.extend(hits);
                    }
                }
                if !exact_attr.is_empty() {
                    return (exact_attr, Confidence::Exact);
                }
                if !heur_attr.is_empty() {
                    return (heur_attr, Confidence::Heuristic);
                }
                return (Vec::new(), Confidence::Exact);
            }

            let same_file = self.find_in_same_file_rust_scope(
                file_idx,
                caller_mod_scope,
                clean_qual,
                callee_name,
                depth,
                visited,
            );
            if !same_file.0.is_empty() {
                return same_file;
            }

            // Chained `use` in the same scope: `use crate::eng; use eng::Client; Client::new()`.
            if depth < MAX_REEXPORT_DEPTH {
                let target_file = &self.files[file_idx];
                for imp in &target_file.imports {
                    if imp.module_scope == caller_mod_scope
                        && imp.kind != ImportKind::Glob
                        && imp.local_name == first_seg
                        && !is_rust_stdlib_path(&imp.source_hint)
                    {
                        let expanded = if rest_segs.is_empty() {
                            imp.source_hint.clone()
                        } else {
                            format!("{}::{rest_segs}", imp.source_hint)
                        };
                        if expanded != clean_qual {
                            let hits = self.resolve_rust_module_path(
                                file_idx,
                                target_file,
                                &expanded,
                                callee_name,
                                caller_mod_scope,
                                depth + 1,
                                visited,
                            );
                            if !hits.0.is_empty() {
                                return hits;
                            }
                        }
                    }
                }
            }

            if let Some(rctx) = self.rust_contexts[file_idx].as_ref() {
                let scope_dir =
                    join_slash(&rctx.child_mod_dir, &caller_mod_scope.replace("::", "/"));
                let local_mod_path = join_slash(&scope_dir, &clean_qual.replace("::", "/"));
                let local_hits = self.resolve_rust_absolute_path_from(
                    &local_mod_path,
                    callee_name,
                    rctx.explicit_root_file.as_deref(),
                    seg_count(&scope_dir),
                    depth,
                    visited,
                );
                if !local_hits.0.is_empty() {
                    return local_hits;
                }
            }
        }

        let (first, rest) = match clean_qual.split_once("::") {
            Some((f, r)) => (f, r),
            None => (clean_qual, ""),
        };
        if let Some(mapped_src) = self.rust_crates.get(first) {
            let ws_path = join_slash(mapped_src, &rest.replace("::", "/"));
            let lib_root = join_slash(mapped_src, "lib.rs");
            let explicit_lib = if self.by_file_path.contains_key(&lib_root) {
                Some(lib_root)
            } else {
                None
            };
            return self.resolve_rust_absolute_path_from(
                &ws_path,
                callee_name,
                explicit_lib.as_deref(),
                seg_count(mapped_src),
                depth,
                visited,
            );
        }

        (Vec::new(), Confidence::Exact)
    }

    fn rust_path_attr_entry(
        &self,
        file_idx: usize,
        caller_mod_scope: &str,
        mod_name: &str,
    ) -> Option<&RustPathAttrEntry> {
        if !self.rust_path_attr_names.contains(mod_name) {
            return None;
        }
        self.rust_path_attr_map
            .get(&(file_idx, caller_mod_scope.to_string(), mod_name.to_string()))
    }

    fn candidate_rust_fidxs_for_mod(
        &self,
        file_mod: &str,
        explicit_root_file: Option<&str>,
    ) -> Vec<usize> {
        let mut out = Vec::new();
        if let Some(fidxs) = self
            .by_module_path
            .get(&(LanguageFamily::Rust, file_mod.to_string()))
        {
            for &fidx in fidxs {
                if !skip_other_crate_root(
                    &self.files[fidx].path,
                    self.rust_contexts[fidx].as_ref(),
                    explicit_root_file,
                ) {
                    out.push(fidx);
                }
            }
        }
        // Single-file roots such as `src/bin/tool.rs` or `tests/it.rs` normalize to `src/bin/tool`
        // / `tests/it`, not their `crate_dir` (`src/bin` / `tests`), so include `explicit_root_file`
        // when its `crate_dir` matches `file_mod`.
        if let Some(exp) = explicit_root_file {
            if let Some(&exp_fidx) = self.by_file_path.get(exp) {
                if self.rust_contexts[exp_fidx]
                    .as_ref()
                    .is_some_and(|c| c.crate_dir == file_mod)
                    && !out.contains(&exp_fidx)
                {
                    out.push(exp_fidx);
                }
            }
        }
        out
    }

    fn rust_unprefixed_path_is_local(
        &self,
        file_idx: usize,
        path: &str,
        caller_mod_scope: &str,
    ) -> bool {
        let mut seen = HashSet::new();
        self.rust_unprefixed_path_is_local_inner(file_idx, path, caller_mod_scope, &mut seen)
    }

    fn rust_unprefixed_path_is_local_inner(
        &self,
        file_idx: usize,
        path: &str,
        caller_mod_scope: &str,
        seen: &mut HashSet<String>,
    ) -> bool {
        let first = path.split("::").next().unwrap_or(path);
        if first.is_empty() || !seen.insert(first.to_string()) {
            return false;
        }
        // Check explicit `mod first;` (including `#[path = "..."]`) or inline `mod first { ... }`
        // in `caller_mod_scope` — works even when an inline mod contains only re-exports.
        if self.files[file_idx]
            .declared_mods
            .iter()
            .any(|m| m.module_scope == caller_mod_scope && m.name == first)
        {
            return true;
        }
        // Check inline `mod first` inside the current `caller_mod_scope`.
        let expected_inline = join_colons(caller_mod_scope, first);
        let inline_prefix = format!("{expected_inline}::");
        let has_inline = self.file_nodes[file_idx].iter().any(|&i| {
            let scope = &self.indexed[i].module_scope;
            *scope == expected_inline || scope.starts_with(&inline_prefix)
        });
        if has_inline {
            return true;
        }
        if let Some(rctx) = self.rust_contexts[file_idx].as_ref() {
            let scope_dir = join_slash(&rctx.child_mod_dir, &caller_mod_scope.replace("::", "/"));
            let candidate = join_slash(&scope_dir, first);
            if self.rust_module_exists(&candidate) {
                return true;
            }
        }
        // Chained `use` in the same scope: only local if the target import ITSELF resolves in-project
        // (prevents `use regex::{self, Regex};` or `use tokio::sync; use sync::Mutex;` being treated as local).
        for imp in &self.files[file_idx].imports {
            if imp.module_scope != caller_mod_scope
                || imp.kind == ImportKind::Glob
                || imp.local_name != first
                || imp.source_hint == path
            {
                continue;
            }
            if is_rust_stdlib_path(&imp.source_hint) {
                continue;
            }
            if is_rust_relative_or_crate_path(&imp.source_hint)
                || self.is_known_rust_crate_path(&imp.source_hint)
                || self.rust_unprefixed_path_is_local_inner(
                    file_idx,
                    &imp.source_hint,
                    caller_mod_scope,
                    seen,
                )
            {
                return true;
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_rust_module_path(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        qual: &str,
        callee_name: &str,
        caller_mod_scope: &str,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> (Vec<usize>, Confidence) {
        let family = LanguageFamily::Rust;
        let Some(rctx) = self.rust_contexts[file_idx].as_ref() else {
            return (Vec::new(), Confidence::Exact);
        };

        // `self` or `self::...`
        if qual == "self" || qual.starts_with("self::") {
            let rest = qual
                .strip_prefix("self")
                .unwrap_or("")
                .trim_start_matches("::");
            let (first_seg, rest_segs) = match rest.split_once("::") {
                Some((f, r)) => (f, r),
                None => (rest, ""),
            };
            if !rest.is_empty() {
                if let Some(entry) =
                    self.rust_path_attr_entry(file_idx, caller_mod_scope, first_seg)
                {
                    let total_variants =
                        entry.file_variants.len() + usize::from(entry.has_inline_variant);
                    let is_multi = total_variants > 1;
                    let mut exact_attr = Vec::new();
                    let mut heur_attr = Vec::new();
                    if entry.has_inline_variant {
                        let (hits, conf) = self.find_in_same_file_rust_scope(
                            file_idx,
                            caller_mod_scope,
                            rest,
                            callee_name,
                            depth,
                            visited,
                        );
                        if !is_multi && conf == Confidence::Exact {
                            exact_attr.extend(hits);
                        } else {
                            heur_attr.extend(hits);
                        }
                    }
                    for attr_mod in &entry.file_variants {
                        let var_segs = attr_mod.split('/').filter(|s| !s.is_empty()).count();
                        let full = join_slash(attr_mod, &rest_segs.replace("::", "/"));
                        let (hits, conf) = self.resolve_rust_absolute_path_from(
                            &full,
                            callee_name,
                            None,
                            var_segs,
                            depth,
                            visited,
                        );
                        if !is_multi && conf == Confidence::Exact {
                            exact_attr.extend(hits);
                        } else {
                            heur_attr.extend(hits);
                        }
                    }
                    if !exact_attr.is_empty() {
                        return (exact_attr, Confidence::Exact);
                    }
                    if !heur_attr.is_empty() {
                        return (heur_attr, Confidence::Heuristic);
                    }
                    return (Vec::new(), Confidence::Exact);
                }
            }
            let matches = self.find_in_same_file_rust_scope(
                file_idx,
                caller_mod_scope,
                rest,
                callee_name,
                depth,
                visited,
            );
            if !matches.0.is_empty() {
                return matches;
            }
            if !rest.is_empty() {
                let scope_dir =
                    join_slash(&rctx.child_mod_dir, &caller_mod_scope.replace("::", "/"));
                let full = join_slash(&scope_dir, &rest.replace("::", "/"));
                return self.resolve_rust_absolute_path_from(
                    &full,
                    callee_name,
                    rctx.explicit_root_file.as_deref(),
                    seg_count(&scope_dir),
                    depth,
                    visited,
                );
            }
            return (Vec::new(), Confidence::Exact);
        }

        // `super` or `super::super::...`
        if qual == "super" || qual.starts_with("super::") {
            let (super_count, rest) = count_leading_supers(qual);
            let inline_parts: Vec<&str> = caller_mod_scope
                .split("::")
                .filter(|s| !s.is_empty())
                .collect();

            if super_count <= inline_parts.len() {
                let parent_scope = inline_parts[..inline_parts.len() - super_count].join("::");
                if !rest.is_empty() {
                    let (first_seg, rest_segs) = match rest.split_once("::") {
                        Some((f, r)) => (f, r),
                        None => (rest, ""),
                    };
                    if let Some(entry) =
                        self.rust_path_attr_entry(file_idx, &parent_scope, first_seg)
                    {
                        let total_variants =
                            entry.file_variants.len() + usize::from(entry.has_inline_variant);
                        let is_multi = total_variants > 1;
                        let mut exact_attr = Vec::new();
                        let mut heur_attr = Vec::new();
                        if entry.has_inline_variant {
                            let (hits, conf) = self.find_in_same_file_rust_scope(
                                file_idx,
                                &parent_scope,
                                rest,
                                callee_name,
                                depth,
                                visited,
                            );
                            if !is_multi && conf == Confidence::Exact {
                                exact_attr.extend(hits);
                            } else {
                                heur_attr.extend(hits);
                            }
                        }
                        for attr_mod in &entry.file_variants {
                            let var_segs = attr_mod.split('/').filter(|s| !s.is_empty()).count();
                            let full = join_slash(attr_mod, &rest_segs.replace("::", "/"));
                            let (hits, conf) = self.resolve_rust_absolute_path_from(
                                &full,
                                callee_name,
                                None,
                                var_segs,
                                depth,
                                visited,
                            );
                            if !is_multi && conf == Confidence::Exact {
                                exact_attr.extend(hits);
                            } else {
                                heur_attr.extend(hits);
                            }
                        }
                        if !exact_attr.is_empty() {
                            return (exact_attr, Confidence::Exact);
                        }
                        if !heur_attr.is_empty() {
                            return (heur_attr, Confidence::Heuristic);
                        }
                        return (Vec::new(), Confidence::Exact);
                    }
                }
                let inline_matches = self.find_in_same_file_rust_scope(
                    file_idx,
                    &parent_scope,
                    rest,
                    callee_name,
                    depth,
                    visited,
                );
                if !inline_matches.0.is_empty() {
                    return inline_matches;
                }
                if !rest.is_empty() {
                    let scope_dir =
                        join_slash(&rctx.child_mod_dir, &parent_scope.replace("::", "/"));
                    let full = join_slash(&scope_dir, &rest.replace("::", "/"));
                    let exp_root = if parent_scope.is_empty() {
                        rctx.explicit_root_file.as_deref()
                    } else {
                        None
                    };
                    return self.resolve_rust_absolute_path_from(
                        &full,
                        callee_name,
                        exp_root,
                        seg_count(&scope_dir),
                        depth,
                        visited,
                    );
                }
                if parent_scope.is_empty() {
                    let full = join_slash(&rctx.child_mod_dir, &rest.replace("::", "/"));
                    return self.resolve_rust_absolute_path_from(
                        &full,
                        callee_name,
                        rctx.explicit_root_file.as_deref(),
                        seg_count(&rctx.child_mod_dir),
                        depth,
                        visited,
                    );
                }
                return (Vec::new(), Confidence::Exact);
            }

            let dir_ups = super_count - inline_parts.len();
            let norm_path = normalize_module_path(&file.path, family);
            let mut dir_segs: Vec<&str> = norm_path.split('/').filter(|s| !s.is_empty()).collect();
            for _ in 0..dir_ups {
                if dir_segs.is_empty() {
                    break;
                }
                dir_segs.pop();
            }
            let base_dir = dir_segs.join("/");
            let full = join_slash(&base_dir, &rest.replace("::", "/"));
            return self.resolve_rust_absolute_path_from(
                &full,
                callee_name,
                rctx.explicit_root_file.as_deref(),
                seg_count(&base_dir),
                depth,
                visited,
            );
        }

        // `crate` or `crate::...`
        if qual == "crate" || qual.starts_with("crate::") {
            let after_crate = qual
                .strip_prefix("crate")
                .unwrap_or("")
                .trim_start_matches("::");

            if let Some(root_file_path) = rctx.explicit_root_file.as_deref() {
                if let Some(&root_fidx) = self.by_file_path.get(root_file_path) {
                    let first_after = after_crate.split("::").next().unwrap_or("");
                    let root_has_path_attr = !first_after.is_empty()
                        && self
                            .rust_path_attr_entry(root_fidx, "", first_after)
                            .is_some();
                    if !root_has_path_attr {
                        let in_root = self.find_in_same_file_rust_scope(
                            root_fidx,
                            "",
                            after_crate,
                            callee_name,
                            depth,
                            visited,
                        );
                        if !in_root.0.is_empty() {
                            return in_root;
                        }
                    }
                }
                if after_crate.is_empty() {
                    return (Vec::new(), Confidence::Exact);
                }
            }

            let full = join_slash(&rctx.crate_dir, &after_crate.replace("::", "/"));
            return self.resolve_rust_absolute_path_from(
                &full,
                callee_name,
                rctx.explicit_root_file.as_deref(),
                seg_count(&rctx.crate_dir),
                depth,
                visited,
            );
        }

        self.resolve_rust_unprefixed_path(
            file_idx,
            qual,
            callee_name,
            caller_mod_scope,
            depth,
            visited,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_rust_absolute_path_from(
        &self,
        full_mod_path: &str,
        callee_name: &str,
        explicit_root_file: Option<&str>,
        min_attr_seg: usize,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> (Vec<usize>, Confidence) {
        let segs: Vec<&str> = full_mod_path.split('/').filter(|s| !s.is_empty()).collect();

        // 0. Before matching literal files on disk, check whether any module segment at or after
        // `min_attr_seg` is declared with `#[path]` / `#[cfg_attr(..., path = "...")]` in its
        // parent module. Passing `min_attr_seg = variant_seg_count` on recursion ensures expanded
        // file paths (e.g. `#[path = "sys.rs"] mod sys_common;`) are never re-expanded through a
        // sibling `#[path = "sys_linux.rs"] mod sys;`.
        if !self.rust_path_attr_names.is_empty()
            && min_attr_seg < segs.len()
            && depth < MAX_REEXPORT_DEPTH
        {
            for sym_idx in min_attr_seg..segs.len() {
                let next_sym = segs[sym_idx];
                if !self.rust_path_attr_names.contains(next_sym) {
                    continue;
                }
                let tail = &segs[sym_idx + 1..];
                let default_here = segs[..=sym_idx].join("/");
                for file_split in (0..=sym_idx).rev() {
                    let file_mod = segs[..file_split].join("/");
                    let inline_scope = segs[file_split..sym_idx].join("::");
                    let fidxs = self.candidate_rust_fidxs_for_mod(&file_mod, explicit_root_file);
                    if fidxs.is_empty() {
                        continue;
                    }

                    let mut all_file_variants: Vec<String> = Vec::new();
                    let mut inline_fidxs: Vec<usize> = Vec::new();
                    let mut saw_attr = false;
                    let mut has_plain_other_root = false;

                    for &fidx in &fidxs {
                        if let Some(entry) = self.rust_path_attr_map.get(&(
                            fidx,
                            inline_scope.clone(),
                            next_sym.to_string(),
                        )) {
                            saw_attr = true;
                            for v in &entry.file_variants {
                                if !all_file_variants.contains(v) {
                                    all_file_variants.push(v.clone());
                                }
                            }
                            if entry.has_inline_variant && !inline_fidxs.contains(&fidx) {
                                inline_fidxs.push(fidx);
                            }
                        } else if self.rust_module_exists(&default_here) {
                            has_plain_other_root = true;
                        }
                    }

                    if !saw_attr {
                        continue;
                    }
                    if has_plain_other_root && !all_file_variants.contains(&default_here) {
                        all_file_variants.push(default_here.clone());
                    }

                    let total_variants = all_file_variants.len() + inline_fidxs.len();
                    let is_multi = total_variants > 1;
                    let mut exact_attr = Vec::new();
                    let mut heur_attr = Vec::new();
                    let mut any_dispatched = false;

                    for variant in all_file_variants {
                        let var_segs = variant.split('/').filter(|s| !s.is_empty()).count();
                        let full_expanded = if tail.is_empty() {
                            variant
                        } else {
                            join_slash(&variant, &tail.join("/"))
                        };
                        let vkey = (
                            fidxs[0],
                            inline_scope.clone(),
                            format!("path-attr:{full_expanded}::{callee_name}"),
                        );
                        if !visited.insert(vkey) {
                            continue;
                        }
                        any_dispatched = true;
                        let (hits, conf) = self.resolve_rust_absolute_path_from(
                            &full_expanded,
                            callee_name,
                            None,
                            var_segs,
                            depth,
                            visited,
                        );
                        if !is_multi && conf == Confidence::Exact {
                            exact_attr.extend(hits);
                        } else {
                            heur_attr.extend(hits);
                        }
                    }

                    for infidx in inline_fidxs {
                        let rest_colons = if tail.is_empty() {
                            next_sym.to_string()
                        } else {
                            format!("{next_sym}::{}", tail.join("::"))
                        };
                        let vkey = (
                            infidx,
                            inline_scope.clone(),
                            format!("path-attr-inline:{rest_colons}::{callee_name}"),
                        );
                        if !visited.insert(vkey) {
                            continue;
                        }
                        any_dispatched = true;
                        let (hits, conf) = self.find_in_same_file_rust_scope(
                            infidx,
                            &inline_scope,
                            &rest_colons,
                            callee_name,
                            depth + 1,
                            visited,
                        );
                        if !is_multi && conf == Confidence::Exact {
                            exact_attr.extend(hits);
                        } else {
                            heur_attr.extend(hits);
                        }
                    }

                    if any_dispatched {
                        if !exact_attr.is_empty() {
                            return (exact_attr, Confidence::Exact);
                        }
                        if !heur_attr.is_empty() {
                            return (heur_attr, Confidence::Heuristic);
                        }
                        return (Vec::new(), Confidence::Exact);
                    }
                }
            }
        }

        // 1. Free function or `use`/`pub use` binding at every `(file_mod, inline_scope)` split.
        for split in (0..=segs.len()).rev() {
            let file_mod = segs[..split].join("/");
            let inline_scope = segs[split..].join("::");
            let hits = self.find_fn_or_binding_in_rust_mod(
                &file_mod,
                &inline_scope,
                callee_name,
                explicit_root_file,
                depth,
                visited,
            );
            if !hits.0.is_empty() {
                return hits;
            }
        }

        // 2. Associated function / method `...::Type::method`.
        if let Some((&type_name, mod_segs)) = segs.split_last() {
            for split in (0..=mod_segs.len()).rev() {
                let file_mod = mod_segs[..split].join("/");
                let inline_scope = mod_segs[split..].join("::");
                let hits = self.find_type_method_or_binding_in_rust_mod(
                    &file_mod,
                    &inline_scope,
                    type_name,
                    callee_name,
                    explicit_root_file,
                    depth,
                    visited,
                );
                if !hits.0.is_empty() {
                    return hits;
                }
            }

            // 2b. Re-exported intermediate or trailing module (named OR chained glob, top-level OR inline `mod`),
            // e.g. `pub use inner::api; crate::api::Client::new()`, `use crate::support::*; mod tests { use super::*; helpers::go(); }`,
            // or chained preludes `prelude -> base -> net; net::connect()`.
            // Uses memoized `resolve_rust_reexported_module` so module prefix lookups are O(1) after first compute.
            if depth < MAX_REEXPORT_DEPTH {
                for sym_idx in (0..segs.len()).rev() {
                    let next_sym = segs[sym_idx];
                    let tail_after_sym = &segs[sym_idx + 1..];
                    for file_split in (0..=sym_idx).rev() {
                        let file_mod = segs[..file_split].join("/");
                        let inline_scope = segs[file_split..sym_idx].join("::");
                        let Some(fidxs) =
                            self.by_module_path.get(&(LanguageFamily::Rust, file_mod))
                        else {
                            continue;
                        };
                        for &fidx in fidxs {
                            if skip_other_crate_root(
                                &self.files[fidx].path,
                                self.rust_contexts[fidx].as_ref(),
                                explicit_root_file,
                            ) {
                                continue;
                            }
                            let resolved_mods =
                                self.resolve_rust_reexported_module(fidx, &inline_scope, next_sym);
                            if resolved_mods.is_empty() {
                                continue;
                            }
                            let is_multi = resolved_mods.len() > 1;
                            let mut exact_2b = Vec::new();
                            let mut heur_2b = Vec::new();
                            for target in resolved_mods {
                                let full_expanded = if tail_after_sym.is_empty() {
                                    target.mod_path.clone()
                                } else {
                                    join_slash(&target.mod_path, &tail_after_sym.join("/"))
                                };
                                let vkey = (
                                    fidx,
                                    inline_scope.clone(),
                                    format!("2b-mod:{full_expanded}::{callee_name}"),
                                );
                                if !visited.insert(vkey) {
                                    continue;
                                }
                                let (hits, conf) = self.resolve_rust_absolute_path_from(
                                    &full_expanded,
                                    callee_name,
                                    target.exp_root.as_deref(),
                                    target.min_attr_seg,
                                    depth + 1,
                                    visited,
                                );
                                if !is_multi && conf == Confidence::Exact {
                                    exact_2b.extend(hits);
                                } else {
                                    heur_2b.extend(hits);
                                }
                            }
                            if !exact_2b.is_empty() {
                                return (exact_2b, Confidence::Exact);
                            }
                            if !heur_2b.is_empty() {
                                return (heur_2b, Confidence::Heuristic);
                            }
                        }
                    }
                }
            }

            // 2c. Same-crate split-impl fallback -> Heuristic (uses `rust_contexts.crate_dir` so
            // non-`src` paths like `tests/common` stay scoped to `tests` and never match `src/lib.rs`).
            // Check `by_container_and_name` FIRST in O(1); only check `mod_imports_type_externally`
            // when a same-crate split-impl candidate actually exists.
            if let Some(list) = self.by_container_and_name.get(&(
                LanguageFamily::Rust,
                type_name.to_string(),
                callee_name.to_string(),
            )) {
                let mod_path = mod_segs.join("/");
                if let Some(target_crate_dir) = self.crate_dir_for_rust_mod(&mod_path) {
                    let split_matches: Vec<usize> = list
                        .iter()
                        .copied()
                        .filter(|&i| {
                            self.by_file_path
                                .get(&self.indexed[i].file_path)
                                .and_then(|&fidx| self.rust_contexts[fidx].as_ref())
                                .is_some_and(|c| c.crate_dir == target_crate_dir)
                        })
                        .collect();
                    if !split_matches.is_empty() {
                        let mod_imports_type_externally = self
                            .by_module_path
                            .get(&(LanguageFamily::Rust, mod_path))
                            .is_some_and(|fidxs| {
                                fidxs.iter().any(|&fidx| {
                                    !skip_other_crate_root(
                                        &self.files[fidx].path,
                                        self.rust_contexts[fidx].as_ref(),
                                        explicit_root_file,
                                    ) && {
                                        let mut ext_visited = HashSet::new();
                                        self.scope_has_external_named_import(
                                            fidx,
                                            "",
                                            type_name,
                                            0,
                                            &mut ext_visited,
                                        )
                                    }
                                })
                            });
                        if !mod_imports_type_externally {
                            return (split_matches, Confidence::Heuristic);
                        }
                    }
                }
            }
        }

        (Vec::new(), Confidence::Exact)
    }

    /// Memoized resolver for a Rust module segment `mod_name` visible inside `(fidx, inline_scope)`
    /// via `#[path]` attributes, a direct child file, a named `use`, or chained glob imports.
    /// Returns all candidate module targets (multiple when cfg-gated `#[path]` variants exist).
    fn resolve_rust_reexported_module(
        &self,
        fidx: usize,
        inline_scope: &str,
        mod_name: &str,
    ) -> Vec<ReexportedModTarget> {
        let key = (fidx, inline_scope.to_string(), mod_name.to_string());
        if let Some(cached) = self.reexported_mod_cache.borrow().get(&key) {
            return cached.clone();
        }
        let mut active = HashSet::new();
        let result = self.resolve_rust_reexported_module_uncached(
            fidx,
            inline_scope,
            mod_name,
            0,
            &mut active,
        );
        self.reexported_mod_cache
            .borrow_mut()
            .insert(key, result.clone());
        result
    }

    fn resolve_rust_reexported_module_uncached(
        &self,
        fidx: usize,
        inline_scope: &str,
        mod_name: &str,
        depth: usize,
        active: &mut HashSet<VisitKey>,
    ) -> Vec<ReexportedModTarget> {
        let key = (fidx, inline_scope.to_string(), mod_name.to_string());
        if let Some(cached) = self.reexported_mod_cache.borrow().get(&key) {
            return cached.clone();
        }
        if depth >= MAX_REEXPORT_DEPTH || !active.insert(key) {
            return Vec::new();
        }

        // Direct child module of this file (in top-level or inline `mod` scope).
        if let Some(rctx) = self.rust_contexts[fidx].as_ref() {
            let scope_dir = join_slash(&rctx.child_mod_dir, &inline_scope.replace("::", "/"));
            if let Some(entry) = self.rust_path_attr_entry(fidx, inline_scope, mod_name) {
                if entry.has_inline_variant {
                    return vec![ReexportedModTarget {
                        mod_path: join_slash(&scope_dir, mod_name),
                        exp_root: rctx.explicit_root_file.clone(),
                        min_attr_seg: seg_count(&scope_dir),
                    }];
                }
                return entry
                    .file_variants
                    .iter()
                    .map(|m| ReexportedModTarget {
                        min_attr_seg: seg_count(m),
                        mod_path: m.clone(),
                        exp_root: None,
                    })
                    .collect();
            }
            let child = join_slash(&scope_dir, mod_name);
            if self.rust_module_exists(&child) {
                return vec![ReexportedModTarget {
                    min_attr_seg: seg_count(&child),
                    mod_path: child,
                    exp_root: None,
                }];
            }
        }

        let target_file = &self.files[fidx];

        // Pass 1: named import of a module in `(fidx, inline_scope)`.
        for imp in &target_file.imports {
            if imp.module_scope != inline_scope
                || imp.kind == ImportKind::Glob
                || imp.local_name != mod_name
            {
                continue;
            }
            if is_rust_stdlib_path(&imp.source_hint) {
                return Vec::new();
            }
            let mut out: Vec<ReexportedModTarget> = Vec::new();
            let mut ts = self.resolve_rust_simple_mod_targets(fidx, &imp.source_hint, inline_scope);
            if ts.iter().any(|t| t.has_inline_variant) {
                ts.retain(|t| t.has_inline_variant);
            }
            for t in ts {
                if (t.has_inline_variant || self.rust_module_exists(&t.mod_path))
                    && !out.iter().any(|x| x.mod_path == t.mod_path)
                {
                    out.push(ReexportedModTarget {
                        mod_path: t.mod_path,
                        exp_root: t.exp_root,
                        min_attr_seg: t.min_attr_seg,
                    });
                }
            }
            return out;
        }

        // Pass 2: glob imports in `(fidx, inline_scope)`.
        let mut out: Vec<ReexportedModTarget> = Vec::new();
        for imp in &target_file.imports {
            if imp.module_scope != inline_scope
                || imp.kind != ImportKind::Glob
                || is_rust_stdlib_path(&imp.source_hint)
            {
                continue;
            }
            let ts = self.resolve_rust_simple_mod_targets(fidx, &imp.source_hint, inline_scope);
            let hybrid = ts.iter().find(|t| t.has_inline_variant).cloned();
            for t in ts {
                if t.has_inline_variant {
                    continue;
                }
                let direct_child = join_slash(&t.mod_path, mod_name);
                if let Some(h) = hybrid
                    .as_ref()
                    .filter(|_| self.rust_module_exists(&direct_child))
                {
                    let hp = join_slash(&h.mod_path, mod_name);
                    if !out.iter().any(|x| x.mod_path == hp) {
                        out.push(ReexportedModTarget {
                            mod_path: hp,
                            exp_root: h.exp_root.clone(),
                            min_attr_seg: h.min_attr_seg,
                        });
                    }
                    continue;
                }
                if self.rust_module_exists(&direct_child)
                    && !out.iter().any(|x| x.mod_path == direct_child)
                {
                    out.push(ReexportedModTarget {
                        min_attr_seg: seg_count(&direct_child),
                        mod_path: direct_child,
                        exp_root: None,
                    });
                }
                if let Some(glob_fidxs) = self
                    .by_module_path
                    .get(&(LanguageFamily::Rust, t.mod_path.clone()))
                {
                    for &gfidx in glob_fidxs {
                        if skip_other_crate_root(
                            &self.files[gfidx].path,
                            self.rust_contexts[gfidx].as_ref(),
                            t.exp_root.as_deref(),
                        ) {
                            continue;
                        }
                        for found in self.resolve_rust_reexported_module_uncached(
                            gfidx,
                            "",
                            mod_name,
                            depth + 1,
                            active,
                        ) {
                            let found = match hybrid.as_ref() {
                                Some(h) => ReexportedModTarget {
                                    mod_path: join_slash(&h.mod_path, mod_name),
                                    exp_root: h.exp_root.clone(),
                                    min_attr_seg: h.min_attr_seg,
                                },
                                None => found,
                            };
                            if !out.iter().any(|x| x.mod_path == found.mod_path) {
                                out.push(found);
                            }
                        }
                    }
                }
            }
        }

        out
    }

    fn crate_dir_for_rust_mod(&self, mod_path: &str) -> Option<String> {
        if let Some(fidxs) = self
            .by_module_path
            .get(&(LanguageFamily::Rust, mod_path.to_string()))
        {
            if let Some(&first) = fidxs.first() {
                if let Some(rctx) = self.rust_contexts[first].as_ref() {
                    return Some(rctx.crate_dir.clone());
                }
            }
        }
        None
    }

    /// Expands a normalized Rust module path (such as `"src/sys"`) through any `#[path]` /
    /// `#[cfg_attr(..., path = "...")]` declarations on its segments at or after `min_attr_seg`,
    /// so glob fast paths see all platform variants without re-expanding already-expanded prefixes.
    fn expand_rust_path_attr_targets(
        &self,
        mod_path: String,
        exp_root: Option<String>,
        min_attr_seg: usize,
        depth: usize,
    ) -> Vec<SimpleModTarget> {
        let leaf_min = seg_count(&mod_path);
        if self.rust_path_attr_names.is_empty() || depth >= MAX_REEXPORT_DEPTH {
            return vec![SimpleModTarget {
                mod_path,
                exp_root,
                min_attr_seg: leaf_min,
                has_inline_variant: false,
            }];
        }
        let segs: Vec<&str> = mod_path.split('/').filter(|s| !s.is_empty()).collect();
        if min_attr_seg >= segs.len() {
            return vec![SimpleModTarget {
                mod_path,
                exp_root,
                min_attr_seg: leaf_min,
                has_inline_variant: false,
            }];
        }
        for sym_idx in min_attr_seg..segs.len() {
            let next_sym = segs[sym_idx];
            if !self.rust_path_attr_names.contains(next_sym) {
                continue;
            }
            let tail = &segs[sym_idx + 1..];
            let default_here = segs[..=sym_idx].join("/");
            for file_split in (0..=sym_idx).rev() {
                let file_mod = segs[..file_split].join("/");
                let inline_scope = segs[file_split..sym_idx].join("::");
                let fidxs = self.candidate_rust_fidxs_for_mod(&file_mod, exp_root.as_deref());
                if fidxs.is_empty() {
                    continue;
                }
                let mut all_file_variants: Vec<String> = Vec::new();
                let mut saw_attr = false;
                let mut any_inline = false;
                let mut has_plain_other_root = false;
                for &fidx in &fidxs {
                    if let Some(entry) = self.rust_path_attr_map.get(&(
                        fidx,
                        inline_scope.clone(),
                        next_sym.to_string(),
                    )) {
                        saw_attr = true;
                        if entry.has_inline_variant {
                            any_inline = true;
                        }
                        for v in &entry.file_variants {
                            if !all_file_variants.contains(v) {
                                all_file_variants.push(v.clone());
                            }
                        }
                    } else if self.rust_module_exists(&default_here) {
                        has_plain_other_root = true;
                    }
                }
                if !saw_attr {
                    continue;
                }
                if any_inline {
                    // Preserve the unexpanded path with `min_attr_seg = sym_idx` and
                    // `has_inline_variant = true` alongside the expanded file variants so
                    // Pass 2 module re-exports and external-import checks see the file variants
                    // while hybrid dispatches keep both file and inline variants.
                    let mut out = vec![SimpleModTarget {
                        mod_path: mod_path.clone(),
                        exp_root,
                        min_attr_seg: sym_idx,
                        has_inline_variant: true,
                    }];
                    for v in all_file_variants {
                        let vs = seg_count(&v);
                        for sub in self.expand_rust_path_attr_targets(
                            join_slash(&v, &tail.join("/")),
                            None,
                            vs,
                            depth + 1,
                        ) {
                            if !out.contains(&sub) {
                                out.push(sub);
                            }
                        }
                    }
                    return out;
                }
                if has_plain_other_root && !all_file_variants.contains(&default_here) {
                    all_file_variants.push(default_here.clone());
                }
                let mut expanded = Vec::new();
                for variant in all_file_variants {
                    let var_segs = seg_count(&variant);
                    let full = if tail.is_empty() {
                        variant
                    } else {
                        join_slash(&variant, &tail.join("/"))
                    };
                    let sub_exp = if full == mod_path {
                        exp_root.clone()
                    } else {
                        None
                    };
                    for sub in
                        self.expand_rust_path_attr_targets(full, sub_exp, var_segs, depth + 1)
                    {
                        if !expanded.contains(&sub) {
                            expanded.push(sub);
                        }
                    }
                }
                if !expanded.is_empty() {
                    return expanded;
                }
            }
        }
        vec![SimpleModTarget {
            mod_path,
            exp_root,
            min_attr_seg: leaf_min,
            has_inline_variant: false,
        }]
    }

    /// Resolves a Rust glob import prefix (like `inner`, `crate::inner`, `super`, `mycrate`)
    /// directly to all `SimpleModTarget` candidates without recursion, returning multiple entries
    /// when cfg-gated `#[path]` variants exist.
    fn resolve_rust_simple_mod_targets(
        &self,
        file_idx: usize,
        hint: &str,
        inline_scope: &str,
    ) -> Vec<SimpleModTarget> {
        let Some(rctx) = self.rust_contexts[file_idx].as_ref() else {
            return Vec::new();
        };
        if hint == "crate" || hint.starts_with("crate::") {
            let rest = hint
                .strip_prefix("crate")
                .unwrap_or("")
                .trim_start_matches("::");
            let path = join_slash(&rctx.crate_dir, &rest.replace("::", "/"));
            return self.expand_rust_path_attr_targets(
                path,
                rctx.explicit_root_file.clone(),
                seg_count(&rctx.crate_dir),
                0,
            );
        }
        if hint == "self" || hint.starts_with("self::") {
            // Inside an inline module, `self::` refers to a child inline module, not a top-level file.
            if !inline_scope.is_empty() {
                return Vec::new();
            }
            let rest = hint
                .strip_prefix("self")
                .unwrap_or("")
                .trim_start_matches("::");
            let path = join_slash(&rctx.child_mod_dir, &rest.replace("::", "/"));
            return self.expand_rust_path_attr_targets(
                path,
                rctx.explicit_root_file.clone(),
                seg_count(&rctx.child_mod_dir),
                0,
            );
        }
        if hint == "super" || hint.starts_with("super::") {
            let (super_count, rest) = count_leading_supers(hint);
            let inline_parts: Vec<&str> =
                inline_scope.split("::").filter(|s| !s.is_empty()).collect();
            if super_count <= inline_parts.len() {
                return Vec::new();
            }
            let dir_ups = super_count - inline_parts.len();
            let norm_path = normalize_module_path(&self.files[file_idx].path, LanguageFamily::Rust);
            let mut dir_segs: Vec<&str> = norm_path.split('/').filter(|s| !s.is_empty()).collect();
            for _ in 0..dir_ups {
                dir_segs.pop();
            }
            let base_dir = dir_segs.join("/");
            let path = join_slash(&base_dir, &rest.replace("::", "/"));
            return self.expand_rust_path_attr_targets(
                path,
                rctx.explicit_root_file.clone(),
                seg_count(&base_dir),
                0,
            );
        }
        let clean_hint = hint.strip_prefix("::").unwrap_or(hint);
        if !hint.starts_with("::") {
            let (first_seg, rest_segs) = match clean_hint.split_once("::") {
                Some((f, r)) => (f, r),
                None => (clean_hint, ""),
            };
            let scope_dir = join_slash(&rctx.child_mod_dir, &inline_scope.replace("::", "/"));
            if let Some(entry) = self.rust_path_attr_entry(file_idx, inline_scope, first_seg) {
                if entry.has_inline_variant {
                    let mut out = vec![SimpleModTarget {
                        mod_path: join_slash(&scope_dir, &clean_hint.replace("::", "/")),
                        exp_root: rctx.explicit_root_file.clone(),
                        min_attr_seg: seg_count(&scope_dir),
                        has_inline_variant: true,
                    }];
                    let tail = rest_segs.replace("::", "/");
                    for v in &entry.file_variants {
                        for sub in self.expand_rust_path_attr_targets(
                            join_slash(v, &tail),
                            None,
                            seg_count(v),
                            1,
                        ) {
                            if !out.contains(&sub) {
                                out.push(sub);
                            }
                        }
                    }
                    return out;
                }
                let tail = rest_segs.replace("::", "/");
                let mut out = Vec::new();
                for m in &entry.file_variants {
                    let var_segs = seg_count(m);
                    for sub in
                        self.expand_rust_path_attr_targets(join_slash(m, &tail), None, var_segs, 1)
                    {
                        if !out.contains(&sub) {
                            out.push(sub);
                        }
                    }
                }
                return out;
            }
            let local = join_slash(&scope_dir, &clean_hint.replace("::", "/"));
            if self.rust_module_exists(&local) {
                return self.expand_rust_path_attr_targets(
                    local,
                    rctx.explicit_root_file.clone(),
                    seg_count(&scope_dir),
                    0,
                );
            }
        }
        let (first, rest) = match clean_hint.split_once("::") {
            Some((f, r)) => (f, r),
            None => (clean_hint, ""),
        };
        let Some(mapped_src) = self.rust_crates.get(first) else {
            return Vec::new();
        };
        let lib_root = join_slash(mapped_src, "lib.rs");
        let explicit_lib = if self.by_file_path.contains_key(&lib_root) {
            Some(lib_root)
        } else {
            None
        };
        let path = join_slash(mapped_src, &rest.replace("::", "/"));
        self.expand_rust_path_attr_targets(path, explicit_lib, seg_count(mapped_src), 0)
    }

    fn find_fn_or_binding_in_rust_mod(
        &self,
        file_mod: &str,
        inline_scope: &str,
        callee_name: &str,
        explicit_root_file: Option<&str>,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> (Vec<usize>, Confidence) {
        let Some(fidxs) = self
            .by_module_path
            .get(&(LanguageFamily::Rust, file_mod.to_string()))
        else {
            return (Vec::new(), Confidence::Exact);
        };

        let mut exact = Vec::new();
        let mut heur = Vec::new();
        for &fidx in fidxs {
            if skip_other_crate_root(
                &self.files[fidx].path,
                self.rust_contexts[fidx].as_ref(),
                explicit_root_file,
            ) {
                continue;
            }
            let (hits, conf) = self.find_fn_or_binding_in_single_rust_file(
                fidx,
                inline_scope,
                callee_name,
                depth,
                visited,
            );
            if conf == Confidence::Exact {
                exact.extend(hits);
            } else {
                heur.extend(hits);
            }
        }
        if !exact.is_empty() {
            (exact, Confidence::Exact)
        } else {
            (heur, Confidence::Heuristic)
        }
    }

    fn find_fn_or_binding_in_single_rust_file(
        &self,
        fidx: usize,
        inline_scope: &str,
        callee_name: &str,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> (Vec<usize>, Confidence) {
        let key = (fidx, inline_scope.to_string(), callee_name.to_string());
        if !visited.insert(key) {
            return (Vec::new(), Confidence::Exact);
        }

        let mut exact = Vec::new();
        for &node_idx in &self.file_nodes[fidx] {
            let info = &self.indexed[node_idx];
            if info.name == callee_name
                && info.kind != SymbolKind::Method
                && info.module_scope == inline_scope
                && info.lexical_parent_range.is_none()
            {
                exact.push(node_idx);
            }
        }
        if !exact.is_empty() || depth >= MAX_REEXPORT_DEPTH {
            return (exact, Confidence::Exact);
        }

        let mut heur = Vec::new();
        let target_file = &self.files[fidx];
        // Pass 1: named imports in `(fidx, inline_scope)`.
        for imp in &target_file.imports {
            if imp.module_scope != inline_scope || imp.kind == ImportKind::Glob {
                continue;
            }
            if imp.kind == ImportKind::Symbol && imp.local_name == callee_name {
                let orig = imp.imported_name.as_deref().unwrap_or(callee_name);
                if let Some((parent, _)) = imp.source_hint.rsplit_once("::") {
                    if !is_rust_stdlib_path(parent) {
                        let (hits, conf) = self.resolve_rust_module_path(
                            fidx,
                            target_file,
                            parent,
                            orig,
                            inline_scope,
                            depth + 1,
                            visited,
                        );
                        if conf == Confidence::Exact {
                            exact.extend(hits);
                        } else {
                            heur.extend(hits);
                        }
                    }
                }
            }
        }
        if !exact.is_empty() {
            return (exact, Confidence::Exact);
        }

        // In Rust, a named external import in this scope shadows any glob in the same scope
        // (after local definitions and named in-project imports have been checked above).
        if self.scope_has_direct_external_named_import(fidx, inline_scope, callee_name) {
            return (Vec::new(), Confidence::Exact);
        }

        // Pass 2: glob imports in `(fidx, inline_scope)`.
        // Fast path: check `by_name` directly against this scope's glob targets before recursing
        // through every glob (turns 50-module mutual-glob scans from quadratic into O(1) per call).
        let candidate_nodes = self
            .by_name
            .get(&(LanguageFamily::Rust, callee_name.to_string()));
        let has_non_method_cand = candidate_nodes.is_some_and(|cands| {
            cands
                .iter()
                .any(|&i| self.indexed[i].kind != SymbolKind::Method)
        });
        let is_aliased = self.rust_aliased_names.contains(callee_name);
        if !has_non_method_cand && !is_aliased {
            return (heur, Confidence::Heuristic);
        }

        let mut glob_targets: Vec<(&RawImport, Vec<SimpleModTarget>)> = Vec::new();
        for imp in &target_file.imports {
            if imp.module_scope != inline_scope
                || imp.kind != ImportKind::Glob
                || is_rust_stdlib_path(&imp.source_hint)
            {
                continue;
            }
            let targets =
                self.resolve_rust_simple_mod_targets(fidx, &imp.source_hint, inline_scope);
            glob_targets.push((imp, targets));
        }

        if let Some(cands) = candidate_nodes {
            let mut fast_multi = false;
            for &node_idx in cands {
                let info = &self.indexed[node_idx];
                if info.kind == SymbolKind::Method
                    || !info.module_scope.is_empty()
                    || info.lexical_parent_range.is_some()
                {
                    continue;
                }
                let node_mod = normalize_module_path(&info.file_path, LanguageFamily::Rust);
                let cand_ctx = self
                    .by_file_path
                    .get(&info.file_path)
                    .and_then(|&cfidx| self.rust_contexts[cfidx].as_ref());
                let mut matched = false;
                for (_, targets) in &glob_targets {
                    if targets.iter().any(|t| t.has_inline_variant) {
                        continue;
                    }
                    if targets.iter().any(|t| {
                        t.mod_path == node_mod
                            && !skip_other_crate_root(
                                &info.file_path,
                                cand_ctx,
                                t.exp_root.as_deref(),
                            )
                    }) {
                        matched = true;
                        if targets.len() > 1 {
                            fast_multi = true;
                        }
                    }
                }
                if matched {
                    exact.push(node_idx);
                }
            }
            if !exact.is_empty() {
                let conf = if fast_multi {
                    Confidence::Heuristic
                } else {
                    Confidence::Exact
                };
                return (exact, conf);
            }
        }

        // Fallback: multi-hop glob chains or aliased re-exports inside globbed modules.
        for (imp, _) in glob_targets {
            let (hits, conf) = self.resolve_rust_module_path(
                fidx,
                target_file,
                &imp.source_hint,
                callee_name,
                inline_scope,
                depth + 1,
                visited,
            );
            if conf == Confidence::Exact {
                exact.extend(hits);
            } else {
                heur.extend(hits);
            }
        }
        if !exact.is_empty() {
            (exact, Confidence::Exact)
        } else {
            (heur, Confidence::Heuristic)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn find_type_method_or_binding_in_rust_mod(
        &self,
        file_mod: &str,
        inline_scope: &str,
        type_name: &str,
        callee_name: &str,
        explicit_root_file: Option<&str>,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> (Vec<usize>, Confidence) {
        let Some(fidxs) = self
            .by_module_path
            .get(&(LanguageFamily::Rust, file_mod.to_string()))
        else {
            return (Vec::new(), Confidence::Exact);
        };

        let mut exact = Vec::new();
        let mut heur = Vec::new();
        for &fidx in fidxs {
            if skip_other_crate_root(
                &self.files[fidx].path,
                self.rust_contexts[fidx].as_ref(),
                explicit_root_file,
            ) {
                continue;
            }
            let (hits, conf) = self.find_type_method_or_binding_in_single_rust_file(
                fidx,
                inline_scope,
                type_name,
                callee_name,
                depth,
                visited,
            );
            if conf == Confidence::Exact {
                exact.extend(hits);
            } else {
                heur.extend(hits);
            }
        }
        if !exact.is_empty() {
            (exact, Confidence::Exact)
        } else {
            (heur, Confidence::Heuristic)
        }
    }

    fn find_type_method_or_binding_in_single_rust_file(
        &self,
        fidx: usize,
        inline_scope: &str,
        type_name: &str,
        callee_name: &str,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> (Vec<usize>, Confidence) {
        let key = (
            fidx,
            inline_scope.to_string(),
            format!("{type_name}::{callee_name}"),
        );
        if !visited.insert(key) {
            return (Vec::new(), Confidence::Exact);
        }

        let mut exact = Vec::new();
        for &node_idx in &self.file_nodes[fidx] {
            let info = &self.indexed[node_idx];
            if info.name == callee_name
                && info.container.as_deref() == Some(type_name)
                && info.module_scope == inline_scope
            {
                exact.push(node_idx);
            }
        }
        if !exact.is_empty() || depth >= MAX_REEXPORT_DEPTH {
            return (exact, Confidence::Exact);
        }

        let mut heur = Vec::new();
        let target_file = &self.files[fidx];
        // Pass 1: named imports in `(fidx, inline_scope)`.
        for imp in &target_file.imports {
            if imp.module_scope != inline_scope || imp.kind == ImportKind::Glob {
                continue;
            }
            if imp.local_name == type_name && !is_rust_stdlib_path(&imp.source_hint) {
                let (hits, conf) = self.resolve_rust_module_path(
                    fidx,
                    target_file,
                    &imp.source_hint,
                    callee_name,
                    inline_scope,
                    depth + 1,
                    visited,
                );
                if conf == Confidence::Exact {
                    exact.extend(hits);
                } else {
                    heur.extend(hits);
                }
            }
        }
        if !exact.is_empty() {
            return (exact, Confidence::Exact);
        }

        // A named external import for `type_name` in this scope shadows globs (e.g. `use std::process::Command; use crate::cli::*;`),
        // after local definitions and named in-project imports have been checked above.
        if self.scope_has_direct_external_named_import(fidx, inline_scope, type_name) {
            return (Vec::new(), Confidence::Exact);
        }

        // Pass 2: glob imports in `(fidx, inline_scope)`.
        // Gate glob type fan-out in O(1) and check `by_container_and_name` directly against
        // this scope's glob targets before recursing through every glob.
        let candidate_nodes = self.by_container_and_name.get(&(
            LanguageFamily::Rust,
            type_name.to_string(),
            callee_name.to_string(),
        ));
        let is_aliased = self.rust_aliased_names.contains(type_name);
        if candidate_nodes.is_none() && !is_aliased {
            return (heur, Confidence::Heuristic);
        }

        let mut glob_targets: Vec<(&RawImport, Vec<SimpleModTarget>)> = Vec::new();
        for imp in &target_file.imports {
            if imp.module_scope != inline_scope
                || imp.kind != ImportKind::Glob
                || is_rust_stdlib_path(&imp.source_hint)
            {
                continue;
            }
            let targets =
                self.resolve_rust_simple_mod_targets(fidx, &imp.source_hint, inline_scope);
            glob_targets.push((imp, targets));
        }

        if let Some(cands) = candidate_nodes {
            let mut fast_multi = false;
            for &node_idx in cands {
                let info = &self.indexed[node_idx];
                if !info.module_scope.is_empty() {
                    continue;
                }
                let node_mod = normalize_module_path(&info.file_path, LanguageFamily::Rust);
                let cand_ctx = self
                    .by_file_path
                    .get(&info.file_path)
                    .and_then(|&cfidx| self.rust_contexts[cfidx].as_ref());
                let mut matched = false;
                for (_, targets) in &glob_targets {
                    if targets.iter().any(|t| t.has_inline_variant) {
                        continue;
                    }
                    if targets.iter().any(|t| {
                        t.mod_path == node_mod
                            && !skip_other_crate_root(
                                &info.file_path,
                                cand_ctx,
                                t.exp_root.as_deref(),
                            )
                    }) {
                        matched = true;
                        if targets.len() > 1 {
                            fast_multi = true;
                        }
                    }
                }
                if matched {
                    exact.push(node_idx);
                }
            }
            if !exact.is_empty() {
                let conf = if fast_multi {
                    Confidence::Heuristic
                } else {
                    Confidence::Exact
                };
                return (exact, conf);
            }
        }

        for (imp, _) in glob_targets {
            let glob_type_path = format!("{}::{type_name}", imp.source_hint);
            let (hits, conf) = self.resolve_rust_module_path(
                fidx,
                target_file,
                &glob_type_path,
                callee_name,
                inline_scope,
                depth + 1,
                visited,
            );
            if conf == Confidence::Exact {
                exact.extend(hits);
            } else {
                heur.extend(hits);
            }
        }
        if !exact.is_empty() {
            (exact, Confidence::Exact)
        } else {
            (heur, Confidence::Heuristic)
        }
    }

    fn find_in_same_file_rust_scope(
        &self,
        file_idx: usize,
        base_scope: &str,
        rest: &str,
        callee_name: &str,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> (Vec<usize>, Confidence) {
        let target_scope = join_colons(base_scope, rest);
        let fn_matches = self.find_fn_or_binding_in_single_rust_file(
            file_idx,
            &target_scope,
            callee_name,
            depth,
            visited,
        );
        if !fn_matches.0.is_empty() {
            return fn_matches;
        }

        if !rest.is_empty() {
            let (mod_sub, type_name) = split_mod_and_type(rest);
            let method_scope = join_colons(base_scope, mod_sub);
            return self.find_type_method_or_binding_in_single_rust_file(
                file_idx,
                &method_scope,
                type_name,
                callee_name,
                depth,
                visited,
            );
        }
        (Vec::new(), Confidence::Exact)
    }

    fn rust_module_exists(&self, module_path: &str) -> bool {
        self.by_module_path
            .contains_key(&(LanguageFamily::Rust, module_path.to_string()))
            || self.by_file_path.contains_key(&format!("{module_path}.rs"))
            || self
                .by_file_path
                .contains_key(&format!("{module_path}/mod.rs"))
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
        let mut self_expr_matches: Vec<(usize, usize)> = Vec::new();
        let mut nested_matches: Vec<(usize, usize)> = Vec::new();
        let mut top_matches = Vec::new();

        for &i in &self.file_nodes[file_idx] {
            let info = &self.indexed[i];
            if info.module_scope != target_mod_scope {
                continue;
            }
            if info.inner_self_name.as_deref() == Some(call.callee_name.as_str())
                && info.start_byte <= call.byte
                && call.byte < info.end_byte
            {
                self_expr_matches.push((info.end_byte - info.start_byte, i));
                continue;
            }
            if info.name != call.callee_name
                || info.kind == SymbolKind::Method
                || info.is_export_only
            {
                continue;
            }
            match info.lexical_parent_range {
                Some((p_start, p_end)) => {
                    if p_start <= call.byte && call.byte < p_end {
                        nested_matches.push((p_end - p_start, i));
                    }
                }
                None => top_matches.push(i),
            }
        }

        if !self_expr_matches.is_empty() {
            let min_span = self_expr_matches
                .iter()
                .map(|(span, _)| *span)
                .min()
                .unwrap();
            return self_expr_matches
                .into_iter()
                .filter(|(span, _)| *span == min_span)
                .map(|(_, i)| i)
                .collect();
        }
        if !nested_matches.is_empty() {
            let min_span = nested_matches.iter().map(|(span, _)| *span).min().unwrap();
            nested_matches
                .into_iter()
                .filter(|(span, _)| *span == min_span)
                .map(|(_, i)| i)
                .collect()
        } else {
            top_matches
        }
    }

    fn same_file_constructor(&self, file_idx: usize, class_name: &str) -> Vec<usize> {
        let direct: Vec<usize> = self.file_nodes[file_idx]
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.name == "__init__"
                    && info.kind == SymbolKind::Method
                    && info.container.as_deref() == Some(class_name)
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
        let direct: Vec<usize> = self.file_nodes[file_idx]
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.name == callee_name
                    && info.module_scope == caller_mod_scope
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
                        for &i in &self.file_nodes[file_idx] {
                            let info = &self.indexed[i];
                            if info.name == *target_ident
                                && info.kind != SymbolKind::Method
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

    /// Resolves Rust `use` statements strictly inside `caller_mod_scope` (in Rust, child `mod` blocks
    /// do not inherit parent `use` bindings). Checks named imports first, then glob imports for both
    /// unqualified calls (`go()`) and qualified calls (`Client::new()`, `api::Client::new()`).
    fn resolve_rust_imports_in_scope(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
        caller_mod_scope: &str,
    ) -> ImportLookup {
        let mut matched_external_import = false;
        let mut matched_project_import = false;
        let mut exact_matches: BTreeSet<usize> = BTreeSet::new();
        let mut heur_matches: BTreeSet<usize> = BTreeSet::new();

        // Pass A: named imports in `caller_mod_scope`.
        for imp in &file.imports {
            if imp.module_scope != caller_mod_scope || imp.kind == ImportKind::Glob {
                continue;
            }
            if call.qualifier.is_none()
                && !call.is_method_call
                && imp.local_name == call.callee_name
            {
                let target_name = imp.imported_name.as_deref().unwrap_or(&call.callee_name);
                if let Some((parent_mod, _)) = imp.source_hint.rsplit_once("::") {
                    if is_rust_stdlib_path(parent_mod) {
                        matched_external_import = true;
                        continue;
                    }
                    let is_in_project = is_rust_relative_or_crate_path(parent_mod)
                        || self.rust_unprefixed_path_is_local(
                            file_idx,
                            parent_mod,
                            &imp.module_scope,
                        )
                        || self.is_known_rust_crate_path(parent_mod);
                    if is_in_project {
                        let mut visited = HashSet::new();
                        let (hits, conf) = self.resolve_rust_module_path(
                            file_idx,
                            file,
                            parent_mod,
                            target_name,
                            &imp.module_scope,
                            0,
                            &mut visited,
                        );
                        if !hits.is_empty() {
                            matched_project_import = true;
                            if conf == Confidence::Exact {
                                exact_matches.extend(hits);
                            } else {
                                heur_matches.extend(hits);
                            }
                        } else {
                            let mut ext_visited = HashSet::new();
                            if self.glob_target_has_external_import(
                                file_idx,
                                parent_mod,
                                &imp.module_scope,
                                target_name,
                                0,
                                &mut ext_visited,
                            ) {
                                matched_external_import = true;
                            } else {
                                matched_project_import = true;
                            }
                        }
                    } else {
                        let first_crate = parent_mod
                            .strip_prefix("::")
                            .unwrap_or(parent_mod)
                            .split("::")
                            .next()
                            .unwrap_or("");
                        if call.callee_name.ends_with('!') || !is_rust_proc_macro_crate(first_crate)
                        {
                            matched_external_import = true;
                        }
                    }
                }
            } else if let Some(qual) = call.qualifier.as_deref() {
                if qual.starts_with("::") {
                    continue;
                }
                let root_qual = qual.split("::").next();
                if root_qual != Some(imp.local_name.as_str()) {
                    continue;
                }
                if is_rust_stdlib_path(&imp.source_hint) {
                    matched_external_import = true;
                    continue;
                }
                let expanded_qual = if qual == imp.local_name {
                    imp.source_hint.clone()
                } else if let Some(rest) = qual.strip_prefix(&format!("{}::", imp.local_name)) {
                    format!("{}::{rest}", imp.source_hint)
                } else {
                    continue;
                };
                let is_in_project = is_rust_relative_or_crate_path(&expanded_qual)
                    || self.rust_unprefixed_path_is_local(
                        file_idx,
                        &expanded_qual,
                        &imp.module_scope,
                    )
                    || self.is_known_rust_crate_path(&expanded_qual);
                if is_in_project {
                    let mut visited = HashSet::new();
                    let (hits, conf) = self.resolve_rust_module_path(
                        file_idx,
                        file,
                        &expanded_qual,
                        &call.callee_name,
                        &imp.module_scope,
                        0,
                        &mut visited,
                    );
                    if !hits.is_empty() {
                        matched_project_import = true;
                        if conf == Confidence::Exact {
                            exact_matches.extend(hits);
                        } else {
                            heur_matches.extend(hits);
                        }
                    } else {
                        let mut ext_visited = HashSet::new();
                        let is_ext_reexport = self.glob_target_has_external_import(
                            file_idx,
                            &expanded_qual,
                            &imp.module_scope,
                            &call.callee_name,
                            0,
                            &mut ext_visited,
                        ) || expanded_qual.rsplit_once("::").is_some_and(
                            |(parent, sym)| {
                                self.glob_target_has_external_import(
                                    file_idx,
                                    parent,
                                    &imp.module_scope,
                                    sym,
                                    0,
                                    &mut ext_visited,
                                )
                            },
                        );
                        if is_ext_reexport {
                            matched_external_import = true;
                        } else {
                            matched_project_import = true;
                        }
                    }
                } else {
                    let first_crate = expanded_qual
                        .strip_prefix("::")
                        .unwrap_or(&expanded_qual)
                        .split("::")
                        .next()
                        .unwrap_or("");
                    if call.callee_name.ends_with('!') || !is_rust_proc_macro_crate(first_crate) {
                        matched_external_import = true;
                    }
                }
            }
        }

        if !exact_matches.is_empty() {
            return ImportLookup::Matched(tag_matches(
                exact_matches.into_iter().collect(),
                Confidence::Exact,
            ));
        }
        if !heur_matches.is_empty() {
            return ImportLookup::Matched(tag_matches(
                heur_matches.into_iter().collect(),
                Confidence::Heuristic,
            ));
        }
        if matched_external_import && !matched_project_import {
            return ImportLookup::ExternalImport;
        }
        if matched_project_import {
            return ImportLookup::NotImported;
        }

        // Pass B: glob imports in `caller_mod_scope` (handles both `go()` and `Client::new()`).
        // Resolve exact project definitions FIRST (e.g. `use std::env; fn env() {}` resolves to `fn env`),
        // then check recursively whether the glob target imports `target_sym` from an external crate
        // so external imports are not hijacked by heuristic fallbacks.
        let target_sym = match call.qualifier.as_deref() {
            None if !call.is_method_call => Some(call.callee_name.as_str()),
            Some(q) if !q.starts_with("::") => q.split("::").next(),
            _ => None,
        };
        let mut glob_saw_external = false;
        let mut glob_visited: HashSet<VisitKey> = HashSet::new();
        let mut ext_visited: HashSet<(usize, String, String)> = HashSet::new();
        for imp in &file.imports {
            if imp.module_scope != caller_mod_scope
                || imp.kind != ImportKind::Glob
                || is_rust_stdlib_path(&imp.source_hint)
            {
                continue;
            }
            let glob_qual = match call.qualifier.as_deref() {
                None if !call.is_method_call => imp.source_hint.clone(),
                Some(q) if !q.starts_with("::") => format!("{}::{q}", imp.source_hint),
                _ => continue,
            };
            let (glob_hits, conf) = self.resolve_rust_module_path(
                file_idx,
                file,
                &glob_qual,
                &call.callee_name,
                &imp.module_scope,
                0,
                &mut glob_visited,
            );
            if !glob_hits.is_empty() {
                if conf == Confidence::Exact {
                    exact_matches.extend(glob_hits);
                } else {
                    heur_matches.extend(glob_hits);
                }
                continue;
            }
            if let Some(sym) = target_sym {
                if self.glob_target_has_external_import(
                    file_idx,
                    &imp.source_hint,
                    caller_mod_scope,
                    sym,
                    0,
                    &mut ext_visited,
                ) {
                    glob_saw_external = true;
                    continue;
                }
            }
        }

        if !exact_matches.is_empty() {
            ImportLookup::Matched(tag_matches(
                exact_matches.into_iter().collect(),
                Confidence::Exact,
            ))
        } else if !heur_matches.is_empty() {
            ImportLookup::Matched(tag_matches(
                heur_matches.into_iter().collect(),
                Confidence::Heuristic,
            ))
        } else if glob_saw_external {
            ImportLookup::ExternalImport
        } else {
            ImportLookup::NotImported
        }
    }

    fn glob_target_has_external_import(
        &self,
        file_idx: usize,
        glob_source: &str,
        caller_mod_scope: &str,
        sym: &str,
        depth: usize,
        visited: &mut HashSet<(usize, String, String)>,
    ) -> bool {
        if depth >= MAX_REEXPORT_DEPTH {
            return false;
        }
        // Case 1: `use super::*;` inside an inline `mod` -> inspect parent scope in the same file.
        if glob_source == "super" || glob_source.starts_with("super::") {
            let (super_count, rest) = count_leading_supers(glob_source);
            let inline_parts: Vec<&str> = caller_mod_scope
                .split("::")
                .filter(|s| !s.is_empty())
                .collect();
            if super_count <= inline_parts.len() {
                let parent_scope = inline_parts[..inline_parts.len() - super_count].join("::");
                let target_scope = join_colons(&parent_scope, rest);
                return self.scope_has_external_named_import(
                    file_idx,
                    &target_scope,
                    sym,
                    depth + 1,
                    visited,
                );
            }
        }
        // Case 2: inline sibling/child module in the same file (`use prelude::*;` or `use self::prelude::*;`).
        let inline_rel = glob_source.strip_prefix("self::").unwrap_or(glob_source);
        if !inline_rel.is_empty()
            && !matches!(inline_rel, "crate" | "self" | "super")
            && !inline_rel.starts_with("crate::")
            && !inline_rel.starts_with("super::")
        {
            let inline_target = join_colons(caller_mod_scope, inline_rel);
            if self.files[file_idx]
                .imports
                .iter()
                .any(|i| i.module_scope == inline_target)
                && self.scope_has_external_named_import(
                    file_idx,
                    &inline_target,
                    sym,
                    depth + 1,
                    visited,
                )
            {
                return true;
            }
        }
        // Case 3: file-based or file+inline-scope target (`use crate::prelude::*;`, `use crate::app::prelude::*;`,
        // file-based `use super::*;`, or workspace crate prelude).
        for target in self.resolve_rust_simple_mod_targets(file_idx, glob_source, caller_mod_scope)
        {
            let segs: Vec<&str> = target
                .mod_path
                .split('/')
                .filter(|s| !s.is_empty())
                .collect();
            for split in (0..=segs.len()).rev() {
                let file_mod = segs[..split].join("/");
                let inline_scope = segs[split..].join("::");
                if let Some(fidxs) = self.by_module_path.get(&(LanguageFamily::Rust, file_mod)) {
                    for &target_fidx in fidxs {
                        if skip_other_crate_root(
                            &self.files[target_fidx].path,
                            self.rust_contexts[target_fidx].as_ref(),
                            target.exp_root.as_deref(),
                        ) {
                            continue;
                        }
                        if self.scope_has_external_named_import(
                            target_fidx,
                            &inline_scope,
                            sym,
                            depth + 1,
                            visited,
                        ) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    fn scope_has_direct_external_named_import(&self, fidx: usize, scope: &str, sym: &str) -> bool {
        // Local type/trait/function definitions in this scope take precedence over external imports
        // (e.g. `use std::env; fn env() {}`, or a local `struct`/`trait` paired with a derive macro).
        if self.files[fidx]
            .defined_types
            .get(scope)
            .is_some_and(|types| types.contains(sym))
        {
            return false;
        }
        if self.file_nodes[fidx].iter().any(|&node_idx| {
            let info = &self.indexed[node_idx];
            info.name == sym
                && info.kind != SymbolKind::Method
                && info.module_scope == scope
                && info.lexical_parent_range.is_none()
        }) {
            return false;
        }

        let mut saw_external = false;
        for imp in &self.files[fidx].imports {
            if imp.module_scope != scope || imp.kind == ImportKind::Glob || imp.local_name != sym {
                continue;
            }
            let check_path = imp
                .source_hint
                .rsplit_once("::")
                .map(|(p, _)| p)
                .unwrap_or(&imp.source_hint);
            if is_rust_stdlib_path(check_path) {
                saw_external = true;
                continue;
            }
            let in_project = is_rust_relative_or_crate_path(check_path)
                || self.rust_unprefixed_path_is_local(fidx, check_path, scope)
                || self.is_known_rust_crate_path(check_path);
            if in_project {
                // An explicit in-project named import exists in this scope (e.g. `pub use zeroable::Zeroable`
                // alongside `pub use probe_derive::Zeroable`), so do not suppress it as external.
                return false;
            }
            // Proc-macro / derive crates live strictly in the macro namespace and cannot shadow
            // types, traits, or functions re-exported via a sibling glob (`pub use zeroable::*; pub use bytemuck_derive::Zeroable;`).
            let first_crate = check_path
                .strip_prefix("::")
                .unwrap_or(check_path)
                .split("::")
                .next()
                .unwrap_or("");
            if !is_rust_proc_macro_crate(first_crate) {
                saw_external = true;
            }
        }
        saw_external
    }

    fn scope_has_external_named_import(
        &self,
        fidx: usize,
        scope: &str,
        sym: &str,
        depth: usize,
        visited: &mut HashSet<(usize, String, String)>,
    ) -> bool {
        let key = (fidx, scope.to_string(), sym.to_string());
        if let Some(&cached) = self.external_import_cache.borrow().get(&key) {
            if depth == 0 || !cached {
                return cached;
            }
        }
        if !visited.insert(key.clone()) {
            return false;
        }
        let result = self.scope_has_external_named_import_inner(fidx, scope, sym, depth, visited);
        if depth == 0 {
            self.external_import_cache.borrow_mut().insert(key, result);
        }
        result
    }

    fn scope_has_external_named_import_inner(
        &self,
        fidx: usize,
        scope: &str,
        sym: &str,
        depth: usize,
        visited: &mut HashSet<(usize, String, String)>,
    ) -> bool {
        if self.scope_has_direct_external_named_import(fidx, scope, sym) {
            return true;
        }
        if depth >= MAX_REEXPORT_DEPTH {
            return false;
        }
        // Follow named in-project re-exports (e.g. `a.rs` has `pub use crate::b::Command`, `b.rs` has `pub use clap::Command`).
        for imp in &self.files[fidx].imports {
            if imp.module_scope != scope || imp.kind == ImportKind::Glob || imp.local_name != sym {
                continue;
            }
            let orig = imp.imported_name.as_deref().unwrap_or(sym);
            if let Some((parent, _)) = imp.source_hint.rsplit_once("::") {
                if !is_rust_stdlib_path(parent)
                    && self.glob_target_has_external_import(
                        fidx,
                        parent,
                        scope,
                        orig,
                        depth + 1,
                        visited,
                    )
                {
                    return true;
                }
            }
        }
        // Recurse through nested glob imports (e.g. `use crate::prelude::*;` or nested `mod unix { use super::*; }`).
        for imp in &self.files[fidx].imports {
            if imp.module_scope != scope
                || imp.kind != ImportKind::Glob
                || is_rust_stdlib_path(&imp.source_hint)
            {
                continue;
            }
            if self.glob_target_has_external_import(
                fidx,
                &imp.source_hint,
                scope,
                sym,
                depth,
                visited,
            ) {
                return true;
            }
        }
        false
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

    /// Resolves a function or class constructor in `file_idx`, following explicit imports/re-exports
    /// recorded in that file (e.g. `pkg/__init__.py`) with alias mapping and a visited set.
    fn resolve_python_symbol_in_file(
        &self,
        file_idx: usize,
        name: &str,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> PyLookup {
        let key = (file_idx, String::new(), name.to_string());
        if !visited.insert(key) {
            return PyLookup::NotFound;
        }

        let mut results = Vec::new();
        for &idx in &self.file_nodes[file_idx] {
            let info = &self.indexed[idx];
            if info.name == name
                && info.kind != SymbolKind::Method
                && info.lexical_parent_range.is_none()
            {
                results.push(idx);
            }
        }
        if !results.is_empty() {
            return PyLookup::Found(results);
        }

        let ctors = self.same_file_constructor(file_idx, name);
        if !ctors.is_empty() {
            return PyLookup::Found(ctors);
        }

        if depth >= MAX_REEXPORT_DEPTH {
            return PyLookup::NotFound;
        }

        // Follow explicit imports inside `file_idx` (e.g. `from .impl import run_impl as run`).
        let mut saw_external = false;
        let file = &self.files[file_idx];
        for imp in &file.imports {
            if imp.kind == ImportKind::Symbol && imp.local_name == name {
                let orig = imp.imported_name.as_deref().unwrap_or(name);
                let targets =
                    self.files_matching_import(file_idx, file, imp, LanguageFamily::Python);
                if targets.is_empty() {
                    saw_external = true;
                    continue;
                }
                for target_fidx in targets {
                    match self.resolve_python_symbol_in_file(target_fidx, orig, depth + 1, visited)
                    {
                        PyLookup::Found(hits) => results.extend(hits),
                        PyLookup::ExternalReexport => saw_external = true,
                        PyLookup::NotFound => {}
                    }
                }
            } else if imp.kind == ImportKind::Glob {
                for target_fidx in
                    self.files_matching_import(file_idx, file, imp, LanguageFamily::Python)
                {
                    if let PyLookup::Found(hits) =
                        self.resolve_python_symbol_in_file(target_fidx, name, depth + 1, visited)
                    {
                        results.extend(hits);
                    }
                }
            }
        }
        if !results.is_empty() {
            PyLookup::Found(results)
        } else if saw_external {
            PyLookup::ExternalReexport
        } else {
            PyLookup::NotFound
        }
    }

    /// Resolves a class `(file_idx, class_name)` defined in or re-exported by `file_idx`.
    fn resolve_python_class_in_file(
        &self,
        file_idx: usize,
        class_name: &str,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> Vec<(usize, String)> {
        let key = (file_idx, "cls".to_string(), class_name.to_string());
        if !visited.insert(key) {
            return Vec::new();
        }

        if self.file_has_class(file_idx, class_name) {
            return vec![(file_idx, class_name.to_string())];
        }
        if depth >= MAX_REEXPORT_DEPTH {
            return Vec::new();
        }

        let mut results = Vec::new();
        let file = &self.files[file_idx];
        for imp in &file.imports {
            if imp.kind == ImportKind::Symbol && imp.local_name == class_name {
                let orig = imp.imported_name.as_deref().unwrap_or(class_name);
                for target_fidx in
                    self.files_matching_import(file_idx, file, imp, LanguageFamily::Python)
                {
                    results.extend(self.resolve_python_class_in_file(
                        target_fidx,
                        orig,
                        depth + 1,
                        visited,
                    ));
                }
            } else if imp.kind == ImportKind::Glob {
                for target_fidx in
                    self.files_matching_import(file_idx, file, imp, LanguageFamily::Python)
                {
                    results.extend(self.resolve_python_class_in_file(
                        target_fidx,
                        class_name,
                        depth + 1,
                        visited,
                    ));
                }
            }
        }
        results
    }

    fn collect_python_class_method(
        &self,
        file_idx: usize,
        class_name: &str,
        method_name: &str,
        matches: &mut BTreeSet<usize>,
    ) {
        let mut found = false;
        for &idx in &self.file_nodes[file_idx] {
            let info = &self.indexed[idx];
            if info.name == method_name
                && info.kind == SymbolKind::Method
                && info.container.as_deref() == Some(class_name)
            {
                matches.insert(idx);
                found = true;
            }
        }
        if !found && self.file_has_class(file_idx, class_name) {
            matches.extend(self.resolve_in_bases(
                file_idx,
                LanguageFamily::Python,
                class_name,
                method_name,
            ));
        }
    }

    fn same_file_jsts_constructor(&self, file_idx: usize, class_name: &str) -> Vec<usize> {
        let direct: Vec<usize> = self.file_nodes[file_idx]
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.name == "constructor"
                    && info.kind == SymbolKind::Method
                    && info.container.as_deref() == Some(class_name)
            })
            .collect();
        if !direct.is_empty() {
            return direct;
        }
        if self.file_has_class(file_idx, class_name) {
            return self.resolve_in_bases(
                file_idx,
                LanguageFamily::JsTs,
                class_name,
                "constructor",
            );
        }
        Vec::new()
    }

    fn same_file_jsts_component_class(&self, file_idx: usize, class_name: &str) -> Vec<usize> {
        let render: Vec<usize> = self.file_nodes[file_idx]
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.name == "render"
                    && info.kind == SymbolKind::Method
                    && info.container.as_deref() == Some(class_name)
            })
            .collect();
        if !render.is_empty() {
            return render;
        }
        if self.file_has_class(file_idx, class_name) {
            let inherited_render =
                self.resolve_in_bases(file_idx, LanguageFamily::JsTs, class_name, "render");
            if !inherited_render.is_empty() {
                return inherited_render;
            }
        }
        self.same_file_jsts_constructor(file_idx, class_name)
    }

    fn resolve_jsts_imports(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
    ) -> ImportLookup {
        let mut matched_external_import = false;
        let mut matched_project_import = false;
        let mut exact_matches: BTreeSet<usize> = BTreeSet::new();
        let is_upper_callee = call
            .callee_name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase());

        for imp in &file.imports {
            if imp.is_reexport {
                continue;
            }
            if call.qualifier.is_none() && !call.is_method_call {
                if imp.local_name != call.callee_name {
                    continue;
                }
                let target_files = self.files_matching_jsts_import(file_idx, file, imp);
                if target_files.is_empty() {
                    matched_external_import = true;
                    continue;
                }
                let target_name = if imp.kind == ImportKind::Module {
                    "default"
                } else {
                    imp.imported_name.as_deref().unwrap_or(&call.callee_name)
                };
                let allow_local = imp.source_hint.is_empty();
                let mut visited = HashSet::new();
                let mut saw_external_reexport = false;
                let mut matched_class_without_ctor = false;
                for target_fidx in target_files {
                    match self.resolve_jsts_symbol_in_file(
                        target_fidx,
                        target_name,
                        call.is_constructor_call,
                        is_upper_callee,
                        allow_local,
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
                            if call.is_constructor_call {
                                let mut cls_visited = HashSet::new();
                                if !self
                                    .resolve_jsts_class_in_file(
                                        target_fidx,
                                        target_name,
                                        allow_local,
                                        0,
                                        &mut cls_visited,
                                    )
                                    .is_empty()
                                {
                                    matched_class_without_ctor = true;
                                }
                            }
                        }
                    }
                }
                if (saw_external_reexport || matched_class_without_ctor) && exact_matches.is_empty()
                {
                    matched_external_import = true;
                    matched_project_import = false;
                }
            } else if let Some(qual) = call.qualifier.as_deref() {
                let root_qual = qual.split('.').next();
                if root_qual != Some(imp.local_name.as_str()) {
                    continue;
                }
                let target_files = self.files_matching_jsts_import(file_idx, file, imp);
                if target_files.is_empty() {
                    matched_external_import = true;
                    continue;
                }
                matched_project_import = true;

                let rest_segs: Vec<&str> = qual.split('.').skip(1).collect();
                let mut saw_external_reexport = false;

                if imp.kind == ImportKind::Module {
                    // `import * as ns from './mod'` or `const ns = require('./mod')`
                    if rest_segs.is_empty() {
                        // `ns.fn()` or `new ns.Worker()`
                        let mut visited = HashSet::new();
                        for &target_fidx in &target_files {
                            match self.resolve_jsts_symbol_in_file(
                                target_fidx,
                                &call.callee_name,
                                call.is_constructor_call,
                                is_upper_callee,
                                false,
                                0,
                                &mut visited,
                            ) {
                                PyLookup::Found(hits) => exact_matches.extend(hits),
                                PyLookup::ExternalReexport => saw_external_reexport = true,
                                PyLookup::NotFound => {}
                            }
                        }
                        // CommonJS default class static method or `export default { get() {} }`:
                        // `const Base = require('./base'); Base.make();`
                        if exact_matches.is_empty() && !call.is_constructor_call {
                            let mut cls_visited = HashSet::new();
                            for &target_fidx in &target_files {
                                for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                    target_fidx,
                                    "default",
                                    false,
                                    0,
                                    &mut cls_visited,
                                ) {
                                    self.collect_jsts_class_method(
                                        cls_fidx,
                                        &cls_name,
                                        &call.callee_name,
                                        &mut exact_matches,
                                    );
                                }
                            }
                        }
                    } else {
                        // `ns.Worker.create()`, `ns.api.users.list()`, `ns.sub.fn()`, `new ns.sub.Worker()`
                        let mut current_files = target_files.clone();
                        for (idx, seg) in rest_segs.iter().enumerate() {
                            let is_last = idx + 1 == rest_segs.len();
                            let mut next_ns_files = Vec::new();
                            let mut ns_visited = HashSet::new();
                            for &cfidx in &current_files {
                                let (found, ext) = self.resolve_jsts_namespace_in_file(
                                    cfidx,
                                    seg,
                                    false,
                                    0,
                                    &mut ns_visited,
                                );
                                if ext {
                                    saw_external_reexport = true;
                                }
                                next_ns_files.extend(found);
                            }
                            if !next_ns_files.is_empty() {
                                current_files = next_ns_files;
                                if is_last {
                                    let mut visited = HashSet::new();
                                    for &nfidx in &current_files {
                                        match self.resolve_jsts_symbol_in_file(
                                            nfidx,
                                            &call.callee_name,
                                            call.is_constructor_call,
                                            is_upper_callee,
                                            false,
                                            0,
                                            &mut visited,
                                        ) {
                                            PyLookup::Found(hits) => exact_matches.extend(hits),
                                            PyLookup::ExternalReexport => {
                                                saw_external_reexport = true;
                                            }
                                            PyLookup::NotFound => {}
                                        }
                                    }
                                }
                                continue;
                            }
                            if !call.is_constructor_call {
                                // Remaining segments may name a class or nested object container
                                // (`ns.Worker.create()`, `ns.api.users.list()`, or `default.users.list()`).
                                let rem_container = rest_segs[idx..].join(".");
                                let mut cls_visited = HashSet::new();
                                for &cfidx in &current_files {
                                    for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                        cfidx,
                                        &rem_container,
                                        false,
                                        0,
                                        &mut cls_visited,
                                    ) {
                                        self.collect_jsts_class_method(
                                            cls_fidx,
                                            &cls_name,
                                            &call.callee_name,
                                            &mut exact_matches,
                                        );
                                    }
                                    if exact_matches.is_empty() && idx == 0 {
                                        for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                            cfidx,
                                            "default",
                                            false,
                                            0,
                                            &mut cls_visited,
                                        ) {
                                            let nested = format!("{cls_name}.{rem_container}");
                                            self.collect_jsts_class_method(
                                                cls_fidx,
                                                &nested,
                                                &call.callee_name,
                                                &mut exact_matches,
                                            );
                                        }
                                    }
                                }
                            }
                            break;
                        }
                    }
                } else {
                    // `import { Worker } from './worker'`, `import api from './api'`,
                    // or `import { sub } from './barrel'` (where barrel has `export * as sub` / `export { sub }`)
                    let imported_sym = imp.imported_name.as_deref().unwrap_or(&imp.local_name);
                    let allow_local = imp.source_hint.is_empty();
                    let mut ns_files = Vec::new();
                    let mut ns_visited = HashSet::new();
                    for &target_fidx in &target_files {
                        let (found, ext) = self.resolve_jsts_namespace_in_file(
                            target_fidx,
                            imported_sym,
                            allow_local,
                            0,
                            &mut ns_visited,
                        );
                        if ext {
                            saw_external_reexport = true;
                        }
                        ns_files.extend(found);
                    }
                    if rest_segs.is_empty() {
                        if !ns_files.is_empty() {
                            let mut visited = HashSet::new();
                            for &nfidx in &ns_files {
                                match self.resolve_jsts_symbol_in_file(
                                    nfidx,
                                    &call.callee_name,
                                    call.is_constructor_call,
                                    is_upper_callee,
                                    false,
                                    0,
                                    &mut visited,
                                ) {
                                    PyLookup::Found(hits) => exact_matches.extend(hits),
                                    PyLookup::ExternalReexport => saw_external_reexport = true,
                                    PyLookup::NotFound => {}
                                }
                            }
                        } else if !call.is_constructor_call {
                            // Class static method or object property: `Worker.create()` / `api.fetch()`
                            let mut cls_visited = HashSet::new();
                            for &target_fidx in &target_files {
                                for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                    target_fidx,
                                    imported_sym,
                                    allow_local,
                                    0,
                                    &mut cls_visited,
                                ) {
                                    self.collect_jsts_class_method(
                                        cls_fidx,
                                        &cls_name,
                                        &call.callee_name,
                                        &mut exact_matches,
                                    );
                                }
                            }
                        }
                    } else if !ns_files.is_empty() {
                        let mut current_files = ns_files;
                        for (idx, seg) in rest_segs.iter().enumerate() {
                            let is_last = idx + 1 == rest_segs.len();
                            let mut next_ns = Vec::new();
                            let mut v = HashSet::new();
                            for &cfidx in &current_files {
                                let (found, ext) = self
                                    .resolve_jsts_namespace_in_file(cfidx, seg, false, 0, &mut v);
                                if ext {
                                    saw_external_reexport = true;
                                }
                                next_ns.extend(found);
                            }
                            if !next_ns.is_empty() {
                                current_files = next_ns;
                                if is_last {
                                    let mut visited = HashSet::new();
                                    for &nfidx in &current_files {
                                        match self.resolve_jsts_symbol_in_file(
                                            nfidx,
                                            &call.callee_name,
                                            call.is_constructor_call,
                                            is_upper_callee,
                                            false,
                                            0,
                                            &mut visited,
                                        ) {
                                            PyLookup::Found(hits) => exact_matches.extend(hits),
                                            PyLookup::ExternalReexport => {
                                                saw_external_reexport = true;
                                            }
                                            PyLookup::NotFound => {}
                                        }
                                    }
                                }
                                continue;
                            }
                            if !call.is_constructor_call {
                                let rem_container = rest_segs[idx..].join(".");
                                let mut cls_visited = HashSet::new();
                                for &cfidx in &current_files {
                                    for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                        cfidx,
                                        &rem_container,
                                        false,
                                        0,
                                        &mut cls_visited,
                                    ) {
                                        self.collect_jsts_class_method(
                                            cls_fidx,
                                            &cls_name,
                                            &call.callee_name,
                                            &mut exact_matches,
                                        );
                                    }
                                }
                            }
                            break;
                        }
                    } else if !call.is_constructor_call {
                        // Nested object container: `import { api } from './api'; api.users.list()`
                        // or `import api from './api'; api.users.list()`.
                        let rest_joined = rest_segs.join(".");
                        let mut cls_visited = HashSet::new();
                        for &target_fidx in &target_files {
                            for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                target_fidx,
                                imported_sym,
                                false,
                                0,
                                &mut cls_visited,
                            ) {
                                let nested_container = format!("{cls_name}.{rest_joined}");
                                self.collect_jsts_class_method(
                                    cls_fidx,
                                    &nested_container,
                                    &call.callee_name,
                                    &mut exact_matches,
                                );
                            }
                        }
                    }

                    // Propagate external re-exports on qualified calls (e.g. `export { z } from 'zod';`
                    // followed by `z.string()`), so they stay External instead of falling through to Step 7.
                    if exact_matches.is_empty() && !saw_external_reexport {
                        let mut ext_visited = HashSet::new();
                        for &target_fidx in &target_files {
                            if matches!(
                                self.resolve_jsts_symbol_in_file(
                                    target_fidx,
                                    imported_sym,
                                    false,
                                    false,
                                    false,
                                    0,
                                    &mut ext_visited,
                                ),
                                PyLookup::ExternalReexport
                            ) {
                                saw_external_reexport = true;
                                break;
                            }
                        }
                    }
                }

                if saw_external_reexport && exact_matches.is_empty() {
                    return ImportLookup::ExternalImport;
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

    #[allow(clippy::too_many_arguments)]
    fn resolve_jsts_symbol_in_file(
        &self,
        file_idx: usize,
        name: &str,
        is_constructor: bool,
        is_upper_callee: bool,
        allow_local_imports: bool,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> PyLookup {
        let key_kind = match (is_constructor, allow_local_imports) {
            (true, true) => "js-new-loc",
            (true, false) => "js-new",
            (false, true) => "js-sym-loc",
            (false, false) => "js-sym",
        };
        let key = (file_idx, key_kind.to_string(), name.to_string());
        if !visited.insert(key) {
            return PyLookup::NotFound;
        }

        if is_constructor {
            let ctors = self.same_file_jsts_constructor(file_idx, name);
            if !ctors.is_empty() {
                return PyLookup::Found(ctors);
            }
        }

        let mut results = Vec::new();
        let mut wrapper_results = Vec::new();
        for &idx in &self.file_nodes[file_idx] {
            let info = &self.indexed[idx];
            if info.name != name || info.kind == SymbolKind::Method {
                continue;
            }
            if info.is_export_only
                || (info.lexical_parent_range.is_none()
                    && (allow_local_imports || info.is_exported))
            {
                results.push(idx);
            } else if allow_local_imports && info.in_anon_wrapper {
                wrapper_results.push(idx);
            }
        }
        if !results.is_empty() {
            return PyLookup::Found(results);
        }
        if !wrapper_results.is_empty() {
            return PyLookup::Found(wrapper_results);
        }

        if !is_constructor && is_upper_callee {
            let comp = self.same_file_jsts_component_class(file_idx, name);
            if !comp.is_empty() {
                return PyLookup::Found(comp);
            }
        }

        if depth >= MAX_REEXPORT_DEPTH {
            return PyLookup::NotFound;
        }

        let mut saw_external = false;
        let file = &self.files[file_idx];
        for imp in &file.imports {
            if !imp.is_reexport && !allow_local_imports {
                continue;
            }
            if imp.kind == ImportKind::Symbol && imp.local_name == name {
                let orig = imp.imported_name.as_deref().unwrap_or(name);
                if imp.source_hint.is_empty() {
                    // Same-file alias (`export default Foo;`, `export { foo };`, `export { foo as bar };`).
                    match self.resolve_jsts_symbol_in_file(
                        file_idx,
                        orig,
                        is_constructor,
                        is_upper_callee,
                        true,
                        depth + 1,
                        visited,
                    ) {
                        PyLookup::Found(hits) => results.extend(hits),
                        PyLookup::ExternalReexport => saw_external = true,
                        PyLookup::NotFound => {}
                    }
                    continue;
                }
                let targets = self.files_matching_jsts_import(file_idx, file, imp);
                if targets.is_empty() {
                    saw_external = true;
                    continue;
                }
                for target_fidx in targets {
                    match self.resolve_jsts_symbol_in_file(
                        target_fidx,
                        orig,
                        is_constructor,
                        is_upper_callee,
                        false,
                        depth + 1,
                        visited,
                    ) {
                        PyLookup::Found(hits) => results.extend(hits),
                        PyLookup::ExternalReexport => saw_external = true,
                        PyLookup::NotFound => {}
                    }
                }
            } else if imp.kind == ImportKind::Module && imp.local_name == name {
                let targets = self.files_matching_jsts_import(file_idx, file, imp);
                if targets.is_empty() {
                    saw_external = true;
                    continue;
                }
                for target_fidx in targets {
                    match self.resolve_jsts_symbol_in_file(
                        target_fidx,
                        "default",
                        is_constructor,
                        is_upper_callee,
                        false,
                        depth + 1,
                        visited,
                    ) {
                        PyLookup::Found(hits) => results.extend(hits),
                        PyLookup::ExternalReexport => saw_external = true,
                        PyLookup::NotFound => {}
                    }
                }
            } else if imp.is_reexport && imp.kind == ImportKind::Glob && name != "default" {
                // `export * from './sub'` or `module.exports = require('./sub')`
                // (per ESM spec, `export *` does not re-export `default`).
                let targets = self.files_matching_jsts_import(file_idx, file, imp);
                if targets.is_empty() {
                    saw_external = true;
                    continue;
                }
                for target_fidx in targets {
                    match self.resolve_jsts_symbol_in_file(
                        target_fidx,
                        name,
                        is_constructor,
                        is_upper_callee,
                        false,
                        depth + 1,
                        visited,
                    ) {
                        PyLookup::Found(hits) => results.extend(hits),
                        PyLookup::ExternalReexport => saw_external = true,
                        PyLookup::NotFound => {}
                    }
                }
            }
        }
        if !results.is_empty() {
            PyLookup::Found(results)
        } else if saw_external {
            PyLookup::ExternalReexport
        } else {
            PyLookup::NotFound
        }
    }

    fn resolve_jsts_class_in_file(
        &self,
        file_idx: usize,
        class_name: &str,
        allow_local_imports: bool,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> Vec<(usize, String)> {
        let key_kind = if allow_local_imports {
            "js-cls-loc"
        } else {
            "js-cls"
        };
        let key = (file_idx, key_kind.to_string(), class_name.to_string());
        if !visited.insert(key) {
            return Vec::new();
        }
        if self.file_has_class(file_idx, class_name) {
            return vec![(file_idx, class_name.to_string())];
        }
        if depth >= MAX_REEXPORT_DEPTH {
            return Vec::new();
        }

        let mut results = Vec::new();
        let file = &self.files[file_idx];
        for imp in &file.imports {
            if !imp.is_reexport && !allow_local_imports {
                continue;
            }
            if imp.kind == ImportKind::Symbol && imp.local_name == class_name {
                let orig = imp.imported_name.as_deref().unwrap_or(class_name);
                if imp.source_hint.is_empty() {
                    results.extend(self.resolve_jsts_class_in_file(
                        file_idx,
                        orig,
                        true,
                        depth + 1,
                        visited,
                    ));
                    continue;
                }
                for target_fidx in self.files_matching_jsts_import(file_idx, file, imp) {
                    results.extend(self.resolve_jsts_class_in_file(
                        target_fidx,
                        orig,
                        false,
                        depth + 1,
                        visited,
                    ));
                }
            } else if imp.kind == ImportKind::Module && imp.local_name == class_name {
                for target_fidx in self.files_matching_jsts_import(file_idx, file, imp) {
                    results.extend(self.resolve_jsts_class_in_file(
                        target_fidx,
                        "default",
                        false,
                        depth + 1,
                        visited,
                    ));
                }
            } else if imp.is_reexport && imp.kind == ImportKind::Glob && class_name != "default" {
                for target_fidx in self.files_matching_jsts_import(file_idx, file, imp) {
                    results.extend(self.resolve_jsts_class_in_file(
                        target_fidx,
                        class_name,
                        false,
                        depth + 1,
                        visited,
                    ));
                }
            }
        }
        results
    }

    fn resolve_jsts_namespace_in_file(
        &self,
        file_idx: usize,
        ns_name: &str,
        allow_local_imports: bool,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> (Vec<usize>, bool) {
        let key_kind = if allow_local_imports {
            "js-ns-loc"
        } else {
            "js-ns"
        };
        let key = (file_idx, key_kind.to_string(), ns_name.to_string());
        if !visited.insert(key) || depth >= MAX_REEXPORT_DEPTH {
            return (Vec::new(), false);
        }
        let mut out = Vec::new();
        let mut saw_external = false;
        let file = &self.files[file_idx];
        for imp in &file.imports {
            if !imp.is_reexport && !allow_local_imports {
                continue;
            }
            if imp.kind == ImportKind::Module && imp.local_name == ns_name {
                let targets = self.files_matching_jsts_import(file_idx, file, imp);
                if targets.is_empty() {
                    saw_external = true;
                } else {
                    for target_fidx in targets {
                        if !out.contains(&target_fidx) {
                            out.push(target_fidx);
                        }
                    }
                }
            } else if imp.kind == ImportKind::Symbol && imp.local_name == ns_name {
                let orig = imp.imported_name.as_deref().unwrap_or(ns_name);
                if imp.source_hint.is_empty() {
                    let (found, ext) = self.resolve_jsts_namespace_in_file(
                        file_idx,
                        orig,
                        true,
                        depth + 1,
                        visited,
                    );
                    if ext {
                        saw_external = true;
                    }
                    for f in found {
                        if !out.contains(&f) {
                            out.push(f);
                        }
                    }
                } else {
                    let targets = self.files_matching_jsts_import(file_idx, file, imp);
                    if targets.is_empty() {
                        saw_external = true;
                    } else {
                        for target_fidx in targets {
                            let (found, ext) = self.resolve_jsts_namespace_in_file(
                                target_fidx,
                                orig,
                                false,
                                depth + 1,
                                visited,
                            );
                            if ext {
                                saw_external = true;
                            }
                            for f in found {
                                if !out.contains(&f) {
                                    out.push(f);
                                }
                            }
                        }
                    }
                }
            } else if imp.is_reexport && imp.kind == ImportKind::Glob && ns_name != "default" {
                for target_fidx in self.files_matching_jsts_import(file_idx, file, imp) {
                    let (found, ext) = self.resolve_jsts_namespace_in_file(
                        target_fidx,
                        ns_name,
                        false,
                        depth + 1,
                        visited,
                    );
                    if ext {
                        saw_external = true;
                    }
                    for f in found {
                        if !out.contains(&f) {
                            out.push(f);
                        }
                    }
                }
            }
        }
        let is_ext = saw_external && out.is_empty();
        (out, is_ext)
    }

    fn collect_jsts_class_method(
        &self,
        file_idx: usize,
        class_name: &str,
        method_name: &str,
        matches: &mut BTreeSet<usize>,
    ) {
        let mut found = false;
        for &idx in &self.file_nodes[file_idx] {
            let info = &self.indexed[idx];
            if info.name == method_name
                && info.kind == SymbolKind::Method
                && info.container.as_deref() == Some(class_name)
            {
                matches.insert(idx);
                found = true;
            }
        }
        if !found && self.file_has_class(file_idx, class_name) {
            matches.extend(self.resolve_in_bases(
                file_idx,
                LanguageFamily::JsTs,
                class_name,
                method_name,
            ));
        }
    }

    fn files_matching_jsts_import(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
    ) -> Vec<usize> {
        if imp.source_hint.is_empty() {
            return vec![importing_fidx];
        }
        for candidate in resolve_jsts_specifier(&file.path, &imp.source_hint) {
            if let Some(files) = self.by_module_path.get(&(LanguageFamily::JsTs, candidate)) {
                if !files.is_empty() {
                    return files.clone();
                }
            }
        }
        Vec::new()
    }

    // ---- Go resolution ----

    fn same_go_package_fn(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        callee_name: &str,
    ) -> Vec<usize> {
        let pkg_key = (
            parent_dir(&file.path).to_string(),
            file.package_name.clone().unwrap_or_default(),
        );
        let Some(pkg_files) = self.go_packages.get(&pkg_key) else {
            return Vec::new();
        };
        let mut hits = Vec::new();
        for &other_fidx in pkg_files {
            if other_fidx == file_idx {
                continue;
            }
            for &i in &self.file_nodes[other_fidx] {
                let info = &self.indexed[i];
                if info.name == callee_name
                    && info.kind != SymbolKind::Method
                    && info.lexical_parent_range.is_none()
                {
                    hits.push(i);
                }
            }
        }
        hits
    }

    fn go_files_for_import(&self, import_path: &str) -> Vec<usize> {
        if !self.go_modules.is_empty() {
            for (mod_path, mod_dir) in self.go_modules {
                if import_path == mod_path {
                    return self.go_dir_files.get(mod_dir).cloned().unwrap_or_default();
                }
                if let Some(sub) = import_path.strip_prefix(&format!("{mod_path}/")) {
                    let target_dir = join_slash(mod_dir, sub);
                    return self
                        .go_dir_files
                        .get(&target_dir)
                        .cloned()
                        .unwrap_or_default();
                }
            }
            return Vec::new();
        }

        if is_go_stdlib_import(import_path) {
            return Vec::new();
        }
        if let Some(files) = self.go_dir_files.get(import_path) {
            return files.clone();
        }
        // Without `go.mod`, match a multi-segment import path suffix against project package dirs.
        if import_path.contains('/') {
            let mut best: Option<(usize, &Vec<usize>)> = None;
            for (dir, files) in self.go_dir_files {
                if dir.is_empty() {
                    continue;
                }
                if import_path == dir || import_path.ends_with(&format!("/{dir}")) {
                    let score = dir.len();
                    if best.is_none_or(|(best_len, _)| score > best_len) {
                        best = Some((score, files));
                    }
                }
            }
            if let Some((_, files)) = best {
                return files.clone();
            }
        }
        Vec::new()
    }

    /// Returns `Some(target_files)` if `imp` binds the given package qualifier `alias`.
    /// For unaliased imports (`import "example.com/p/internal/go-auth"` where files declare
    /// `package auth`), matches against the imported package's declared `package_name`.
    fn go_import_matches_alias(&self, imp: &RawImport, alias: &str) -> Option<Vec<usize>> {
        if imp.is_aliased {
            if imp.local_name == alias {
                return Some(self.go_files_for_import(&imp.source_hint));
            }
            return None;
        }
        let target_files = self.go_files_for_import(&imp.source_hint);
        if target_files.is_empty() {
            return (imp.local_name == alias).then_some(Vec::new());
        }
        let any_pkg_declared = target_files
            .iter()
            .any(|&fidx| self.files[fidx].package_name.is_some());
        if any_pkg_declared {
            let matching: Vec<usize> = target_files
                .into_iter()
                .filter(|&fidx| self.files[fidx].package_name.as_deref() == Some(alias))
                .collect();
            if !matching.is_empty() {
                return Some(matching);
            }
            None
        } else if imp.local_name == alias {
            Some(target_files)
        } else {
            None
        }
    }

    fn resolve_go_imports(
        &self,
        _file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
    ) -> ImportLookup {
        let mut matched_external_import = false;
        let mut matched_project_import = false;
        let mut exact_matches: BTreeSet<usize> = BTreeSet::new();

        for imp in &file.imports {
            if call.qualifier.is_none() && !call.is_method_call {
                if imp.kind != ImportKind::Glob {
                    continue;
                }
                let target_files = self.go_files_for_import(&imp.source_hint);
                if target_files.is_empty() {
                    continue;
                }
                for target_fidx in target_files {
                    for &i in &self.file_nodes[target_fidx] {
                        let info = &self.indexed[i];
                        if info.name == call.callee_name
                            && info.is_exported
                            && info.kind != SymbolKind::Method
                            && info.lexical_parent_range.is_none()
                        {
                            matched_project_import = true;
                            exact_matches.insert(i);
                        }
                    }
                }
            } else if let Some(qual) = call.qualifier.as_deref() {
                if imp.kind != ImportKind::Module {
                    continue;
                }
                let Some(root_qual) = qual.split('.').next() else {
                    continue;
                };
                let Some(target_files) = self.go_import_matches_alias(imp, root_qual) else {
                    continue;
                };
                if target_files.is_empty() {
                    matched_external_import = true;
                    continue;
                }
                matched_project_import = true;
                if qual == root_qual {
                    for target_fidx in target_files {
                        for &i in &self.file_nodes[target_fidx] {
                            let info = &self.indexed[i];
                            if info.name == call.callee_name
                                && info.is_exported
                                && info.kind != SymbolKind::Method
                                && info.lexical_parent_range.is_none()
                            {
                                exact_matches.insert(i);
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

    // ---- Lua resolution ----

    fn files_matching_lua_import(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        spec: &str,
    ) -> Vec<usize> {
        let mut mod_path = spec.trim().replace('.', "/");
        if let Some(stripped) = mod_path.strip_suffix("/init") {
            mod_path = stripped.to_string();
        }
        if mod_path.is_empty() {
            return Vec::new();
        }

        let mut dir_parts: Vec<&str> = file.path.split('/').filter(|s| !s.is_empty()).collect();
        dir_parts.pop();

        let mut candidates = Vec::new();
        // Pass 1: `<ancestor>/lua/<mod_path>` nearest-first (Neovim plugin layout).
        let mut parts = dir_parts.clone();
        loop {
            let dir_str = parts.join("/");
            let via_lua = join_slash(&join_slash(&dir_str, "lua"), &mod_path);
            if !candidates.contains(&via_lua) {
                candidates.push(via_lua);
            }
            if parts.is_empty() {
                break;
            }
            parts.pop();
        }
        // Pass 2: `<ancestor>/<mod_path>` nearest-first (standard Lua project layout).
        let mut parts = dir_parts;
        loop {
            let dir_str = parts.join("/");
            let direct = join_slash(&dir_str, &mod_path);
            if !candidates.contains(&direct) {
                candidates.push(direct);
            }
            if parts.is_empty() {
                break;
            }
            parts.pop();
        }

        for cand in candidates {
            if let Some(files) = self.by_module_path.get(&(LanguageFamily::Lua, cand)) {
                let filtered: Vec<usize> = files
                    .iter()
                    .copied()
                    .filter(|&f| f != importing_fidx)
                    .collect();
                if !filtered.is_empty() {
                    return filtered;
                }
            }
        }
        Vec::new()
    }

    fn resolve_lua_module_member(
        &self,
        target_fidx: usize,
        member_name: &str,
        sub_path: Option<&str>,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> Vec<usize> {
        let key_name = match sub_path {
            Some(sub) => format!("{sub}.{member_name}"),
            None => member_name.to_string(),
        };
        if !visited.insert((target_fidx, "lua".to_string(), key_name))
            || depth >= MAX_REEXPORT_DEPTH
        {
            return Vec::new();
        }

        let target_file = &self.files[target_fidx];
        let mut returned_tables: Vec<String> = Vec::new();
        let mut forward_files: Vec<usize> = Vec::new();
        for imp in &target_file.imports {
            if imp.is_reexport && imp.local_name == "default" {
                if imp.source_hint.is_empty() {
                    if let Some(ref tbl) = imp.imported_name {
                        returned_tables.push(tbl.clone());
                    }
                } else {
                    forward_files.extend(self.files_matching_lua_import(
                        target_fidx,
                        target_file,
                        &imp.source_hint,
                    ));
                }
            }
        }
        if target_file
            .defined_types
            .get("")
            .is_some_and(|s| s.contains("default"))
        {
            returned_tables.push("default".to_string());
        }

        let mut hits = Vec::new();
        for tbl in &returned_tables {
            let expected_container = match sub_path {
                Some(sub) => format!("{tbl}.{sub}"),
                None => tbl.clone(),
            };
            for &i in &self.file_nodes[target_fidx] {
                let info = &self.indexed[i];
                if info.name == member_name
                    && info.kind == SymbolKind::Method
                    && info.container.as_deref() == Some(expected_container.as_str())
                {
                    hits.push(i);
                }
            }
            // Also check functions exported by reference (`return { a = a }`, `M.lf = lf`,
            // `M.fn = require("x").go`, `M.alias = M.f`, `M.f = impl.f`, `M.n = { r = require("x") }`).
            if hits.is_empty() {
                let alias_key = format!("{expected_container}.{member_name}");
                for imp in &target_file.imports {
                    if !imp.is_reexport {
                        continue;
                    }
                    if imp.local_name == alias_key && imp.kind == ImportKind::Symbol {
                        if let Some(ref target_ident) = imp.imported_name {
                            if !imp.source_hint.is_empty() {
                                // `M.fn = require("x").go`
                                for req_fidx in self.files_matching_lua_import(
                                    target_fidx,
                                    target_file,
                                    &imp.source_hint,
                                ) {
                                    hits.extend(self.resolve_lua_module_member(
                                        req_fidx,
                                        target_ident,
                                        None,
                                        depth + 1,
                                        visited,
                                    ));
                                }
                                continue;
                            }
                            if let Some((rhs_prefix, rhs_leaf)) = target_ident.rsplit_once('.') {
                                // 1. Same-file table method alias (`M.alias = M.f`).
                                for &i in &self.file_nodes[target_fidx] {
                                    let info = &self.indexed[i];
                                    if info.name == rhs_leaf
                                        && info.kind == SymbolKind::Method
                                        && info.container.as_deref() == Some(rhs_prefix)
                                    {
                                        hits.push(i);
                                    }
                                }
                                // 2. Imported module member (`local impl = require("impl"); M.f = impl.f`).
                                if hits.is_empty() {
                                    let (rhs_root, rhs_sub) = match rhs_prefix.split_once('.') {
                                        Some((r, s)) => (r, Some(s)),
                                        None => (rhs_prefix, None),
                                    };
                                    for local_imp in &target_file.imports {
                                        if local_imp.is_reexport
                                            || local_imp.kind != ImportKind::Module
                                            || local_imp.local_name != rhs_root
                                        {
                                            continue;
                                        }
                                        for req_fidx in self.files_matching_lua_import(
                                            target_fidx,
                                            target_file,
                                            &local_imp.source_hint,
                                        ) {
                                            hits.extend(self.resolve_lua_module_member(
                                                req_fidx,
                                                rhs_leaf,
                                                rhs_sub,
                                                depth + 1,
                                                visited,
                                            ));
                                        }
                                    }
                                }
                                continue;
                            }
                            // 1. Local or global function in `target_fidx`.
                            for &i in &self.file_nodes[target_fidx] {
                                let info = &self.indexed[i];
                                if info.name == *target_ident
                                    && info.kind != SymbolKind::Method
                                    && info.lexical_parent_range.is_none()
                                {
                                    hits.push(i);
                                }
                            }
                            // 2. Imported function re-exported by reference (`local fn = require("o").fn; M.fn = fn`).
                            if hits.is_empty() {
                                for local_imp in &target_file.imports {
                                    if local_imp.is_reexport
                                        || local_imp.local_name != *target_ident
                                    {
                                        continue;
                                    }
                                    let req_member = if local_imp.kind == ImportKind::Module {
                                        "default"
                                    } else {
                                        local_imp
                                            .imported_name
                                            .as_deref()
                                            .unwrap_or(target_ident.as_str())
                                    };
                                    for req_fidx in self.files_matching_lua_import(
                                        target_fidx,
                                        target_file,
                                        &local_imp.source_hint,
                                    ) {
                                        hits.extend(self.resolve_lua_module_member(
                                            req_fidx,
                                            req_member,
                                            None,
                                            depth + 1,
                                            visited,
                                        ));
                                    }
                                }
                            }
                        }
                    } else if let Some(sub) = sub_path {
                        // `M.sub = require("sub")` or `M.n = { r = require("x") }` followed by `m.n.r.fn()`.
                        let sub_segs: Vec<&str> = sub.split('.').collect();
                        for split_idx in 1..=sub_segs.len() {
                            let sub_head = sub_segs[..split_idx].join(".");
                            let sub_tail = if split_idx < sub_segs.len() {
                                Some(sub_segs[split_idx..].join("."))
                            } else {
                                None
                            };
                            let sub_key = format!("{tbl}.{sub_head}");
                            if imp.local_name == sub_key && imp.kind == ImportKind::Module {
                                for req_fidx in self.files_matching_lua_import(
                                    target_fidx,
                                    target_file,
                                    &imp.source_hint,
                                ) {
                                    hits.extend(self.resolve_lua_module_member(
                                        req_fidx,
                                        member_name,
                                        sub_tail.as_deref(),
                                        depth + 1,
                                        visited,
                                    ));
                                }
                            } else if imp.local_name == sub_key
                                && imp.kind == ImportKind::Symbol
                                && imp.source_hint.is_empty()
                            {
                                if let Some(ref target_ident) = imp.imported_name {
                                    for local_imp in &target_file.imports {
                                        if !local_imp.is_reexport
                                            && local_imp.kind == ImportKind::Module
                                            && local_imp.local_name == *target_ident
                                        {
                                            for req_fidx in self.files_matching_lua_import(
                                                target_fidx,
                                                target_file,
                                                &local_imp.source_hint,
                                            ) {
                                                hits.extend(self.resolve_lua_module_member(
                                                    req_fidx,
                                                    member_name,
                                                    sub_tail.as_deref(),
                                                    depth + 1,
                                                    visited,
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if !hits.is_empty() {
            return hits;
        }

        // If the module returns a function directly (`local fn = require("a"); fn()`).
        if sub_path.is_none() && member_name == "default" {
            for tbl in &returned_tables {
                for &i in &self.file_nodes[target_fidx] {
                    let info = &self.indexed[i];
                    if info.name == *tbl
                        && info.kind != SymbolKind::Method
                        && info.lexical_parent_range.is_none()
                    {
                        hits.push(i);
                    }
                }
            }
            if !hits.is_empty() {
                return hits;
            }
        }

        // Follow `return require("other")` forwarding.
        for fwd_fidx in forward_files {
            hits.extend(self.resolve_lua_module_member(
                fwd_fidx,
                member_name,
                sub_path,
                depth + 1,
                visited,
            ));
        }
        if !hits.is_empty() {
            return hits;
        }

        // Fallback: exported top-level global functions in the required file.
        if sub_path.is_none() {
            for &i in &self.file_nodes[target_fidx] {
                let info = &self.indexed[i];
                if info.name == member_name
                    && info.is_exported
                    && info.kind != SymbolKind::Method
                    && info.lexical_parent_range.is_none()
                {
                    hits.push(i);
                }
            }
        }
        hits
    }

    fn resolve_lua_imports(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
    ) -> ImportLookup {
        let mut matched_external_import = false;
        let mut matched_project_import = false;
        let mut exact_matches: BTreeSet<usize> = BTreeSet::new();

        for imp in &file.imports {
            if imp.is_reexport {
                continue;
            }
            if call.qualifier.is_none() && !call.is_method_call {
                if imp.local_name != call.callee_name {
                    continue;
                }
                let target_files = self.files_matching_lua_import(file_idx, file, &imp.source_hint);
                if target_files.is_empty() {
                    matched_external_import = true;
                    continue;
                }
                matched_project_import = true;
                let member = if imp.kind == ImportKind::Module {
                    "default"
                } else {
                    imp.imported_name.as_deref().unwrap_or(&call.callee_name)
                };
                let mut visited = HashSet::new();
                for target_fidx in target_files {
                    exact_matches.extend(self.resolve_lua_module_member(
                        target_fidx,
                        member,
                        None,
                        0,
                        &mut visited,
                    ));
                }
            } else if let Some(qual) = call.qualifier.as_deref() {
                let root_qual = qual.split('.').next();
                if root_qual != Some(imp.local_name.as_str()) {
                    continue;
                }
                let target_files = self.files_matching_lua_import(file_idx, file, &imp.source_hint);
                if target_files.is_empty() {
                    matched_external_import = true;
                    continue;
                }
                matched_project_import = true;
                let rest: Vec<&str> = qual.split('.').skip(1).collect();
                let sub_path = if rest.is_empty() {
                    None
                } else {
                    Some(rest.join("."))
                };
                let mut visited = HashSet::new();
                for target_fidx in target_files {
                    exact_matches.extend(self.resolve_lua_module_member(
                        target_fidx,
                        &call.callee_name,
                        sub_path.as_deref(),
                        0,
                        &mut visited,
                    ));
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

    // ---- C / C++ resolution ----

    fn same_file_ccpp_constructor(&self, file_idx: usize, class_name: &str) -> Vec<usize> {
        self.file_nodes[file_idx]
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.name == class_name
                    && info.kind == SymbolKind::Method
                    && info.container.as_deref() == Some(class_name)
            })
            .collect()
    }

    fn resolve_ccpp_member_call(
        &self,
        file_idx: usize,
        callee_name: &str,
        container: &str,
    ) -> Vec<usize> {
        let mut hits = Vec::new();
        for &i in &self.file_nodes[file_idx] {
            let info = &self.indexed[i];
            if info.name == callee_name
                && info.kind == SymbolKind::Method
                && info.container.as_deref() == Some(container)
            {
                hits.push(i);
            }
        }
        if !hits.is_empty() {
            return hits;
        }
        for other_fidx in self.ccpp_included_files(file_idx) {
            if other_fidx == file_idx {
                continue;
            }
            for &i in &self.file_nodes[other_fidx] {
                let info = &self.indexed[i];
                if info.name == callee_name
                    && info.kind == SymbolKind::Method
                    && info.container.as_deref() == Some(container)
                {
                    hits.push(i);
                }
            }
        }
        hits
    }

    /// Returns all project C/C++ header and paired implementation files reachable from `file_idx`
    /// via `#include "..."` (up to depth 4) plus same-stem header/source pairs (`foo.cpp` <-> `foo.hpp`).
    fn ccpp_included_files(&self, start_fidx: usize) -> Vec<usize> {
        if let Some(cached) = self.ccpp_includes_cache.borrow().get(&start_fidx) {
            return cached.clone();
        }
        let mut reachable: Vec<usize> = Vec::new();
        let mut seen: HashSet<usize> = HashSet::new();
        let mut queue: Vec<(usize, usize)> = vec![(start_fidx, 0)];
        seen.insert(start_fidx);

        // Always include paired header/source with the exact same stem (`foo.c` <-> `foo.h`),
        // or split `include/foo.h` <-> `src/foo.c` when `start_fidx` itself is a header/source.
        let start_stem = strip_extension(&self.files[start_fidx].path).to_string();
        let mut added_start_pair = false;
        if let Some(paired) = self.ccpp_by_stem.get(&start_stem) {
            for &pf in paired {
                if pf != start_fidx {
                    added_start_pair = true;
                    if seen.insert(pf) {
                        reachable.push(pf);
                        queue.push((pf, 1));
                    }
                }
            }
        }
        if !added_start_pair {
            if let Some(base_stem) = Path::new(&self.files[start_fidx].path)
                .file_stem()
                .and_then(|s| s.to_str())
            {
                if let Some(cands) = self.ccpp_by_basename_stem.get(base_stem) {
                    if cands.len() <= 4 {
                        for &pf in cands {
                            if seen.insert(pf) {
                                reachable.push(pf);
                                queue.push((pf, 1));
                            }
                        }
                    }
                }
            }
        }

        let mut head = 0usize;
        while head < queue.len() {
            let (curr_fidx, depth) = queue[head];
            head += 1;
            if depth >= MAX_REEXPORT_DEPTH {
                continue;
            }
            let curr_file = &self.files[curr_fidx];
            for imp in &curr_file.imports {
                if imp.kind != ImportKind::Glob || imp.relative_dots == 0 {
                    continue;
                }
                for header_fidx in self.resolve_ccpp_header(&curr_file.path, &imp.source_hint) {
                    if seen.insert(header_fidx) {
                        reachable.push(header_fidx);
                        queue.push((header_fidx, depth + 1));
                    }
                    // Include matching implementation files (`.c`/`.cc`/`.cpp`) for this header.
                    let header_stem = strip_extension(&self.files[header_fidx].path).to_string();
                    let mut added_impl = false;
                    if let Some(same_dir_impls) = self.ccpp_by_stem.get(&header_stem) {
                        for &impl_fidx in same_dir_impls {
                            if impl_fidx != header_fidx {
                                added_impl = true;
                                if seen.insert(impl_fidx) {
                                    reachable.push(impl_fidx);
                                }
                            }
                        }
                    }
                    // Handle split `include/util.h` + `src/util.c` layouts by basename stem.
                    if !added_impl {
                        if let Some(base_stem) = Path::new(&self.files[header_fidx].path)
                            .file_stem()
                            .and_then(|s| s.to_str())
                        {
                            if let Some(cands) = self.ccpp_by_basename_stem.get(base_stem) {
                                if cands.len() <= 4 {
                                    for &impl_fidx in cands {
                                        if seen.insert(impl_fidx) {
                                            reachable.push(impl_fidx);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        self.ccpp_includes_cache
            .borrow_mut()
            .insert(start_fidx, reachable.clone());
        reachable
    }

    fn resolve_ccpp_header(&self, including_file: &str, header: &str) -> Vec<usize> {
        let clean_hdr = header.replace('\\', "/");
        let mut segs: Vec<&str> = including_file
            .split('/')
            .filter(|s| !s.is_empty())
            .collect();
        segs.pop(); // drop filename

        // 1. Relative to the including file's directory.
        let mut rel_segs = segs.clone();
        let mut valid_rel = true;
        for part in clean_hdr.split('/') {
            match part {
                "" | "." => {}
                ".." => {
                    if rel_segs.is_empty() {
                        valid_rel = false;
                        break;
                    }
                    rel_segs.pop();
                }
                other => rel_segs.push(other),
            }
        }
        if valid_rel {
            let rel_path = rel_segs.join("/");
            if let Some(&fidx) = self.by_file_path.get(&rel_path) {
                return vec![fidx];
            }
        }

        // 2. Project root, `include/<header>`, `src/<header>`, or ancestor `include/<header>`.
        let trimmed = clean_hdr.trim_start_matches("./");
        for cand in [
            trimmed.to_string(),
            format!("include/{trimmed}"),
            format!("src/{trimmed}"),
        ] {
            if let Some(&fidx) = self.by_file_path.get(&cand) {
                return vec![fidx];
            }
        }

        // 3. O(1)-indexed filename suffix match for nested subprojects (e.g. `foo/include/bar/baz.h`).
        let suffix = format!("/{trimmed}");
        let mut matches = Vec::new();
        if let Some(fname) = Path::new(trimmed).file_name().and_then(|s| s.to_str()) {
            if let Some(cands) = self.ccpp_by_filename.get(fname) {
                for &fidx in cands {
                    if self.files[fidx].path.ends_with(&suffix) {
                        matches.push(fidx);
                    }
                }
            }
        }
        matches
    }

    fn resolve_ccpp_unqualified_in_scopes(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
        caller_mod_scope: &str,
    ) -> ImportLookup {
        let reachable = self.ccpp_included_files(file_idx);

        // 1. Check explicit `using ns::sym;` in `file`.
        let mut exact_matches: BTreeSet<usize> = BTreeSet::new();
        let mut using_namespaces: Vec<&str> = Vec::new();
        let mut matched_external = false;
        for imp in &file.imports {
            if imp.relative_dots > 0 {
                continue;
            }
            if imp.kind == ImportKind::Glob {
                using_namespaces.push(imp.source_hint.as_str());
            } else if imp.kind == ImportKind::Symbol && imp.local_name == call.callee_name {
                if imp.source_hint == "std" || imp.source_hint.starts_with("std::") {
                    matched_external = true;
                    continue;
                }
                let expected_qual = format!("{}::{}", imp.source_hint, call.callee_name);
                let expected_ctor = format!("{expected_qual}::{}", call.callee_name);
                for &fidx in std::iter::once(&file_idx).chain(reachable.iter()) {
                    for &i in &self.file_nodes[fidx] {
                        let info = &self.indexed[i];
                        if (info.is_exported || fidx == file_idx)
                            && (info.qualified_name == expected_qual
                                || info.qualified_name == expected_ctor)
                        {
                            exact_matches.insert(i);
                        }
                    }
                }
            }
        }
        if !exact_matches.is_empty() {
            return ImportLookup::Matched(tag_matches(
                exact_matches.into_iter().collect(),
                Confidence::Exact,
            ));
        }

        // 2. Walk enclosing namespaces innermost -> global; at EACH scope check same-file first
        // and then included headers BEFORE moving outward to the parent/global scope.
        let scopes = ccpp_enclosing_scopes(caller_mod_scope);
        for scope in &scopes {
            let same = self.same_file_in_exact_scope(file_idx, call, scope);
            if !same.is_empty() {
                return ImportLookup::Matched(tag_matches(same, Confidence::Exact));
            }
            let mut hdr_hits: BTreeSet<usize> = BTreeSet::new();
            for &fidx in &reachable {
                for &i in &self.file_nodes[fidx] {
                    let info = &self.indexed[i];
                    if info.name == call.callee_name
                        && info.is_exported
                        && info.kind != SymbolKind::Method
                        && info.lexical_parent_range.is_none()
                        && info.module_scope == *scope
                    {
                        hdr_hits.insert(i);
                    }
                }
            }
            if !hdr_hits.is_empty() {
                return ImportLookup::Matched(tag_matches(
                    hdr_hits.into_iter().collect(),
                    Confidence::Exact,
                ));
            }
        }

        // 3. `using namespace ...;` across same file and included headers.
        if !using_namespaces.is_empty() {
            for &fidx in std::iter::once(&file_idx).chain(reachable.iter()) {
                for &i in &self.file_nodes[fidx] {
                    let info = &self.indexed[i];
                    if info.name == call.callee_name
                        && (info.is_exported || fidx == file_idx)
                        && info.kind != SymbolKind::Method
                        && info.lexical_parent_range.is_none()
                        && using_namespaces.contains(&info.module_scope.as_str())
                    {
                        exact_matches.insert(i);
                    }
                }
            }
            if !exact_matches.is_empty() {
                return ImportLookup::Matched(tag_matches(
                    exact_matches.into_iter().collect(),
                    Confidence::Exact,
                ));
            }
        }

        if matched_external {
            ImportLookup::ExternalImport
        } else {
            ImportLookup::NotImported
        }
    }

    fn resolve_ccpp_imports(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
        caller_mod_scope: &str,
    ) -> ImportLookup {
        let reachable = self.ccpp_included_files(file_idx);
        let mut using_namespaces: Vec<&str> = Vec::new();
        let mut matched_external_import = false;
        let mut exact_matches: BTreeSet<usize> = BTreeSet::new();

        for imp in &file.imports {
            if imp.relative_dots > 0 {
                continue;
            }
            if imp.kind == ImportKind::Glob {
                using_namespaces.push(imp.source_hint.as_str());
            } else if imp.kind == ImportKind::Symbol
                && call.qualifier.is_none()
                && !call.is_method_call
                && imp.local_name == call.callee_name
            {
                if imp.source_hint == "std" || imp.source_hint.starts_with("std::") {
                    matched_external_import = true;
                    continue;
                }
                let expected_qual = format!("{}::{}", imp.source_hint, call.callee_name);
                let expected_ctor = format!("{expected_qual}::{}", call.callee_name);
                for &fidx in std::iter::once(&file_idx).chain(reachable.iter()) {
                    for &i in &self.file_nodes[fidx] {
                        let info = &self.indexed[i];
                        if (info.is_exported || fidx == file_idx)
                            && (info.qualified_name == expected_qual
                                || info.qualified_name == expected_ctor)
                        {
                            exact_matches.insert(i);
                        }
                    }
                }
            }
        }

        if call.is_constructor_call {
            for &fidx in std::iter::once(&file_idx).chain(reachable.iter()) {
                for &i in &self.file_nodes[fidx] {
                    let info = &self.indexed[i];
                    if info.name == call.callee_name
                        && info.kind == SymbolKind::Method
                        && info.container.as_deref() == Some(call.callee_name.as_str())
                    {
                        if let Some(raw_qual) = call.qualifier.as_deref() {
                            let qual = raw_qual.strip_prefix("::").unwrap_or(raw_qual);
                            if info.module_scope == qual
                                || info.qualified_name.starts_with(&format!("{qual}::"))
                            {
                                exact_matches.insert(i);
                            }
                        } else {
                            exact_matches.insert(i);
                        }
                    }
                }
            }
        } else if call.qualifier.is_none() && !call.is_method_call {
            // Walk outward through enclosing namespaces (`mN::detail` -> `mN` -> `""`), then `using namespace`.
            let scopes = ccpp_enclosing_scopes(caller_mod_scope);
            for scope in &scopes {
                for &fidx in &reachable {
                    for &i in &self.file_nodes[fidx] {
                        let info = &self.indexed[i];
                        if info.name == call.callee_name
                            && info.is_exported
                            && info.kind != SymbolKind::Method
                            && info.lexical_parent_range.is_none()
                            && info.module_scope == *scope
                        {
                            exact_matches.insert(i);
                        }
                    }
                }
                if !exact_matches.is_empty() {
                    break;
                }
            }
            if exact_matches.is_empty() && !using_namespaces.is_empty() {
                for &fidx in &reachable {
                    for &i in &self.file_nodes[fidx] {
                        let info = &self.indexed[i];
                        if info.name == call.callee_name
                            && info.is_exported
                            && info.kind != SymbolKind::Method
                            && info.lexical_parent_range.is_none()
                            && using_namespaces.contains(&info.module_scope.as_str())
                        {
                            exact_matches.insert(i);
                        }
                    }
                }
            }
            // Value-style C++ construction without `new` (`Foo(1)`).
            if exact_matches.is_empty() {
                for &fidx in &reachable {
                    for &i in &self.file_nodes[fidx] {
                        let info = &self.indexed[i];
                        if info.name == call.callee_name
                            && info.kind == SymbolKind::Method
                            && info.container.as_deref() == Some(call.callee_name.as_str())
                        {
                            let ns_matches = scopes.iter().any(|s| s == &info.module_scope)
                                || using_namespaces.contains(&info.module_scope.as_str());
                            if ns_matches {
                                exact_matches.insert(i);
                            }
                        }
                    }
                }
            }
        } else if let Some(raw_qual) = call.qualifier.as_deref() {
            if !call.is_method_call {
                let is_abs_global = raw_qual.starts_with("::");
                let qual = raw_qual.strip_prefix("::").unwrap_or(raw_qual);
                // Relative qualifiers (`b::g()` inside `namespace a::c`) walk enclosing scopes
                // (`a::c::b::g`, `a::b::g`, `b::g`) from innermost to outermost; global-rooted
                // `::b::g()` searches only `b::g`.
                let qual_candidates: Vec<String> = if is_abs_global {
                    vec![format!("{qual}::{}", call.callee_name)]
                } else {
                    ccpp_enclosing_scopes(caller_mod_scope)
                        .into_iter()
                        .map(|scope| {
                            if scope.is_empty() {
                                format!("{qual}::{}", call.callee_name)
                            } else {
                                format!("{scope}::{qual}::{}", call.callee_name)
                            }
                        })
                        .collect()
                };
                let qual_leaf = qual.rsplit("::").next().unwrap_or(qual);
                for expected_q in &qual_candidates {
                    for &fidx in std::iter::once(&file_idx).chain(reachable.iter()) {
                        for &i in &self.file_nodes[fidx] {
                            let info = &self.indexed[i];
                            if info.name == call.callee_name
                                && (info.is_exported || fidx == file_idx)
                                && info.qualified_name == *expected_q
                            {
                                exact_matches.insert(i);
                            }
                        }
                    }
                    if !exact_matches.is_empty() {
                        break;
                    }
                }
                if exact_matches.is_empty() {
                    for &fidx in std::iter::once(&file_idx).chain(reachable.iter()) {
                        for &i in &self.file_nodes[fidx] {
                            let info = &self.indexed[i];
                            if info.name != call.callee_name
                                || (!info.is_exported && fidx != file_idx)
                            {
                                continue;
                            }
                            if (info.kind == SymbolKind::Method
                                && info.container.as_deref() == Some(qual_leaf))
                                || (info.kind != SymbolKind::Method && info.module_scope == qual)
                                || (info.kind == SymbolKind::Method
                                    && info.container.as_deref() == Some(call.callee_name.as_str())
                                    && (info.module_scope == qual
                                        || info.qualified_name.starts_with(&format!("{qual}::"))))
                            {
                                exact_matches.insert(i);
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
        } else if matched_external_import {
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

fn find_rust_type_home_scope(
    file: &ExtractedFile,
    caller_mod_scope: &str,
    container: &str,
) -> Option<String> {
    let mut parts: Vec<&str> = caller_mod_scope
        .split("::")
        .filter(|s| !s.is_empty())
        .collect();
    loop {
        let scope = parts.join("::");
        if file
            .defined_types
            .get(&scope)
            .is_some_and(|types| types.contains(container))
        {
            return Some(scope);
        }
        if parts.is_empty() {
            return None;
        }
        parts.pop();
    }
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

fn skip_other_crate_root(
    candidate_path: &str,
    candidate_ctx: Option<&RustCrateContext>,
    explicit_root_file: Option<&str>,
) -> bool {
    let Some(exp) = explicit_root_file else {
        return false;
    };
    if candidate_path == exp {
        return false;
    }
    if !candidate_ctx.is_some_and(|c| c.is_crate_root_file) {
        return false;
    }
    // Only skip a rival crate root that shares the same normalized module path (e.g. `src/main.rs` vs `src/lib.rs`),
    // NEVER skip sibling child modules like `tests/helper.rs` when requested by name from `tests/it.rs`.
    normalize_module_path(candidate_path, LanguageFamily::Rust)
        == normalize_module_path(exp, LanguageFamily::Rust)
}

fn seg_count(path: &str) -> usize {
    path.split('/').filter(|s| !s.is_empty()).count()
}

fn rust_mod_exists_in(
    by_module_path: &HashMap<(LanguageFamily, String), Vec<usize>>,
    by_file_path: &HashMap<String, usize>,
    module_path: &str,
) -> bool {
    by_module_path.contains_key(&(LanguageFamily::Rust, module_path.to_string()))
        || by_file_path.contains_key(&format!("{module_path}.rs"))
        || by_file_path.contains_key(&format!("{module_path}/mod.rs"))
}

fn is_rust_stdlib_path(path: &str) -> bool {
    matches!(path, "std" | "core" | "alloc")
        || path.starts_with("std::")
        || path.starts_with("core::")
        || path.starts_with("alloc::")
}

fn is_rust_proc_macro_crate(crate_name: &str) -> bool {
    crate_name.ends_with("_derive")
        || crate_name.ends_with("_macro")
        || crate_name.ends_with("_macros")
        || crate_name.ends_with("_proc_macro")
        || crate_name.ends_with("_attributes")
}

fn resolve_relative_rust_path_attr(base_dir: &str, attr_path: &str) -> String {
    let mut segs: Vec<String> = base_dir
        .split('/')
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect();
    for part in attr_path.replace('\\', "/").split('/') {
        match part {
            "" | "." => {}
            ".." => {
                segs.pop();
            }
            other => segs.push(other.to_string()),
        }
    }
    let joined = segs.join("/");
    normalize_module_path(&joined, LanguageFamily::Rust)
}

fn is_rust_relative_or_crate_path(path: &str) -> bool {
    matches!(path, "self" | "super" | "crate")
        || path.starts_with("self::")
        || path.starts_with("super::")
        || path.starts_with("crate::")
}

fn count_leading_supers(qual: &str) -> (usize, &str) {
    let mut count = 0usize;
    let mut rest = qual;
    while rest == "super" || rest.starts_with("super::") {
        count += 1;
        rest = rest
            .strip_prefix("super")
            .unwrap_or("")
            .trim_start_matches("::");
    }
    (count, rest)
}

fn split_mod_and_type(path: &str) -> (&str, &str) {
    match path.rsplit_once("::") {
        Some((m, t)) => (m, t),
        None => ("", path),
    }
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

fn resolve_jsts_specifier(importing_file: &str, specifier: &str) -> Vec<String> {
    let trimmed = specifier.trim();
    if trimmed.is_empty() {
        return Vec::new();
    }
    let normalized_spec = strip_jsts_specifier_ext(trimmed);

    if normalized_spec == "."
        || normalized_spec == ".."
        || normalized_spec.starts_with("./")
        || normalized_spec.starts_with("../")
    {
        let mut segs: Vec<&str> = importing_file
            .split('/')
            .filter(|s| !s.is_empty())
            .collect();
        segs.pop(); // drop importing filename
        for part in normalized_spec.split('/') {
            match part {
                "" | "." => {}
                ".." => {
                    if segs.is_empty() {
                        return Vec::new();
                    }
                    segs.pop();
                }
                other => segs.push(other),
            }
        }
        if segs.last().copied() == Some("index") {
            segs.pop();
        }
        return vec![segs.join("/")];
    }

    // Common project path aliases (`@/utils`, `~/lib/foo`) — NOT npm scoped packages (`@scope/pkg`).
    // Walk ancestors of `importing_file` nearest-first so monorepo apps (`apps/web/src/utils.ts`)
    // resolve before root `src/utils.ts`.
    if let Some(rest) = normalized_spec
        .strip_prefix("@/")
        .or_else(|| normalized_spec.strip_prefix("~/"))
    {
        let mut segs: Vec<&str> = rest.split('/').filter(|s| !s.is_empty()).collect();
        if segs.last().copied() == Some("index") {
            segs.pop();
        }
        let cleaned = segs.join("/");
        let mut dir_parts: Vec<&str> = importing_file
            .split('/')
            .filter(|s| !s.is_empty())
            .collect();
        dir_parts.pop(); // drop importing filename

        let mut out = Vec::new();
        // Pass 1: `<ancestor>/src/<cleaned>` nearest-first.
        let mut parts = dir_parts.clone();
        loop {
            let dir_str = parts.join("/");
            let via_src = join_slash(&join_slash(&dir_str, "src"), &cleaned);
            if !out.contains(&via_src) {
                out.push(via_src);
            }
            if parts.is_empty() {
                break;
            }
            parts.pop();
        }
        // Pass 2: `<ancestor>/<cleaned>` nearest-first.
        let mut parts = dir_parts;
        loop {
            let dir_str = parts.join("/");
            let direct = join_slash(&dir_str, &cleaned);
            if !out.contains(&direct) {
                out.push(direct);
            }
            if parts.is_empty() {
                break;
            }
            parts.pop();
        }
        return out;
    }

    // Bare package specifiers (`react`, `node:fs`, `lodash/fp`, `@scope/pkg`) are external.
    Vec::new()
}

fn is_jsts_builtin_global(qual: &str) -> bool {
    let root = qual.split('.').next().unwrap_or(qual);
    matches!(
        root,
        "console"
            | "JSON"
            | "Object"
            | "Array"
            | "String"
            | "Number"
            | "Boolean"
            | "Math"
            | "Date"
            | "RegExp"
            | "Promise"
            | "Reflect"
            | "Proxy"
            | "Symbol"
            | "BigInt"
            | "Intl"
            | "Atomics"
            | "Map"
            | "Set"
            | "WeakMap"
            | "WeakSet"
            | "Error"
            | "TypeError"
            | "RangeError"
            | "SyntaxError"
            | "ReferenceError"
            | "ArrayBuffer"
            | "SharedArrayBuffer"
            | "DataView"
            | "Uint8Array"
            | "Int8Array"
            | "Uint16Array"
            | "Int16Array"
            | "Uint32Array"
            | "Int32Array"
            | "Float32Array"
            | "Float64Array"
            | "BigInt64Array"
            | "BigUint64Array"
            | "URL"
            | "URLSearchParams"
            | "TextEncoder"
            | "TextDecoder"
            | "AbortController"
            | "AbortSignal"
            | "Headers"
            | "Request"
            | "Response"
            | "FormData"
            | "Blob"
            | "File"
            | "ReadableStream"
            | "WritableStream"
            | "TransformStream"
            | "WebSocket"
            | "Event"
            | "CustomEvent"
            | "EventTarget"
            | "process"
            | "Buffer"
            | "global"
            | "globalThis"
            | "window"
            | "document"
            | "navigator"
            | "location"
            | "history"
            | "localStorage"
            | "sessionStorage"
            | "performance"
            | "crypto"
            | "screen"
            | "self"
    )
}

fn is_jsts_builtin_fn(name: &str) -> bool {
    matches!(
        name,
        "setTimeout"
            | "clearTimeout"
            | "setInterval"
            | "clearInterval"
            | "setImmediate"
            | "clearImmediate"
            | "queueMicrotask"
            | "requestAnimationFrame"
            | "cancelAnimationFrame"
            | "parseInt"
            | "parseFloat"
            | "isNaN"
            | "isFinite"
            | "encodeURI"
            | "decodeURI"
            | "encodeURIComponent"
            | "decodeURIComponent"
            | "atob"
            | "btoa"
            | "structuredClone"
            | "fetch"
            | "require"
            | "eval"
            | "alert"
            | "confirm"
            | "prompt"
            | "Number"
            | "String"
            | "Boolean"
            | "Symbol"
            | "BigInt"
            | "Object"
            | "Array"
            | "Error"
            | "TypeError"
            | "RangeError"
            | "SyntaxError"
            | "ReferenceError"
            | "Date"
            | "RegExp"
            | "Map"
            | "Set"
            | "WeakMap"
            | "WeakSet"
            | "Promise"
            | "URL"
            | "URLSearchParams"
            | "AbortController"
            | "TextEncoder"
            | "TextDecoder"
            | "Headers"
            | "Request"
            | "Response"
            | "FormData"
            | "Blob"
            | "Uint8Array"
    )
}

fn parent_dir(path: &str) -> &str {
    match path.rsplit_once('/') {
        Some((dir, _)) => dir,
        None => "",
    }
}

/// Returns C++ enclosing namespace scopes from innermost to outermost, ending with `""` (global).
fn ccpp_enclosing_scopes(scope: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut curr = scope;
    while !curr.is_empty() {
        out.push(curr.to_string());
        curr = match curr.rsplit_once("::") {
            Some((parent, _)) => parent,
            None => "",
        };
    }
    out.push(String::new());
    out
}

/// Checks whether `class_name` is declared as a class/struct/union in `expected_class_scope`
/// inside `file_idx`, its paired same-stem header, or its transitively `#include "..."`d headers
/// (so an unrelated `namespace Foo` elsewhere never reclassifies `Foo::method` into a free
/// function, and an unrelated `gui::util` class never blocks `app::util::run`).
#[allow(clippy::too_many_arguments)]
fn ccpp_file_or_headers_declare_class(
    file_idx: usize,
    expected_class_scope: &str,
    class_name: &str,
    files: &[ExtractedFile],
    by_file_path: &HashMap<String, usize>,
    ccpp_by_stem: &HashMap<String, Vec<usize>>,
    ccpp_by_basename_stem: &HashMap<String, Vec<usize>>,
    ccpp_by_filename: &HashMap<String, Vec<usize>>,
) -> bool {
    let declares_class = |fidx: usize| -> bool {
        files[fidx]
            .defined_types
            .get(expected_class_scope)
            .is_some_and(|types| types.contains(class_name))
    };
    if declares_class(file_idx) {
        return true;
    }

    let mut seen: HashSet<usize> = HashSet::new();
    let mut queue: Vec<(usize, usize)> = vec![(file_idx, 0)];
    seen.insert(file_idx);

    let file = &files[file_idx];
    let stem = strip_extension(&file.path);
    let mut added_pair = false;
    if let Some(paired) = ccpp_by_stem.get(stem) {
        for &pf in paired {
            if pf != file_idx {
                added_pair = true;
                if declares_class(pf) {
                    return true;
                }
                if seen.insert(pf) {
                    queue.push((pf, 1));
                }
            }
        }
    }
    if !added_pair {
        if let Some(base_stem) = Path::new(&file.path).file_stem().and_then(|s| s.to_str()) {
            if let Some(cands) = ccpp_by_basename_stem.get(base_stem) {
                if cands.len() <= 4 {
                    for &pf in cands {
                        if pf != file_idx {
                            if declares_class(pf) {
                                return true;
                            }
                            if seen.insert(pf) {
                                queue.push((pf, 1));
                            }
                        }
                    }
                }
            }
        }
    }

    let mut head = 0usize;
    while head < queue.len() {
        let (curr_fidx, depth) = queue[head];
        head += 1;
        if depth >= MAX_REEXPORT_DEPTH {
            continue;
        }
        let curr = &files[curr_fidx];
        let dir_segs: Vec<&str> = curr.path.split('/').filter(|s| !s.is_empty()).collect();
        let base_dir = if dir_segs.len() > 1 {
            &dir_segs[..dir_segs.len() - 1]
        } else {
            &[][..]
        };
        for imp in &curr.imports {
            if imp.kind != ImportKind::Glob || imp.relative_dots == 0 {
                continue;
            }
            let clean_hdr = imp.source_hint.replace('\\', "/");
            let mut rel: Vec<&str> = base_dir.to_vec();
            let mut valid_rel = true;
            for part in clean_hdr.split('/') {
                match part {
                    "" | "." => {}
                    ".." => {
                        if rel.is_empty() {
                            valid_rel = false;
                            break;
                        }
                        rel.pop();
                    }
                    other => rel.push(other),
                }
            }
            let mut matched = Vec::new();
            if valid_rel {
                if let Some(&hfidx) = by_file_path.get(&rel.join("/")) {
                    matched.push(hfidx);
                }
            }
            if matched.is_empty() {
                let trimmed = clean_hdr.trim_start_matches("./");
                for cand in [
                    trimmed.to_string(),
                    format!("include/{trimmed}"),
                    format!("src/{trimmed}"),
                ] {
                    if let Some(&hfidx) = by_file_path.get(&cand) {
                        matched.push(hfidx);
                    }
                }
                if matched.is_empty() {
                    let suffix = format!("/{trimmed}");
                    if let Some(fname) = Path::new(trimmed).file_name().and_then(|s| s.to_str()) {
                        if let Some(cands) = ccpp_by_filename.get(fname) {
                            for &hfidx in cands {
                                if files[hfidx].path.ends_with(&suffix) {
                                    matched.push(hfidx);
                                }
                            }
                        }
                    }
                }
            }
            for hfidx in matched {
                if declares_class(hfidx) {
                    return true;
                }
                if seen.insert(hfidx) {
                    queue.push((hfidx, depth + 1));
                }
            }
        }
    }
    false
}

fn is_go_stdlib_import(path: &str) -> bool {
    let first = path.split('/').next().unwrap_or(path);
    // In Go, standard library top-level packages have no dot in the first path element.
    matches!(
        first,
        "archive"
            | "bufio"
            | "bytes"
            | "cmp"
            | "compress"
            | "container"
            | "context"
            | "crypto"
            | "database"
            | "debug"
            | "embed"
            | "encoding"
            | "errors"
            | "expvar"
            | "flag"
            | "fmt"
            | "go"
            | "hash"
            | "html"
            | "image"
            | "index"
            | "io"
            | "iter"
            | "log"
            | "maps"
            | "math"
            | "mime"
            | "net"
            | "os"
            | "path"
            | "plugin"
            | "reflect"
            | "regexp"
            | "runtime"
            | "slices"
            | "sort"
            | "strconv"
            | "strings"
            | "structs"
            | "sync"
            | "syscall"
            | "testing"
            | "text"
            | "time"
            | "unicode"
            | "unique"
            | "unsafe"
            | "weak"
            | "C"
    )
}

fn is_go_builtin_fn(name: &str) -> bool {
    matches!(
        name,
        "append"
            | "cap"
            | "clear"
            | "close"
            | "complex"
            | "copy"
            | "delete"
            | "imag"
            | "len"
            | "make"
            | "max"
            | "min"
            | "new"
            | "panic"
            | "print"
            | "println"
            | "real"
            | "recover"
    )
}

fn is_lua_builtin_global(qual: &str) -> bool {
    let root = qual.split('.').next().unwrap_or(qual);
    matches!(
        root,
        "string"
            | "table"
            | "math"
            | "io"
            | "os"
            | "debug"
            | "coroutine"
            | "package"
            | "utf8"
            | "bit"
            | "bit32"
            | "jit"
            | "ffi"
            | "vim"
            | "_G"
    )
}

fn is_lua_builtin_fn(name: &str) -> bool {
    matches!(
        name,
        "assert"
            | "collectgarbage"
            | "dofile"
            | "error"
            | "getfenv"
            | "getmetatable"
            | "ipairs"
            | "load"
            | "loadfile"
            | "loadstring"
            | "next"
            | "pairs"
            | "pcall"
            | "print"
            | "rawequal"
            | "rawget"
            | "rawlen"
            | "rawset"
            | "require"
            | "select"
            | "setfenv"
            | "setmetatable"
            | "tonumber"
            | "tostring"
            | "type"
            | "unpack"
            | "xpcall"
    )
}

fn is_c_stdlib_fn(name: &str) -> bool {
    matches!(
        name,
        "printf"
            | "fprintf"
            | "sprintf"
            | "snprintf"
            | "vprintf"
            | "vfprintf"
            | "vsprintf"
            | "vsnprintf"
            | "scanf"
            | "sscanf"
            | "fscanf"
            | "puts"
            | "fputs"
            | "putchar"
            | "getchar"
            | "fgets"
            | "fopen"
            | "fclose"
            | "fread"
            | "fwrite"
            | "fseek"
            | "ftell"
            | "fflush"
            | "perror"
            | "malloc"
            | "calloc"
            | "realloc"
            | "free"
            | "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "memchr"
            | "strlen"
            | "strnlen"
            | "strcmp"
            | "strncmp"
            | "strcpy"
            | "strncpy"
            | "strcat"
            | "strncat"
            | "strchr"
            | "strrchr"
            | "strstr"
            | "strdup"
            | "strtok"
            | "atoi"
            | "atol"
            | "atof"
            | "strtol"
            | "strtoul"
            | "strtod"
            | "qsort"
            | "bsearch"
            | "exit"
            | "abort"
            | "atexit"
            | "getenv"
            | "system"
            | "assert"
            | "sizeof"
            | "offsetof"
    )
}

fn strip_jsts_specifier_ext(spec: &str) -> &str {
    for ext in [".tsx", ".ts", ".mts", ".cts", ".jsx", ".js", ".mjs", ".cjs"] {
        if let Some(stripped) = spec.strip_suffix(ext) {
            return stripped;
        }
    }
    spec
}

fn resolve_relative_python_module(
    importing_file: &str,
    dots: usize,
    subpath: &str,
) -> Option<String> {
    let mut dir_parts: Vec<&str> = importing_file
        .split('/')
        .filter(|s| !s.is_empty())
        .collect();
    dir_parts.pop();
    let ups = dots.saturating_sub(1);
    if ups > dir_parts.len() {
        return None;
    }
    dir_parts.truncate(dir_parts.len() - ups);

    for seg in subpath.split('.').filter(|s| !s.is_empty()) {
        dir_parts.push(seg);
    }
    Some(dir_parts.join("/"))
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

fn find_enclosing_def(
    file_node_indices: &[usize],
    indexed: &[IndexedNode],
    byte: usize,
) -> Option<usize> {
    file_node_indices
        .iter()
        .copied()
        .filter(|&i| indexed[i].start_byte <= byte && byte < indexed[i].end_byte)
        .min_by_key(|&i| indexed[i].end_byte - indexed[i].start_byte)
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
