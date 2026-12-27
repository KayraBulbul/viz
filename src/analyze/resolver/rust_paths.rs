//! Rust crate roots and `#[path]` module declarations, indexed once before call resolution.

use super::*;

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
pub(super) fn infer_rust_explicit_roots(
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
/// `resolve_rust_absolute_path_from` and `resolve_rust_simple_mod_targets` are O(1).
pub(super) fn build_rust_path_attrs(
    files: &[ExtractedFile],
    paths: &PathIndexes,
) -> (HashMap<VisitKey, RustPathAttrEntry>, HashSet<String>) {
    let exists = |module_path: &str| {
        rust_mod_exists_in(&paths.by_module_path, &paths.by_file_path, module_path)
    };
    let mut map = HashMap::default();
    let mut names = HashSet::default();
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
