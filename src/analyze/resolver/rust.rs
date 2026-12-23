use super::*;

impl<'a> ResolverCtx<'a> {
    pub(super) fn is_known_rust_crate_path(&self, qual: &str) -> bool {
        let stripped = qual.strip_prefix("::").unwrap_or(qual);
        let first = stripped.split("::").next().unwrap_or(stripped);
        self.rust_crates.contains_key(first)
    }

    pub(super) fn resolve_rust_unprefixed_path(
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

    pub(super) fn rust_path_attr_entry(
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

    pub(super) fn candidate_rust_fidxs_for_mod(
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

    pub(super) fn rust_unprefixed_path_is_local(
        &self,
        file_idx: usize,
        path: &str,
        caller_mod_scope: &str,
    ) -> bool {
        let mut seen = HashSet::new();
        self.rust_unprefixed_path_is_local_inner(file_idx, path, caller_mod_scope, &mut seen)
    }

    pub(super) fn rust_unprefixed_path_is_local_inner(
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
    pub(super) fn resolve_rust_module_path(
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
    pub(super) fn resolve_rust_absolute_path_from(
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
    pub(super) fn resolve_rust_reexported_module(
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

    pub(super) fn resolve_rust_reexported_module_uncached(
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

    pub(super) fn crate_dir_for_rust_mod(&self, mod_path: &str) -> Option<String> {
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
    pub(super) fn expand_rust_path_attr_targets(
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
    pub(super) fn resolve_rust_simple_mod_targets(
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

    pub(super) fn find_fn_or_binding_in_rust_mod(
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

    pub(super) fn find_fn_or_binding_in_single_rust_file(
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
    pub(super) fn find_type_method_or_binding_in_rust_mod(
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

    pub(super) fn find_type_method_or_binding_in_single_rust_file(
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

    pub(super) fn find_in_same_file_rust_scope(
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

    pub(super) fn rust_module_exists(&self, module_path: &str) -> bool {
        self.by_module_path
            .contains_key(&(LanguageFamily::Rust, module_path.to_string()))
            || self.by_file_path.contains_key(&format!("{module_path}.rs"))
            || self
                .by_file_path
                .contains_key(&format!("{module_path}/mod.rs"))
    }

    /// Resolves Rust `use` statements strictly inside `caller_mod_scope` (in Rust, child `mod` blocks
    /// do not inherit parent `use` bindings). Checks named imports first, then glob imports for both
    /// unqualified calls (`go()`) and qualified calls (`Client::new()`, `api::Client::new()`).
    pub(super) fn resolve_rust_imports_in_scope(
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

    pub(super) fn glob_target_has_external_import(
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

    pub(super) fn scope_has_direct_external_named_import(
        &self,
        fidx: usize,
        scope: &str,
        sym: &str,
    ) -> bool {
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

    pub(super) fn scope_has_external_named_import(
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

    pub(super) fn scope_has_external_named_import_inner(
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
}

pub(super) fn find_rust_type_home_scope(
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

pub(super) fn skip_other_crate_root(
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

pub(super) fn rust_mod_exists_in(
    by_module_path: &HashMap<(LanguageFamily, String), Vec<usize>>,
    by_file_path: &HashMap<String, usize>,
    module_path: &str,
) -> bool {
    by_module_path.contains_key(&(LanguageFamily::Rust, module_path.to_string()))
        || by_file_path.contains_key(&format!("{module_path}.rs"))
        || by_file_path.contains_key(&format!("{module_path}/mod.rs"))
}

pub(super) fn is_rust_stdlib_path(path: &str) -> bool {
    matches!(path, "std" | "core" | "alloc")
        || path.starts_with("std::")
        || path.starts_with("core::")
        || path.starts_with("alloc::")
}

pub(super) fn is_rust_proc_macro_crate(crate_name: &str) -> bool {
    crate_name.ends_with("_derive")
        || crate_name.ends_with("_macro")
        || crate_name.ends_with("_macros")
        || crate_name.ends_with("_proc_macro")
        || crate_name.ends_with("_attributes")
}

pub(super) fn resolve_relative_rust_path_attr(base_dir: &str, attr_path: &str) -> String {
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

pub(super) fn is_rust_relative_or_crate_path(path: &str) -> bool {
    matches!(path, "self" | "super" | "crate")
        || path.starts_with("self::")
        || path.starts_with("super::")
        || path.starts_with("crate::")
}

pub(super) fn count_leading_supers(qual: &str) -> (usize, &str) {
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

pub(super) fn split_mod_and_type(path: &str) -> (&str, &str) {
    match path.rsplit_once("::") {
        Some((m, t)) => (m, t),
        None => ("", path),
    }
}
