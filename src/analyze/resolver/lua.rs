use super::*;

impl<'a> ResolverCtx<'a> {
    // ---- Lua resolution ----

    pub(super) fn files_matching_lua_import(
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

    pub(super) fn resolve_lua_module_member(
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

    pub(super) fn resolve_lua_imports(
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
}

pub(super) fn is_lua_builtin_global(qual: &str) -> bool {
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

pub(super) fn is_lua_builtin_fn(name: &str) -> bool {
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
