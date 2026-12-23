use super::*;

/// Lua and Neovim standard library tables, sorted.
#[rustfmt::skip]
const LUA_GLOBALS: &[&str] = &[
    "_G", "bit", "bit32", "coroutine", "debug", "ffi", "io", "jit", "math", "os", "package",
    "string", "table", "utf8", "vim",
];

/// Lua base library functions, sorted.
#[rustfmt::skip]
const LUA_BUILTINS: &[&str] = &[
    "assert", "collectgarbage", "dofile", "error", "getfenv", "getmetatable", "ipairs", "load",
    "loadfile", "loadstring", "next", "pairs", "pcall", "print", "rawequal", "rawget", "rawlen",
    "rawset", "require", "select", "setfenv", "setmetatable", "tonumber", "tostring", "type",
    "unpack", "xpcall",
];

impl<'a> ResolverCtx<'a> {
    /// Files that a `require(spec)` in `importing_fidx` can load: the first module path that
    /// matches, trying `<ancestor>/lua/<spec>` (Neovim plugin layout) nearest-first and then
    /// `<ancestor>/<spec>` (standard Lua project layout).
    fn files_matching_lua_import(&self, importing_fidx: usize, spec: &str) -> Vec<usize> {
        let mod_path = spec.trim().replace('.', "/");
        let mod_path = mod_path.strip_suffix("/init").unwrap_or(&mod_path);
        if mod_path.is_empty() {
            return Vec::new();
        }

        let dir = parent_dir(&self.files[importing_fidx].path);
        let ancestors =
            std::iter::successors(Some(dir), |d| (!d.is_empty()).then(|| parent_dir(d)));
        let roots = ancestors
            .clone()
            .map(|d| join_slash(d, "lua"))
            .chain(ancestors.map(str::to_string));
        for root in roots {
            let files = self.module_files(LanguageFamily::Lua, &join_slash(&root, mod_path));
            let found: Vec<usize> = files
                .iter()
                .copied()
                .filter(|&f| f != importing_fidx)
                .collect();
            if !found.is_empty() {
                return found;
            }
        }
        Vec::new()
    }

    /// Methods called `name` in file `fidx` whose container is exactly `container`.
    fn lua_methods(&self, fidx: usize, container: &str, name: &str) -> Vec<usize> {
        let defs = self.named_in(fidx, name).iter().copied();
        let is_method = |&i: &usize| {
            let info = &self.indexed[i];
            info.kind == SymbolKind::Method && info.container.as_deref() == Some(container)
        };
        defs.filter(is_method).collect()
    }

    /// Resolves each request in the files that `require(spec)` loads from `from_fidx`.
    fn lua_resolve_requests(
        &self,
        from_fidx: usize,
        requests: Vec<Request>,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> Vec<usize> {
        let mut hits = Vec::new();
        for (spec, member, sub) in requests {
            for fidx in self.files_matching_lua_import(from_fidx, spec) {
                hits.extend(self.resolve_lua_module_member(fidx, member, sub, depth + 1, visited));
            }
        }
        hits
    }

    /// Resolves `member` (under the table path `sub_path`) of the module in `target_fidx`.
    fn resolve_lua_module_member(
        &self,
        target_fidx: usize,
        member: &str,
        sub_path: Option<&str>,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> Vec<usize> {
        let key_name = match sub_path {
            Some(sub) => format!("{sub}.{member}"),
            None => member.to_string(),
        };
        if !visited.insert((target_fidx, "lua".to_string(), key_name))
            || depth >= MAX_REEXPORT_DEPTH
        {
            return Vec::new();
        }

        // What the file returns: tables (`return M`) and other modules (`return require("x")`).
        let target_file = &self.files[target_fidx];
        let mut returned_tables: Vec<&str> = Vec::new();
        let mut forwarded: Vec<Request> = Vec::new();
        let returns = target_file
            .imports
            .iter()
            .filter(|imp| imp.is_reexport && imp.local_name == "default");
        for imp in returns {
            if !imp.source_hint.is_empty() {
                forwarded.push((&imp.source_hint, member, sub_path));
            } else if let Some(tbl) = &imp.imported_name {
                returned_tables.push(tbl);
            }
        }
        if target_file
            .defined_types
            .get("")
            .is_some_and(|s| s.contains("default"))
        {
            returned_tables.push("default");
        }

        let mut hits = Vec::new();
        for tbl in &returned_tables {
            let container = match sub_path {
                Some(sub) => format!("{tbl}.{sub}"),
                None => tbl.to_string(),
            };
            hits.extend(self.lua_methods(target_fidx, &container, member));
            if !hits.is_empty() {
                continue;
            }
            // Also check functions exported by reference (`return { a = a }`, `M.lf = lf`,
            // `M.fn = require("x").go`, `M.alias = M.f`, `M.f = impl.f`, `M.n = { r = require("x") }`).
            let alias_key = format!("{container}.{member}");
            for imp in target_file.imports.iter().filter(|imp| imp.is_reexport) {
                let requests = if imp.local_name == alias_key && imp.kind == ImportKind::Symbol {
                    self.lua_alias_requests(target_fidx, imp, &mut hits)
                } else {
                    sub_path
                        .map(|sub| sub_requests(target_file, imp, tbl, member, sub))
                        .unwrap_or_default()
                };
                hits.extend(self.lua_resolve_requests(target_fidx, requests, depth, visited));
            }
        }
        if !hits.is_empty() {
            return hits;
        }

        // The module returns a function directly (`local fn = require("a"); fn()`).
        if sub_path.is_none() && member == "default" {
            for tbl in &returned_tables {
                hits.extend(self.package_level_named(target_fidx, tbl));
            }
            if !hits.is_empty() {
                return hits;
            }
        }

        // Follow `return require("other")` forwarding.
        hits.extend(self.lua_resolve_requests(target_fidx, forwarded, depth, visited));
        if !hits.is_empty() {
            return hits;
        }

        // Fallback: exported top-level global functions in the required file.
        if sub_path.is_none() {
            let exported = self.package_level_named(target_fidx, member);
            hits.extend(exported.filter(|&i| self.indexed[i].is_exported));
        }
        hits
    }

    /// For the re-export `imp` of the form `<table>.<member> = <ident>`, adds the functions that
    /// `ident` names in this file to `hits` and returns the requires that lead to the rest.
    fn lua_alias_requests<'s>(
        &self,
        fidx: usize,
        imp: &'s RawImport,
        hits: &mut Vec<usize>,
    ) -> Vec<Request<'s>>
    where
        'a: 's,
    {
        let Some(ident) = imp.imported_name.as_deref() else {
            return Vec::new();
        };
        if !imp.source_hint.is_empty() {
            // `M.fn = require("x").go`
            return vec![(&imp.source_hint, ident, None)];
        }
        let file = &self.files[fidx];
        if let Some((rhs_prefix, rhs_leaf)) = ident.rsplit_once('.') {
            // 1. Same-file table method alias (`M.alias = M.f`).
            hits.extend(self.lua_methods(fidx, rhs_prefix, rhs_leaf));
            if !hits.is_empty() {
                return Vec::new();
            }
            // 2. Imported module member (`local impl = require("impl"); M.f = impl.f`).
            let (rhs_root, rhs_sub) = match rhs_prefix.split_once('.') {
                Some((root, sub)) => (root, Some(sub)),
                None => (rhs_prefix, None),
            };
            return local_imports(file, rhs_root)
                .filter(|local| local.kind == ImportKind::Module)
                .map(|local| (local.source_hint.as_str(), rhs_leaf, rhs_sub))
                .collect();
        }
        // 1. Local or global function in this file.
        hits.extend(self.package_level_named(fidx, ident));
        if !hits.is_empty() {
            return Vec::new();
        }
        // 2. Imported function re-exported by reference (`local fn = require("o").fn; M.fn = fn`).
        let requests = local_imports(file, ident).map(|local| {
            let member = match local.kind {
                ImportKind::Module => "default",
                _ => local.imported_name.as_deref().unwrap_or(ident),
            };
            (local.source_hint.as_str(), member, None)
        });
        requests.collect()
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

        for imp in file.imports.iter().filter(|imp| !imp.is_reexport) {
            let (member, sub_path) = if let Some(qual) = call.qualifier.as_deref() {
                let (root, sub) = qual
                    .split_once('.')
                    .map_or((qual, None), |(r, s)| (r, Some(s)));
                if root != imp.local_name {
                    continue;
                }
                (call.callee_name.as_str(), sub)
            } else if !call.is_method_call && imp.local_name == call.callee_name {
                let member = match imp.kind {
                    ImportKind::Module => "default",
                    _ => imp.imported_name.as_deref().unwrap_or(&call.callee_name),
                };
                (member, None)
            } else {
                continue;
            };

            let target_files = self.files_matching_lua_import(file_idx, &imp.source_hint);
            if target_files.is_empty() {
                matched_external_import = true;
                continue;
            }
            matched_project_import = true;
            let mut visited = HashSet::new();
            for target_fidx in target_files {
                exact_matches.extend(self.resolve_lua_module_member(
                    target_fidx,
                    member,
                    sub_path,
                    0,
                    &mut visited,
                ));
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

/// A `require(spec)` to follow, and the member (under a table path) to look up in what it loads.
type Request<'s> = (&'s str, &'s str, Option<&'s str>);

/// Imports in `file` that bind the local name `name` (`local name = require(...)`), skipping
/// the re-exports recorded for `return` values.
fn local_imports<'f>(
    file: &'f ExtractedFile,
    name: &'f str,
) -> impl Iterator<Item = &'f RawImport> {
    let named = file.imports.iter();
    named.filter(move |imp| !imp.is_reexport && imp.local_name == name)
}

/// Requests for `<tbl>.<sub>.<member>` when the re-export `imp` binds a prefix of `<tbl>.<sub>`
/// to a module: `M.sub = require("sub")` or `M.n = { r = require("x") }`, then `m.n.r.fn()`.
fn sub_requests<'s>(
    file: &'s ExtractedFile,
    imp: &'s RawImport,
    tbl: &str,
    member: &'s str,
    sub: &'s str,
) -> Vec<Request<'s>> {
    let Some(head) = imp
        .local_name
        .strip_prefix(tbl)
        .and_then(|r| r.strip_prefix('.'))
    else {
        return Vec::new();
    };
    // `head` must be a whole-segment prefix of `sub`; the rest of `sub` stays to be resolved.
    let tail = match sub.strip_prefix(head) {
        Some("") => None,
        Some(rest) => match rest.strip_prefix('.') {
            Some(tail) => Some(tail),
            None => return Vec::new(),
        },
        None => return Vec::new(),
    };
    match (&imp.kind, imp.imported_name.as_deref()) {
        (ImportKind::Module, _) => vec![(&imp.source_hint, member, tail)],
        (ImportKind::Symbol, Some(ident)) if imp.source_hint.is_empty() => {
            let modules = local_imports(file, ident).filter(|l| l.kind == ImportKind::Module);
            modules
                .map(|l| (l.source_hint.as_str(), member, tail))
                .collect()
        }
        _ => Vec::new(),
    }
}

pub(super) fn is_lua_builtin_global(qual: &str) -> bool {
    let root = qual.split('.').next().unwrap_or(qual);
    LUA_GLOBALS.binary_search(&root).is_ok()
}

pub(super) fn is_lua_builtin_fn(name: &str) -> bool {
    LUA_BUILTINS.binary_search(&name).is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn name_tables_are_sorted() {
        assert!(LUA_GLOBALS.is_sorted());
        assert!(LUA_BUILTINS.is_sorted());
    }
}
