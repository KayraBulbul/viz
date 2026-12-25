use super::*;
use crate::analyze::{join_dot, path_heads};

/// Lua and Neovim standard library tables, sorted.
#[rustfmt::skip]
const LUA_GLOBALS: &[&str] = &[
    "_G", "bit", "bit32", "coroutine", "debug", "ffi", "io", "jit", "math", "os", "package",
    "string", "table", "utf8", "vim",
];

/// Bounds how many bindings and `require`s are followed to resolve one name.
const MAX_LUA_STEPS: usize = 64;

/// Stands for every directory that holds a `lua/` directory in the keys of `by_module_path`.
pub(super) const OTHER_LUA_DIRS: &str = "*/lua";

/// Lua base library functions, sorted.
#[rustfmt::skip]
const LUA_BUILTINS: &[&str] = &[
    "assert", "collectgarbage", "dofile", "error", "getfenv", "getmetatable", "ipairs", "load",
    "loadfile", "loadstring", "next", "pairs", "pcall", "print", "rawequal", "rawget", "rawlen",
    "rawset", "require", "select", "setfenv", "setmetatable", "tonumber", "tostring", "type",
    "unpack", "xpcall",
];

/// The `string` library, sorted. Every Lua string has these as methods, and strings are by far
/// their most common receiver, so when the `x` of `x:gsub()` is unknown the name says nothing
/// about which project function is meant.
#[rustfmt::skip]
const LUA_STRING_METHODS: &[&str] = &[
    "byte", "char", "dump", "find", "format", "gmatch", "gsub", "len", "lower", "match", "pack",
    "packsize", "rep", "reverse", "sub", "unpack", "upper",
];

/// The search for what one name leads to.
#[derive(Default)]
struct LuaWalk {
    /// File, binding and path of each step.
    visited: HashSet<(usize, usize, String)>,
    scan: ImportScan,
    /// A name on the way to a hit may hold something else too.
    uncertain: bool,
}

impl<'a> ResolverCtx<'a> {
    /// Files that a `require(spec)` in `importing_fidx` can load: the first module path that
    /// matches, trying `<ancestor>/lua/<spec>` (Neovim plugin layout) nearest-first, then
    /// `<ancestor>/<spec>` (standard Lua project layout), then any other `lua/` directory (other
    /// plugins on the runtime path).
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
            .chain(ancestors.map(str::to_string))
            .chain([OTHER_LUA_DIRS.to_string()]);
        for root in roots {
            let files = self.module_files(LanguageFamily::Lua, &join_slash(&root, mod_path));
            let found: Vec<usize> = files
                .iter()
                .copied()
                .filter(|&f| f != importing_fidx || root.ends_with("lua"))
                .collect();
            if !found.is_empty() {
                return found;
            }
        }
        Vec::new()
    }

    /// The functions `path` (`f`, `M.sub.f`) names in file `fidx`: defined under that name, or
    /// bound to it by reference (`M.f = f`, `M.sub = require("sub")`, `local f = require("m").f`).
    /// `binding` is the one its first name refers to. Other files read `path` once it `is_last`
    /// set; this one may read it before.
    fn resolve_lua_path(
        &self,
        fidx: usize,
        path: &str,
        binding: usize,
        is_last: bool,
        walk: &mut LuaWalk,
    ) -> Vec<usize> {
        if !walk.visited.insert((fidx, binding, path.to_string())) {
            return Vec::new();
        }
        // `path` may be what came with a bound table or what this file sets there, depending on
        // when it is read: `local open = m.open`, then `m.open = function() open() end`.
        let bound = self.lua_bindings_of(fidx, path, binding);
        let had_bound = !bound.is_empty();
        // Leaves room for the original of a function that is replaced many times.
        let max = MAX_HEURISTIC_TARGETS - usize::from(had_bound);
        let mut hits: Vec<usize> = match path.rsplit_once('.') {
            Some((table, name)) => self.methods_in(fidx, name, table).take(max).collect(),
            None => self.package_level_named(fidx, path).take(max).collect(),
        };
        let may_be_earlier = !is_last && bound.len() + usize::from(!hits.is_empty()) > 1;
        let is_rebound = (bound.iter()).any(|(imp, rest)| rest.is_empty() || imp.uncertain);
        let was_external = walk.scan.external;
        let followed = self.follow_lua_bindings(fidx, bound, walk);
        if is_last && !is_rebound && !hits.is_empty() && followed.is_empty() {
            // All there is to call, even if the module that `path` was added to is missing.
            walk.scan.external = was_external;
        } else {
            walk.uncertain |= may_be_earlier || !hits.is_empty() && had_bound;
        }
        hits.extend(followed);
        hits
    }

    /// What file `fidx` binds `path` itself or a table on the way to it to, by reference, and
    /// the rest of the path.
    fn lua_bindings_of<'p>(
        &self,
        fidx: usize,
        path: &'p str,
        binding: usize,
    ) -> Vec<(&'a RawImport, &'p str)> {
        let bindings = &self.file_indexes[fidx].lua_bindings;
        path_heads(path)
            .flat_map(|(head, rest)| {
                let imports = bindings.get(&(binding, head)).into_iter().flatten();
                imports.map(move |&imp| (imp, rest))
            })
            .collect()
    }

    fn follow_lua_bindings(
        &self,
        fidx: usize,
        bound: Vec<(&RawImport, &str)>,
        walk: &mut LuaWalk,
    ) -> Vec<usize> {
        let mut hits = Vec::new();
        for (imp, rest) in bound {
            if walk.visited.len() >= MAX_LUA_STEPS {
                walk.uncertain = true;
                break;
            }
            let bound_to = imp.imported_name.as_deref().unwrap_or("");
            let target = join_dot(bound_to, rest.trim_start_matches('.'));
            let known = hits.len();
            if imp.source_hint.is_empty() {
                let is_last = imp.binding == 0;
                hits.extend(self.resolve_lua_path(fidx, &target, imp.target, is_last, walk));
            } else {
                let modules = self.files_matching_lua_import(fidx, &imp.source_hint);
                walk.scan.external |= modules.is_empty();
                walk.scan.project |= !modules.is_empty();
                for module in modules {
                    hits.extend(self.resolve_lua_module_path(module, &target, walk));
                }
            }
            walk.uncertain |= if hits.len() > known {
                imp.uncertain
            } else {
                // After `t.f = vim.f`, `t.f` may not be the `f` of the module `t`.
                known > 0
            };
        }
        hits
    }

    /// The functions `path` names in what `require` returns for file `fidx` (empty for that value
    /// itself), falling back to the global functions the file defines.
    fn resolve_lua_module_path(&self, fidx: usize, path: &str, walk: &mut LuaWalk) -> Vec<usize> {
        let mut hits = self.resolve_lua_path(fidx, &join_dot("default", path), 0, true, walk);
        if hits.is_empty() {
            let globals = self.package_level_named(fidx, path);
            hits.extend(globals.filter(|&i| self.indexed[i].is_exported));
        }
        hits
    }

    /// Adds to the functions `found` in the calling file what it also binds that name to.
    pub(super) fn or_lua_bindings(&self, site: &CallSite, found: Resolution) -> Option<Resolution> {
        if site.family != LanguageFamily::Lua {
            return Some(found);
        }
        let (file_idx, call) = (site.file_idx, site.call);
        let path = join_dot(call.qualifier.as_deref().unwrap_or(""), &call.callee_name);
        let bindings = &self.file_indexes[file_idx].lua_bindings;
        if !path_heads(&path).any(|(head, _)| bindings.contains_key(&(call.binding, head))) {
            return Some(found);
        }
        let bound = match self.resolve_lua_imports(site) {
            ImportLookup::Matched(bound) => bound,
            _ => Vec::new(),
        };
        // After `local m = p.m`, a function this file defines on `m` is all there is to call.
        if bound.is_empty() && !bindings.contains_key(&(call.binding, path.as_str())) {
            return Some(found);
        }
        let hits = found.0.into_iter().chain(bound).map(|(i, _)| i).collect();
        some_tagged(hits, Confidence::Heuristic).map(|hits| (hits, false))
    }

    pub(super) fn resolve_lua_imports(&self, site: &CallSite) -> ImportLookup {
        let (file_idx, call) = (site.file_idx, site.call);
        if call.binding == 0 {
            return ImportLookup::NotImported;
        }
        let path = join_dot(call.qualifier.as_deref().unwrap_or(""), &call.callee_name);
        let key = (file_idx, call.binding, path);
        if let Some(lookup) = self.lua_lookups.borrow().get(&key) {
            return lookup.clone();
        }
        let mut walk = LuaWalk::default();
        let bound = self.lua_bindings_of(file_idx, &key.2, call.binding);
        walk.uncertain = bound.len() > 1; // `t.f()` may come before `t.f = g`.
        let hits = self.follow_lua_bindings(file_idx, bound, &mut walk);
        walk.scan.exact.extend(hits);
        let uncertain = call.uncertain || walk.uncertain || walk.scan.external;
        let mut lookup = walk.scan.finish();
        if let (ImportLookup::Matched(hits), true) = (&mut lookup, uncertain) {
            hits.iter_mut()
                .for_each(|hit| hit.1 = Confidence::Heuristic);
        }
        self.lua_lookups.borrow_mut().insert(key, lookup.clone());
        lookup
    }

    /// Narrows the guesses for a method call to the likely ones, if any: not nested in another
    /// file's functions (`function obj.f() end` on a parameter), and for `x:f()`, taking `self`.
    pub(super) fn likely_lua_methods(
        &self,
        site: &CallSite,
        mut hits: Vec<(usize, Confidence)>,
    ) -> Vec<(usize, Confidence)> {
        let name = site.call.callee_name.as_str();
        let receiver = site.call.raw_target.strip_suffix(name);
        let is_colon_call = receiver.is_some_and(|receiver| receiver.ends_with(':'));
        let may_be_string = is_colon_call && receiver != Some("self:");
        if may_be_string && LUA_STRING_METHODS.binary_search(&name).is_ok() {
            return Vec::new();
        }
        let likely = |&(i, _): &(usize, Confidence)| {
            let info = &self.indexed[i];
            self.visible_from(i, site) && (info.takes_self || !is_colon_call)
        };
        if hits.iter().any(likely) {
            hits.retain(likely);
        }
        // When there are too many to guess from, a table called like the receiver still tells.
        let owner = (site.call.qualifier.as_deref()).filter(|owner| {
            let root = owner.split('.').next().unwrap_or(owner);
            root != "self" && !is_own_lua_table(site.file, root)
        });
        if let (true, Some(owner)) = (hits.is_empty(), owner) {
            let named = self.methods_named(LanguageFamily::Lua, owner, name);
            return capped_heuristic(named.iter().copied());
        }
        hits
    }
}

pub(super) fn is_lua_builtin_global(qual: &str) -> bool {
    let root = qual.split('.').next().unwrap_or(qual);
    LUA_GLOBALS.binary_search(&root).is_ok()
}

/// Whether `name` is a table that `file` keeps to itself, such as the usual `local M = {}`: a
/// table of that name in another file is a different one.
pub(super) fn is_own_lua_table(file: &ExtractedFile, name: &str) -> bool {
    declares_file_private(file, name) && declares_type_in(file, "", name)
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
        assert!(LUA_STRING_METHODS.is_sorted());
    }
}
