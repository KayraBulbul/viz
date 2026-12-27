use super::*;
use std::borrow::Cow;
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};

/// Definition indices plus the confidence they were found with.
type Resolved = (Vec<usize>, Confidence);

fn nothing() -> Resolved {
    (Vec::new(), Confidence::Exact)
}

/// Collects hits from several lookups; exact hits win over heuristic ones.
#[derive(Default)]
struct Tally {
    exact: Vec<usize>,
    heur: Vec<usize>,
}

/// The name a resolution is looking for, how many re-export hops deep it is, and the
/// `(file, scope, key)` searches already started. A hop that revisits a key finds nothing,
/// which makes a deeper result depend on `visited`, so a memo of such results may only be
/// read at depth 0.
struct Lookup<'a> {
    name: &'a str,
    depth: usize,
    visited: &'a mut HashSet<VisitKey>,
}

impl<'a> Lookup<'a> {
    fn new(name: &'a str, visited: &'a mut HashSet<VisitKey>) -> Self {
        Self {
            name,
            depth: 0,
            visited,
        }
    }

    /// Records that `tag:path::name` is being searched in `scope` of file `fidx`; false if it
    /// already was.
    fn first_visit(&mut self, fidx: usize, scope: &str, tag: &str, path: &str) -> bool {
        let key = [tag, ":", path, "::", self.name].concat();
        self.visited.insert((fidx, scope.to_string(), key))
    }

    /// The same lookup one hop deeper.
    fn deeper(&mut self) -> Lookup<'_> {
        self.with(self.name, self.depth + 1)
    }

    /// A lookup for `name` at `depth`, sharing this one's `visited`.
    fn with<'b>(&'b mut self, name: &'b str, depth: usize) -> Lookup<'b> {
        Lookup {
            name,
            depth,
            visited: self.visited,
        }
    }
}

const MEMO_SHARDS: usize = 64;

/// A memo table shared by all resolver threads, sharded by key so lookups rarely contend.
/// Only for values that depend on the key alone: whichever thread fills an entry stores the value
/// every other thread would have computed, and threads asking for it meanwhile wait for it.
struct Memo<V>(Vec<RwLock<HashMap<VisitKey, Arc<OnceLock<V>>>>>);

impl<V> Default for Memo<V> {
    fn default() -> Self {
        Self((0..MEMO_SHARDS).map(|_| RwLock::default()).collect())
    }
}

impl<V: Clone> Memo<V> {
    fn get_or_compute(&self, key: VisitKey, compute: impl FnOnce() -> V) -> V {
        let hash = BuildHasherDefault::<DefaultHasher>::default().hash_one(&key);
        let shard = &self.0[hash as usize % MEMO_SHARDS];
        let pending = match shard.read().unwrap().get(&key) {
            Some(cell) => match cell.get() {
                Some(done) => return done.clone(),
                None => Some(Arc::clone(cell)),
            },
            None => None,
        };
        let cell =
            pending.unwrap_or_else(|| Arc::clone(shard.write().unwrap().entry(key).or_default()));
        cell.get_or_init(compute).clone()
    }
}

/// The memo tables shared by every resolver thread.
#[derive(Default)]
pub(super) struct RustMemos {
    /// `(file_idx, inline_scope, mod_name)` -> the module targets `mod_name` can denote there.
    reexported_mods: Memo<Arc<[ReexportedModTarget]>>,
    /// `(file_idx, hint, inline_scope)` -> the modules a glob prefix resolves to.
    simple_mods: Memo<Arc<[SimpleModTarget]>>,
}

/// What following one named `use` revealed about a call.
enum Followed {
    External,
    Project(Resolved),
    Ignored,
}

impl Tally {
    /// Files `found` under its confidence, or under `Heuristic` when `demote` is set.
    fn add(&mut self, (hits, conf): Resolved, demote: bool) {
        if conf == Confidence::Exact && !demote {
            self.exact.extend(hits);
        } else {
            self.heur.extend(hits);
        }
    }

    fn into_lookup(self) -> Option<ImportLookup> {
        let (hits, conf) = self.finish();
        (!hits.is_empty()).then(|| ImportLookup::Matched(tag_matches(hits, conf)))
    }

    fn finish(self) -> Resolved {
        if !self.exact.is_empty() {
            (self.exact, Confidence::Exact)
        } else if !self.heur.is_empty() {
            (self.heur, Confidence::Heuristic)
        } else {
            nothing()
        }
    }
}

/// Every `(file_mod, inline_scope)` split of a module path, longest file module first.
fn mod_splits<'s>(segs: &'s [&str]) -> impl Iterator<Item = (String, String)> + 's {
    (0..=segs.len())
        .rev()
        .map(move |i| (segs[..i].join("/"), segs[i..].join("::")))
}

/// The non-empty segments of a `/`-separated module path.
fn path_segs(path: &str) -> Vec<&str> {
    path.split('/').filter(|s| !s.is_empty()).collect()
}

/// The non-empty segments of a `::`-separated inline scope.
fn scope_segs(scope: &str) -> Vec<&str> {
    scope.split("::").filter(|s| !s.is_empty()).collect()
}

/// `a` joined with the `::` path `b` as a `/` path.
fn join_path(a: &str, b: &str) -> String {
    if b.contains("::") {
        join_slash(a, &b.replace("::", "/"))
    } else {
        join_slash(a, b)
    }
}

/// The first segment of `path`, ignoring a leading `::`.
fn crate_name(path: &str) -> &str {
    split_first(path.strip_prefix("::").unwrap_or(path)).0
}

fn split_first(path: &str) -> (&str, &str) {
    path.split_once("::").unwrap_or((path, ""))
}

/// The path after the leading keyword (`self`, `super`, `crate`), if `path` starts with it.
fn strip_keyword<'p>(path: &'p str, keyword: &str) -> Option<&'p str> {
    let rest = path.strip_prefix(keyword)?;
    (rest.is_empty() || rest.starts_with("::")).then(|| rest.trim_start_matches("::"))
}

/// What a lookup in one file searches for.
#[derive(Clone, Copy)]
enum Target<'t> {
    /// A free function, or a binding, called `callee_name`.
    Function,
    /// The associated function `callee_name` of the type with this name.
    Method(&'t str),
}

impl Target<'_> {
    /// The name an import must bind for this lookup to follow it, and which an external
    /// import of that name shadows globs for.
    fn bound_name<'n>(self, callee_name: &'n str) -> &'n str
    where
        Self: 'n,
    {
        match self {
            Target::Function => callee_name,
            Target::Method(type_name) => type_name,
        }
    }

    fn visit_key(self, callee_name: &str) -> String {
        match self {
            Target::Function => callee_name.to_string(),
            Target::Method(type_name) => format!("{type_name}::{callee_name}"),
        }
    }

    fn is_defined_in(self, info: &IndexedNode, scope: &str) -> bool {
        info.module_scope == scope
            && match self {
                Target::Function => info.is_package_level(),
                Target::Method(type_name) => info.container == Some(type_name),
            }
    }

    /// Project-wide definitions that could be the lookup's result.
    fn candidates<'a>(self, ctx: &ResolverCtx<'a>, callee_name: &str) -> &'a [usize] {
        match self {
            Target::Function => ctx.named(LanguageFamily::Rust, callee_name),
            Target::Method(type_name) => {
                ctx.methods_named(LanguageFamily::Rust, type_name, callee_name)
            }
        }
    }

    fn admits(self, info: &IndexedNode) -> bool {
        matches!(self, Target::Method(_)) || info.kind != SymbolKind::Method
    }

    /// Whether a candidate can be reached through a glob import of its file's module.
    fn is_top_level(self, info: &IndexedNode) -> bool {
        info.module_scope.is_empty()
            && (matches!(self, Target::Method(_)) || info.is_package_level())
    }

    /// The module path and name to resolve when following the named import `imp`.
    fn import_path<'i>(
        self,
        imp: &'i RawImport,
        callee_name: &'i str,
    ) -> Option<(&'i str, &'i str)> {
        match self {
            Target::Function => {
                if imp.kind != ImportKind::Symbol || imp.local_name != callee_name {
                    return None;
                }
                let (parent, _) = imp.source_hint.rsplit_once("::")?;
                let original = imp.imported_name.as_deref().unwrap_or(callee_name);
                (!is_rust_stdlib_path(parent)).then_some((parent, original))
            }
            Target::Method(type_name) => (imp.local_name == type_name
                && !is_rust_stdlib_path(&imp.source_hint))
            .then_some((&imp.source_hint, callee_name)),
        }
    }

    /// The path to resolve `callee_name` through when searching inside the glob `source_hint`.
    fn glob_path(self, source_hint: &str) -> Cow<'_, str> {
        match self {
            Target::Function => Cow::Borrowed(source_hint),
            Target::Method(type_name) => Cow::Owned(format!("{source_hint}::{type_name}")),
        }
    }
}

impl SimpleModTarget {
    /// The module `name` inside this one, keeping its `#[path]` bookkeeping.
    fn child(&self, name: &str) -> ReexportedModTarget {
        ReexportedModTarget {
            mod_path: join_slash(&self.mod_path, name),
            exp_root: self.exp_root.clone(),
            min_attr_seg: self.min_attr_seg,
        }
    }

    /// A module path that needs no further `#[path]` expansion.
    fn leaf(mod_path: String, exp_root: Option<String>) -> Self {
        Self {
            min_attr_seg: seg_count(&mod_path),
            mod_path,
            exp_root,
            has_inline_variant: false,
        }
    }
}

impl ReexportedModTarget {
    fn at(mod_path: String) -> Self {
        Self {
            min_attr_seg: seg_count(&mod_path),
            mod_path,
            exp_root: None,
        }
    }
}

impl From<&SimpleModTarget> for ReexportedModTarget {
    fn from(t: &SimpleModTarget) -> Self {
        Self {
            mod_path: t.mod_path.clone(),
            exp_root: t.exp_root.clone(),
            min_attr_seg: t.min_attr_seg,
        }
    }
}

fn push_unique(out: &mut Vec<ReexportedModTarget>, target: ReexportedModTarget) {
    if !out.iter().any(|x| x.mod_path == target.mod_path) {
        out.push(target);
    }
}

fn extend_unique(out: &mut Vec<SimpleModTarget>, targets: Vec<SimpleModTarget>) {
    for target in targets {
        if !out.contains(&target) {
            out.push(target);
        }
    }
}

impl<'a> ResolverCtx<'a> {
    /// Whether some `use` binds `name`; for any other name every external-import search comes
    /// back empty, whatever it has visited.
    fn is_imported_rust_name(&self, name: &str) -> bool {
        self.rust_imported_names.contains(name)
    }

    /// Whether `name` could be a re-exported module: bound by a `use` or a module name.
    fn is_rust_module_name(&self, name: &str) -> bool {
        self.is_imported_rust_name(name)
            || self.rust_module_names.contains(name)
            || self.rust_path_attr_names.contains(name)
    }

    /// Whether `name` is defined or renamed (`use ... as name`) anywhere in the project; for any
    /// other name every search for a definition comes back empty.
    fn is_rust_definition_name(&self, name: &str) -> bool {
        !self.named(LanguageFamily::Rust, name).is_empty() || self.rust_aliased_names.contains(name)
    }

    fn is_known_rust_crate_path(&self, qual: &str) -> bool {
        self.rust_crates.contains_key(crate_name(qual))
    }

    /// The crate context of the file at `path`, if it is a known Rust file.
    fn rust_context_of(&self, path: &str) -> Option<&RustCrateContext> {
        let &fidx = self.by_file_path.get(path)?;
        self.rust_contexts[fidx].as_ref()
    }

    /// The `lib.rs` of a workspace crate rooted at `src_dir`, when it is part of the project.
    fn crate_lib_root(&self, src_dir: &str) -> Option<String> {
        let lib_root = join_slash(src_dir, "lib.rs");
        self.by_file_path
            .contains_key(&lib_root)
            .then_some(lib_root)
    }

    /// Files of module `file_mod`, minus rival crate roots when `explicit_root_file` is set.
    fn rust_files_in<'r>(
        &'r self,
        file_mod: &str,
        explicit_root_file: Option<&'r str>,
    ) -> impl Iterator<Item = usize> + 'r {
        self.module_files(LanguageFamily::Rust, file_mod)
            .iter()
            .copied()
            .filter(move |&fidx| {
                !skip_other_crate_root(
                    &self.files[fidx].path,
                    self.rust_contexts[fidx].as_ref(),
                    explicit_root_file,
                )
            })
    }

    /// Resolves the `::` path `rest` below the module directory `dir`.
    fn resolve_below(
        &self,
        dir: &str,
        rest: &str,
        explicit_root_file: Option<&str>,
        lk: &mut Lookup,
    ) -> Resolved {
        self.resolve_rust_absolute_path_from(
            &join_path(dir, rest),
            explicit_root_file,
            seg_count(dir),
            lk,
        )
    }

    /// Resolves `rest` as a definition in `scope` of one file, or through a `#[path]` module there.
    fn resolve_in_file_scope(
        &self,
        file_idx: usize,
        scope: &str,
        rest: &str,
        lk: &mut Lookup,
    ) -> Option<Resolved> {
        if let Some(found) = self.resolve_path_attr_mod(file_idx, scope, rest, lk) {
            return Some(found);
        }
        let found = self.find_in_same_file_rust_scope(file_idx, scope, rest, lk);
        (!found.0.is_empty()).then_some(found)
    }

    /// Resolves `rest` when its first segment is a `mod` declared with `#[path]` (including
    /// hybrid inline + `#[path]` cfg alternatives) in `scope`. Expanded file paths are never
    /// re-expanded and inline alternatives do not hide `#[path]` variants.
    fn resolve_path_attr_mod(
        &self,
        file_idx: usize,
        scope: &str,
        rest: &str,
        lk: &mut Lookup,
    ) -> Option<Resolved> {
        let (first, tail) = split_first(rest);
        let entry = self.rust_path_attr_entry(file_idx, scope, first)?;
        let is_multi = entry.file_variants.len() + usize::from(entry.has_inline_variant) > 1;
        let mut tally = Tally::default();
        if entry.has_inline_variant {
            let found = self.find_in_same_file_rust_scope(file_idx, scope, rest, lk);
            tally.add(found, is_multi);
        }
        for variant in &entry.file_variants {
            let found = self.resolve_below(variant, tail, None, lk);
            tally.add(found, is_multi);
        }
        Some(tally.finish())
    }

    /// Entry point for `qual` without a `self`/`super`/`crate` prefix.
    pub(super) fn resolve_rust_unprefixed_path(
        &self,
        file_idx: usize,
        qual: &str,
        callee_name: &str,
        caller_mod_scope: &str,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> Resolved {
        if !self.is_rust_definition_name(callee_name) {
            return nothing();
        }
        let mut lk = Lookup {
            name: callee_name,
            depth,
            visited,
        };
        self.resolve_unprefixed(file_idx, qual, caller_mod_scope, &mut lk)
    }

    fn resolve_unprefixed(
        &self,
        file_idx: usize,
        qual: &str,
        caller_mod_scope: &str,
        lk: &mut Lookup,
    ) -> Resolved {
        let clean_qual = qual.strip_prefix("::").unwrap_or(qual);
        if clean_qual == qual {
            if let Some(found) = self.resolve_in_file_scope(file_idx, caller_mod_scope, qual, lk) {
                return found;
            }

            // Chained `use` in the same scope: `use crate::eng; use eng::Client; Client::new()`.
            if lk.depth < MAX_REEXPORT_DEPTH {
                let (first_seg, rest_segs) = split_first(clean_qual);
                let chained = self.files[file_idx].imports.iter().filter(|imp| {
                    imp.module_scope == caller_mod_scope
                        && imp.kind != ImportKind::Glob
                        && imp.local_name == first_seg
                        && !is_rust_stdlib_path(&imp.source_hint)
                });
                for imp in chained {
                    let expanded = if rest_segs.is_empty() {
                        imp.source_hint.clone()
                    } else {
                        format!("{}::{rest_segs}", imp.source_hint)
                    };
                    if expanded == clean_qual {
                        continue;
                    }
                    let hits = self.resolve_rust_path(
                        file_idx,
                        &expanded,
                        caller_mod_scope,
                        &mut lk.deeper(),
                    );
                    if !hits.0.is_empty() {
                        return hits;
                    }
                }
            }

            if let Some(rctx) = self.rust_contexts[file_idx].as_ref() {
                let scope_dir = join_path(&rctx.child_mod_dir, caller_mod_scope);
                let root = rctx.explicit_root_file.as_deref();
                let local_hits = self.resolve_below(&scope_dir, clean_qual, root, lk);
                if !local_hits.0.is_empty() {
                    return local_hits;
                }
            }
        }

        let (first, rest) = split_first(clean_qual);
        if let Some(mapped_src) = self.rust_crates.get(first) {
            let explicit_lib = self.crate_lib_root(mapped_src);
            return self.resolve_below(mapped_src, rest, explicit_lib.as_deref(), lk);
        }
        nothing()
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
        let mut out: Vec<usize> = self.rust_files_in(file_mod, explicit_root_file).collect();
        // Single-file roots such as `src/bin/tool.rs` or `tests/it.rs` normalize to `src/bin/tool`
        // / `tests/it`, not their `crate_dir` (`src/bin` / `tests`), so include `explicit_root_file`
        // when its `crate_dir` matches `file_mod`.
        if let Some(&exp_fidx) = explicit_root_file.and_then(|exp| self.by_file_path.get(exp)) {
            if self.rust_contexts[exp_fidx]
                .as_ref()
                .is_some_and(|c| c.crate_dir == file_mod)
                && !out.contains(&exp_fidx)
            {
                out.push(exp_fidx);
            }
        }
        out
    }

    fn rust_unprefixed_path_is_local(
        &self,
        file_idx: usize,
        path: &str,
        caller_mod_scope: &str,
        seen: &mut HashSet<String>,
    ) -> bool {
        let first = split_first(path).0;
        if first.is_empty() || !seen.insert(first.to_string()) {
            return false;
        }
        let file = &self.files[file_idx];
        // `mod first;` (including `#[path = "..."]`) or inline `mod first { ... }` in
        // `caller_mod_scope` — works even when an inline mod contains only re-exports.
        if file
            .declared_mods
            .iter()
            .any(|m| m.module_scope == caller_mod_scope && m.name == first)
        {
            return true;
        }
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
            let scope_dir = join_path(&rctx.child_mod_dir, caller_mod_scope);
            if self.rust_module_exists(&join_slash(&scope_dir, first)) {
                return true;
            }
        }
        // Chained `use` in the same scope: only local if the target import ITSELF resolves in-project
        // (prevents `use regex::{self, Regex};` or `use tokio::sync; use sync::Mutex;` being treated as local).
        file.imports.iter().any(|imp| {
            imp.module_scope == caller_mod_scope
                && imp.kind != ImportKind::Glob
                && imp.local_name == first
                && imp.source_hint != path
                && !is_rust_stdlib_path(&imp.source_hint)
                && (is_rust_relative_or_crate_path(&imp.source_hint)
                    || self.is_known_rust_crate_path(&imp.source_hint)
                    || self.rust_unprefixed_path_is_local(
                        file_idx,
                        &imp.source_hint,
                        caller_mod_scope,
                        seen,
                    ))
        })
    }

    /// Resolves `qual` (any path) as written in `caller_mod_scope` of file `file_idx`, as a
    /// fresh top-level query.
    pub(super) fn resolve_rust_module_path(
        &self,
        file_idx: usize,
        qual: &str,
        callee_name: &str,
        caller_mod_scope: &str,
    ) -> Resolved {
        let mut visited = HashSet::default();
        let mut lk = Lookup::new(callee_name, &mut visited);
        self.resolve_rust_path(file_idx, qual, caller_mod_scope, &mut lk)
    }

    fn resolve_rust_path(
        &self,
        file_idx: usize,
        qual: &str,
        caller_mod_scope: &str,
        lk: &mut Lookup,
    ) -> Resolved {
        if !self.is_rust_definition_name(lk.name) {
            return nothing();
        }
        let Some(rctx) = self.rust_contexts[file_idx].as_ref() else {
            return nothing();
        };
        let explicit_root = rctx.explicit_root_file.as_deref();

        // `self::` and `super::` that stay inside this file's modules: look in `scope` first.
        let (super_count, super_rest) = count_leading_supers(qual);
        let (scope, rest, is_super) = if let Some(rest) = strip_keyword(qual, "self") {
            (Cow::Borrowed(caller_mod_scope), rest, false)
        } else if super_count > 0 {
            let inline_parts = scope_segs(caller_mod_scope);
            if super_count > inline_parts.len() {
                let base_dir =
                    module_dir_above(&self.files[file_idx].path, super_count - inline_parts.len());
                return self.resolve_below(&base_dir, super_rest, explicit_root, lk);
            }
            let parent_parts = &inline_parts[..inline_parts.len() - super_count];
            (Cow::Owned(parent_parts.join("::")), super_rest, true)
        } else if let Some(after_crate) = strip_keyword(qual, "crate") {
            return self.resolve_from_crate_root(rctx, after_crate, lk);
        } else {
            return self.resolve_unprefixed(file_idx, qual, caller_mod_scope, lk);
        };

        if let Some(found) = self.resolve_in_file_scope(file_idx, &scope, rest, lk) {
            return found;
        }
        // A bare `super` out of the top level of a file still names that file's module.
        let is_file_root = is_super && scope.is_empty();
        if rest.is_empty() && !is_file_root {
            return nothing();
        }
        let exp_root = if is_super && !scope.is_empty() {
            None
        } else {
            explicit_root
        };
        self.resolve_below(&join_path(&rctx.child_mod_dir, &scope), rest, exp_root, lk)
    }

    /// Resolves `crate::after_crate`, looking in the crate's explicit root file first.
    fn resolve_from_crate_root(
        &self,
        rctx: &RustCrateContext,
        after_crate: &str,
        lk: &mut Lookup,
    ) -> Resolved {
        let explicit_root = rctx.explicit_root_file.as_deref();
        if let Some(root_path) = explicit_root {
            if let Some(&root_fidx) = self.by_file_path.get(root_path) {
                let has_path_attr = self
                    .rust_path_attr_entry(root_fidx, "", split_first(after_crate).0)
                    .is_some();
                if !has_path_attr {
                    let in_root = self.find_in_same_file_rust_scope(root_fidx, "", after_crate, lk);
                    if !in_root.0.is_empty() {
                        return in_root;
                    }
                }
            }
            if after_crate.is_empty() {
                return nothing();
            }
        }
        self.resolve_below(&rctx.crate_dir, after_crate, explicit_root, lk)
    }

    fn resolve_rust_absolute_path_from(
        &self,
        full_mod_path: &str,
        explicit_root_file: Option<&str>,
        min_attr_seg: usize,
        lk: &mut Lookup,
    ) -> Resolved {
        let segs = path_segs(full_mod_path);

        // 0. Before matching literal files on disk, check whether any module segment at or after
        // `min_attr_seg` is declared with `#[path]` / `#[cfg_attr(..., path = "...")]` in its
        // parent module. Passing `min_attr_seg = variant_seg_count` on recursion ensures expanded
        // file paths (e.g. `#[path = "sys.rs"] mod sys_common;`) are never re-expanded through a
        // sibling `#[path = "sys_linux.rs"] mod sys;`.
        if lk.depth < MAX_REEXPORT_DEPTH {
            for (sym_idx, inline_scope, mut split) in
                self.path_attr_splits(&segs, min_attr_seg, explicit_root_file)
            {
                split.add_default_variant();
                let tail = segs[sym_idx + 1..].join("/");
                let is_multi = split.file_variants.len() + split.inline_fidxs.len() > 1;
                let mut tally = Tally::default();
                let mut any_dispatched = false;

                for variant in &split.file_variants {
                    let full_expanded = join_slash(variant, &tail);
                    if !lk.first_visit(split.first_fidx, &inline_scope, "path-attr", &full_expanded)
                    {
                        continue;
                    }
                    any_dispatched = true;
                    let found = self.resolve_rust_absolute_path_from(
                        &full_expanded,
                        None,
                        seg_count(variant),
                        lk,
                    );
                    tally.add(found, is_multi);
                }

                let rest_colons = segs[sym_idx..].join("::");
                for &infidx in &split.inline_fidxs {
                    if !lk.first_visit(infidx, &inline_scope, "path-attr-inline", &rest_colons) {
                        continue;
                    }
                    any_dispatched = true;
                    let found = self.find_in_same_file_rust_scope(
                        infidx,
                        &inline_scope,
                        &rest_colons,
                        &mut lk.deeper(),
                    );
                    tally.add(found, is_multi);
                }

                if any_dispatched {
                    return tally.finish();
                }
            }
        }

        // 1. Free function or `use`/`pub use` binding at every `(file_mod, inline_scope)` split.
        let hits = self.find_in_mod_path(&segs, Target::Function, explicit_root_file, lk);
        if !hits.0.is_empty() {
            return hits;
        }

        // 2. Associated function / method `...::Type::method`.
        let Some((&type_name, mod_segs)) = segs.split_last() else {
            return nothing();
        };
        let hits =
            self.find_in_mod_path(mod_segs, Target::Method(type_name), explicit_root_file, lk);
        if !hits.0.is_empty() {
            return hits;
        }

        // 2b. Re-exported intermediate or trailing module (named OR chained glob, top-level OR inline `mod`),
        // e.g. `pub use inner::api; crate::api::Client::new()`, `use crate::support::*; mod tests { use super::*; helpers::go(); }`,
        // or chained preludes `prelude -> base -> net; net::connect()`.
        // Uses memoized `resolve_rust_reexported_module` so module prefix lookups are O(1) after first compute.
        if lk.depth < MAX_REEXPORT_DEPTH {
            for sym_idx in (0..segs.len()).rev() {
                let next_sym = segs[sym_idx];
                let tail = segs[sym_idx + 1..].join("/");
                for (file_mod, inline_scope) in mod_splits(&segs[..sym_idx]) {
                    for fidx in self.rust_files_in(&file_mod, explicit_root_file) {
                        let targets =
                            self.resolve_rust_reexported_module(fidx, &inline_scope, next_sym);
                        let is_multi = targets.len() > 1;
                        let mut tally = Tally::default();
                        for target in targets.iter() {
                            let full_expanded = join_slash(&target.mod_path, &tail);
                            if !lk.first_visit(fidx, &inline_scope, "2b-mod", &full_expanded) {
                                continue;
                            }
                            let found = self.resolve_rust_absolute_path_from(
                                &full_expanded,
                                target.exp_root.as_deref(),
                                target.min_attr_seg,
                                &mut lk.deeper(),
                            );
                            tally.add(found, is_multi);
                        }
                        let found = tally.finish();
                        if !found.0.is_empty() {
                            return found;
                        }
                    }
                }
            }
        }

        // 2c. Same-crate split-impl fallback -> Heuristic (uses `rust_contexts.crate_dir` so
        // non-`src` paths like `tests/common` stay scoped to `tests` and never match `src/lib.rs`).
        // Check the container index FIRST in O(1); only check `imports_type_externally`
        // when a same-crate split-impl candidate actually exists.
        let candidates = self.methods_named(LanguageFamily::Rust, type_name, lk.name);
        if candidates.is_empty() {
            return nothing();
        }
        let mod_path = mod_segs.join("/");
        let Some(target_ctx) = self
            .module_files(LanguageFamily::Rust, &mod_path)
            .first()
            .and_then(|&fidx| self.rust_contexts[fidx].as_ref())
        else {
            return nothing();
        };
        let split_matches: Vec<usize> = candidates
            .iter()
            .copied()
            .filter(|&i| {
                self.rust_context_of(self.indexed[i].file_path)
                    .is_some_and(|c| c.crate_dir == target_ctx.crate_dir)
            })
            .collect();
        let imports_type_externally = || {
            self.rust_files_in(&mod_path, explicit_root_file)
                .any(|fidx| {
                    let mut visited = HashSet::default();
                    let mut ext = Lookup::new(type_name, &mut visited);
                    self.scope_has_external_named_import(fidx, "", &mut ext)
                })
        };
        if split_matches.is_empty() || imports_type_externally() {
            return nothing();
        }
        (split_matches, Confidence::Heuristic)
    }

    /// Every module segment of `segs` at or after `min_attr_seg` that is declared with
    /// `#[path]` somewhere, as `(segment index, inline scope, variants)`, once for each
    /// `(file_mod, inline_scope)` split of the segments before it that declares it.
    fn path_attr_splits<'s>(
        &'s self,
        segs: &'s [&str],
        min_attr_seg: usize,
        explicit_root_file: Option<&'s str>,
    ) -> impl Iterator<Item = (usize, String, AttrSplit)> + 's {
        (min_attr_seg..segs.len())
            .filter(|&i| self.rust_path_attr_names.contains(segs[i]))
            .flat_map(move |sym_idx| {
                let default_here = segs[..=sym_idx].join("/");
                mod_splits(&segs[..sym_idx]).filter_map(move |(file_mod, inline_scope)| {
                    let split = self.attr_split(
                        &file_mod,
                        &inline_scope,
                        segs[sym_idx],
                        &default_here,
                        explicit_root_file,
                    )?;
                    Some((sym_idx, inline_scope, split))
                })
            })
    }

    /// The `#[path]` variants of module `next_sym` declared in `inline_scope` of the files of
    /// `file_mod`, or `None` if no such file declares it with `#[path]`.
    fn attr_split(
        &self,
        file_mod: &str,
        inline_scope: &str,
        next_sym: &str,
        default_here: &str,
        explicit_root_file: Option<&str>,
    ) -> Option<AttrSplit> {
        let fidxs = self.candidate_rust_fidxs_for_mod(file_mod, explicit_root_file);
        let mut split = AttrSplit {
            first_fidx: *fidxs.first()?,
            ..AttrSplit::default()
        };
        let mut saw_attr = false;
        let mut key = (0, inline_scope.to_string(), next_sym.to_string());
        for &fidx in &fidxs {
            key.0 = fidx;
            if let Some(entry) = self.rust_path_attr_map.get(&key) {
                saw_attr = true;
                for v in &entry.file_variants {
                    if !split.file_variants.contains(v) {
                        split.file_variants.push(v.clone());
                    }
                }
                if entry.has_inline_variant {
                    split.inline_fidxs.push(fidx);
                }
            } else if !split.plain_other_root && self.rust_module_exists(default_here) {
                split.plain_other_root = true;
            }
        }
        saw_attr.then(|| AttrSplit {
            default_here: default_here.to_string(),
            ..split
        })
    }

    /// Memoized resolver for a Rust module segment `mod_name` visible inside `(fidx, inline_scope)`
    /// via `#[path]` attributes, a direct child file, a named `use`, or chained glob imports.
    /// Returns all candidate module targets (multiple when cfg-gated `#[path]` variants exist).
    /// The walk starts fresh, so the result depends on the key alone.
    fn resolve_rust_reexported_module(
        &self,
        fidx: usize,
        inline_scope: &str,
        mod_name: &str,
    ) -> Arc<[ReexportedModTarget]> {
        if !self.is_rust_module_name(mod_name) {
            return Arc::default();
        }
        let key = (fidx, inline_scope.to_string(), mod_name.to_string());
        self.rust_memos.reexported_mods.get_or_compute(key, || {
            let mut visited = HashSet::default();
            let mut lk = Lookup::new(mod_name, &mut visited);
            self.reexported_module_walk(fidx, inline_scope, &mut lk)
                .into()
        })
    }

    /// The uncached walk behind [`Self::resolve_rust_reexported_module`] for `lk.name`.
    fn reexported_module_walk(
        &self,
        fidx: usize,
        inline_scope: &str,
        lk: &mut Lookup,
    ) -> Vec<ReexportedModTarget> {
        let mod_name = lk.name;
        let key = (fidx, inline_scope.to_string(), mod_name.to_string());
        if lk.depth >= MAX_REEXPORT_DEPTH || !lk.visited.insert(key) {
            return Vec::new();
        }

        // Direct child module of this file (in top-level or inline `mod` scope).
        if let Some(rctx) = self.rust_contexts[fidx].as_ref() {
            let scope_dir = join_path(&rctx.child_mod_dir, inline_scope);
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
                    .map(|m| ReexportedModTarget::at(m.clone()))
                    .collect();
            }
            let child = join_slash(&scope_dir, mod_name);
            if self.rust_module_exists(&child) {
                return vec![ReexportedModTarget::at(child)];
            }
        }

        let imports = &self.files[fidx].imports;
        let in_scope = |imp: &&RawImport| imp.module_scope == inline_scope;

        let named = imports.iter().find(|imp| {
            in_scope(imp) && imp.kind != ImportKind::Glob && imp.local_name == mod_name
        });
        if let Some(imp) = named {
            let mut out = Vec::new();
            if is_rust_stdlib_path(&imp.source_hint) {
                return out;
            }
            let targets =
                self.resolve_rust_simple_mod_targets(fidx, &imp.source_hint, inline_scope);
            // A hybrid inline + `#[path]` module hides its file variants.
            let any_inline = targets.iter().any(|t| t.has_inline_variant);
            for t in targets.iter() {
                let keep = if any_inline {
                    t.has_inline_variant
                } else {
                    self.rust_module_exists(&t.mod_path)
                };
                if keep {
                    push_unique(&mut out, t.into());
                }
            }
            return out;
        }

        let mut out = Vec::new();
        for imp in imports.iter().filter(in_scope) {
            if imp.kind != ImportKind::Glob || is_rust_stdlib_path(&imp.source_hint) {
                continue;
            }
            let targets =
                self.resolve_rust_simple_mod_targets(fidx, &imp.source_hint, inline_scope);
            let hybrid = targets
                .iter()
                .find(|t| t.has_inline_variant)
                .map(|h| h.child(mod_name));
            for t in targets.iter().filter(|t| !t.has_inline_variant) {
                let direct_child = join_slash(&t.mod_path, mod_name);
                let child_exists = self.rust_module_exists(&direct_child);
                if let Some(h) = hybrid.as_ref().filter(|_| child_exists) {
                    push_unique(&mut out, h.clone());
                    continue;
                }
                if child_exists {
                    push_unique(&mut out, ReexportedModTarget::at(direct_child));
                }
                for gfidx in self.rust_files_in(&t.mod_path, t.exp_root.as_deref()) {
                    let found = self.reexported_module_walk(gfidx, "", &mut lk.deeper());
                    match &hybrid {
                        Some(h) if !found.is_empty() => push_unique(&mut out, h.clone()),
                        Some(_) => {}
                        None => found.into_iter().for_each(|f| push_unique(&mut out, f)),
                    }
                }
            }
        }
        out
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
        if depth >= MAX_REEXPORT_DEPTH || self.rust_path_attr_names.is_empty() {
            return vec![SimpleModTarget::leaf(mod_path, exp_root)];
        }
        let segs = path_segs(&mod_path);
        for (sym_idx, _, mut split) in
            self.path_attr_splits(&segs, min_attr_seg, exp_root.as_deref())
        {
            let tail = segs[sym_idx + 1..].join("/");
            let has_inline = !split.inline_fidxs.is_empty();
            let mut out = Vec::new();
            if has_inline {
                // Preserve the unexpanded path with `min_attr_seg = sym_idx` and
                // `has_inline_variant = true` alongside the expanded file variants so
                // Pass 2 module re-exports and external-import checks see the file variants
                // while hybrid dispatches keep both file and inline variants.
                out.push(SimpleModTarget {
                    mod_path: mod_path.clone(),
                    exp_root: exp_root.clone(),
                    min_attr_seg: sym_idx,
                    has_inline_variant: true,
                });
            } else {
                split.add_default_variant();
            }
            for variant in &split.file_variants {
                let full = join_slash(variant, &tail);
                let sub_exp = if full == mod_path && !has_inline {
                    exp_root.clone()
                } else {
                    None
                };
                let subs = self.expand_rust_path_attr_targets(
                    full,
                    sub_exp,
                    seg_count(variant),
                    depth + 1,
                );
                extend_unique(&mut out, subs);
            }
            if !out.is_empty() {
                return out;
            }
        }
        vec![SimpleModTarget::leaf(mod_path, exp_root)]
    }

    /// `expand_rust_path_attr_targets` for the `::` path `rest` below the module directory `dir`.
    fn expand_below(
        &self,
        dir: &str,
        rest: &str,
        exp_root: Option<String>,
    ) -> Vec<SimpleModTarget> {
        self.expand_rust_path_attr_targets(join_path(dir, rest), exp_root, seg_count(dir), 0)
    }

    /// Resolves a Rust glob import prefix (like `inner`, `crate::inner`, `super`, `mycrate`)
    /// directly to all `SimpleModTarget` candidates without recursion, returning multiple entries
    /// when cfg-gated `#[path]` variants exist.
    ///
    /// Memoized at every depth: the result is a pure function of
    /// `(file_idx, hint, inline_scope)` and the immutable indexes (no `visited` set, no depth).
    fn resolve_rust_simple_mod_targets(
        &self,
        file_idx: usize,
        hint: &str,
        inline_scope: &str,
    ) -> Arc<[SimpleModTarget]> {
        let key = (file_idx, hint.to_string(), inline_scope.to_string());
        (self.rust_memos.simple_mods).get_or_compute(key, || {
            self.compute_simple_mod_targets(file_idx, hint, inline_scope)
                .into()
        })
    }

    fn compute_simple_mod_targets(
        &self,
        file_idx: usize,
        hint: &str,
        inline_scope: &str,
    ) -> Vec<SimpleModTarget> {
        let Some(rctx) = self.rust_contexts[file_idx].as_ref() else {
            return Vec::new();
        };
        let root = rctx.explicit_root_file.clone();
        if let Some(rest) = strip_keyword(hint, "crate") {
            return self.expand_below(&rctx.crate_dir, rest, root);
        }
        if let Some(rest) = strip_keyword(hint, "self") {
            // Inside an inline module, `self::` refers to a child inline module, not a top-level file.
            if !inline_scope.is_empty() {
                return Vec::new();
            }
            return self.expand_below(&rctx.child_mod_dir, rest, root);
        }
        let (super_count, rest) = count_leading_supers(hint);
        if super_count > 0 {
            let inline_depth = scope_segs(inline_scope).len();
            if super_count <= inline_depth {
                return Vec::new();
            }
            let base_dir = module_dir_above(&self.files[file_idx].path, super_count - inline_depth);
            return self.expand_below(&base_dir, rest, root);
        }
        let clean_hint = hint.strip_prefix("::").unwrap_or(hint);
        if clean_hint == hint {
            let (first_seg, rest_segs) = split_first(clean_hint);
            let scope_dir = join_path(&rctx.child_mod_dir, inline_scope);
            if let Some(entry) = self.rust_path_attr_entry(file_idx, inline_scope, first_seg) {
                let mut out = Vec::new();
                if entry.has_inline_variant {
                    out.push(SimpleModTarget {
                        mod_path: join_path(&scope_dir, clean_hint),
                        exp_root: root,
                        min_attr_seg: seg_count(&scope_dir),
                        has_inline_variant: true,
                    });
                }
                for variant in &entry.file_variants {
                    let path = join_path(variant, rest_segs);
                    let subs =
                        self.expand_rust_path_attr_targets(path, None, seg_count(variant), 1);
                    extend_unique(&mut out, subs);
                }
                return out;
            }
            let local = join_path(&scope_dir, clean_hint);
            if self.rust_module_exists(&local) {
                return self.expand_rust_path_attr_targets(local, root, seg_count(&scope_dir), 0);
            }
        }
        let (first, rest) = split_first(clean_hint);
        match self.rust_crates.get(first) {
            Some(mapped_src) => {
                self.expand_below(mapped_src, rest, self.crate_lib_root(mapped_src))
            }
            None => Vec::new(),
        }
    }

    /// Looks for `callee_name` (per `target`) in every file of every `(file_mod, inline_scope)`
    /// split of the module path `segs`, longest file module first.
    fn find_in_mod_path(
        &self,
        segs: &[&str],
        target: Target,
        explicit_root_file: Option<&str>,
        lk: &mut Lookup,
    ) -> Resolved {
        for (file_mod, inline_scope) in mod_splits(segs) {
            let mut tally = Tally::default();
            for fidx in self.rust_files_in(&file_mod, explicit_root_file) {
                let found = self.find_in_single_rust_file(fidx, &inline_scope, target, lk);
                tally.add(found, false);
            }
            let found = tally.finish();
            if !found.0.is_empty() {
                return found;
            }
        }
        nothing()
    }

    /// Finds `callee_name` (per `target`) in `inline_scope` of one file: a local definition, a
    /// named in-project import, or a definition reachable through the scope's glob imports.
    fn find_in_single_rust_file(
        &self,
        fidx: usize,
        inline_scope: &str,
        target: Target,
        lk: &mut Lookup,
    ) -> Resolved {
        let callee_name = lk.name;
        let key = (
            fidx,
            inline_scope.to_string(),
            target.visit_key(callee_name),
        );
        if !lk.visited.insert(key) {
            return nothing();
        }

        let local: Vec<usize> = self
            .named_in(fidx, callee_name)
            .iter()
            .copied()
            .filter(|&i| target.is_defined_in(&self.indexed[i], inline_scope))
            .collect();
        if !local.is_empty() || lk.depth >= MAX_REEXPORT_DEPTH {
            return (local, Confidence::Exact);
        }

        let scope_imports = || {
            let imports = &self.files[fidx].imports;
            imports
                .iter()
                .filter(|imp| imp.module_scope == inline_scope)
        };
        let mut tally = Tally::default();
        for imp in scope_imports().filter(|imp| imp.kind != ImportKind::Glob) {
            if let Some((path, name)) = target.import_path(imp, callee_name) {
                let found = self.resolve_rust_path(
                    fidx,
                    path,
                    inline_scope,
                    &mut lk.with(name, lk.depth + 1),
                );
                tally.add(found, false);
            }
        }
        if !tally.exact.is_empty() {
            return tally.finish();
        }

        // In Rust, a named external import in this scope shadows any glob in the same scope
        // (after local definitions and named in-project imports have been checked above).
        let bound_name = target.bound_name(callee_name);
        if self.scope_has_direct_external_named_import(fidx, inline_scope, bound_name) {
            return nothing();
        }

        // Pass 2: glob imports in `(fidx, inline_scope)`.
        // Fast path: check the project-wide index directly against this scope's glob targets
        // before recursing through every glob (turns 50-module mutual-glob scans from quadratic
        // into O(1) per call).
        let candidates = target.candidates(self, callee_name);
        let has_candidate = candidates.iter().any(|&i| target.admits(&self.indexed[i]));
        if !has_candidate && !self.rust_aliased_names.contains(bound_name) {
            return tally.finish();
        }

        let glob_targets: Vec<(&RawImport, Arc<[SimpleModTarget]>)> = scope_imports()
            .filter(|imp| imp.kind == ImportKind::Glob && !is_rust_stdlib_path(&imp.source_hint))
            .map(|imp| {
                let targets =
                    self.resolve_rust_simple_mod_targets(fidx, &imp.source_hint, inline_scope);
                (imp, targets)
            })
            .collect();

        let mut fast = Vec::new();
        let mut fast_multi = false;
        for &node_idx in candidates {
            let info = &self.indexed[node_idx];
            if !target.is_top_level(info) {
                continue;
            }
            let node_mod = normalize_module_path(info.file_path, LanguageFamily::Rust);
            let cand_ctx = self.rust_context_of(info.file_path);
            let mut matched = false;
            for (_, targets) in &glob_targets {
                if targets.iter().any(|t| t.has_inline_variant) {
                    continue;
                }
                if targets.iter().any(|t| {
                    t.mod_path == node_mod
                        && !skip_other_crate_root(info.file_path, cand_ctx, t.exp_root.as_deref())
                }) {
                    matched = true;
                    fast_multi |= targets.len() > 1;
                }
            }
            if matched {
                fast.push(node_idx);
            }
        }
        if !fast.is_empty() {
            let conf = if fast_multi {
                Confidence::Heuristic
            } else {
                Confidence::Exact
            };
            return (fast, conf);
        }

        // Fallback: multi-hop glob chains or aliased re-exports inside globbed modules.
        for (imp, _) in glob_targets {
            let path = target.glob_path(&imp.source_hint);
            let found = self.resolve_rust_path(fidx, &path, inline_scope, &mut lk.deeper());
            tally.add(found, false);
        }
        tally.finish()
    }

    fn find_in_same_file_rust_scope(
        &self,
        file_idx: usize,
        base_scope: &str,
        rest: &str,
        lk: &mut Lookup,
    ) -> Resolved {
        let found = self.find_in_single_rust_file(
            file_idx,
            &join_colons(base_scope, rest),
            Target::Function,
            lk,
        );
        if !found.0.is_empty() || rest.is_empty() {
            return found;
        }
        let (mod_sub, type_name) = split_mod_and_type(rest);
        self.find_in_single_rust_file(
            file_idx,
            &join_colons(base_scope, mod_sub),
            Target::Method(type_name),
            lk,
        )
    }

    fn rust_module_exists(&self, module_path: &str) -> bool {
        rust_mod_exists_in(self.by_module_path, self.by_file_path, module_path)
    }

    /// Whether `path` names something in the project rather than an external crate.
    fn is_in_project_path(&self, fidx: usize, path: &str, scope: &str) -> bool {
        is_rust_relative_or_crate_path(path)
            || self.rust_unprefixed_path_is_local(fidx, path, scope, &mut HashSet::default())
            || self.is_known_rust_crate_path(path)
    }

    /// Resolves Rust `use` statements strictly inside `caller_mod_scope` (in Rust, child `mod` blocks
    /// do not inherit parent `use` bindings). Checks named imports first, then glob imports for both
    /// unqualified calls (`go()`) and qualified calls (`Client::new()`, `api::Client::new()`).
    pub(super) fn resolve_rust_imports_in_scope(
        &self,
        file_idx: usize,
        call: &RawCall,
        caller_mod_scope: &str,
    ) -> ImportLookup {
        let callee = call.callee_name.as_str();
        let scope_imports = || {
            let imports = &self.files[file_idx].imports;
            imports
                .iter()
                .filter(|imp| imp.module_scope == caller_mod_scope)
        };

        // Resolves `path::name` for one named import; `retry_parent` also looks for an external
        // re-export of the path's last segment.
        let follow = |path: &str, name: &str, retry_parent: bool| {
            if is_rust_stdlib_path(path) {
                return Followed::External;
            }
            if !self.is_in_project_path(file_idx, path, caller_mod_scope) {
                let is_external =
                    callee.ends_with('!') || !is_rust_proc_macro_crate(crate_name(path));
                return if is_external {
                    Followed::External
                } else {
                    Followed::Ignored
                };
            }
            let found = self.resolve_rust_path(
                file_idx,
                path,
                caller_mod_scope,
                &mut Lookup::new(name, &mut HashSet::default()),
            );
            if !found.0.is_empty() {
                return Followed::Project(found);
            }
            let mut ext_visited = HashSet::default();
            let is_ext_reexport = self.glob_target_has_external_import(
                file_idx,
                path,
                caller_mod_scope,
                &mut Lookup::new(name, &mut ext_visited),
            ) || retry_parent
                && path.rsplit_once("::").is_some_and(|(parent, sym)| {
                    self.glob_target_has_external_import(
                        file_idx,
                        parent,
                        caller_mod_scope,
                        &mut Lookup::new(sym, &mut ext_visited),
                    )
                });
            if is_ext_reexport {
                Followed::External
            } else {
                Followed::Project(nothing())
            }
        };

        // Pass A: named imports in `caller_mod_scope`.
        let mut tally = Tally::default();
        let mut matched_external_import = false;
        let mut matched_project_import = false;
        for imp in scope_imports().filter(|imp| imp.kind != ImportKind::Glob) {
            let followed = match call.qualifier.as_deref() {
                None if !call.is_method_call && imp.local_name == callee => {
                    let Some((parent_mod, _)) = imp.source_hint.rsplit_once("::") else {
                        continue;
                    };
                    let target_name = imp.imported_name.as_deref().unwrap_or(callee);
                    follow(parent_mod, target_name, false)
                }
                Some(qual) if !qual.starts_with("::") && split_first(qual).0 == imp.local_name => {
                    if is_rust_stdlib_path(&imp.source_hint) {
                        Followed::External
                    } else {
                        // `qual` starts with the name this import binds.
                        let expanded =
                            format!("{}{}", imp.source_hint, &qual[imp.local_name.len()..]);
                        follow(&expanded, callee, true)
                    }
                }
                _ => continue,
            };
            match followed {
                Followed::External => matched_external_import = true,
                Followed::Project(found) => {
                    matched_project_import = true;
                    tally.add(found, false);
                }
                Followed::Ignored => {}
            }
        }
        if let Some(found) = tally.into_lookup() {
            return found;
        }
        if matched_project_import {
            return ImportLookup::NotImported;
        }
        if matched_external_import {
            return ImportLookup::ExternalImport;
        }

        // Pass B: glob imports in `caller_mod_scope` (handles both `go()` and `Client::new()`).
        // Resolve exact project definitions FIRST (e.g. `use std::env; fn env() {}` resolves to `fn env`),
        // then check recursively whether the glob target imports `sym` from an external crate
        // so external imports are not hijacked by heuristic fallbacks.
        let qualifier = match call.qualifier.as_deref() {
            None if !call.is_method_call => None,
            Some(q) if !q.starts_with("::") => Some(q),
            _ => return ImportLookup::NotImported,
        };
        let sym = qualifier.map_or(callee, |q| split_first(q).0);
        let mut tally = Tally::default();
        let mut glob_saw_external = false;
        let mut glob_visited = HashSet::default();
        let mut ext_visited = HashSet::default();
        let mut resolving = Lookup::new(callee, &mut glob_visited);
        let mut ext_lookup = Lookup::new(sym, &mut ext_visited);
        for imp in scope_imports() {
            if imp.kind != ImportKind::Glob || is_rust_stdlib_path(&imp.source_hint) {
                continue;
            }
            let glob_qual = match qualifier {
                None => imp.source_hint.clone(),
                Some(q) => format!("{}::{q}", imp.source_hint),
            };
            let found =
                self.resolve_rust_path(file_idx, &glob_qual, caller_mod_scope, &mut resolving);
            if !found.0.is_empty() {
                tally.add(found, false);
            } else if self.glob_target_has_external_import(
                file_idx,
                &imp.source_hint,
                caller_mod_scope,
                &mut ext_lookup,
            ) {
                glob_saw_external = true;
            }
        }
        match tally.into_lookup() {
            Some(found) => found,
            None if glob_saw_external => ImportLookup::ExternalImport,
            None => ImportLookup::NotImported,
        }
    }

    /// Whether a glob import of `glob_source` in `caller_mod_scope` leads to an external import
    /// of `sym`.
    fn glob_target_has_external_import(
        &self,
        file_idx: usize,
        glob_source: &str,
        caller_mod_scope: &str,
        lk: &mut Lookup,
    ) -> bool {
        if lk.depth >= MAX_REEXPORT_DEPTH || !self.is_imported_rust_name(lk.name) {
            return false;
        }
        // Case 1: `use super::*;` inside an inline `mod` -> inspect parent scope in the same file.
        let (super_count, rest) = count_leading_supers(glob_source);
        let inline_parts = scope_segs(caller_mod_scope);
        if super_count > 0 && super_count <= inline_parts.len() {
            let parent_scope = inline_parts[..inline_parts.len() - super_count].join("::");
            let target_scope = join_colons(&parent_scope, rest);
            return self.scope_has_external_named_import(file_idx, &target_scope, &mut lk.deeper());
        }
        // Case 2: inline sibling/child module in the same file (`use prelude::*;` or `use self::prelude::*;`).
        let inline_rel = glob_source.strip_prefix("self::").unwrap_or(glob_source);
        if !inline_rel.is_empty() && !is_rust_relative_or_crate_path(inline_rel) {
            let inline_target = join_colons(caller_mod_scope, inline_rel);
            if self.files[file_idx]
                .imports
                .iter()
                .any(|i| i.module_scope == inline_target)
                && self.scope_has_external_named_import(file_idx, &inline_target, &mut lk.deeper())
            {
                return true;
            }
        }
        // Case 3: file-based or file+inline-scope target (`use crate::prelude::*;`, `use crate::app::prelude::*;`,
        // file-based `use super::*;`, or workspace crate prelude).
        let targets = self.resolve_rust_simple_mod_targets(file_idx, glob_source, caller_mod_scope);
        targets.iter().any(|target| {
            let segs = path_segs(&target.mod_path);
            let found = mod_splits(&segs).any(|(file_mod, inline_scope)| {
                self.rust_files_in(&file_mod, target.exp_root.as_deref())
                    .any(|tfidx| {
                        self.scope_has_external_named_import(tfidx, &inline_scope, &mut lk.deeper())
                    })
            });
            found
        })
    }

    /// Whether `scope` of `fidx` imports `sym` from an external crate (and defines no item of
    /// that name itself), without following re-exports.
    fn scope_has_direct_external_named_import(&self, fidx: usize, scope: &str, sym: &str) -> bool {
        let file = &self.files[fidx];
        // Local type/trait/function definitions in this scope take precedence over external imports
        // (e.g. `use std::env; fn env() {}`, or a local `struct`/`trait` paired with a derive macro).
        if declares_type_in(file, scope, sym)
            || self
                .named_in(fidx, sym)
                .iter()
                .any(|&i| Target::Function.is_defined_in(&self.indexed[i], scope))
        {
            return false;
        }

        let mut saw_external = false;
        for imp in &file.imports {
            if imp.module_scope != scope || imp.kind == ImportKind::Glob || imp.local_name != sym {
                continue;
            }
            let (check_path, _) = imp
                .source_hint
                .rsplit_once("::")
                .unwrap_or((&imp.source_hint, ""));
            if is_rust_stdlib_path(check_path) {
                saw_external = true;
            } else if self.is_in_project_path(fidx, check_path, scope) {
                // An explicit in-project named import exists in this scope (e.g. `pub use zeroable::Zeroable`
                // alongside `pub use probe_derive::Zeroable`), so do not suppress it as external.
                return false;
            } else if !is_rust_proc_macro_crate(crate_name(check_path)) {
                // Proc-macro / derive crates live strictly in the macro namespace and cannot shadow
                // types, traits, or functions re-exported via a sibling glob (`pub use zeroable::*; pub use bytemuck_derive::Zeroable;`).
                saw_external = true;
            }
        }
        saw_external
    }

    /// Whether `scope` of `fidx` imports `lk.name` from an external crate, directly or through
    /// in-project re-exports and glob imports. Only top-level queries (`depth == 0`, fresh
    /// `visited`) are memoized: a deeper result depends on what `visited` already pruned.
    fn scope_has_external_named_import(&self, fidx: usize, scope: &str, lk: &mut Lookup) -> bool {
        let sym = lk.name;
        if !self.is_imported_rust_name(sym) {
            return false;
        }
        let depth = lk.depth;
        let key = (fidx, scope.to_string(), sym.to_string());
        if depth == 0 {
            if let Some(&cached) = self.external_import_cache.borrow().get(&key) {
                return cached;
            }
        }
        if !lk.visited.insert(key.clone()) {
            return false;
        }
        let result = self.scope_has_direct_external_named_import(fidx, scope, sym)
            || depth < MAX_REEXPORT_DEPTH && {
                let in_scope = || {
                    let imports = &self.files[fidx].imports;
                    imports.iter().filter(|imp| imp.module_scope == scope)
                };
                // Named in-project re-exports (e.g. `a.rs` has `pub use crate::b::Command`, `b.rs` has `pub use clap::Command`).
                in_scope()
                    .filter(|imp| imp.kind != ImportKind::Glob && imp.local_name == sym)
                    .any(|imp| {
                        let orig = imp.imported_name.as_deref().unwrap_or(sym);
                        imp.source_hint.rsplit_once("::").is_some_and(|(parent, _)| {
                            !is_rust_stdlib_path(parent)
                                && self.glob_target_has_external_import(
                                    fidx,
                                    parent,
                                    scope,
                                    &mut lk.with(orig, depth + 1),
                                )
                        })
                    })
                    // Nested glob imports (e.g. `use crate::prelude::*;` or `mod unix { use super::*; }`).
                    || in_scope()
                        .filter(|imp| {
                            imp.kind == ImportKind::Glob && !is_rust_stdlib_path(&imp.source_hint)
                        })
                        .any(|imp| {
                            self.glob_target_has_external_import(
                                fidx,
                                &imp.source_hint,
                                scope,
                                lk,
                            )
                        })
            };
        if depth == 0 {
            self.external_import_cache.borrow_mut().insert(key, result);
        }
        result
    }
}

pub(super) fn find_rust_type_home_scope(
    file: &ExtractedFile,
    caller_mod_scope: &str,
    container: &str,
) -> Option<String> {
    // The innermost enclosing scope (`a::b`, `a`, then the file root) that defines `container`.
    std::iter::successors(Some(caller_mod_scope), |scope| {
        (!scope.is_empty()).then(|| scope.rsplit_once("::").map_or("", |(parent, _)| parent))
    })
    .find(|&scope| declares_type_in(file, scope, container))
    .map(str::to_string)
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

pub(super) fn rust_mod_exists_in(
    by_module_path: &HashMap<(LanguageFamily, String), Vec<usize>>,
    by_file_path: &HashMap<String, usize>,
    module_path: &str,
) -> bool {
    let key = (LanguageFamily::Rust, module_path.to_string());
    if by_module_path.contains_key(&key) {
        return true;
    }
    // One buffer for both file spellings.
    let mut file = key.1;
    file.push_str(".rs");
    if by_file_path.contains_key(&file) {
        return true;
    }
    file.truncate(module_path.len());
    file.push_str("/mod.rs");
    by_file_path.contains_key(&file)
}

pub(super) fn is_rust_stdlib_path(path: &str) -> bool {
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

pub(super) fn resolve_relative_rust_path_attr(base_dir: &str, attr_path: &str) -> String {
    let mut segs = path_segs(base_dir);
    let attr_path = attr_path.replace('\\', "/");
    for part in attr_path.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                segs.pop();
            }
            other => segs.push(other),
        }
    }
    normalize_module_path(&segs.join("/"), LanguageFamily::Rust)
}

pub(super) fn is_rust_relative_or_crate_path(path: &str) -> bool {
    ["self", "super", "crate"]
        .iter()
        .any(|keyword| strip_keyword(path, keyword).is_some())
}

fn count_leading_supers(qual: &str) -> (usize, &str) {
    let mut count = 0;
    let mut rest = qual;
    while let Some(after) = strip_keyword(rest, "super") {
        count += 1;
        rest = after;
    }
    (count, rest)
}

/// The module directory of `file_path` with its last `ups` segments removed.
fn module_dir_above(file_path: &str, ups: usize) -> String {
    let norm_path = normalize_module_path(file_path, LanguageFamily::Rust);
    let mut dir_segs = path_segs(&norm_path);
    dir_segs.truncate(dir_segs.len().saturating_sub(ups));
    dir_segs.join("/")
}

/// The `#[path]` variants found for one `(file_mod, inline_scope)` split of a module path.
#[derive(Default)]
struct AttrSplit {
    first_fidx: usize,
    file_variants: Vec<String>,
    inline_fidxs: Vec<usize>,
    /// The module path the segment has when it carries no `#[path]`.
    default_here: String,
    /// Another file of the same module has no `#[path]` and the `default_here` file exists.
    plain_other_root: bool,
}

impl AttrSplit {
    fn add_default_variant(&mut self) {
        if self.plain_other_root && !self.file_variants.contains(&self.default_here) {
            self.file_variants.push(self.default_here.clone());
        }
    }
}

fn split_mod_and_type(path: &str) -> (&str, &str) {
    match path.rsplit_once("::") {
        Some((m, t)) => (m, t),
        None => ("", path),
    }
}
