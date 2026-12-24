use super::*;
use std::iter::once;
use std::sync::OnceLock;

impl<'a> ResolverCtx<'a> {
    /// Definitions called `name` that `file_idx` can see: the exported ones of every `reachable`
    /// file, plus all of its own when `with_own`.
    fn ccpp_visible<'s>(
        &'s self,
        file_idx: usize,
        reachable: &'s [usize],
        with_own: bool,
        name: &'s str,
    ) -> impl Iterator<Item = (usize, &'a IndexedNode)> + 's {
        let own = if with_own {
            self.named_in(file_idx, name)
        } else {
            &[]
        };
        let exported = self
            .named_in_files(LanguageFamily::CCpp, reachable, name)
            .filter(|&i| self.indexed[i].is_exported);
        own.iter()
            .copied()
            .chain(exported)
            .map(|i| (i, &self.indexed[i]))
    }

    pub(super) fn same_file_ccpp_constructor(
        &self,
        file_idx: usize,
        class_name: &str,
    ) -> Vec<usize> {
        self.methods_in(file_idx, class_name, class_name).collect()
    }

    pub(super) fn resolve_ccpp_member_call(
        &self,
        file_idx: usize,
        callee_name: &str,
        container: &str,
    ) -> Vec<usize> {
        let own: Vec<usize> = self.methods_in(file_idx, callee_name, container).collect();
        if !own.is_empty() {
            return own;
        }
        let reachable = self.ccpp_included_files(file_idx);
        self.named_in_files(LanguageFamily::CCpp, reachable, callee_name)
            .filter(|&i| self.indexed[i].is_method_of(container))
            .collect()
    }

    /// All project C/C++ header and paired implementation files reachable from `file_idx` via
    /// `#include "..."` (up to depth 4) plus same-stem header/source pairs (`foo.cpp` <-> `foo.hpp`).
    pub(super) fn ccpp_included_files(&self, file_idx: usize) -> &'a [usize] {
        self.includes.reachable(file_idx)
    }

    /// Splits `file`'s `using` declarations into `using namespace` targets and the definitions that
    /// `using ns::name;` brings in for a call to `name` (skipped unless `match_symbols`).
    fn ccpp_usings<'f>(
        &self,
        file_idx: usize,
        file: &'f ExtractedFile,
        reachable: &[usize],
        name: &str,
        match_symbols: bool,
    ) -> Usings<'f> {
        let mut usings = Usings::default();
        for imp in file.imports.iter().filter(|imp| imp.relative_dots == 0) {
            if imp.kind == ImportKind::Glob {
                usings.namespaces.push(&imp.source_hint);
            } else if match_symbols && imp.kind == ImportKind::Symbol && imp.local_name == name {
                if imp.source_hint == "std" || imp.source_hint.starts_with("std::") {
                    usings.std_symbol = true;
                    continue;
                }
                let qualified = format!("{}::{name}", imp.source_hint);
                let ctor = format!("{qualified}::{name}");
                for (i, info) in self.ccpp_visible(file_idx, reachable, true, name) {
                    if info.qualified_name == qualified || info.qualified_name == ctor {
                        usings.symbols.push(i);
                    }
                }
            }
        }
        usings
    }

    pub(super) fn resolve_ccpp_unqualified_in_scopes(&self, site: &CallSite) -> ImportLookup {
        let (file_idx, call) = (site.file_idx, site.call);
        let reachable = self.ccpp_included_files(file_idx);
        let name = call.callee_name.as_str();
        let usings = self.ccpp_usings(file_idx, site.file, reachable, name, true);
        if !usings.symbols.is_empty() {
            return lookup_result(usings.symbols, false);
        }

        // Walk enclosing namespaces innermost -> global; at EACH scope check same-file first
        // and then included headers BEFORE moving outward to the parent/global scope.
        for scope in ccpp_scope_chain(site.mod_scope) {
            let same = self.same_file_in_exact_scope(file_idx, call, scope);
            if !same.is_empty() {
                return lookup_result(same, false);
            }
            let in_headers = self.ccpp_free_fns(file_idx, reachable, false, name, |ns| ns == scope);
            if !in_headers.is_empty() {
                return lookup_result(in_headers, false);
            }
        }

        // `using namespace ...;` across same file and included headers.
        let in_namespaces = self.ccpp_free_fns(file_idx, reachable, true, name, |ns| {
            usings.namespaces.contains(&ns)
        });
        lookup_result(in_namespaces, usings.std_symbol)
    }

    /// Non-method, non-nested functions called `name` in namespaces accepted by `in_namespace`,
    /// among the definitions `file_idx` can see (see `ccpp_visible`).
    fn ccpp_free_fns(
        &self,
        file_idx: usize,
        reachable: &[usize],
        with_own: bool,
        name: &str,
        in_namespace: impl Fn(&str) -> bool,
    ) -> Vec<usize> {
        self.ccpp_visible(file_idx, reachable, with_own, name)
            .filter(|(_, info)| info.is_package_level() && in_namespace(&info.module_scope))
            .map(|(i, _)| i)
            .collect()
    }

    pub(super) fn resolve_ccpp_imports(&self, site: &CallSite) -> ImportLookup {
        let (file_idx, call, caller_mod_scope) = (site.file_idx, site.call, site.mod_scope);
        let reachable = self.ccpp_included_files(file_idx);
        let name = call.callee_name.as_str();
        let plain_call = call.qualifier.is_none() && !call.is_method_call;
        let usings = self.ccpp_usings(file_idx, site.file, reachable, name, plain_call);
        let mut exact = usings.symbols;

        if call.is_constructor_call {
            let qualifier = call
                .qualifier
                .as_deref()
                .map(|q| q.strip_prefix("::").unwrap_or(q));
            let own = self.named_in(file_idx, name).iter().copied();
            for i in own.chain(self.named_in_files(site.family, reachable, name)) {
                let info = &self.indexed[i];
                if info.is_method_of(name) && qualifier.is_none_or(|qual| in_qualifier(info, qual))
                {
                    exact.push(i);
                }
            }
        } else if plain_call {
            // Walk outward through enclosing namespaces (`mN::detail` -> `mN` -> `""`), then `using namespace`.
            let scopes: Vec<&str> = ccpp_scope_chain(caller_mod_scope).collect();
            for scope in &scopes {
                exact.extend(
                    self.ccpp_free_fns(file_idx, reachable, false, name, |ns| ns == *scope),
                );
                if !exact.is_empty() {
                    break;
                }
            }
            if exact.is_empty() {
                exact = self.ccpp_free_fns(file_idx, reachable, false, name, |ns| {
                    usings.namespaces.contains(&ns)
                });
            }
            // Value-style C++ construction without `new` (`Foo(1)`).
            if exact.is_empty() {
                for i in self.named_in_files(site.family, reachable, name) {
                    let info = &self.indexed[i];
                    let ns = info.module_scope.as_str();
                    if info.is_method_of(name)
                        && (scopes.contains(&ns) || usings.namespaces.contains(&ns))
                    {
                        exact.push(i);
                    }
                }
            }
        } else if let (Some(raw_qual), false) = (call.qualifier.as_deref(), call.is_method_call) {
            let is_abs_global = raw_qual.starts_with("::");
            let qual = raw_qual.strip_prefix("::").unwrap_or(raw_qual);
            // Relative qualifiers (`b::g()` inside `namespace a::c`) walk enclosing scopes
            // (`a::c::b::g`, `a::b::g`, `b::g`) from innermost to outermost; global-rooted
            // `::b::g()` searches only `b::g`.
            let prefixes: Vec<&str> = if is_abs_global {
                vec![""]
            } else {
                ccpp_scope_chain(caller_mod_scope).collect()
            };
            for prefix in prefixes {
                let expected = if prefix.is_empty() {
                    format!("{qual}::{name}")
                } else {
                    format!("{prefix}::{qual}::{name}")
                };
                for (i, info) in self.ccpp_visible(file_idx, reachable, true, name) {
                    if info.qualified_name == expected {
                        exact.push(i);
                    }
                }
                if !exact.is_empty() {
                    break;
                }
            }
            if exact.is_empty() {
                let qual_leaf = qual.rsplit("::").next().unwrap_or(qual);
                for (i, info) in self.ccpp_visible(file_idx, reachable, true, name) {
                    let is_method = info.kind == SymbolKind::Method;
                    if (is_method && info.container.as_deref() == Some(qual_leaf))
                        || (!is_method && info.module_scope == qual)
                        || (info.is_method_of(name) && in_qualifier(info, qual))
                    {
                        exact.push(i);
                    }
                }
            }
        }

        lookup_result(exact, usings.std_symbol)
    }

    /// Explicit global-scope call (`::reset()`, `::close(fd)`, `::W(1)`): skips class members and
    /// enclosing namespaces and searches only global free functions and global constructors.
    pub(super) fn resolve_ccpp_global_call(&self, site: &CallSite) -> Resolution {
        let (call, file_idx) = (site.call, site.file_idx);
        let name = call.callee_name.as_str();
        let reachable = self.ccpp_included_files(file_idx);
        if !call.is_constructor_call {
            if let Some(found) = exact(self.same_file_in_exact_scope(file_idx, call, "")) {
                return found;
            }
            let header_fns = reachable
                .iter()
                .flat_map(|&f| self.package_level_named(f, name));
            let header_fns = header_fns.filter(|&i| {
                let info = &self.indexed[i];
                info.is_exported && info.module_scope.is_empty()
            });
            if let Some(found) = exact(header_fns.collect()) {
                return found;
            }
        }
        // Global-scope constructor (`::W(1)` or `new ::W(1)`) in this file or its headers.
        let ctors = std::iter::once(file_idx).chain(reachable.iter().copied());
        let ctors = ctors.flat_map(|f| self.methods_in(f, name, name).map(move |i| (f, i)));
        let ctors = ctors.filter(|&(f, i)| {
            let info = &self.indexed[i];
            info.module_scope.is_empty() && (info.is_exported || f == file_idx)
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
                let is_ctor = info.is_method_of(name);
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
        external_import()
    }
}

/// `Matched` when `hits` is non-empty, else `ExternalImport` for a `using std::name;`, else `NotImported`.
fn lookup_result(hits: Vec<usize>, std_symbol: bool) -> ImportLookup {
    if !hits.is_empty() {
        ImportLookup::Matched(tag_matches(hits, Confidence::Exact))
    } else if std_symbol {
        ImportLookup::ExternalImport
    } else {
        ImportLookup::NotImported
    }
}

/// What a file's non-relative (`using`) imports contribute to resolving a call.
#[derive(Default)]
struct Usings<'f> {
    /// `using namespace ns;` targets.
    namespaces: Vec<&'f str>,
    /// Definitions named by a matching `using ns::name;`.
    symbols: Vec<usize>,
    /// The call matched a `using std::name;`.
    std_symbol: bool,
}

/// Whether `info` lives in namespace `qual` or in a scope nested below it.
fn in_qualifier(info: &IndexedNode, qual: &str) -> bool {
    info.module_scope == qual
        || info
            .qualified_name
            .strip_prefix(qual)
            .is_some_and(|rest| rest.starts_with("::"))
}

/// C++ enclosing namespace scopes from innermost to outermost, ending with `""` (global).
pub(super) fn ccpp_scope_chain(scope: &str) -> impl Iterator<Item = &str> {
    std::iter::successors(Some(scope), |s| {
        s.rsplit_once("::").map(|(parent, _)| parent)
    })
    .take_while(|s| !s.is_empty())
    .chain(once(""))
}

/// C/C++ files by path stem, by basename stem and by file name, plus the memoized include walks.
#[derive(Default)]
pub(super) struct CcppFiles {
    pub(super) by_stem: HashMap<String, Vec<usize>>,
    pub(super) by_basename_stem: HashMap<String, Vec<usize>>,
    pub(super) by_filename: HashMap<String, Vec<usize>>,
    /// Per file, `IncludeIndex::reachable`, filled on first use.
    reachable: Vec<OnceLock<Box<[usize]>>>,
}

impl CcppFiles {
    pub(super) fn new(file_count: usize) -> Self {
        CcppFiles {
            reachable: (0..file_count).map(|_| OnceLock::new()).collect(),
            ..Default::default()
        }
    }
}

/// Everything needed to follow C/C++ `#include "..."` edges.
#[derive(Clone, Copy)]
pub(super) struct IncludeIndex<'a> {
    files: &'a [ExtractedFile],
    by_file_path: &'a HashMap<String, usize>,
    ccpp: &'a CcppFiles,
}

impl<'a> IncludeIndex<'a> {
    pub(super) fn new(files: &'a [ExtractedFile], paths: &'a PathIndexes) -> Self {
        IncludeIndex {
            files,
            by_file_path: &paths.by_file_path,
            ccpp: &paths.ccpp,
        }
    }

    /// Files reachable from `start`, as `walk` visits them with its include-graph mode.
    fn reachable(&self, start: usize) -> &'a [usize] {
        self.ccpp.reachable[start].get_or_init(|| {
            let mut reachable = Vec::new();
            self.walk(start, true, |fidx| {
                reachable.push(fidx);
                false
            });
            reachable.sort_unstable();
            reachable.into()
        })
    }

    /// Whether `class_name` is declared as a class/struct/union in `class_scope` inside `file_idx`,
    /// its paired same-stem header, or its transitively `#include "..."`d headers (so an unrelated
    /// `namespace Foo` elsewhere never reclassifies `Foo::method` into a free function, and an
    /// unrelated `gui::util` class never blocks `app::util::run`).
    pub(super) fn declares_class(
        &self,
        file_idx: usize,
        class_scope: &str,
        class_name: &str,
    ) -> bool {
        let declares = |fidx: usize| declares_type_in(&self.files[fidx], class_scope, class_name);
        declares(file_idx) || self.walk(file_idx, false, declares)
    }

    /// Files paired with `fidx`: same-path-stem siblings (`foo.c` <-> `foo.h`) or, when there are
    /// none, files with the same basename stem in a split `include/foo.h` + `src/foo.c` layout.
    fn paired(&self, fidx: usize) -> impl Iterator<Item = usize> + 'a {
        let path = &self.files[fidx].path;
        let same_stem = self.ccpp.by_stem.get(strip_extension(path));
        let candidates = match same_stem.filter(|c| c.iter().any(|&f| f != fidx)) {
            Some(siblings) => siblings.as_slice(),
            None => Path::new(path)
                .file_stem()
                .and_then(|stem| stem.to_str())
                .and_then(|stem| self.ccpp.by_basename_stem.get(stem))
                .filter(|c| c.len() <= 4)
                .map_or(&[][..], Vec::as_slice),
        };
        candidates.iter().copied().filter(move |&f| f != fidx)
    }

    /// Project files that `#include "header"` in `including` can name: relative to its directory,
    /// else the project root, `include/` or `src/`, else any file whose path ends with the header.
    /// A root/`include/`/`src/` match yields only the first one when `first_only` is set.
    fn header(&self, including: &str, header: &str, first_only: bool) -> Vec<usize> {
        let clean = header.replace('\\', "/");
        let mut rel: Vec<&str> = including.split('/').filter(|s| !s.is_empty()).collect();
        rel.pop(); // drop the filename
        let stays_inside = clean.split('/').all(|part| match part {
            "" | "." => true,
            ".." => rel.pop().is_some(),
            other => {
                rel.push(other);
                true
            }
        });
        if stays_inside {
            if let Some(&fidx) = self.by_file_path.get(&rel.join("/")) {
                return vec![fidx];
            }
        }

        let trimmed = clean.trim_start_matches("./");
        let mut hits: Vec<usize> = [
            trimmed.to_string(),
            format!("include/{trimmed}"),
            format!("src/{trimmed}"),
        ]
        .iter()
        .filter_map(|path| self.by_file_path.get(path).copied())
        .collect();
        if first_only {
            hits.truncate(1);
        }
        if !hits.is_empty() {
            return hits;
        }

        // Nested subprojects (e.g. `foo/include/bar/baz.h`), via the filename index.
        let suffix = format!("/{trimmed}");
        let by_name = Path::new(trimmed)
            .file_name()
            .and_then(|name| name.to_str())
            .and_then(|name| self.ccpp.by_filename.get(name));
        by_name
            .into_iter()
            .flatten()
            .copied()
            .filter(|&fidx| self.files[fidx].path.ends_with(&suffix))
            .collect()
    }

    /// Calls `visit` on every file reachable from `start` through paired files and `#include "..."`
    /// edges (breadth first, `MAX_REEXPORT_DEPTH` deep), each once and in discovery order; stops
    /// and returns true as soon as `visit` does. With `with_impls` (the include-graph mode), the
    /// first match of an ambiguous header wins and each header's paired implementation files are
    /// visited too, without following their includes.
    fn walk(&self, start: usize, with_impls: bool, mut visit: impl FnMut(usize) -> bool) -> bool {
        let mut seen = HashSet::from([start]);
        let mut queue = vec![(start, 0)];
        for fidx in self.paired(start) {
            if seen.insert(fidx) {
                if visit(fidx) {
                    return true;
                }
                queue.push((fidx, 1));
            }
        }
        let mut head = 0;
        while head < queue.len() {
            let (curr, depth) = queue[head];
            head += 1;
            if depth >= MAX_REEXPORT_DEPTH {
                continue;
            }
            let file = &self.files[curr];
            for imp in &file.imports {
                if imp.kind != ImportKind::Glob || imp.relative_dots == 0 {
                    continue;
                }
                for header in self.header(&file.path, &imp.source_hint, with_impls) {
                    if seen.insert(header) {
                        if visit(header) {
                            return true;
                        }
                        queue.push((header, depth + 1));
                    }
                    if with_impls {
                        for impl_fidx in self.paired(header) {
                            if seen.insert(impl_fidx) && visit(impl_fidx) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        false
    }
}

/// C standard library functions that are never project definitions (sorted for binary search).
#[rustfmt::skip]
const C_STDLIB_FNS: &[&str] = &[
    "abort", "assert", "atexit", "atof", "atoi", "atol", "bsearch", "calloc", "exit", "fclose",
    "fflush", "fgets", "fopen", "fprintf", "fputs", "fread", "free", "fscanf", "fseek", "ftell",
    "fwrite", "getchar", "getenv", "malloc", "memchr", "memcmp", "memcpy", "memmove", "memset",
    "offsetof", "perror", "printf", "putchar", "puts", "qsort", "realloc", "scanf", "sizeof",
    "snprintf", "sprintf", "sscanf", "strcat", "strchr", "strcmp", "strcpy", "strdup", "strlen",
    "strncat", "strncmp", "strncpy", "strnlen", "strrchr", "strstr", "strtod", "strtok",
    "strtol", "strtoul", "system", "vfprintf", "vprintf", "vsnprintf", "vsprintf",
];

pub(super) fn is_c_stdlib_fn(name: &str) -> bool {
    C_STDLIB_FNS.binary_search(&name).is_ok()
}

#[cfg(test)]
mod tests {
    #[test]
    fn c_stdlib_table_is_sorted() {
        assert!(super::C_STDLIB_FNS.windows(2).all(|w| w[0] < w[1]));
    }
}
