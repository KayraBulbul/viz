use super::*;
use std::iter::once;

impl<'a> ResolverCtx<'a> {
    /// Methods called `name` of class `class` defined in file `fidx`, in source order.
    fn ccpp_methods_in<'s>(
        &'s self,
        fidx: usize,
        name: &str,
        class: &'s str,
    ) -> impl Iterator<Item = usize> + 's {
        let indexed = self.indexed;
        let methods = self.named_in(fidx, name).iter().copied();
        methods.filter(move |&i| is_method_of(&indexed[i], class))
    }

    /// Definitions called `name` in `files` that `file_idx` can see: all of its own, and the
    /// exported ones of every other file.
    fn ccpp_visible<'s>(
        &'s self,
        file_idx: usize,
        files: impl Iterator<Item = usize> + 's,
        name: &'s str,
    ) -> impl Iterator<Item = (usize, &'a IndexedNode)> + 's {
        files.flat_map(move |fidx| {
            self.named_in(fidx, name)
                .iter()
                .map(|&i| (i, &self.indexed[i]))
                .filter(move |(_, info)| fidx == file_idx || info.is_exported)
        })
    }

    pub(super) fn same_file_ccpp_constructor(
        &self,
        file_idx: usize,
        class_name: &str,
    ) -> Vec<usize> {
        self.ccpp_methods_in(file_idx, class_name, class_name)
            .collect()
    }

    pub(super) fn resolve_ccpp_member_call(
        &self,
        file_idx: usize,
        callee_name: &str,
        container: &str,
    ) -> Vec<usize> {
        let own: Vec<usize> = self
            .ccpp_methods_in(file_idx, callee_name, container)
            .collect();
        if !own.is_empty() {
            return own;
        }
        let included = self.ccpp_included_files(file_idx);
        included
            .into_iter()
            .flat_map(|fidx| self.ccpp_methods_in(fidx, callee_name, container))
            .collect()
    }

    fn includes(&self) -> IncludeIndex<'a> {
        IncludeIndex {
            files: self.files,
            by_file_path: self.by_file_path,
            by_stem: self.ccpp_by_stem,
            by_basename_stem: self.ccpp_by_basename_stem,
            by_filename: self.ccpp_by_filename,
        }
    }

    /// Returns all project C/C++ header and paired implementation files reachable from `file_idx`
    /// via `#include "..."` (up to depth 4) plus same-stem header/source pairs (`foo.cpp` <-> `foo.hpp`).
    pub(super) fn ccpp_included_files(&self, start_fidx: usize) -> Vec<usize> {
        if let Some(cached) = self.ccpp_includes_cache.borrow().get(&start_fidx) {
            return cached.clone();
        }
        let mut reachable = Vec::new();
        self.includes().walk(start_fidx, true, |fidx| {
            reachable.push(fidx);
            false
        });
        self.ccpp_includes_cache
            .borrow_mut()
            .insert(start_fidx, reachable.clone());
        reachable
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
                let files = once(file_idx).chain(reachable.iter().copied());
                for (i, info) in self.ccpp_visible(file_idx, files, name) {
                    if info.qualified_name == qualified || info.qualified_name == ctor {
                        usings.symbols.push(i);
                    }
                }
            }
        }
        usings
    }

    pub(super) fn resolve_ccpp_unqualified_in_scopes(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
        caller_mod_scope: &str,
    ) -> ImportLookup {
        let reachable = self.ccpp_included_files(file_idx);
        let name = call.callee_name.as_str();
        let usings = self.ccpp_usings(file_idx, file, &reachable, name, true);
        let exact = |hits: Vec<usize>| ImportLookup::Matched(tag_matches(hits, Confidence::Exact));
        if !usings.symbols.is_empty() {
            return exact(usings.symbols);
        }

        // Walk enclosing namespaces innermost -> global; at EACH scope check same-file first
        // and then included headers BEFORE moving outward to the parent/global scope.
        for scope in ccpp_scope_chain(caller_mod_scope) {
            let same = self.same_file_in_exact_scope(file_idx, call, scope);
            if !same.is_empty() {
                return exact(same);
            }
            let in_headers =
                self.ccpp_free_fns(file_idx, reachable.iter().copied(), name, |ns| ns == scope);
            if !in_headers.is_empty() {
                return exact(in_headers);
            }
        }

        // `using namespace ...;` across same file and included headers.
        let files = once(file_idx).chain(reachable.iter().copied());
        let in_namespaces =
            self.ccpp_free_fns(file_idx, files, name, |ns| usings.namespaces.contains(&ns));
        if !in_namespaces.is_empty() {
            exact(in_namespaces)
        } else if usings.std_symbol {
            ImportLookup::ExternalImport
        } else {
            ImportLookup::NotImported
        }
    }

    /// Non-method, non-nested functions called `name` in namespaces accepted by `in_namespace`,
    /// among the definitions of `files` that `file_idx` can see.
    fn ccpp_free_fns(
        &self,
        file_idx: usize,
        files: impl Iterator<Item = usize>,
        name: &str,
        in_namespace: impl Fn(&str) -> bool,
    ) -> Vec<usize> {
        self.ccpp_visible(file_idx, files, name)
            .filter(|(_, info)| {
                info.kind != SymbolKind::Method
                    && info.lexical_parent_range.is_none()
                    && in_namespace(&info.module_scope)
            })
            .map(|(i, _)| i)
            .collect()
    }

    pub(super) fn resolve_ccpp_imports(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
        caller_mod_scope: &str,
    ) -> ImportLookup {
        let reachable = self.ccpp_included_files(file_idx);
        let name = call.callee_name.as_str();
        let plain_call = call.qualifier.is_none() && !call.is_method_call;
        let usings = self.ccpp_usings(file_idx, file, &reachable, name, plain_call);
        let mut exact = usings.symbols;
        let with_own = || once(file_idx).chain(reachable.iter().copied());

        if call.is_constructor_call {
            let qualifier = call
                .qualifier
                .as_deref()
                .map(|q| q.strip_prefix("::").unwrap_or(q));
            for fidx in with_own() {
                for i in self.ccpp_methods_in(fidx, name, name) {
                    if qualifier.is_none_or(|qual| in_qualifier(&self.indexed[i], qual)) {
                        exact.push(i);
                    }
                }
            }
        } else if plain_call {
            // Walk outward through enclosing namespaces (`mN::detail` -> `mN` -> `""`), then `using namespace`.
            let scopes: Vec<&str> = ccpp_scope_chain(caller_mod_scope).collect();
            for scope in &scopes {
                exact.extend(
                    self.ccpp_free_fns(file_idx, reachable.iter().copied(), name, |ns| {
                        ns == *scope
                    }),
                );
                if !exact.is_empty() {
                    break;
                }
            }
            if exact.is_empty() {
                exact = self.ccpp_free_fns(file_idx, reachable.iter().copied(), name, |ns| {
                    usings.namespaces.contains(&ns)
                });
            }
            // Value-style C++ construction without `new` (`Foo(1)`).
            if exact.is_empty() {
                for &fidx in &reachable {
                    for i in self.ccpp_methods_in(fidx, name, name) {
                        let ns = self.indexed[i].module_scope.as_str();
                        if scopes.contains(&ns) || usings.namespaces.contains(&ns) {
                            exact.push(i);
                        }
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
                for (i, info) in self.ccpp_visible(file_idx, with_own(), name) {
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
                for (i, info) in self.ccpp_visible(file_idx, with_own(), name) {
                    let is_method = info.kind == SymbolKind::Method;
                    if (is_method && info.container.as_deref() == Some(qual_leaf))
                        || (!is_method && info.module_scope == qual)
                        || (is_method_of(info, name) && in_qualifier(info, qual))
                    {
                        exact.push(i);
                    }
                }
            }
        }

        if !exact.is_empty() {
            ImportLookup::Matched(tag_matches(exact, Confidence::Exact))
        } else if usings.std_symbol {
            ImportLookup::ExternalImport
        } else {
            ImportLookup::NotImported
        }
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

fn is_method_of(info: &IndexedNode, class: &str) -> bool {
    info.kind == SymbolKind::Method && info.container.as_deref() == Some(class)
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
fn ccpp_scope_chain(scope: &str) -> impl Iterator<Item = &str> {
    std::iter::successors(Some(scope), |s| {
        s.rsplit_once("::").map(|(parent, _)| parent)
    })
    .take_while(|s| !s.is_empty())
    .chain(once(""))
}

pub(super) fn ccpp_enclosing_scopes(scope: &str) -> Vec<String> {
    ccpp_scope_chain(scope).map(str::to_string).collect()
}

/// Checks whether `class_name` is declared as a class/struct/union in `expected_class_scope`
/// inside `file_idx`, its paired same-stem header, or its transitively `#include "..."`d headers
/// (so an unrelated `namespace Foo` elsewhere never reclassifies `Foo::method` into a free
/// function, and an unrelated `gui::util` class never blocks `app::util::run`).
#[allow(clippy::too_many_arguments)]
pub(super) fn ccpp_file_or_headers_declare_class(
    file_idx: usize,
    expected_class_scope: &str,
    class_name: &str,
    files: &[ExtractedFile],
    by_file_path: &HashMap<String, usize>,
    ccpp_by_stem: &HashMap<String, Vec<usize>>,
    ccpp_by_basename_stem: &HashMap<String, Vec<usize>>,
    ccpp_by_filename: &HashMap<String, Vec<usize>>,
) -> bool {
    let declares_class = |fidx: usize| {
        files[fidx]
            .defined_types
            .get(expected_class_scope)
            .is_some_and(|types| types.contains(class_name))
    };
    let includes = IncludeIndex {
        files,
        by_file_path,
        by_stem: ccpp_by_stem,
        by_basename_stem: ccpp_by_basename_stem,
        by_filename: ccpp_by_filename,
    };
    declares_class(file_idx) || includes.walk(file_idx, false, declares_class)
}

/// The project-wide lookup tables needed to follow C/C++ `#include "..."` edges.
struct IncludeIndex<'a> {
    files: &'a [ExtractedFile],
    by_file_path: &'a HashMap<String, usize>,
    by_stem: &'a HashMap<String, Vec<usize>>,
    by_basename_stem: &'a HashMap<String, Vec<usize>>,
    by_filename: &'a HashMap<String, Vec<usize>>,
}

impl<'a> IncludeIndex<'a> {
    /// Files paired with `fidx`: same-path-stem siblings (`foo.c` <-> `foo.h`) or, when there are
    /// none, files with the same basename stem in a split `include/foo.h` + `src/foo.c` layout.
    fn paired(&self, fidx: usize) -> impl Iterator<Item = usize> + 'a {
        let path = &self.files[fidx].path;
        let same_stem = self.by_stem.get(strip_extension(path));
        let candidates = match same_stem.filter(|c| c.iter().any(|&f| f != fidx)) {
            Some(siblings) => siblings.as_slice(),
            None => Path::new(path)
                .file_stem()
                .and_then(|stem| stem.to_str())
                .and_then(|stem| self.by_basename_stem.get(stem))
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
            .and_then(|name| self.by_filename.get(name));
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

pub(super) fn is_c_stdlib_fn(name: &str) -> bool {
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
