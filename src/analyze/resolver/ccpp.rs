use super::*;

impl<'a> ResolverCtx<'a> {
    // ---- C / C++ resolution ----

    pub(super) fn same_file_ccpp_constructor(
        &self,
        file_idx: usize,
        class_name: &str,
    ) -> Vec<usize> {
        self.named_in(file_idx, class_name)
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.kind == SymbolKind::Method && info.container.as_deref() == Some(class_name)
            })
            .collect()
    }

    pub(super) fn resolve_ccpp_member_call(
        &self,
        file_idx: usize,
        callee_name: &str,
        container: &str,
    ) -> Vec<usize> {
        let mut hits = Vec::new();
        for &i in self.named_in(file_idx, callee_name) {
            let info = &self.indexed[i];
            if info.kind == SymbolKind::Method && info.container.as_deref() == Some(container) {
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
            for &i in self.named_in(other_fidx, callee_name) {
                let info = &self.indexed[i];
                if info.kind == SymbolKind::Method && info.container.as_deref() == Some(container) {
                    hits.push(i);
                }
            }
        }
        hits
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

    pub(super) fn resolve_ccpp_unqualified_in_scopes(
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
                for &i in self.named_in(fidx, &call.callee_name) {
                    let info = &self.indexed[i];
                    if info.is_exported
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
                for &i in self.named_in(fidx, &call.callee_name) {
                    let info = &self.indexed[i];
                    if (info.is_exported || fidx == file_idx)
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

    pub(super) fn resolve_ccpp_imports(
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
                for &i in self.named_in(fidx, &call.callee_name) {
                    let info = &self.indexed[i];
                    if info.kind == SymbolKind::Method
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
                    for &i in self.named_in(fidx, &call.callee_name) {
                        let info = &self.indexed[i];
                        if info.is_exported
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
                    for &i in self.named_in(fidx, &call.callee_name) {
                        let info = &self.indexed[i];
                        if info.is_exported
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
                    for &i in self.named_in(fidx, &call.callee_name) {
                        let info = &self.indexed[i];
                        if info.kind == SymbolKind::Method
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
                        for &i in self.named_in(fidx, &call.callee_name) {
                            let info = &self.indexed[i];
                            if (info.is_exported || fidx == file_idx)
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
                        for &i in self.named_in(fidx, &call.callee_name) {
                            let info = &self.indexed[i];
                            if !info.is_exported && fidx != file_idx {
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
}

/// Returns C++ enclosing namespace scopes from innermost to outermost, ending with `""` (global).
pub(super) fn ccpp_enclosing_scopes(scope: &str) -> Vec<String> {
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
