use super::*;

impl<'a> ResolverCtx<'a> {
    // ---- C / C++ resolution ----

    pub(super) fn same_file_ccpp_constructor(
        &self,
        file_idx: usize,
        class_name: &str,
    ) -> Vec<usize> {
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

    pub(super) fn resolve_ccpp_member_call(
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
    pub(super) fn ccpp_included_files(&self, start_fidx: usize) -> Vec<usize> {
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

    pub(super) fn resolve_ccpp_header(&self, including_file: &str, header: &str) -> Vec<usize> {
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
