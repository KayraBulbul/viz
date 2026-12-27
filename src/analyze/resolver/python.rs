use super::*;

impl<'a> ResolverCtx<'a> {
    /// Resolves a function or class constructor in `file_idx`, following explicit imports/re-exports
    /// recorded in that file (e.g. `pkg/__init__.py`) with alias mapping and a visited set.
    pub(super) fn resolve_python_symbol_in_file(
        &self,
        file_idx: usize,
        name: &str,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> PyLookup {
        let key = (file_idx, String::new(), name.to_string());
        if !visited.insert(key) {
            return PyLookup::NotFound;
        }

        let mut results: Vec<usize> = self.package_level_named(file_idx, name).collect();
        if !results.is_empty() {
            return PyLookup::Found(results);
        }

        let ctors = self.same_file_constructor(file_idx, name);
        if !ctors.is_empty() {
            return PyLookup::Found(ctors);
        }

        if depth >= MAX_REEXPORT_DEPTH {
            return PyLookup::NotFound;
        }

        // Follow explicit imports inside `file_idx` (e.g. `from .impl import run_impl as run`)
        // and glob imports. Only a named import that leads outside the project is external.
        let mut saw_external = false;
        let file = &self.files[file_idx];
        for imp in &file.imports {
            let Some((orig, named)) = python_import_of(imp, name) else {
                continue;
            };
            let targets = self.files_matching_import(file_idx, file, imp, LanguageFamily::Python);
            saw_external |= named && targets.is_empty();
            for target_fidx in targets {
                match self.resolve_python_symbol_in_file(target_fidx, orig, depth + 1, visited) {
                    PyLookup::Found(hits) => results.extend(hits),
                    PyLookup::ExternalReexport => saw_external |= named,
                    PyLookup::NotFound => {}
                }
            }
        }
        if !results.is_empty() {
            PyLookup::Found(results)
        } else if saw_external {
            PyLookup::ExternalReexport
        } else {
            PyLookup::NotFound
        }
    }

    /// Resolves a class `(file_idx, class_name)` defined in or re-exported by `file_idx`.
    pub(super) fn resolve_python_class_in_file(
        &self,
        file_idx: usize,
        class_name: &str,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> Vec<(usize, String)> {
        let key = (file_idx, "cls".to_string(), class_name.to_string());
        if !visited.insert(key) {
            return Vec::new();
        }

        if self.file_has_class(file_idx, class_name) {
            return vec![(file_idx, class_name.to_string())];
        }
        if depth >= MAX_REEXPORT_DEPTH {
            return Vec::new();
        }

        let mut results = Vec::new();
        let file = &self.files[file_idx];
        for imp in &file.imports {
            let Some((orig, _)) = python_import_of(imp, class_name) else {
                continue;
            };
            for target in self.files_matching_import(file_idx, file, imp, LanguageFamily::Python) {
                results.extend(self.resolve_python_class_in_file(target, orig, depth + 1, visited));
            }
        }
        results
    }

    pub(super) fn collect_python_class_method(
        &self,
        file_idx: usize,
        class_name: &str,
        method_name: &str,
        matches: &mut BTreeSet<usize>,
    ) {
        let mut found = false;
        for idx in self.methods_in(file_idx, method_name, class_name) {
            matches.insert(idx);
            found = true;
        }
        if !found && self.file_has_class(file_idx, class_name) {
            matches.extend(self.resolve_in_bases(
                file_idx,
                LanguageFamily::Python,
                class_name,
                method_name,
            ));
        }
    }

    pub(super) fn resolve_python_imports(&self, site: &CallSite) -> ImportLookup {
        let (file_idx, file, call) = (site.file_idx, site.file, site.call);
        let family = LanguageFamily::Python;
        let unqualified = call.qualifier.is_none() && !call.is_method_call;
        let mut scan = ImportScan::default();
        let mut glob_visited: HashSet<VisitKey> = HashSet::default();

        for imp in &file.imports {
            if unqualified && imp.kind == ImportKind::Glob {
                for target in self.files_matching_import(file_idx, file, imp, family) {
                    let name = &call.callee_name;
                    let found =
                        self.resolve_python_symbol_in_file(target, name, 0, &mut glob_visited);
                    if let PyLookup::Found(hits) = found {
                        scan.exact.extend(hits);
                    }
                }
            } else if unqualified {
                if imp.local_name == call.callee_name {
                    self.scan_python_direct_import(file_idx, file, imp, call, &mut scan);
                }
            } else if let Some(qual) = call.qualifier.as_deref() {
                if self.scan_python_qualified_import(file_idx, file, imp, call, qual, &mut scan) {
                    return ImportLookup::ExternalImport;
                }
            }
        }

        scan.finish()
    }

    /// `from pkg import name` / `import name` used as a bare call `name()`.
    fn scan_python_direct_import(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        call: &RawCall,
        scan: &mut ImportScan,
    ) {
        let target_name = imp.imported_name.as_deref().unwrap_or(&call.callee_name);
        let targets = self.files_matching_import(file_idx, file, imp, LanguageFamily::Python);
        if targets.is_empty() {
            scan.external = true;
            return;
        }
        let (resolved, external_reexport) =
            self.python_symbols_in(&targets, target_name, &mut scan.exact);
        scan.project |= resolved;
        scan.external |= external_reexport && scan.exact.is_empty();
    }

    /// `mod.f()` / `Class.f()` through an import of `mod` / `Class`. Returns `true` when the
    /// call is known to go to an external re-export and nothing else can match.
    fn scan_python_qualified_import(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        call: &RawCall,
        qual: &str,
        scan: &mut ImportScan,
    ) -> bool {
        let family = LanguageFamily::Python;
        let root_qual = qual.split("::").next().and_then(|s| s.split('.').next());
        if root_qual != Some(imp.local_name.as_str()) {
            return false;
        }
        let imported_sym = imp.imported_name.as_deref().unwrap_or(&imp.local_name);
        let exact_mod_files = self.files_matching_import_module(file_idx, file, imp, qual, family);
        let base_files = self.files_matching_import(file_idx, file, imp, family);
        let class_part = qual.rsplit_once('.');
        let parent_mod_files = class_part
            .map(|(m, _)| self.files_matching_import_module(file_idx, file, imp, m, family))
            .unwrap_or_default();

        if exact_mod_files.is_empty() && base_files.is_empty() && parent_mod_files.is_empty() {
            scan.external = true;
            return false;
        }
        scan.project = true;

        let name = &call.callee_name;
        if imp.kind == ImportKind::Symbol && qual == imp.local_name {
            self.collect_python_class_methods(&base_files, imported_sym, name, &mut scan.exact);
        }
        if scan.exact.is_empty() {
            let (_, external_reexport) =
                self.python_symbols_in(&exact_mod_files, name, &mut scan.exact);
            if external_reexport && scan.exact.is_empty() {
                return true;
            }
        }
        if let (true, Some((_, class_part))) = (scan.exact.is_empty(), class_part) {
            self.collect_python_class_methods(&parent_mod_files, class_part, name, &mut scan.exact);
        }
        false
    }

    /// Looks `name` up in each of `targets`, adding hits to `exact`. Returns whether any target
    /// resolved (found or definitely absent) and whether any was an external re-export.
    fn python_symbols_in(
        &self,
        targets: &[usize],
        name: &str,
        exact: &mut BTreeSet<usize>,
    ) -> (bool, bool) {
        let mut visited = HashSet::default();
        let (mut resolved, mut external_reexport) = (false, false);
        for &target in targets {
            match self.resolve_python_symbol_in_file(target, name, 0, &mut visited) {
                PyLookup::Found(hits) => {
                    resolved = true;
                    exact.extend(hits);
                }
                PyLookup::ExternalReexport => external_reexport = true,
                PyLookup::NotFound => resolved = true,
            }
        }
        (resolved, external_reexport)
    }

    /// Adds method `method` of class `class_name`, as found in each of `targets`, to `exact`.
    fn collect_python_class_methods(
        &self,
        targets: &[usize],
        class_name: &str,
        method: &str,
        exact: &mut BTreeSet<usize>,
    ) {
        let mut visited = HashSet::default();
        for &target in targets {
            let classes = self.resolve_python_class_in_file(target, class_name, 0, &mut visited);
            for (cls_fidx, cls_name) in classes {
                self.collect_python_class_method(cls_fidx, &cls_name, method, exact);
            }
        }
    }

    pub(super) fn files_matching_import(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        family: LanguageFamily,
    ) -> Vec<usize> {
        self.import_target_files(importing_fidx, file, imp, None, family)
    }

    pub(super) fn files_matching_import_module(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        qual: &str,
        family: LanguageFamily,
    ) -> Vec<usize> {
        self.import_target_files(importing_fidx, file, imp, Some(qual), family)
    }

    fn import_target_files(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
        qual: Option<&str>,
        family: LanguageFamily,
    ) -> Vec<usize> {
        let Some(expected) = resolve_import_module_path(file, imp, qual) else {
            return Vec::new();
        };
        // A relative import names exactly one path; an absolute one is looked up from the
        // nearest non-package ancestor directory outwards, never finding the importing file itself.
        let exact_only = imp.relative_dots > 0;
        let candidates =
            candidate_module_paths(&file.path, &expected, exact_only, self.python_packages);
        for candidate in candidates {
            // Looked up with the owned key to avoid copying the candidate again.
            let files = self.by_module_path.get(&(family, candidate));
            let files = files.into_iter().flatten().copied();
            let hits: Vec<usize> = files
                .filter(|&fidx| exact_only || fidx != importing_fidx)
                .collect();
            if !hits.is_empty() {
                return hits;
            }
        }
        Vec::new()
    }
}

/// The name `name` has in the module `imp` imports from, and whether `imp` names it explicitly
/// (`from m import orig as name`) rather than through a glob. `None` if `imp` cannot provide it.
fn python_import_of<'i>(imp: &'i RawImport, name: &'i str) -> Option<(&'i str, bool)> {
    match imp.kind {
        ImportKind::Symbol if imp.local_name == name => {
            Some((imp.imported_name.as_deref().unwrap_or(name), true))
        }
        ImportKind::Glob => Some((name, false)),
        _ => None,
    }
}

fn resolve_relative_python_module(
    importing_file: &str,
    dots: usize,
    subpath: &str,
) -> Option<String> {
    let mut parts: Vec<&str> = importing_file
        .split('/')
        .filter(|s| !s.is_empty())
        .collect();
    parts.pop();
    parts.truncate(parts.len().checked_sub(dots.saturating_sub(1))?);
    parts.extend(subpath.split('.').filter(|s| !s.is_empty()));
    Some(parts.join("/"))
}

/// Generates candidate module paths for a Python/module import.
/// Skips ancestor directories that contain `__init__.py` (they are packages, not `sys.path` roots),
/// and tries `<ancestor>/src/<expected>` at each non-package ancestor.
fn candidate_module_paths(
    importing_file: &str,
    expected: &str,
    exact_only: bool,
    python_packages: &HashSet<String>,
) -> Vec<String> {
    if exact_only {
        return vec![expected.to_string()];
    }
    let mut out: Vec<String> = Vec::new();
    let mut dir = parent_dir(importing_file);
    loop {
        if !python_packages.contains(dir) {
            let (direct, via_src) = if dir.is_empty() {
                (expected.to_string(), format!("src/{expected}"))
            } else {
                (format!("{dir}/{expected}"), format!("{dir}/src/{expected}"))
            };
            for candidate in [direct, via_src] {
                if !out.contains(&candidate) {
                    out.push(candidate);
                }
            }
        }
        if dir.is_empty() {
            return out;
        }
        dir = parent_dir(dir);
    }
}

fn resolve_import_module_path(
    file: &ExtractedFile,
    imp: &RawImport,
    qual: Option<&str>,
) -> Option<String> {
    let relative =
        |subpath: &str| resolve_relative_python_module(&file.path, imp.relative_dots, subpath);
    let Some(qual) = qual else {
        if imp.relative_dots > 0 {
            return relative(&imp.source_hint);
        }
        let cleaned = imp.source_hint.trim().replace('.', "/");
        return (!cleaned.is_empty()).then_some(cleaned);
    };
    if imp.kind != ImportKind::Module {
        if qual != imp.local_name {
            return None;
        }
        let sym = imp.imported_name.as_deref().unwrap_or(&imp.local_name);
        let combined = match imp.source_hint.as_str() {
            "" => sym.to_string(),
            hint => format!("{hint}.{sym}"),
        };
        if imp.relative_dots > 0 {
            return relative(&combined);
        }
        return Some(combined.replace('.', "/"));
    }
    if imp.relative_dots > 0 {
        return if qual == imp.local_name {
            relative(&imp.source_hint)
        } else {
            None
        };
    }
    // `qual` is the imported name itself or a dotted path below it.
    let below = qual.strip_prefix(imp.local_name.as_str())?;
    let below = below
        .strip_prefix('.')
        .or_else(|| below.is_empty().then_some(""))?;
    if !imp.is_aliased {
        // Unaliased `import pkg.helpers` or `import pkg`: `pkg.helpers` maps literally to `pkg/helpers`.
        return Some(qual.replace('.', "/"));
    }
    // `import pkg.helpers as h`: `h` -> `pkg/helpers`, `h.sub` -> `pkg/helpers/sub`.
    let base = imp.source_hint.replace('.', "/");
    Some(if below.is_empty() {
        base
    } else {
        format!("{base}/{}", below.replace('.', "/"))
    })
}
