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
        for &idx in self.named_in(file_idx, method_name) {
            let info = &self.indexed[idx];
            if info.kind == SymbolKind::Method && info.container.as_deref() == Some(class_name) {
                matches.insert(idx);
                found = true;
            }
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

pub(super) fn resolve_relative_python_module(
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
