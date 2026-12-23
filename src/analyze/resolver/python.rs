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

        let mut results = Vec::new();
        for &idx in &self.file_nodes[file_idx] {
            let info = &self.indexed[idx];
            if info.name == name
                && info.kind != SymbolKind::Method
                && info.lexical_parent_range.is_none()
            {
                results.push(idx);
            }
        }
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

        // Follow explicit imports inside `file_idx` (e.g. `from .impl import run_impl as run`).
        let mut saw_external = false;
        let file = &self.files[file_idx];
        for imp in &file.imports {
            if imp.kind == ImportKind::Symbol && imp.local_name == name {
                let orig = imp.imported_name.as_deref().unwrap_or(name);
                let targets =
                    self.files_matching_import(file_idx, file, imp, LanguageFamily::Python);
                if targets.is_empty() {
                    saw_external = true;
                    continue;
                }
                for target_fidx in targets {
                    match self.resolve_python_symbol_in_file(target_fidx, orig, depth + 1, visited)
                    {
                        PyLookup::Found(hits) => results.extend(hits),
                        PyLookup::ExternalReexport => saw_external = true,
                        PyLookup::NotFound => {}
                    }
                }
            } else if imp.kind == ImportKind::Glob {
                for target_fidx in
                    self.files_matching_import(file_idx, file, imp, LanguageFamily::Python)
                {
                    if let PyLookup::Found(hits) =
                        self.resolve_python_symbol_in_file(target_fidx, name, depth + 1, visited)
                    {
                        results.extend(hits);
                    }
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
            if imp.kind == ImportKind::Symbol && imp.local_name == class_name {
                let orig = imp.imported_name.as_deref().unwrap_or(class_name);
                for target_fidx in
                    self.files_matching_import(file_idx, file, imp, LanguageFamily::Python)
                {
                    results.extend(self.resolve_python_class_in_file(
                        target_fidx,
                        orig,
                        depth + 1,
                        visited,
                    ));
                }
            } else if imp.kind == ImportKind::Glob {
                for target_fidx in
                    self.files_matching_import(file_idx, file, imp, LanguageFamily::Python)
                {
                    results.extend(self.resolve_python_class_in_file(
                        target_fidx,
                        class_name,
                        depth + 1,
                        visited,
                    ));
                }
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
        for &idx in &self.file_nodes[file_idx] {
            let info = &self.indexed[idx];
            if info.name == method_name
                && info.kind == SymbolKind::Method
                && info.container.as_deref() == Some(class_name)
            {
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

pub(super) fn resolve_relative_python_module(
    importing_file: &str,
    dots: usize,
    subpath: &str,
) -> Option<String> {
    let mut dir_parts: Vec<&str> = importing_file
        .split('/')
        .filter(|s| !s.is_empty())
        .collect();
    dir_parts.pop();
    let ups = dots.saturating_sub(1);
    if ups > dir_parts.len() {
        return None;
    }
    dir_parts.truncate(dir_parts.len() - ups);

    for seg in subpath.split('.').filter(|s| !s.is_empty()) {
        dir_parts.push(seg);
    }
    Some(dir_parts.join("/"))
}
