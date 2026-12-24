use super::*;

/// Packages whose `@(builtin)` procedures every Odin file sees without an import.
const IMPLICIT_PACKAGE_DIRS: [&str; 2] = ["base/runtime", "base/builtin"];

/// How many `name :: other` aliases are followed before giving up (cycles, mostly).
const MAX_ALIAS_DEPTH: u8 = 3;

impl<'a> ResolverCtx<'a> {
    /// Files of the package directory that `import "<path>"` names inside the scanned tree.
    /// `coll:dir` (`core:fmt`, `vendor:raylib`) is relative to the scanned root, which is where
    /// an Odin installation keeps its collections; any other path is relative to `file`.
    fn odin_files_for_import(&self, file: &ExtractedFile, path: &str) -> &'a [usize] {
        let (base, rel) = match path.split_once(':') {
            Some((collection, rel)) => (collection, rel),
            None => (parent_dir(&file.path), path),
        };
        let mut dir: Vec<&str> = base.split('/').filter(|s| !s.is_empty()).collect();
        for seg in rel.split('/') {
            match seg {
                "" | "." => {}
                ".." if dir.pop().is_none() => return &[],
                ".." => {}
                _ => dir.push(seg),
            }
        }
        let files = self.odin_dir_files.get(&dir.join("/"));
        files.map_or(&[], Vec::as_slice)
    }

    /// Procedures called `name` in the package made of `files`: its own definitions, or else
    /// what its aliases lead to. Imported packages expose only exported ones.
    fn odin_package_member(
        &self,
        files: &[usize],
        name: &str,
        exported: bool,
        depth: u8,
    ) -> Vec<usize> {
        let defs = files
            .iter()
            .flat_map(|&f| self.package_level_named(f, name));
        let defs: Vec<usize> = defs
            .filter(|&i| !exported || self.indexed[i].is_exported)
            .collect();
        match files.first() {
            Some(&first) if defs.is_empty() => self.odin_aliased(&self.files[first], name, depth),
            _ => defs,
        }
    }

    /// Procedures that the `name :: target` aliases of the package of `file` lead to.
    fn odin_aliased(&self, file: &ExtractedFile, name: &str, depth: u8) -> Vec<usize> {
        let targets = self.odin_alias_targets(file, name);
        let hops = targets.iter().filter(|_| depth > 0);
        let hits = hops.map(|&(files, target, exported)| {
            self.odin_package_member(files, target, exported, depth - 1)
        });
        hits.flatten().collect()
    }

    /// Where each `name :: target` alias in the package of `file` points: the files of the
    /// target's package, the target's name, and whether only exported members count.
    fn odin_alias_targets(
        &self,
        file: &ExtractedFile,
        name: &str,
    ) -> Vec<(&'a [usize], &'a str, bool)> {
        let key = (go_package_key(file), name.to_string());
        let mut targets = Vec::new();
        for &(fidx, imp_idx) in self.odin_aliases.get(&key).into_iter().flatten() {
            let (afile, imp) = (&self.files[fidx], &self.files[fidx].imports[imp_idx]);
            let target = imp.imported_name.as_deref().unwrap_or_default();
            if imp.source_hint.is_empty() {
                targets.push((self.go_package_files(afile), target, false));
                continue;
            }
            let pkgs = afile
                .imports
                .iter()
                .filter(|p| p.local_name == imp.source_hint);
            for pkg in pkgs.filter(|p| p.kind == ImportKind::Module) {
                targets.push((
                    self.odin_files_for_import(afile, &pkg.source_hint),
                    target,
                    true,
                ));
            }
        }
        targets
    }

    /// Whether `name` is a type of the package made of `files`, or an alias of one.
    fn odin_is_type(&self, files: &[usize], name: &str, depth: u8) -> bool {
        // Both lists are in file order.
        let declared = self.class_files(LanguageFamily::Odin, name);
        let in_package = |f: &usize| files.binary_search(f).is_ok();
        declared.iter().any(in_package)
            || match files.first() {
                Some(&first) if depth > 0 => {
                    let targets = self.odin_alias_targets(&self.files[first], name);
                    targets
                        .iter()
                        .any(|&(files, target, _)| self.odin_is_type(files, target, depth - 1))
                }
                _ => false,
            }
    }

    /// `T(x)` and `pkg.T(x)` where `T` is a type: a conversion, not a call.
    pub(super) fn is_odin_conversion(&self, file: &ExtractedFile, call: &RawCall) -> bool {
        if file.language.family() != LanguageFamily::Odin {
            return false;
        }
        let name = call.callee_name.as_str();
        match call.qualifier.as_deref() {
            None => {
                !call.is_method_call
                    && self.odin_is_type(self.go_package_files(file), name, MAX_ALIAS_DEPTH)
            }
            Some(qual) => {
                let pkgs = file.imports.iter().filter(|imp| imp.local_name == qual);
                pkgs.filter(|imp| imp.kind == ImportKind::Module)
                    .any(|imp| {
                        let files = self.odin_files_for_import(file, &imp.source_hint);
                        self.odin_is_type(files, name, MAX_ALIAS_DEPTH)
                    })
            }
        }
    }

    pub(super) fn resolve_odin_imports(&self, site: &CallSite) -> ImportLookup {
        let (file, call) = (site.file, site.call);
        let name = call.callee_name.as_str();
        let matched =
            |hits: Vec<usize>| ImportLookup::Matched(tag_matches(hits, Confidence::Exact));
        let Some(qual) = call.qualifier.as_deref() else {
            // `a[i].f()` and the like: a member of a value, not of this package.
            if call.is_method_call {
                return ImportLookup::NotImported;
            }
            // Nothing in this package defines the name: an alias might, or an implicit package.
            let mut hits = self.odin_aliased(file, name, MAX_ALIAS_DEPTH);
            for dir in IMPLICIT_PACKAGE_DIRS {
                let files = self.odin_dir_files.get(dir).map_or(&[][..], Vec::as_slice);
                hits.extend(self.odin_package_member(files, name, true, MAX_ALIAS_DEPTH));
            }
            return if hits.is_empty() {
                ImportLookup::NotImported
            } else {
                matched(hits)
            };
        };
        let root = qual.split('.').next().unwrap_or(qual);
        let (mut external, mut project) = (false, false);
        let mut hits = Vec::new();
        for imp in file.imports.iter().filter(|imp| imp.local_name == root) {
            let files = self.odin_files_for_import(file, &imp.source_hint);
            external |= files.is_empty();
            project |= !files.is_empty();
            // `pkg.var.field.f()` calls a procedure stored in a variable, not a package member.
            if qual == root {
                hits.extend(self.odin_package_member(files, name, true, MAX_ALIAS_DEPTH));
            }
        }
        if !hits.is_empty() {
            matched(hits)
        } else if external && !project {
            ImportLookup::ExternalImport
        } else {
            ImportLookup::NotImported
        }
    }
}
