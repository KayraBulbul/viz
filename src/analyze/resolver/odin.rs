use super::*;
use std::collections::VecDeque;

/// Packages whose `@(builtin)` procedures every Odin file sees without an import.
const IMPLICIT_PACKAGE_DIRS: [&str; 2] = ["base/runtime", "base/builtin"];

/// Stands for "no alias" where a file index is expected.
const NO_FILE: usize = usize::MAX;

/// How many `name :: other` aliases are followed before giving up (cycles, mostly).
const MAX_ALIAS_DEPTH: u8 = 3;

impl<'a> ResolverCtx<'a> {
    /// Files of the package directory that `import "<path>"` names inside the scanned tree.
    /// `coll:dir` (`core:fmt`, `vendor:raylib`) is relative to the scanned root, which is where
    /// an Odin installation keeps its collections; any other path is relative to `file`.
    fn odin_files_for_import(&self, file: &ExtractedFile, path: &str) -> &'a [usize] {
        let (base, rel) = path
            .split_once(':')
            .unwrap_or((parent_dir(&file.path), path));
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

    /// What `name` is in the package made of `files`: the procedures it defines or, through
    /// `name :: target` aliases, leads to, and whether it is a type. With `types_only` the
    /// definitions are not searched. Each package member is visited once and chains are cut
    /// after `MAX_ALIAS_DEPTH` hops, so alias cycles and duplicates stay cheap.
    fn odin_member(
        &self,
        files: &[usize],
        name: &str,
        exported: bool,
        types_only: bool,
    ) -> (Vec<usize>, bool) {
        self.odin_walk(vec![(files, name, exported, 0, NO_FILE)], types_only)
    }

    /// `odin_member` from several starting points at once, each with the hops already taken and
    /// the file of the alias that led there, which may use its own file-private procedures.
    fn odin_walk<'s>(
        &self,
        start: Vec<(&'s [usize], &'s str, bool, u8, usize)>,
        types_only: bool,
    ) -> (Vec<usize>, bool)
    where
        'a: 's,
    {
        let (mut procs, mut is_type) = (Vec::new(), false);
        let mut seen: HashSet<(usize, &str, bool, usize)> = HashSet::default();
        // Shortest routes first, so a member is first seen with the most hops left.
        let mut queue: VecDeque<_> = start.into();
        while let Some((files, name, exported, hops, home)) = queue.pop_front() {
            let Some(&first) = files.first() else {
                continue;
            };
            if !seen.insert((first, name, exported, home)) {
                continue;
            }
            // Both lists are in file order.
            let declared = self.class_files(LanguageFamily::Odin, name);
            if declared.iter().any(|f| files.binary_search(f).is_ok()) {
                is_type = true;
                continue;
            }
            let defs = files.iter().flat_map(|&f| {
                let found = self.package_level_named(f, name);
                found.map(move |i| (f, i))
            });
            let visible = |&(f, i): &(usize, usize)| {
                (!exported || self.indexed[i].is_exported)
                    && (f == home || !declares_file_private(&self.files[f], name))
            };
            let defs: Vec<usize> = (defs.filter(visible).map(|(_, i)| i))
                .filter(|_| !types_only)
                .collect();
            if !defs.is_empty() {
                procs.extend(defs);
            } else if hops < MAX_ALIAS_DEPTH {
                let targets = self.odin_alias_targets(&self.files[first], name, exported);
                queue.extend(
                    targets
                        .into_iter()
                        .map(|(f, t, e, h)| (f, t, e, hops + 1, h)),
                );
            }
        }
        (procs, is_type)
    }

    /// Where each `name :: target` alias in the package of `file` points: the files of the
    /// target's package, the target's name, and whether only exported members count.
    /// `exported` hides the aliases that the package keeps private.
    fn odin_alias_targets(
        &self,
        file: &ExtractedFile,
        name: &str,
        exported: bool,
    ) -> Vec<(&'a [usize], &'a str, bool, usize)> {
        let key = (go_package_key(file), name.to_string());
        let (mut targets, mut done) = (Vec::new(), HashSet::default());
        for &(fidx, imp_idx) in self.odin_aliases.get(&key).into_iter().flatten() {
            let (afile, imp) = (&self.files[fidx], &self.files[fidx].imports[imp_idx]);
            let target = imp.imported_name.as_deref().unwrap_or_default();
            // Repeated declarations lead to the same place.
            if (exported && !imp.is_reexport) || !done.insert((fidx, &imp.source_hint, target)) {
                continue;
            }
            if imp.source_hint.is_empty() {
                targets.push((self.go_package_files(afile), target, false, fidx));
                continue;
            }
            let pkgs = afile
                .imports
                .iter()
                .filter(|p| p.local_name == imp.source_hint);
            let mut hints = HashSet::default();
            let pkgs = pkgs.filter(|p| p.kind == ImportKind::Module);
            for pkg in pkgs.filter(|p| hints.insert(&p.source_hint)) {
                targets.push((
                    self.odin_files_for_import(afile, &pkg.source_hint),
                    target,
                    true,
                    fidx,
                ));
            }
        }
        targets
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
                    && self
                        .odin_member(self.go_package_files(file), name, false, true)
                        .1
            }
            Some(qual) => {
                let pkgs = file.imports.iter().filter(|imp| imp.local_name == qual);
                pkgs.filter(|imp| imp.kind == ImportKind::Module)
                    .any(|imp| {
                        let files = self.odin_files_for_import(file, &imp.source_hint);
                        self.odin_member(files, name, true, true).1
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
            let targets = self.odin_alias_targets(file, name, false);
            let start = targets
                .into_iter()
                .map(|(f, t, e, h)| (f, t, e, 1, h))
                .collect();
            let mut hits = self.odin_walk(start, false).0;
            // An alias of the package hides the implicit packages. Of `base:runtime`, only
            // `@(builtin)` procedures are in every package's scope.
            let implicit = if hits.is_empty() {
                &IMPLICIT_PACKAGE_DIRS[..]
            } else {
                &[]
            };
            for &dir in implicit {
                let files = self.odin_dir_files.get(dir).map_or(&[][..], Vec::as_slice);
                let builtin = |&f: &usize| declares_odin_builtin(&self.files[f], name);
                if dir != "base/runtime" || files.iter().any(builtin) {
                    hits.extend(self.odin_member(files, name, true, false).0);
                }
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
        let pkgs = file.imports.iter().filter(|imp| imp.local_name == root);
        for imp in pkgs.filter(|imp| imp.kind == ImportKind::Module) {
            let files = self.odin_files_for_import(file, &imp.source_hint);
            external |= files.is_empty();
            project |= !files.is_empty();
            // `pkg.var.field.f()` calls a procedure stored in a variable, not a package member.
            if qual == root {
                hits.extend(self.odin_member(files, name, true, false).0);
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
