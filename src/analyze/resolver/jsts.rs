use super::*;
use std::borrow::Cow;

/// One step from a lookup in a file into the file an import or re-export points to.
struct Hop<'n> {
    /// `None` when the import names an external package.
    file: Option<usize>,
    name: &'n str,
    allow_local_imports: bool,
    kind: ImportKind,
}

impl<'a> ResolverCtx<'a> {
    /// Methods called `method` on `class` in this file, or inherited from its bases
    /// when the class declares none.
    fn jsts_class_methods(&self, file_idx: usize, class: &str, method: &str) -> Vec<usize> {
        let own: Vec<usize> = self
            .named_in(file_idx, method)
            .iter()
            .copied()
            .filter(|&i| {
                let info = &self.indexed[i];
                info.kind == SymbolKind::Method && info.container.as_deref() == Some(class)
            })
            .collect();
        if !own.is_empty() || !self.file_has_class(file_idx, class) {
            return own;
        }
        self.resolve_in_bases(file_idx, LanguageFamily::JsTs, class, method)
    }

    pub(super) fn same_file_jsts_constructor(
        &self,
        file_idx: usize,
        class_name: &str,
    ) -> Vec<usize> {
        self.jsts_class_methods(file_idx, class_name, "constructor")
    }

    pub(super) fn same_file_jsts_component_class(
        &self,
        file_idx: usize,
        class_name: &str,
    ) -> Vec<usize> {
        let render = self.jsts_class_methods(file_idx, class_name, "render");
        if render.is_empty() {
            self.same_file_jsts_constructor(file_idx, class_name)
        } else {
            render
        }
    }

    pub(super) fn resolve_jsts_imports(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
    ) -> ImportLookup {
        let mut matched_external_import = false;
        let mut matched_project_import = false;
        let mut exact_matches: BTreeSet<usize> = BTreeSet::new();
        let is_upper_callee = call
            .callee_name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase());

        for imp in &file.imports {
            if imp.is_reexport {
                continue;
            }
            if call.qualifier.is_none() && !call.is_method_call {
                if imp.local_name != call.callee_name {
                    continue;
                }
                let target_files = self.files_matching_jsts_import(file_idx, file, imp);
                if target_files.is_empty() {
                    matched_external_import = true;
                    continue;
                }
                let target_name = if imp.kind == ImportKind::Module {
                    "default"
                } else {
                    imp.imported_name.as_deref().unwrap_or(&call.callee_name)
                };
                let allow_local = imp.source_hint.is_empty();
                let mut visited = HashSet::new();
                let mut saw_external_reexport = false;
                let mut matched_class_without_ctor = false;
                for target_fidx in target_files {
                    match self.resolve_jsts_symbol_in_file(
                        target_fidx,
                        target_name,
                        call.is_constructor_call,
                        is_upper_callee,
                        allow_local,
                        0,
                        &mut visited,
                    ) {
                        PyLookup::Found(hits) => {
                            matched_project_import = true;
                            exact_matches.extend(hits);
                        }
                        PyLookup::ExternalReexport => {
                            saw_external_reexport = true;
                        }
                        PyLookup::NotFound => {
                            matched_project_import = true;
                            if call.is_constructor_call {
                                let mut cls_visited = HashSet::new();
                                if !self
                                    .resolve_jsts_class_in_file(
                                        target_fidx,
                                        target_name,
                                        allow_local,
                                        0,
                                        &mut cls_visited,
                                    )
                                    .is_empty()
                                {
                                    matched_class_without_ctor = true;
                                }
                            }
                        }
                    }
                }
                if (saw_external_reexport || matched_class_without_ctor) && exact_matches.is_empty()
                {
                    matched_external_import = true;
                    matched_project_import = false;
                }
            } else if let Some(qual) = call.qualifier.as_deref() {
                let root_qual = qual.split('.').next();
                if root_qual != Some(imp.local_name.as_str()) {
                    continue;
                }
                let target_files = self.files_matching_jsts_import(file_idx, file, imp);
                if target_files.is_empty() {
                    matched_external_import = true;
                    continue;
                }
                matched_project_import = true;

                let rest_segs: Vec<&str> = qual.split('.').skip(1).collect();
                let mut saw_external_reexport = false;

                if imp.kind == ImportKind::Module {
                    // `import * as ns from './mod'` or `const ns = require('./mod')`
                    if rest_segs.is_empty() {
                        // `ns.fn()` or `new ns.Worker()`
                        let mut visited = HashSet::new();
                        for &target_fidx in &target_files {
                            match self.resolve_jsts_symbol_in_file(
                                target_fidx,
                                &call.callee_name,
                                call.is_constructor_call,
                                is_upper_callee,
                                false,
                                0,
                                &mut visited,
                            ) {
                                PyLookup::Found(hits) => exact_matches.extend(hits),
                                PyLookup::ExternalReexport => saw_external_reexport = true,
                                PyLookup::NotFound => {}
                            }
                        }
                        // CommonJS default class static method or `export default { get() {} }`:
                        // `const Base = require('./base'); Base.make();`
                        if exact_matches.is_empty() && !call.is_constructor_call {
                            let mut cls_visited = HashSet::new();
                            for &target_fidx in &target_files {
                                for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                    target_fidx,
                                    "default",
                                    false,
                                    0,
                                    &mut cls_visited,
                                ) {
                                    self.collect_jsts_class_method(
                                        cls_fidx,
                                        &cls_name,
                                        &call.callee_name,
                                        &mut exact_matches,
                                    );
                                }
                            }
                        }
                    } else {
                        // `ns.Worker.create()`, `ns.api.users.list()`, `ns.sub.fn()`, `new ns.sub.Worker()`
                        let mut current_files = target_files.clone();
                        for (idx, seg) in rest_segs.iter().enumerate() {
                            let is_last = idx + 1 == rest_segs.len();
                            let mut next_ns_files = Vec::new();
                            let mut ns_visited = HashSet::new();
                            for &cfidx in &current_files {
                                let (found, ext) = self.resolve_jsts_namespace_in_file(
                                    cfidx,
                                    seg,
                                    false,
                                    0,
                                    &mut ns_visited,
                                );
                                if ext {
                                    saw_external_reexport = true;
                                }
                                next_ns_files.extend(found);
                            }
                            if !next_ns_files.is_empty() {
                                current_files = next_ns_files;
                                if is_last {
                                    let mut visited = HashSet::new();
                                    for &nfidx in &current_files {
                                        match self.resolve_jsts_symbol_in_file(
                                            nfidx,
                                            &call.callee_name,
                                            call.is_constructor_call,
                                            is_upper_callee,
                                            false,
                                            0,
                                            &mut visited,
                                        ) {
                                            PyLookup::Found(hits) => exact_matches.extend(hits),
                                            PyLookup::ExternalReexport => {
                                                saw_external_reexport = true;
                                            }
                                            PyLookup::NotFound => {}
                                        }
                                    }
                                }
                                continue;
                            }
                            if !call.is_constructor_call {
                                // Remaining segments may name a class or nested object container
                                // (`ns.Worker.create()`, `ns.api.users.list()`, or `default.users.list()`).
                                let rem_container = rest_segs[idx..].join(".");
                                let mut cls_visited = HashSet::new();
                                for &cfidx in &current_files {
                                    for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                        cfidx,
                                        &rem_container,
                                        false,
                                        0,
                                        &mut cls_visited,
                                    ) {
                                        self.collect_jsts_class_method(
                                            cls_fidx,
                                            &cls_name,
                                            &call.callee_name,
                                            &mut exact_matches,
                                        );
                                    }
                                    if exact_matches.is_empty() && idx == 0 {
                                        for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                            cfidx,
                                            "default",
                                            false,
                                            0,
                                            &mut cls_visited,
                                        ) {
                                            let nested = format!("{cls_name}.{rem_container}");
                                            self.collect_jsts_class_method(
                                                cls_fidx,
                                                &nested,
                                                &call.callee_name,
                                                &mut exact_matches,
                                            );
                                        }
                                    }
                                }
                            }
                            break;
                        }
                    }
                } else {
                    // `import { Worker } from './worker'`, `import api from './api'`,
                    // or `import { sub } from './barrel'` (where barrel has `export * as sub` / `export { sub }`)
                    let imported_sym = imp.imported_name.as_deref().unwrap_or(&imp.local_name);
                    let allow_local = imp.source_hint.is_empty();
                    let mut ns_files = Vec::new();
                    let mut ns_visited = HashSet::new();
                    for &target_fidx in &target_files {
                        let (found, ext) = self.resolve_jsts_namespace_in_file(
                            target_fidx,
                            imported_sym,
                            allow_local,
                            0,
                            &mut ns_visited,
                        );
                        if ext {
                            saw_external_reexport = true;
                        }
                        ns_files.extend(found);
                    }
                    if rest_segs.is_empty() {
                        if !ns_files.is_empty() {
                            let mut visited = HashSet::new();
                            for &nfidx in &ns_files {
                                match self.resolve_jsts_symbol_in_file(
                                    nfidx,
                                    &call.callee_name,
                                    call.is_constructor_call,
                                    is_upper_callee,
                                    false,
                                    0,
                                    &mut visited,
                                ) {
                                    PyLookup::Found(hits) => exact_matches.extend(hits),
                                    PyLookup::ExternalReexport => saw_external_reexport = true,
                                    PyLookup::NotFound => {}
                                }
                            }
                        } else if !call.is_constructor_call {
                            // Class static method or object property: `Worker.create()` / `api.fetch()`
                            let mut cls_visited = HashSet::new();
                            for &target_fidx in &target_files {
                                for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                    target_fidx,
                                    imported_sym,
                                    allow_local,
                                    0,
                                    &mut cls_visited,
                                ) {
                                    self.collect_jsts_class_method(
                                        cls_fidx,
                                        &cls_name,
                                        &call.callee_name,
                                        &mut exact_matches,
                                    );
                                }
                            }
                        }
                    } else if !ns_files.is_empty() {
                        let mut current_files = ns_files;
                        for (idx, seg) in rest_segs.iter().enumerate() {
                            let is_last = idx + 1 == rest_segs.len();
                            let mut next_ns = Vec::new();
                            let mut v = HashSet::new();
                            for &cfidx in &current_files {
                                let (found, ext) = self
                                    .resolve_jsts_namespace_in_file(cfidx, seg, false, 0, &mut v);
                                if ext {
                                    saw_external_reexport = true;
                                }
                                next_ns.extend(found);
                            }
                            if !next_ns.is_empty() {
                                current_files = next_ns;
                                if is_last {
                                    let mut visited = HashSet::new();
                                    for &nfidx in &current_files {
                                        match self.resolve_jsts_symbol_in_file(
                                            nfidx,
                                            &call.callee_name,
                                            call.is_constructor_call,
                                            is_upper_callee,
                                            false,
                                            0,
                                            &mut visited,
                                        ) {
                                            PyLookup::Found(hits) => exact_matches.extend(hits),
                                            PyLookup::ExternalReexport => {
                                                saw_external_reexport = true;
                                            }
                                            PyLookup::NotFound => {}
                                        }
                                    }
                                }
                                continue;
                            }
                            if !call.is_constructor_call {
                                let rem_container = rest_segs[idx..].join(".");
                                let mut cls_visited = HashSet::new();
                                for &cfidx in &current_files {
                                    for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                        cfidx,
                                        &rem_container,
                                        false,
                                        0,
                                        &mut cls_visited,
                                    ) {
                                        self.collect_jsts_class_method(
                                            cls_fidx,
                                            &cls_name,
                                            &call.callee_name,
                                            &mut exact_matches,
                                        );
                                    }
                                }
                            }
                            break;
                        }
                    } else if !call.is_constructor_call {
                        // Nested object container: `import { api } from './api'; api.users.list()`
                        // or `import api from './api'; api.users.list()`.
                        let rest_joined = rest_segs.join(".");
                        let mut cls_visited = HashSet::new();
                        for &target_fidx in &target_files {
                            for (cls_fidx, cls_name) in self.resolve_jsts_class_in_file(
                                target_fidx,
                                imported_sym,
                                false,
                                0,
                                &mut cls_visited,
                            ) {
                                let nested_container = format!("{cls_name}.{rest_joined}");
                                self.collect_jsts_class_method(
                                    cls_fidx,
                                    &nested_container,
                                    &call.callee_name,
                                    &mut exact_matches,
                                );
                            }
                        }
                    }

                    // Propagate external re-exports on qualified calls (e.g. `export { z } from 'zod';`
                    // followed by `z.string()`), so they stay External instead of falling through to Step 7.
                    if exact_matches.is_empty() && !saw_external_reexport {
                        let mut ext_visited = HashSet::new();
                        for &target_fidx in &target_files {
                            if matches!(
                                self.resolve_jsts_symbol_in_file(
                                    target_fidx,
                                    imported_sym,
                                    false,
                                    false,
                                    false,
                                    0,
                                    &mut ext_visited,
                                ),
                                PyLookup::ExternalReexport
                            ) {
                                saw_external_reexport = true;
                                break;
                            }
                        }
                    }
                }

                if saw_external_reexport && exact_matches.is_empty() {
                    return ImportLookup::ExternalImport;
                }
            }
        }

        if !exact_matches.is_empty() {
            ImportLookup::Matched(tag_matches(
                exact_matches.into_iter().collect(),
                Confidence::Exact,
            ))
        } else if matched_external_import && !matched_project_import {
            ImportLookup::ExternalImport
        } else {
            ImportLookup::NotImported
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_jsts_symbol_in_file(
        &self,
        file_idx: usize,
        name: &str,
        is_constructor: bool,
        is_upper_callee: bool,
        allow_local_imports: bool,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> PyLookup {
        let key_kind = match (is_constructor, allow_local_imports) {
            (true, true) => "js-new-loc",
            (true, false) => "js-new",
            (false, true) => "js-sym-loc",
            (false, false) => "js-sym",
        };
        if !visited.insert((file_idx, key_kind.to_string(), name.to_string())) {
            return PyLookup::NotFound;
        }

        if is_constructor {
            let ctors = self.same_file_jsts_constructor(file_idx, name);
            if !ctors.is_empty() {
                return PyLookup::Found(ctors);
            }
        }

        let mut results = Vec::new();
        let mut wrapper_results = Vec::new();
        for &idx in self.named_in(file_idx, name) {
            let info = &self.indexed[idx];
            if info.kind == SymbolKind::Method {
                continue;
            }
            if info.is_export_only
                || (info.lexical_parent_range.is_none()
                    && (allow_local_imports || info.is_exported))
            {
                results.push(idx);
            } else if allow_local_imports && info.in_anon_wrapper {
                wrapper_results.push(idx);
            }
        }
        if !results.is_empty() {
            return PyLookup::Found(results);
        }
        if !wrapper_results.is_empty() {
            return PyLookup::Found(wrapper_results);
        }

        if !is_constructor && is_upper_callee {
            let comp = self.same_file_jsts_component_class(file_idx, name);
            if !comp.is_empty() {
                return PyLookup::Found(comp);
            }
        }

        if depth >= MAX_REEXPORT_DEPTH {
            return PyLookup::NotFound;
        }

        let mut saw_external = false;
        self.follow_imports(file_idx, name, allow_local_imports, |hop| {
            let Some(target) = hop.file else {
                saw_external = true;
                return;
            };
            match self.resolve_jsts_symbol_in_file(
                target,
                hop.name,
                is_constructor,
                is_upper_callee,
                hop.allow_local_imports,
                depth + 1,
                visited,
            ) {
                PyLookup::Found(hits) => results.extend(hits),
                PyLookup::ExternalReexport => saw_external = true,
                PyLookup::NotFound => {}
            }
        });
        if !results.is_empty() {
            PyLookup::Found(results)
        } else if saw_external {
            PyLookup::ExternalReexport
        } else {
            PyLookup::NotFound
        }
    }

    pub(super) fn resolve_jsts_class_in_file(
        &self,
        file_idx: usize,
        class_name: &str,
        allow_local_imports: bool,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> Vec<(usize, String)> {
        let key_kind = if allow_local_imports {
            "js-cls-loc"
        } else {
            "js-cls"
        };
        if !visited.insert((file_idx, key_kind.to_string(), class_name.to_string())) {
            return Vec::new();
        }
        if self.file_has_class(file_idx, class_name) {
            return vec![(file_idx, class_name.to_string())];
        }
        if depth >= MAX_REEXPORT_DEPTH {
            return Vec::new();
        }

        let mut results = Vec::new();
        self.follow_imports(file_idx, class_name, allow_local_imports, |hop| {
            if let Some(target) = hop.file {
                results.extend(self.resolve_jsts_class_in_file(
                    target,
                    hop.name,
                    hop.allow_local_imports,
                    depth + 1,
                    visited,
                ));
            }
        });
        results
    }

    /// Files that `ns_name` names as a namespace (`import * as ns`, `export * as ns`, or a
    /// re-export of one), plus whether an external package hid the answer.
    fn resolve_jsts_namespace_in_file(
        &self,
        file_idx: usize,
        ns_name: &str,
        allow_local_imports: bool,
        depth: usize,
        visited: &mut HashSet<VisitKey>,
    ) -> (Vec<usize>, bool) {
        let key_kind = if allow_local_imports {
            "js-ns-loc"
        } else {
            "js-ns"
        };
        let first_visit = visited.insert((file_idx, key_kind.to_string(), ns_name.to_string()));
        if !first_visit || depth >= MAX_REEXPORT_DEPTH {
            return (Vec::new(), false);
        }
        let mut out: Vec<usize> = Vec::new();
        let mut saw_external = false;
        self.follow_imports(file_idx, ns_name, allow_local_imports, |hop| {
            let found = match (hop.file, hop.kind) {
                // Unlike symbol lookups, `export * from 'pkg'` does not make a namespace external.
                (None, ImportKind::Glob) => return,
                (None, _) => {
                    saw_external = true;
                    return;
                }
                (Some(target), ImportKind::Module) => vec![target],
                (Some(target), _) => {
                    let (found, external) = self.resolve_jsts_namespace_in_file(
                        target,
                        hop.name,
                        hop.allow_local_imports,
                        depth + 1,
                        visited,
                    );
                    saw_external |= external;
                    found
                }
            };
            for f in found {
                if !out.contains(&f) {
                    out.push(f);
                }
            }
        });
        let external = saw_external && out.is_empty();
        (out, external)
    }

    /// Calls `visit` for every import or re-export in `file_idx` that can supply `name`.
    fn follow_imports(
        &self,
        file_idx: usize,
        name: &str,
        allow_local_imports: bool,
        mut visit: impl FnMut(Hop),
    ) {
        let file = &self.files[file_idx];
        for imp in &file.imports {
            if !imp.is_reexport && !allow_local_imports {
                continue;
            }
            let (target_name, allow_local) = match imp.kind {
                // `export default Foo;`, `export { foo as bar };` have no source: same-file alias.
                ImportKind::Symbol if imp.local_name == name => (
                    imp.imported_name.as_deref().unwrap_or(name),
                    imp.source_hint.is_empty(),
                ),
                ImportKind::Module if imp.local_name == name => ("default", false),
                // `export * from './sub'` or `module.exports = require('./sub')`
                // (per ESM spec, `export *` does not re-export `default`).
                ImportKind::Glob if imp.is_reexport && name != "default" => (name, false),
                _ => continue,
            };
            let hop = |file| Hop {
                file,
                name: target_name,
                allow_local_imports: allow_local,
                kind: imp.kind,
            };
            let targets = self.import_targets(file_idx, file, imp);
            if targets.is_empty() {
                visit(hop(None));
            }
            for &target in targets.iter() {
                visit(hop(Some(target)));
            }
        }
    }

    pub(super) fn collect_jsts_class_method(
        &self,
        file_idx: usize,
        class_name: &str,
        method_name: &str,
        matches: &mut BTreeSet<usize>,
    ) {
        matches.extend(self.jsts_class_methods(file_idx, class_name, method_name));
    }

    /// Project files an import can refer to; the importing file itself when it has no source.
    fn import_targets(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
    ) -> Cow<'a, [usize]> {
        if imp.source_hint.is_empty() {
            return Cow::Owned(vec![importing_fidx]);
        }
        let found = resolve_jsts_specifier(&file.path, &imp.source_hint)
            .iter()
            .map(|candidate| self.module_files(LanguageFamily::JsTs, candidate))
            .find(|files| !files.is_empty());
        Cow::Borrowed(found.unwrap_or_default())
    }

    pub(super) fn files_matching_jsts_import(
        &self,
        importing_fidx: usize,
        file: &ExtractedFile,
        imp: &RawImport,
    ) -> Vec<usize> {
        self.import_targets(importing_fidx, file, imp).into_owned()
    }
}

pub(super) fn resolve_jsts_specifier(importing_file: &str, specifier: &str) -> Vec<String> {
    let trimmed = specifier.trim();
    if trimmed.is_empty() {
        return Vec::new();
    }
    let normalized_spec = strip_jsts_specifier_ext(trimmed);

    if normalized_spec == "."
        || normalized_spec == ".."
        || normalized_spec.starts_with("./")
        || normalized_spec.starts_with("../")
    {
        let mut segs: Vec<&str> = importing_file
            .split('/')
            .filter(|s| !s.is_empty())
            .collect();
        segs.pop(); // drop importing filename
        for part in normalized_spec.split('/') {
            match part {
                "" | "." => {}
                ".." => {
                    if segs.is_empty() {
                        return Vec::new();
                    }
                    segs.pop();
                }
                other => segs.push(other),
            }
        }
        if segs.last().copied() == Some("index") {
            segs.pop();
        }
        return vec![segs.join("/")];
    }

    // Common project path aliases (`@/utils`, `~/lib/foo`) — NOT npm scoped packages (`@scope/pkg`).
    // Walk ancestors of `importing_file` nearest-first so monorepo apps (`apps/web/src/utils.ts`)
    // resolve before root `src/utils.ts`.
    if let Some(rest) = normalized_spec
        .strip_prefix("@/")
        .or_else(|| normalized_spec.strip_prefix("~/"))
    {
        let mut segs: Vec<&str> = rest.split('/').filter(|s| !s.is_empty()).collect();
        if segs.last().copied() == Some("index") {
            segs.pop();
        }
        let cleaned = segs.join("/");
        let mut dir_parts: Vec<&str> = importing_file
            .split('/')
            .filter(|s| !s.is_empty())
            .collect();
        dir_parts.pop(); // drop importing filename

        let mut out = Vec::new();
        // Pass 1: `<ancestor>/src/<cleaned>` nearest-first.
        let mut parts = dir_parts.clone();
        loop {
            let dir_str = parts.join("/");
            let via_src = join_slash(&join_slash(&dir_str, "src"), &cleaned);
            if !out.contains(&via_src) {
                out.push(via_src);
            }
            if parts.is_empty() {
                break;
            }
            parts.pop();
        }
        // Pass 2: `<ancestor>/<cleaned>` nearest-first.
        let mut parts = dir_parts;
        loop {
            let dir_str = parts.join("/");
            let direct = join_slash(&dir_str, &cleaned);
            if !out.contains(&direct) {
                out.push(direct);
            }
            if parts.is_empty() {
                break;
            }
            parts.pop();
        }
        return out;
    }

    // Bare package specifiers (`react`, `node:fs`, `lodash/fp`, `@scope/pkg`) are external.
    Vec::new()
}

pub(super) fn is_jsts_builtin_global(qual: &str) -> bool {
    let root = qual.split('.').next().unwrap_or(qual);
    matches!(
        root,
        "console"
            | "JSON"
            | "Object"
            | "Array"
            | "String"
            | "Number"
            | "Boolean"
            | "Math"
            | "Date"
            | "RegExp"
            | "Promise"
            | "Reflect"
            | "Proxy"
            | "Symbol"
            | "BigInt"
            | "Intl"
            | "Atomics"
            | "Map"
            | "Set"
            | "WeakMap"
            | "WeakSet"
            | "Error"
            | "TypeError"
            | "RangeError"
            | "SyntaxError"
            | "ReferenceError"
            | "ArrayBuffer"
            | "SharedArrayBuffer"
            | "DataView"
            | "Uint8Array"
            | "Int8Array"
            | "Uint16Array"
            | "Int16Array"
            | "Uint32Array"
            | "Int32Array"
            | "Float32Array"
            | "Float64Array"
            | "BigInt64Array"
            | "BigUint64Array"
            | "URL"
            | "URLSearchParams"
            | "TextEncoder"
            | "TextDecoder"
            | "AbortController"
            | "AbortSignal"
            | "Headers"
            | "Request"
            | "Response"
            | "FormData"
            | "Blob"
            | "File"
            | "ReadableStream"
            | "WritableStream"
            | "TransformStream"
            | "WebSocket"
            | "Event"
            | "CustomEvent"
            | "EventTarget"
            | "process"
            | "Buffer"
            | "global"
            | "globalThis"
            | "window"
            | "document"
            | "navigator"
            | "location"
            | "history"
            | "localStorage"
            | "sessionStorage"
            | "performance"
            | "crypto"
            | "screen"
            | "self"
    )
}

pub(super) fn is_jsts_builtin_fn(name: &str) -> bool {
    matches!(
        name,
        "setTimeout"
            | "clearTimeout"
            | "setInterval"
            | "clearInterval"
            | "setImmediate"
            | "clearImmediate"
            | "queueMicrotask"
            | "requestAnimationFrame"
            | "cancelAnimationFrame"
            | "parseInt"
            | "parseFloat"
            | "isNaN"
            | "isFinite"
            | "encodeURI"
            | "decodeURI"
            | "encodeURIComponent"
            | "decodeURIComponent"
            | "atob"
            | "btoa"
            | "structuredClone"
            | "fetch"
            | "require"
            | "eval"
            | "alert"
            | "confirm"
            | "prompt"
            | "Number"
            | "String"
            | "Boolean"
            | "Symbol"
            | "BigInt"
            | "Object"
            | "Array"
            | "Error"
            | "TypeError"
            | "RangeError"
            | "SyntaxError"
            | "ReferenceError"
            | "Date"
            | "RegExp"
            | "Map"
            | "Set"
            | "WeakMap"
            | "WeakSet"
            | "Promise"
            | "URL"
            | "URLSearchParams"
            | "AbortController"
            | "TextEncoder"
            | "TextDecoder"
            | "Headers"
            | "Request"
            | "Response"
            | "FormData"
            | "Blob"
            | "Uint8Array"
    )
}

pub(super) fn strip_jsts_specifier_ext(spec: &str) -> &str {
    for ext in [".tsx", ".ts", ".mts", ".cts", ".jsx", ".js", ".mjs", ".cjs"] {
        if let Some(stripped) = spec.strip_suffix(ext) {
            return stripped;
        }
    }
    spec
}
