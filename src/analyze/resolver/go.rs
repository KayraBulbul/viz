use super::*;

/// Top-level standard library packages, sorted. They have no dot in their first path element.
#[rustfmt::skip]
const GO_STDLIB: &[&str] = &[
    "C", "archive", "bufio", "bytes", "cmp", "compress", "container", "context", "crypto",
    "database", "debug", "embed", "encoding", "errors", "expvar", "flag", "fmt", "go", "hash",
    "html", "image", "index", "io", "iter", "log", "maps", "math", "mime", "net", "os", "path",
    "plugin", "reflect", "regexp", "runtime", "slices", "sort", "strconv", "strings", "structs",
    "sync", "syscall", "testing", "text", "time", "unicode", "unique", "unsafe", "weak",
];

/// Predeclared Go functions, sorted.
#[rustfmt::skip]
const GO_BUILTINS: &[&str] = &[
    "append", "cap", "clear", "close", "complex", "copy", "delete", "imag", "len", "make", "max",
    "min", "new", "panic", "print", "println", "real", "recover",
];

impl<'a> ResolverCtx<'a> {
    /// Package-level definitions called `name` in file `fidx`: no methods, nothing nested.
    pub(super) fn package_level_named(
        &self,
        fidx: usize,
        name: &str,
    ) -> impl Iterator<Item = usize> + 'a {
        let indexed = self.indexed;
        let defs = self.named_in(fidx, name).iter().copied();
        defs.filter(move |&i| {
            indexed[i].kind != SymbolKind::Method && indexed[i].lexical_parent_range.is_none()
        })
    }

    pub(super) fn same_go_package_fn(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        callee_name: &str,
    ) -> Vec<usize> {
        let pkg_key = (
            parent_dir(&file.path).to_string(),
            file.package_name.clone().unwrap_or_default(),
        );
        let pkg_files = self
            .go_packages
            .get(&pkg_key)
            .map_or(&[][..], Vec::as_slice);
        pkg_files
            .iter()
            .filter(|&&other_fidx| other_fidx != file_idx)
            .flat_map(|&other_fidx| self.package_level_named(other_fidx, callee_name))
            .collect()
    }

    pub(super) fn go_files_for_import(&self, import_path: &str) -> &'a [usize] {
        let dir_files = |dir: &str| self.go_dir_files.get(dir).map_or(&[][..], Vec::as_slice);

        if !self.go_modules.is_empty() {
            // `go_modules` is sorted by module path length, longest first, then by dir. Try the
            // import path itself, then each shorter `/`-prefix, so the first hit is the first
            // module the sorted list would have matched.
            let ends = std::iter::once(import_path.len())
                .chain(import_path.rmatch_indices('/').map(|(end, _)| end));
            for end in ends {
                let first = self.go_modules.partition_point(|m| m.0.len() > end);
                let same_len = &self.go_modules[first..];
                let same_len = &same_len[..same_len.partition_point(|m| m.0.len() == end)];
                if let Some((_, mod_dir)) = same_len.iter().find(|m| m.0 == import_path[..end]) {
                    let sub = import_path.get(end + 1..).unwrap_or("");
                    return dir_files(&join_slash(mod_dir, sub));
                }
            }
            return &[];
        }

        if is_go_stdlib_import(import_path) {
            return &[];
        }
        if let Some(files) = self.go_dir_files.get(import_path) {
            return files;
        }
        // Without `go.mod`, the longest project package dir that ends the import path wins.
        import_path
            .match_indices('/')
            .map(|(slash, _)| &import_path[slash + 1..])
            .find(|dir| !dir.is_empty() && self.go_dir_files.contains_key(*dir))
            .map_or(&[], dir_files)
    }

    /// Returns `Some(target_files)` if `imp` binds the given package qualifier `alias`.
    /// For unaliased imports (`import "example.com/p/internal/go-auth"` where files declare
    /// `package auth`), matches against the imported package's declared `package_name`.
    pub(super) fn go_import_matches_alias(
        &self,
        imp: &RawImport,
        alias: &str,
    ) -> Option<Vec<usize>> {
        if imp.is_aliased && imp.local_name != alias {
            return None;
        }
        let files = self.go_files_for_import(&imp.source_hint);
        let declares_package =
            !imp.is_aliased && files.iter().any(|&f| self.files[f].package_name.is_some());
        if !declares_package {
            return (imp.local_name == alias).then(|| files.to_vec());
        }
        let matching: Vec<usize> = files
            .iter()
            .copied()
            .filter(|&f| self.files[f].package_name.as_deref() == Some(alias))
            .collect();
        (!matching.is_empty()).then_some(matching)
    }

    pub(super) fn resolve_go_imports(
        &self,
        _file_idx: usize,
        file: &ExtractedFile,
        call: &RawCall,
    ) -> ImportLookup {
        let mut matched_external_import = false;
        let mut matched_project_import = false;
        let mut exact_matches: BTreeSet<usize> = BTreeSet::new();
        let exported_in = |fidx: usize| {
            self.package_level_named(fidx, &call.callee_name)
                .filter(|&i| self.indexed[i].is_exported)
        };

        for imp in &file.imports {
            if let Some(qual) = call.qualifier.as_deref() {
                if imp.kind != ImportKind::Module {
                    continue;
                }
                let root_qual = qual.split('.').next().unwrap_or(qual);
                let Some(target_files) = self.go_import_matches_alias(imp, root_qual) else {
                    continue;
                };
                if target_files.is_empty() {
                    matched_external_import = true;
                    continue;
                }
                matched_project_import = true;
                if qual == root_qual {
                    exact_matches.extend(target_files.into_iter().flat_map(exported_in));
                }
            } else if !call.is_method_call && imp.kind == ImportKind::Glob {
                let target_files = self.go_files_for_import(&imp.source_hint);
                exact_matches.extend(target_files.iter().copied().flat_map(exported_in));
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
}

fn is_go_stdlib_import(path: &str) -> bool {
    let first = path.split('/').next().unwrap_or(path);
    GO_STDLIB.binary_search(&first).is_ok()
}

pub(super) fn is_go_builtin_fn(name: &str) -> bool {
    GO_BUILTINS.binary_search(&name).is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn name_tables_are_sorted() {
        assert!(GO_STDLIB.is_sorted());
        assert!(GO_BUILTINS.is_sorted());
    }
}
