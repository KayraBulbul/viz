use super::*;
use crate::analyze::go::is_go_exported;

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
    /// Package-level `callee_name` in the other files of `file`'s package (Go and Odin).
    pub(super) fn same_go_package_fn(
        &self,
        file_idx: usize,
        file: &ExtractedFile,
        callee_name: &str,
    ) -> Vec<usize> {
        let family = file.language.family();
        self.named_in_files(family, self.go_package_files(file), callee_name)
            .filter(|&i| {
                let info = &self.indexed[i];
                // Odin's file-private procedures are visible to their own file only.
                info.file_idx != file_idx
                    && info.is_package_level()
                    && !declares_file_private(&self.files[info.file_idx], callee_name)
            })
            .collect()
    }

    /// A number for the package of the Go file `file_idx`, if only that can use a field or
    /// variable `name`.
    pub(super) fn go_private_package(&self, file_idx: usize, name: &str) -> Option<usize> {
        let file = &self.files[file_idx];
        let is_private = file.language == Language::Go && !is_go_exported(name);
        let package = self.go_package_files(file);
        package.first().copied().filter(|_| is_private)
    }

    /// Whether the call at `site` may lead to `slot`: a field that a struct in its package or an
    /// imported one has, unlike `t.Run()` and `err.Error()`, or a table, unlike the function in
    /// `slices.Sort[[]int](x)`.
    pub(super) fn go_may_use(&self, site: &CallSite, slot: &Slot) -> bool {
        let name = match slot {
            _ if site.family != LanguageFamily::Go => return true,
            Slot::Field(name) => name,
            _ => return !matches!(self.resolve_go_imports(site), ImportLookup::ExternalImport),
        };
        let mut visible = self.go_visible_fields.borrow_mut();
        let visible = visible.entry((site.file_idx, name.clone()));
        *visible.or_insert_with(|| {
            let declaring = self.by_go_field.of(LanguageFamily::Go).get(&**name);
            let declares = |files: &[usize]| {
                let mut declaring = declaring.into_iter().flatten();
                declaring.any(|file_idx| files.binary_search(file_idx).is_ok())
            };
            let mut imports = site.file.imports.iter();
            declares(self.go_package_files(site.file))
                || imports.any(|imp| declares(self.go_files_for_import(&imp.source_hint)))
        })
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

    pub(super) fn resolve_go_imports(&self, site: &CallSite) -> ImportLookup {
        let (file, call) = (site.file, site.call);
        let mut scan = ImportScan::default();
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
                    scan.external = true;
                    continue;
                }
                scan.project = true;
                if qual == root_qual {
                    scan.exact
                        .extend(target_files.into_iter().flat_map(exported_in));
                }
            } else if !call.is_method_call && imp.kind == ImportKind::Glob {
                let target_files = self.go_files_for_import(&imp.source_hint);
                scan.exact
                    .extend(target_files.iter().copied().flat_map(exported_in));
            }
        }

        scan.finish()
    }

    /// Methods of `container` declared in other files of the same Go package.
    pub(super) fn go_sibling_methods(&self, site: &CallSite, container: &str) -> Vec<usize> {
        let name = site.call.callee_name.as_str();
        self.named_in_files(site.family, self.go_package_files(site.file), name)
            .filter(|&i| {
                let info = &self.indexed[i];
                info.file_idx != site.file_idx && info.is_method_of(container)
            })
            .collect()
    }

    pub(super) fn enqueue_go_base(
        &self,
        src_fidx: usize,
        expr: &str,
        queue: &mut Vec<(usize, String)>,
    ) {
        let src_file = &self.files[src_fidx];
        let Some((pkg_alias, base_cls)) = expr.rsplit_once('.') else {
            for &f in self.go_package_files(src_file) {
                if self.file_has_class(f, expr) {
                    queue.push((f, expr.to_string()));
                }
            }
            return;
        };
        for imp in src_file
            .imports
            .iter()
            .filter(|imp| imp.kind == ImportKind::Module)
        {
            let targets = self
                .go_import_matches_alias(imp, pkg_alias)
                .unwrap_or_default();
            for target in targets
                .into_iter()
                .filter(|&t| self.file_has_class(t, base_cls))
            {
                queue.push((target, base_cls.to_string()));
            }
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
