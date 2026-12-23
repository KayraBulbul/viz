use super::*;

impl<'a> ResolverCtx<'a> {
    // ---- Go resolution ----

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
        let Some(pkg_files) = self.go_packages.get(&pkg_key) else {
            return Vec::new();
        };
        let mut hits = Vec::new();
        for &other_fidx in pkg_files {
            if other_fidx == file_idx {
                continue;
            }
            for &i in &self.file_nodes[other_fidx] {
                let info = &self.indexed[i];
                if info.name == callee_name
                    && info.kind != SymbolKind::Method
                    && info.lexical_parent_range.is_none()
                {
                    hits.push(i);
                }
            }
        }
        hits
    }

    pub(super) fn go_files_for_import(&self, import_path: &str) -> Vec<usize> {
        if !self.go_modules.is_empty() {
            for (mod_path, mod_dir) in self.go_modules {
                if import_path == mod_path {
                    return self.go_dir_files.get(mod_dir).cloned().unwrap_or_default();
                }
                if let Some(sub) = import_path.strip_prefix(&format!("{mod_path}/")) {
                    let target_dir = join_slash(mod_dir, sub);
                    return self
                        .go_dir_files
                        .get(&target_dir)
                        .cloned()
                        .unwrap_or_default();
                }
            }
            return Vec::new();
        }

        if is_go_stdlib_import(import_path) {
            return Vec::new();
        }
        if let Some(files) = self.go_dir_files.get(import_path) {
            return files.clone();
        }
        // Without `go.mod`, match a multi-segment import path suffix against project package dirs.
        if import_path.contains('/') {
            let mut best: Option<(usize, &Vec<usize>)> = None;
            for (dir, files) in self.go_dir_files {
                if dir.is_empty() {
                    continue;
                }
                if import_path == dir || import_path.ends_with(&format!("/{dir}")) {
                    let score = dir.len();
                    if best.is_none_or(|(best_len, _)| score > best_len) {
                        best = Some((score, files));
                    }
                }
            }
            if let Some((_, files)) = best {
                return files.clone();
            }
        }
        Vec::new()
    }

    /// Returns `Some(target_files)` if `imp` binds the given package qualifier `alias`.
    /// For unaliased imports (`import "example.com/p/internal/go-auth"` where files declare
    /// `package auth`), matches against the imported package's declared `package_name`.
    pub(super) fn go_import_matches_alias(
        &self,
        imp: &RawImport,
        alias: &str,
    ) -> Option<Vec<usize>> {
        if imp.is_aliased {
            if imp.local_name == alias {
                return Some(self.go_files_for_import(&imp.source_hint));
            }
            return None;
        }
        let target_files = self.go_files_for_import(&imp.source_hint);
        if target_files.is_empty() {
            return (imp.local_name == alias).then_some(Vec::new());
        }
        let any_pkg_declared = target_files
            .iter()
            .any(|&fidx| self.files[fidx].package_name.is_some());
        if any_pkg_declared {
            let matching: Vec<usize> = target_files
                .into_iter()
                .filter(|&fidx| self.files[fidx].package_name.as_deref() == Some(alias))
                .collect();
            if !matching.is_empty() {
                return Some(matching);
            }
            None
        } else if imp.local_name == alias {
            Some(target_files)
        } else {
            None
        }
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

        for imp in &file.imports {
            if call.qualifier.is_none() && !call.is_method_call {
                if imp.kind != ImportKind::Glob {
                    continue;
                }
                let target_files = self.go_files_for_import(&imp.source_hint);
                if target_files.is_empty() {
                    continue;
                }
                for target_fidx in target_files {
                    for &i in &self.file_nodes[target_fidx] {
                        let info = &self.indexed[i];
                        if info.name == call.callee_name
                            && info.is_exported
                            && info.kind != SymbolKind::Method
                            && info.lexical_parent_range.is_none()
                        {
                            matched_project_import = true;
                            exact_matches.insert(i);
                        }
                    }
                }
            } else if let Some(qual) = call.qualifier.as_deref() {
                if imp.kind != ImportKind::Module {
                    continue;
                }
                let Some(root_qual) = qual.split('.').next() else {
                    continue;
                };
                let Some(target_files) = self.go_import_matches_alias(imp, root_qual) else {
                    continue;
                };
                if target_files.is_empty() {
                    matched_external_import = true;
                    continue;
                }
                matched_project_import = true;
                if qual == root_qual {
                    for target_fidx in target_files {
                        for &i in &self.file_nodes[target_fidx] {
                            let info = &self.indexed[i];
                            if info.name == call.callee_name
                                && info.is_exported
                                && info.kind != SymbolKind::Method
                                && info.lexical_parent_range.is_none()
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
        } else if matched_external_import && !matched_project_import {
            ImportLookup::ExternalImport
        } else {
            ImportLookup::NotImported
        }
    }
}

pub(super) fn is_go_stdlib_import(path: &str) -> bool {
    let first = path.split('/').next().unwrap_or(path);
    // In Go, standard library top-level packages have no dot in the first path element.
    matches!(
        first,
        "archive"
            | "bufio"
            | "bytes"
            | "cmp"
            | "compress"
            | "container"
            | "context"
            | "crypto"
            | "database"
            | "debug"
            | "embed"
            | "encoding"
            | "errors"
            | "expvar"
            | "flag"
            | "fmt"
            | "go"
            | "hash"
            | "html"
            | "image"
            | "index"
            | "io"
            | "iter"
            | "log"
            | "maps"
            | "math"
            | "mime"
            | "net"
            | "os"
            | "path"
            | "plugin"
            | "reflect"
            | "regexp"
            | "runtime"
            | "slices"
            | "sort"
            | "strconv"
            | "strings"
            | "structs"
            | "sync"
            | "syscall"
            | "testing"
            | "text"
            | "time"
            | "unicode"
            | "unique"
            | "unsafe"
            | "weak"
            | "C"
    )
}

pub(super) fn is_go_builtin_fn(name: &str) -> bool {
    matches!(
        name,
        "append"
            | "cap"
            | "clear"
            | "close"
            | "complex"
            | "copy"
            | "delete"
            | "imag"
            | "len"
            | "make"
            | "max"
            | "min"
            | "new"
            | "panic"
            | "print"
            | "println"
            | "real"
            | "recover"
    )
}
