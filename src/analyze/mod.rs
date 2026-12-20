pub mod ccpp;
pub mod go;
pub mod jsts;
pub mod lua;
pub mod python;
pub mod resolver;
pub mod rust;

use crate::schema::{Edge, FileInfo, Language, Node, SymbolKind};
use rayon::prelude::*;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::io::{self, Write};
use std::path::Path;
use tree_sitter::Parser;

const MAX_FILE_BYTES: u64 = 10 * 1024 * 1024;
const MAX_SIGNATURE_LEN: usize = 160;

#[derive(Debug, Clone)]
pub struct RawDef {
    pub name: String,
    pub qualified_name: String,
    pub container: Option<String>,
    pub module_scope: String,
    pub lexical_parent_range: Option<(usize, usize)>,
    pub kind: SymbolKind,
    pub line: usize,
    pub end_line: usize,
    pub col: usize,
    pub signature: String,
    pub is_exported: bool,
    pub is_export_only: bool,
    pub inner_self_name: Option<String>,
    pub in_anon_wrapper: bool,
    pub is_main: bool,
    pub start_byte: usize,
    pub end_byte: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportKind {
    Module,
    Symbol,
    Glob,
}

#[derive(Debug, Clone)]
pub struct RawImport {
    pub local_name: String,
    pub imported_name: Option<String>,
    pub source_hint: String,
    pub kind: ImportKind,
    pub relative_dots: usize,
    pub module_scope: String,
    pub is_reexport: bool,
    pub is_aliased: bool,
}

#[derive(Debug, Clone)]
pub struct RawCall {
    pub callee_name: String,
    pub qualifier: Option<String>,
    pub raw_target: String,
    pub line: usize,
    pub col: usize,
    pub byte: usize,
    pub is_method_call: bool,
    pub is_constructor_call: bool,
}

#[derive(Debug, Clone)]
pub struct RawDeclaredMod {
    pub name: String,
    pub module_scope: String,
    pub is_inline: bool,
    pub path_attrs: Vec<String>,
    pub has_unconditional_path_attr: bool,
    pub is_cfg_gated: bool,
}

#[derive(Debug, Clone)]
pub struct ExtractedFile {
    pub path: String,
    pub language: Language,
    pub defs: Vec<RawDef>,
    pub imports: Vec<RawImport>,
    pub calls: Vec<RawCall>,
    pub class_bases: HashMap<String, Vec<String>>,
    /// Maps `module_scope` -> type names (`struct`/`enum`/`type`/`trait`) declared in that scope.
    pub defined_types: HashMap<String, HashSet<String>>,
    /// Rust `mod x;` and `mod x { ... }` declarations (including `#[path = "..."]` attributes).
    pub declared_mods: Vec<RawDeclaredMod>,
    /// Go `package <name>` declaration for same-package resolution across sibling `.go` files.
    pub package_name: Option<String>,
    pub allow_module_entry: bool,
    pub line_count: usize,
}

#[derive(Debug, Clone, Default)]
pub struct RustWorkspaceInfo {
    /// Maps normalized crate name (`-` -> `_`) to `<manifest_dir>/src` (or `<manifest_dir>`).
    pub crate_srcs: HashMap<String, String>,
    /// Set of relative directories that contain a `Cargo.toml` file (empty string `""` for repo root).
    pub manifest_dirs: HashSet<String>,
    /// Discovered Go modules as `(module_path, manifest_dir)` pairs sorted by longest `module_path` first.
    pub go_modules: Vec<(String, String)>,
}

pub trait LanguageExtractor: Sync {
    fn ts_language(&self) -> tree_sitter::Language;
    fn extract(&self, path: &str, source: &str, tree: &tree_sitter::Tree) -> ExtractedFile;
}

pub fn extractor_for(language: Language) -> Option<&'static dyn LanguageExtractor> {
    match language {
        Language::Rust => Some(&rust::RustExtractor),
        Language::Python => Some(&python::PythonExtractor),
        Language::TypeScript => Some(&jsts::TsExtractor),
        Language::Tsx => Some(&jsts::TsxExtractor),
        Language::JavaScript | Language::Jsx => Some(&jsts::JsExtractor),
        Language::Go => Some(&go::GoExtractor),
        Language::Lua => Some(&lua::LuaExtractor),
        Language::C => Some(&ccpp::CExtractor),
        Language::Cpp => Some(&ccpp::CppExtractor),
    }
}

pub fn analyze_files(
    root: &Path,
    files: &[FileInfo],
    rust_ws: &RustWorkspaceInfo,
) -> (Vec<Node>, Vec<Edge>, Vec<String>) {
    let mut extracted: Vec<ExtractedFile> = files
        .par_iter()
        .filter_map(|file| parse_single_file(root, file))
        .collect();

    extracted.sort_by(|a, b| a.path.cmp(&b.path));
    resolver::resolve_graph(&extracted, rust_ws)
}

/// Discovers Cargo package/`[lib]` names, manifest directories, and a deterministic cache fingerprint.
pub fn discover_rust_crates(root: &Path, files: &[FileInfo]) -> (RustWorkspaceInfo, String) {
    let mut info = RustWorkspaceInfo::default();
    let mut checked_manifests: HashSet<String> = HashSet::new();
    let mut checked_go_mods: HashSet<String> = HashSet::new();
    let mut fingerprint_entries: BTreeMap<String, String> = BTreeMap::new();

    for file in files {
        if file.language == Language::Go {
            let mut candidate_dirs: Vec<String> = Vec::new();
            let mut curr = Path::new(&file.path).parent();
            while let Some(p) = curr {
                candidate_dirs.push(p.to_string_lossy().into_owned());
                curr = p.parent();
            }
            if candidate_dirs.is_empty() {
                candidate_dirs.push(String::new());
            }
            for dir in candidate_dirs {
                let go_mod = if dir.is_empty() {
                    root.join("go.mod")
                } else {
                    root.join(&dir).join("go.mod")
                };
                if !go_mod.is_file() {
                    continue;
                }
                if checked_go_mods.insert(dir.clone()) {
                    if let Ok(content) = fs::read_to_string(&go_mod) {
                        if let Some(mod_path) = parse_go_module_path(&content) {
                            fingerprint_entries.insert(format!("go.mod:{dir}"), mod_path.clone());
                            info.go_modules.push((mod_path, dir.clone()));
                        }
                    }
                }
                break;
            }
            continue;
        }
        if file.language != Language::Rust {
            continue;
        }
        let mut candidate_dirs: Vec<String> = Vec::new();
        let mut curr = Path::new(&file.path).parent();
        while let Some(p) = curr {
            candidate_dirs.push(p.to_string_lossy().into_owned());
            curr = p.parent();
        }
        if candidate_dirs.is_empty() {
            candidate_dirs.push(String::new());
        }

        for dir in candidate_dirs {
            let cargo_toml = if dir.is_empty() {
                root.join("Cargo.toml")
            } else {
                root.join(&dir).join("Cargo.toml")
            };
            if !cargo_toml.is_file() {
                continue;
            }
            if checked_manifests.insert(dir.clone()) {
                info.manifest_dirs.insert(dir.clone());
                if let Ok(content) = fs::read_to_string(&cargo_toml) {
                    let names = parse_cargo_crate_names(&content);
                    if !names.is_empty() {
                        let src_dir = if dir.is_empty() {
                            if root.join("src").is_dir() {
                                "src".to_string()
                            } else {
                                String::new()
                            }
                        } else if root.join(&dir).join("src").is_dir() {
                            format!("{dir}/src")
                        } else {
                            dir.clone()
                        };
                        let mut norm_names: Vec<String> =
                            names.into_iter().map(|n| n.replace('-', "_")).collect();
                        norm_names.sort();
                        norm_names.dedup();
                        fingerprint_entries
                            .insert(dir.clone(), format!("{}={src_dir}", norm_names.join(",")));
                        for name in norm_names {
                            info.crate_srcs.insert(name, src_dir.clone());
                        }
                    }
                }
            }
            break;
        }
    }

    info.go_modules
        .sort_by(|a, b| b.0.len().cmp(&a.0.len()).then_with(|| a.1.cmp(&b.1)));

    let mut hasher = Sha256::new();
    for (dir, val) in &fingerprint_entries {
        hasher.update(dir.as_bytes());
        hasher.update(b":");
        hasher.update(val.as_bytes());
        hasher.update(b"\n");
    }
    let digest = hasher.finalize();
    let fp: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    (info, fp)
}

#[derive(Debug, Clone)]
pub(crate) struct RustCrateContext {
    /// Directory where `crate::` submodules live (e.g. `src`, `src/bin/tool`, `tests/it`).
    pub crate_dir: String,
    /// Exact crate root file path (e.g. `src/main.rs`, `src/lib.rs`, `src/bin/tool.rs`, `tests/it/main.rs`).
    pub explicit_root_file: Option<String>,
    /// True if `file_path` itself is a crate root file.
    pub is_crate_root_file: bool,
    /// Directory where child `mod foo;` declarations from this file look for files.
    pub child_mod_dir: String,
}

pub(crate) fn rust_crate_context(
    file_path: &str,
    manifest_dirs: &HashSet<String>,
    all_files: &HashMap<String, usize>,
) -> RustCrateContext {
    // Find nearest Cargo.toml manifest directory, or infer crate root from `/src/` when no Cargo.toml exists.
    let manifest_dir = find_nearest_manifest_dir(file_path, manifest_dirs).unwrap_or_else(|| {
        if let Some(pos) = file_path.rfind("/src/") {
            file_path[..pos].to_string()
        } else {
            String::new()
        }
    });

    let rel = if manifest_dir.is_empty() {
        file_path
    } else {
        file_path
            .strip_prefix(&format!("{manifest_dir}/"))
            .unwrap_or(file_path)
    };

    // 1. `build.rs` directly beside Cargo.toml (NEVER `src/cmd/build.rs` or `src/build.rs`).
    if rel == "build.rs" {
        return RustCrateContext {
            crate_dir: manifest_dir.clone(),
            explicit_root_file: Some(file_path.to_string()),
            is_crate_root_file: true,
            child_mod_dir: manifest_dir,
        };
    }

    // 2. `src/bin/...` directly under the manifest directory.
    if let Some(after) = rel.strip_prefix("src/bin/") {
        let parts: Vec<&str> = after.split('/').collect();
        let bin_dir = join_prefix(&manifest_dir, "src/bin");
        if parts.len() == 1 {
            return RustCrateContext {
                crate_dir: bin_dir.clone(),
                explicit_root_file: Some(file_path.to_string()),
                is_crate_root_file: true,
                child_mod_dir: bin_dir,
            };
        }
        let tool_dir = format!("{bin_dir}/{}", parts[0]);
        let root_file = format!("{tool_dir}/main.rs");
        if all_files.contains_key(&root_file) {
            let is_root = file_path == root_file;
            let child_dir = if is_root {
                tool_dir.clone()
            } else {
                rust_non_root_child_dir(file_path)
            };
            return RustCrateContext {
                crate_dir: tool_dir,
                explicit_root_file: Some(root_file),
                is_crate_root_file: is_root,
                child_mod_dir: child_dir,
            };
        }
        // Shared helper module directory under `src/bin/`, e.g. `src/bin/common/{mod,a,b}.rs`.
        return RustCrateContext {
            crate_dir: bin_dir,
            explicit_root_file: None,
            is_crate_root_file: false,
            child_mod_dir: rust_non_root_child_dir(file_path),
        };
    }

    // 3. `tests/`, `examples/`, `benches/` directly under the manifest directory (NEVER inside `src/`).
    for target_kind in ["tests", "examples", "benches"] {
        let prefix_marker = format!("{target_kind}/");
        if let Some(after) = rel.strip_prefix(&prefix_marker) {
            let parts: Vec<&str> = after.split('/').collect();
            let base_dir = join_prefix(&manifest_dir, target_kind);
            if parts.len() == 1 {
                return RustCrateContext {
                    crate_dir: base_dir.clone(),
                    explicit_root_file: Some(file_path.to_string()),
                    is_crate_root_file: true,
                    child_mod_dir: base_dir,
                };
            }
            let sub_dir = format!("{base_dir}/{}", parts[0]);
            let candidate_main = format!("{sub_dir}/main.rs");
            if all_files.contains_key(&candidate_main) {
                let is_root = file_path == candidate_main;
                let child_dir = if is_root {
                    sub_dir.clone()
                } else {
                    rust_non_root_child_dir(file_path)
                };
                return RustCrateContext {
                    crate_dir: sub_dir,
                    explicit_root_file: Some(candidate_main),
                    is_crate_root_file: is_root,
                    child_mod_dir: child_dir,
                };
            }
            // Shared helper module like `tests/common/mod.rs`.
            return RustCrateContext {
                crate_dir: base_dir,
                explicit_root_file: None,
                is_crate_root_file: false,
                child_mod_dir: rust_non_root_child_dir(file_path),
            };
        }
    }

    // 4. Normal crate source under `<manifest>/src/...` (or flat directory without `src/`).
    let crate_src = if rel.starts_with("src/") {
        join_prefix(&manifest_dir, "src")
    } else {
        manifest_dir
    };
    let is_lib_root = file_path == join_prefix(&crate_src, "lib.rs");
    let is_main_root = file_path == join_prefix(&crate_src, "main.rs");
    let is_root = is_lib_root || is_main_root;
    let explicit_root_file = if is_root {
        Some(file_path.to_string())
    } else {
        None
    };
    let child_dir = if is_root {
        crate_src.clone()
    } else {
        rust_non_root_child_dir(file_path)
    };

    RustCrateContext {
        crate_dir: crate_src,
        explicit_root_file,
        is_crate_root_file: is_root,
        child_mod_dir: child_dir,
    }
}

fn find_nearest_manifest_dir(file_path: &str, manifest_dirs: &HashSet<String>) -> Option<String> {
    let mut curr = Path::new(file_path).parent();
    while let Some(p) = curr {
        let s = p.to_string_lossy();
        if manifest_dirs.contains(s.as_ref()) {
            return Some(s.into_owned());
        }
        curr = p.parent();
    }
    if manifest_dirs.contains("") {
        return Some(String::new());
    }
    None
}

fn join_prefix(prefix: &str, tail: &str) -> String {
    if prefix.is_empty() {
        tail.to_string()
    } else {
        format!("{prefix}/{tail}")
    }
}

fn rust_non_root_child_dir(file_path: &str) -> String {
    let without_ext = file_path.strip_suffix(".rs").unwrap_or(file_path);
    if let Some(parent) = without_ext.strip_suffix("/mod") {
        parent.to_string()
    } else {
        without_ext.to_string()
    }
}

fn parse_cargo_crate_names(content: &str) -> Vec<String> {
    let mut names = Vec::new();
    let mut section = "";
    for raw_line in content.lines() {
        let line = raw_line.trim();
        if line.starts_with('[') {
            section = line;
            continue;
        }
        if section != "[package]" && section != "[lib]" {
            continue;
        }
        if let Some(rest) = line.strip_prefix("name") {
            let rest = rest.trim();
            if let Some(val) = rest.strip_prefix('=') {
                let val = val.trim();
                if let Some(stripped) = val.strip_prefix('"').and_then(|s| s.split('"').next()) {
                    if !stripped.is_empty() {
                        names.push(stripped.to_string());
                    }
                }
            }
        }
    }
    names
}

fn parse_single_file(root: &Path, file: &FileInfo) -> Option<ExtractedFile> {
    let extractor = extractor_for(file.language)?;
    if file.size > MAX_FILE_BYTES {
        warn(format!(
            "skipping '{}' ({} bytes exceeds {} byte limit)",
            file.path, file.size, MAX_FILE_BYTES
        ));
        return None;
    }

    let full_path = root.join(&file.path);
    let source = match fs::read_to_string(&full_path) {
        Ok(src) => src,
        Err(err) => {
            warn(format!("cannot read '{}': {err}", file.path));
            return None;
        }
    };

    let is_dot_h = file.language == Language::C && file.path.to_ascii_lowercase().ends_with(".h");
    if is_dot_h && looks_like_cpp_header(&source) {
        let mut cpp_parser = Parser::new();
        if cpp_parser
            .set_language(&ccpp::CppExtractor.ts_language())
            .is_ok()
        {
            if let Some((_, ext)) =
                extract_cpp_best(&file.path, &source, Language::C, &mut cpp_parser)
            {
                return Some(ext);
            }
        }
    }

    let mut parser = Parser::new();
    if let Err(err) = parser.set_language(&extractor.ts_language()) {
        warn(format!(
            "cannot load {} grammar for '{}': {err}",
            file.language.as_str(),
            file.path
        ));
        return None;
    }

    if file.language == Language::Cpp {
        if let Some((_, ext)) = extract_cpp_best(&file.path, &source, Language::Cpp, &mut parser) {
            return Some(ext);
        }
        warn(format!("tree-sitter failed to parse '{}'", file.path));
        return None;
    }

    let Some(tree) = parser.parse(&source, None) else {
        warn(format!("tree-sitter failed to parse '{}'", file.path));
        return None;
    };

    // `.h` headers that didn't trip the C++ heuristic may still fail C parsing (e.g. macros,
    // templates, or C++ syntax); fall back to C++ when C++ parses with fewer errors.
    if is_dot_h && tree.root_node().has_error() {
        let mut cpp_parser = Parser::new();
        if cpp_parser
            .set_language(&ccpp::CppExtractor.ts_language())
            .is_ok()
        {
            if let Some((cpp_tree, cpp_ext)) =
                extract_cpp_best(&file.path, &source, Language::C, &mut cpp_parser)
            {
                if !cpp_tree.root_node().has_error()
                    || count_tree_errors(cpp_tree.root_node()) < count_tree_errors(tree.root_node())
                {
                    return Some(cpp_ext);
                }
            }
        }
    }

    Some(extractor.extract(&file.path, &source, &tree))
}

/// Parses C++ source with `sanitize_cpp_macros`, and when sanitization modifies the file,
/// compares extracted definition counts against the raw parse so error-recovery regressions
/// (e.g. complex macro-heavy headers like `doctest.h`) never lose definitions.
fn extract_cpp_best(
    path: &str,
    source: &str,
    lang_for_output: Language,
    parser: &mut Parser,
) -> Option<(tree_sitter::Tree, ExtractedFile)> {
    if let Some(sanitized) = sanitize_cpp_macros(source) {
        let san_pair = parser.parse(&sanitized, None).map(|tree| {
            let ext = ccpp::extract_ccpp(path, source, &tree, lang_for_output);
            (tree, ext)
        });
        let raw_pair = parser.parse(source, None).map(|tree| {
            let ext = ccpp::extract_ccpp(path, source, &tree, lang_for_output);
            (tree, ext)
        });
        return match (san_pair, raw_pair) {
            (Some(san), Some(raw)) => {
                let san_methods = san.1.defs.iter().filter(|d| d.container.is_some()).count();
                let raw_methods = raw.1.defs.iter().filter(|d| d.container.is_some()).count();
                if raw.1.defs.len() > san.1.defs.len() && raw_methods >= san_methods {
                    Some(raw)
                } else {
                    Some(san)
                }
            }
            (Some(san), None) => Some(san),
            (None, Some(raw)) => Some(raw),
            (None, None) => None,
        };
    }

    let tree = parser.parse(source, None)?;
    let ext = ccpp::extract_ccpp(path, source, &tree, lang_for_output);
    Some((tree, ext))
}

/// Blanks out C++ export macros (`class MY_API Name`, `struct MY_API Name`) and bare Qt
/// meta-object macros (`Q_OBJECT`, `Q_GADGET`, `Q_NAMESPACE`) with same-length ASCII spaces
/// so `tree-sitter-cpp` parses the class body without error recovery while preserving all
/// byte offsets, line numbers, and column numbers 1:1. Operates strictly on ASCII bytes so
/// multibyte UTF-8 characters anywhere on a line never panic.
fn sanitize_cpp_macros(source: &str) -> Option<String> {
    let bytes = source.as_bytes();
    let mut out: Option<Vec<u8>> = None;
    let mut pos = 0usize;

    while pos < bytes.len() {
        let line_start = pos;
        while pos < bytes.len() && bytes[pos] != b'\n' {
            pos += 1;
        }
        let line_end = pos;
        if pos < bytes.len() && bytes[pos] == b'\n' {
            pos += 1;
        }

        let line_bytes = &bytes[line_start..line_end];

        // Skip leading whitespace on the line.
        let mut ws = 0usize;
        while ws < line_bytes.len() && line_bytes[ws].is_ascii_whitespace() {
            ws += 1;
        }
        if ws >= line_bytes.len() || line_bytes[ws] == b'#' || line_bytes[ws..].starts_with(b"//") {
            continue;
        }

        // 1. Standalone `Q_OBJECT` / `Q_GADGET` / `Q_NAMESPACE` (optionally followed by a comment).
        let qt_len = if line_bytes[ws..].starts_with(b"Q_OBJECT")
            || line_bytes[ws..].starts_with(b"Q_GADGET")
        {
            Some(8)
        } else if line_bytes[ws..].starts_with(b"Q_NAMESPACE") {
            Some(11)
        } else {
            None
        };
        if let Some(mlen) = qt_len {
            let after_macro = ws + mlen;
            let mut rest = after_macro;
            while rest < line_bytes.len() && line_bytes[rest].is_ascii_whitespace() {
                rest += 1;
            }
            if rest >= line_bytes.len()
                || line_bytes[rest..].starts_with(b"//")
                || line_bytes[rest..].starts_with(b"/*")
            {
                let buf = out.get_or_insert_with(|| bytes.to_vec());
                for b in &mut buf[(line_start + ws)..(line_start + after_macro)] {
                    *b = b' ';
                }
                continue;
            }
        }

        // 2. `class MACRO Name` / `struct MACRO Name` / `union MACRO Name` export macros
        // (including two consecutive macros or `MACRO(...)` call-like export macros).
        let mut i = ws;
        while i < line_bytes.len() {
            if line_bytes[i..].starts_with(b"//") {
                break;
            }
            let kw_len = if line_bytes[i..].starts_with(b"class") {
                5
            } else if line_bytes[i..].starts_with(b"struct") {
                6
            } else if line_bytes[i..].starts_with(b"union") {
                5
            } else {
                i += 1;
                continue;
            };
            let prev_ok = i == 0 || !is_c_ident_char(line_bytes[i - 1]);
            let after_kw = i + kw_len;
            let next_ws = after_kw < line_bytes.len() && line_bytes[after_kw].is_ascii_whitespace();
            if !prev_ok || !next_ws {
                i += 1;
                continue;
            }

            // Collect up to 3 tokens (`[MACRO1] [MACRO2] ClassName`), so an all-caps class name
            // like `class MY_API URL {` or `class MY_API HTTP final : public Base` is recognized
            // as the final class name rather than swallowed as a second macro.
            // Each entry is `(start, full_end, is_macro_like, has_parens)`.
            let mut tokens: Vec<(usize, usize, bool, bool)> = Vec::new();
            let mut j = after_kw;
            let mut unclosed_paren = false;
            for _ in 0..3 {
                while j < line_bytes.len() && line_bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                let t_start = j;
                while j < line_bytes.len() && is_c_ident_char(line_bytes[j]) {
                    j += 1;
                }
                let t_ident_end = j;
                if t_ident_end == t_start {
                    break;
                }
                let ident = &line_bytes[t_start..t_ident_end];
                if ident == b"final" || ident == b"alignas" {
                    break;
                }
                let is_macro = is_export_macro_bytes(ident);
                if tokens.is_empty() && !is_macro {
                    break;
                }
                let mut has_parens = false;
                if is_macro && j < line_bytes.len() && line_bytes[j] == b'(' {
                    // Bound macro argument scan so repeated unclosed `class AA(` stays O(N).
                    let limit = (j + 256).min(line_bytes.len());
                    let mut depth = 0usize;
                    let mut closed = false;
                    while j < limit {
                        if line_bytes[j] == b'(' {
                            depth += 1;
                        } else if line_bytes[j] == b')' {
                            depth = depth.saturating_sub(1);
                            j += 1;
                            if depth == 0 {
                                closed = true;
                                break;
                            }
                            continue;
                        }
                        j += 1;
                    }
                    if !closed {
                        unclosed_paren = true;
                        break;
                    }
                    has_parens = true;
                }
                tokens.push((t_start, j, is_macro, has_parens));
                if !is_macro {
                    break;
                }
            }

            if !unclosed_paren && tokens.len() >= 2 {
                let &(_, name_end, _, last_has_parens) = tokens.last().unwrap();
                if !last_has_parens {
                    let mut k = name_end;
                    while k < line_bytes.len() && line_bytes[k].is_ascii_whitespace() {
                        k += 1;
                    }
                    let final_kw = line_bytes[k..].starts_with(b"final")
                        && (k + 5 >= line_bytes.len() || !is_c_ident_char(line_bytes[k + 5]));
                    let after_name_ok = k >= line_bytes.len()
                        || matches!(line_bytes[k], b'{' | b':' | b';' | b'<' | b'/')
                        || final_kw;
                    if after_name_ok {
                        let buf = out.get_or_insert_with(|| bytes.to_vec());
                        for &(ms, me, _, _) in &tokens[..tokens.len() - 1] {
                            for b in &mut buf[(line_start + ms)..(line_start + me)] {
                                *b = b' ';
                            }
                        }
                        i = name_end;
                        continue;
                    }
                }
            }
            i = after_kw;
        }
    }

    out.map(|v| String::from_utf8(v).expect("ASCII space replacement preserves UTF-8"))
}

fn is_c_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_export_macro_bytes(ident: &[u8]) -> bool {
    if ident.len() < 2 {
        return false;
    }
    let mut has_upper = false;
    for &b in ident {
        if b.is_ascii_uppercase() {
            has_upper = true;
        } else if !b.is_ascii_digit() && b != b'_' {
            return false;
        }
    }
    has_upper
}

fn looks_like_cpp_header(source: &str) -> bool {
    let mut in_block_comment = false;
    for raw_line in source.lines() {
        let mut cleaned = String::with_capacity(raw_line.len());
        let bytes = raw_line.as_bytes();
        let mut i = 0;
        let mut in_str = false;
        let mut in_char = false;
        while i < bytes.len() {
            if in_block_comment {
                if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    in_block_comment = false;
                    i += 2;
                    cleaned.push(' ');
                } else {
                    i += 1;
                }
                continue;
            }
            if in_str {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if in_char {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'\'' {
                    in_char = false;
                }
                i += 1;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
                break;
            }
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                in_block_comment = true;
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = true;
                cleaned.push(' ');
                i += 1;
                continue;
            }
            if bytes[i] == b'\'' {
                in_char = true;
                cleaned.push(' ');
                i += 1;
                continue;
            }
            cleaned.push(bytes[i] as char);
            i += 1;
        }

        let trimmed = cleaned.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.contains("::") {
            return true;
        }
        if matches!(trimmed, "public:" | "private:" | "protected:")
            || trimmed.starts_with("public:")
            || trimmed.starts_with("private:")
            || trimmed.starts_with("protected:")
            || trimmed.starts_with("namespace ")
            || trimmed.starts_with("namespace{")
            || trimmed == "namespace"
            || trimmed.starts_with("template<")
            || trimmed.starts_with("template ")
            || trimmed.starts_with("using namespace ")
            || trimmed.starts_with("class ")
            || trimmed.contains(" class ")
            || trimmed.starts_with("virtual ")
            || trimmed.starts_with("constexpr ")
        {
            return true;
        }
    }
    false
}

fn count_tree_errors(root: tree_sitter::Node<'_>) -> usize {
    let mut errors = 0usize;
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        if node.is_error() || node.is_missing() {
            errors += 1;
            continue;
        }
        if node.has_error() {
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                if child.has_error() || child.is_error() || child.is_missing() {
                    stack.push(child);
                }
            }
        }
    }
    errors
}

fn parse_go_module_path(content: &str) -> Option<String> {
    for raw_line in content.lines() {
        let line = raw_line.split("//").next().unwrap_or("").trim();
        if let Some(rest) = line.strip_prefix("module") {
            if rest.starts_with(char::is_whitespace) {
                let mod_path = rest.trim().trim_matches('"').trim_matches('`').trim();
                if !mod_path.is_empty() {
                    return Some(mod_path.to_string());
                }
            }
        }
    }
    None
}

pub(crate) fn node_text<'a>(node: tree_sitter::Node<'_>, source: &'a str) -> &'a str {
    source.get(node.byte_range()).unwrap_or("")
}

pub(crate) fn format_signature(raw: &str, split_at_brace: bool) -> String {
    let header_src = if split_at_brace {
        raw.split('{').next().unwrap_or(raw)
    } else {
        raw
    };
    let header = header_src
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" ");

    let trimmed = header.trim_end_matches(':').trim_end_matches(';').trim();
    if trimmed.chars().count() <= MAX_SIGNATURE_LEN {
        trimmed.to_string()
    } else {
        let mut out: String = trimmed.chars().take(MAX_SIGNATURE_LEN - 3).collect();
        out.push_str("...");
        out
    }
}

pub(crate) fn line_count(source: &str) -> usize {
    source.lines().count().max(1)
}

fn warn(msg: impl std::fmt::Display) {
    let _ = writeln!(io::stderr(), "viz: warning: {msg}");
}
