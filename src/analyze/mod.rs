pub mod ccpp;
pub mod csharp;
pub mod go;
pub mod jsts;
pub mod lua;
pub mod odin;
pub mod python;
pub mod resolver;
pub mod rust;

use crate::schema::{Edge, FileInfo, Language, LanguageFamily, Node, SymbolKind};
use rayon::prelude::*;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use sha2::{Digest, Sha256};
use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::ops::Range;
use std::path::Path;
use tree_sitter::{Node as TsNode, Parser, TreeCursor};

const MAX_FILE_BYTES: u64 = 10 * 1024 * 1024;
const MAX_SIGNATURE_LEN: usize = 160;

/// Enclosing scopes kept in a qualified name, so deep nesting does not make output quadratic.
pub(crate) const MAX_QUALIFIED_SCOPES: usize = 12;

#[derive(Debug, Clone, Default)]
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
    /// Lua: declared as `T:f()` or with a first parameter called `self`.
    pub takes_self: bool,
    pub is_main: bool,
    pub start_byte: usize,
    pub end_byte: usize,
    pub csharp: Option<csharp::CsharpDef>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum ImportKind {
    #[default]
    Module,
    Symbol,
    Glob,
}

#[derive(Debug, Clone, PartialEq, Default)]
pub struct RawImport {
    pub local_name: String,
    pub imported_name: Option<String>,
    pub source_hint: String,
    pub kind: ImportKind,
    pub relative_dots: usize,
    pub module_scope: String,
    pub is_reexport: bool,
    pub is_aliased: bool,
    /// Lua: which of the file's bindings `local_name` belongs to, and `imported_name` when that
    /// is a path in the same file.
    pub binding: usize,
    pub target: usize,
    /// Lua: the name may hold something else as well.
    pub uncertain: bool,
}

#[derive(Debug, Clone, Default)]
pub struct RawCall {
    pub callee_name: String,
    pub qualifier: Option<String>,
    pub raw_target: String,
    pub line: usize,
    pub col: usize,
    pub byte: usize,
    pub is_method_call: bool,
    pub is_constructor_call: bool,
    /// Lua: the binding that the first name of the callee refers to; `0` if it has none.
    pub binding: usize,
    /// Lua: the callee may be something else than what it is bound to.
    pub uncertain: bool,
    /// Where the function is kept, for `TABLE[key](x)` and `(c.run)(x)`, which name no function.
    pub slot: Option<Box<Slot>>,
    pub csharp: Option<Box<csharp::CsharpCall>>,
}

/// A place that keeps functions as values. Only its name is known, not the object it is in.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Slot {
    /// A field called this, of anything: `x.run`.
    Field(String),
    /// Any element of the array or map called this: `COMMANDS[key]`.
    Element(String),
    /// The field at this position of a type, for `Command{"exit", exit}`.
    Position(String, usize),
}

/// A local variable that was read from a field or a table: `run := COMMANDS[key]`.
#[derive(Debug, Clone)]
pub struct RawHeld {
    pub name: String,
    pub slot: Slot,
    /// The bytes in which the name means this variable.
    pub range: Range<usize>,
    /// Assigned, not declared, so it may also be the function of its name:
    /// `let run = () => {}; if (c.run) run = c.run;`
    pub is_assigned: bool,
}

impl RawDef {
    /// The function `func` as bound at `span` (itself, or the statement that names it): the
    /// position and signature are `span`'s, the byte range is `func`'s. Callers fill in the rest.
    pub(crate) fn of_function(source: &str, span: TsNode<'_>, func: TsNode<'_>) -> Self {
        let (start, end) = (span.start_position(), span.end_position());
        let body = func.child_by_field_name("body");
        Self {
            line: start.row + 1,
            end_line: end.row + 1,
            col: start.column + 1,
            signature: format_signature(header(source, span, span, body)),
            start_byte: func.start_byte(),
            end_byte: func.end_byte(),
            ..Self::default()
        }
    }
}

impl RawCall {
    /// A call reported at the start of `at` and attributed to the expression starting at `byte`.
    pub(crate) fn new(
        at: TsNode<'_>,
        byte: usize,
        callee_name: String,
        qualifier: Option<String>,
        raw_target: String,
        is_method_call: bool,
    ) -> Self {
        let pos = at.start_position();
        Self {
            callee_name,
            qualifier,
            raw_target,
            line: pos.row + 1,
            col: pos.column + 1,
            byte,
            is_method_call,
            is_constructor_call: false,
            binding: 0,
            uncertain: false,
            slot: None,
            csharp: None,
        }
    }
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
    /// Whether the top level is where the program starts, rather than only initializers.
    pub is_script: bool,
    /// C#: the types of the fields, properties and methods of each type, as written.
    pub member_types: HashMap<String, HashMap<String, String>>,
    /// The functions this file keeps as values (as if it called them there), and where.
    pub stored: Vec<(Slot, RawCall)>,
    pub held: Vec<RawHeld>,
    /// The fields of each type in order, for `Slot::Position`.
    pub type_fields: HashMap<String, Vec<String>>,
    pub line_count: usize,
}

impl ExtractedFile {
    /// An extraction with no symbols yet; extractors fill in what they find.
    pub(crate) fn new(path: &str, language: Language, source: &str) -> Self {
        Self {
            path: path.to_string(),
            language,
            defs: Vec::new(),
            imports: Vec::new(),
            calls: Vec::new(),
            class_bases: HashMap::default(),
            defined_types: HashMap::default(),
            declared_mods: Vec::new(),
            package_name: None,
            allow_module_entry: true,
            is_script: matches!(
                language.family(),
                LanguageFamily::Python | LanguageFamily::JsTs | LanguageFamily::Lua
            ),
            member_types: HashMap::default(),
            stored: Vec::new(),
            held: Vec::new(),
            type_fields: HashMap::default(),
            line_count: source.lines().count().max(1),
        }
    }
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

pub fn extractor_for(language: Language) -> &'static dyn LanguageExtractor {
    match language {
        Language::Rust => &rust::RustExtractor,
        Language::Python => &python::PythonExtractor,
        Language::TypeScript => &jsts::TsExtractor,
        Language::Tsx => &jsts::TsxExtractor,
        Language::JavaScript | Language::Jsx => &jsts::JsExtractor,
        Language::Go => &go::GoExtractor,
        Language::Lua => &lua::LuaExtractor,
        Language::C => &ccpp::CExtractor,
        Language::Cpp => &ccpp::CppExtractor,
        Language::Odin => &odin::OdinExtractor,
        Language::CSharp => &csharp::CsharpExtractor,
    }
}

pub fn analyze_files(
    root: &Path,
    files: &[FileInfo],
    rust_ws: &RustWorkspaceInfo,
) -> (Vec<Node>, Vec<Edge>, Vec<String>, bool) {
    // Largest files first, so that a huge one does not start late and finish long after the rest.
    let mut by_size: Vec<_> = files.iter().collect();
    by_size.sort_unstable_by_key(|file| Reverse(file.size));
    let results: BTreeMap<_, _> = by_size
        .into_iter()
        .par_bridge()
        .map(|file| (&file.path, parse_single_file(root, file)))
        .collect();
    let mut complete = true;
    let mut extracted = Vec::with_capacity(results.len());
    for result in results.into_values() {
        match result {
            Ok(file) => extracted.push(file),
            Err((transient, msg)) => {
                complete &= !transient;
                crate::walker::warn(msg);
            }
        }
    }

    let (nodes, edges, entry_points) = resolver::resolve_graph(&extracted, rust_ws);
    std::mem::forget(extracted);
    (nodes, edges, entry_points, complete)
}

/// Discovers Cargo package/`[lib]` names, manifest directories, and a deterministic cache fingerprint.
pub fn discover_rust_crates(root: &Path, files: &[FileInfo]) -> (RustWorkspaceInfo, String) {
    let mut info = RustWorkspaceInfo::default();
    let mut fingerprint: BTreeMap<String, String> = BTreeMap::new();
    // Files in one directory share the same nearest manifest, so walk each directory once.
    let mut walked: HashSet<(&str, &Path)> = HashSet::default();
    let mut read: HashSet<(&str, String)> = HashSet::default();

    for file in files {
        let manifest = match file.language {
            Language::Go => "go.mod",
            Language::Rust => "Cargo.toml",
            _ => continue,
        };
        let parent = Path::new(&file.path).parent().unwrap_or(Path::new(""));
        if !walked.insert((manifest, parent)) {
            continue;
        }
        let Some(dir) = parent
            .ancestors()
            .find(|dir| root.join(dir).join(manifest).is_file())
        else {
            continue;
        };
        let dir = dir.to_string_lossy().into_owned();
        if !read.insert((manifest, dir.clone())) {
            continue;
        }
        let content = fs::read_to_string(root.join(&dir).join(manifest));

        if file.language == Language::Go {
            if let Some(module) = content.ok().as_deref().and_then(parse_go_module_path) {
                fingerprint.insert(format!("go.mod:{dir}"), module.clone());
                info.go_modules.push((module, dir));
            }
            continue;
        }
        info.manifest_dirs.insert(dir.clone());
        let names = content
            .map(|c| parse_cargo_crate_names(&c))
            .unwrap_or_default();
        let src_dir = if root.join(&dir).join("src").is_dir() {
            join_prefix(&dir, "src")
        } else {
            dir.clone()
        };
        fingerprint.insert(dir, format!("{}={src_dir}", names.join(",")));
        for name in names {
            info.crate_srcs.insert(name, src_dir.clone());
        }
    }

    info.go_modules
        .sort_by(|a, b| b.0.len().cmp(&a.0.len()).then_with(|| a.1.cmp(&b.1)));

    let mut hasher = Sha256::new();
    for (dir, val) in &fingerprint {
        hasher.update(format!("{dir}:{val}\n"));
    }
    (info, format!("{:x}", hasher.finalize()))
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
    // Nearest Cargo.toml directory, or infer the crate root from `/src/` when there is none.
    let manifest_dir = Path::new(file_path)
        .ancestors()
        .skip(1)
        .filter_map(Path::to_str)
        .find(|dir| manifest_dirs.contains(*dir))
        .unwrap_or_else(|| file_path.rfind("/src/").map_or("", |pos| &file_path[..pos]));
    let rel = file_path
        .strip_prefix(manifest_dir)
        .and_then(|rel| rel.strip_prefix('/'))
        .unwrap_or(file_path);

    // `build.rs` directly beside Cargo.toml (NEVER `src/cmd/build.rs` or `src/build.rs`).
    if rel == "build.rs" {
        return crate_context(manifest_dir.to_string(), Some(file_path), file_path);
    }

    // `src/bin`, `tests`, `examples` and `benches` directly under the manifest directory.
    let target = ["src/bin", "tests", "examples", "benches"]
        .into_iter()
        .find_map(|dir| Some((dir, rel.strip_prefix(dir)?.strip_prefix('/')?)));
    if let Some((dir, after)) = target {
        let base_dir = join_prefix(manifest_dir, dir);
        // A single file is its own crate root; `<dir>/<name>/main.rs` roots a multi-file target.
        let Some((name, _)) = after.split_once('/') else {
            return crate_context(base_dir, Some(file_path), file_path);
        };
        let sub_dir = format!("{base_dir}/{name}");
        let main_rs = format!("{sub_dir}/main.rs");
        if all_files.contains_key(&main_rs) {
            return crate_context(sub_dir, Some(&main_rs), file_path);
        }
        // Shared helper module such as `tests/common/mod.rs`.
        return crate_context(base_dir, None, file_path);
    }

    // Normal crate source under `<manifest>/src/...` (or a flat directory without `src/`).
    let crate_src = if rel.starts_with("src/") {
        join_prefix(manifest_dir, "src")
    } else {
        manifest_dir.to_string()
    };
    let root_file = ["lib.rs", "main.rs"]
        .into_iter()
        .map(|name| join_prefix(&crate_src, name))
        .find(|root_file| root_file == file_path);
    crate_context(crate_src, root_file.as_deref(), file_path)
}

/// A file is a crate root when it is the explicit root; roots resolve child `mod foo;` in the
/// crate directory, every other file in the directory named after itself.
fn crate_context(crate_dir: String, root_file: Option<&str>, file_path: &str) -> RustCrateContext {
    let is_crate_root_file = root_file == Some(file_path);
    let child_mod_dir = if is_crate_root_file {
        crate_dir.clone()
    } else {
        let stem = file_path.strip_suffix(".rs").unwrap_or(file_path);
        stem.strip_suffix("/mod").unwrap_or(stem).to_string()
    };
    RustCrateContext {
        crate_dir,
        explicit_root_file: root_file.map(str::to_string),
        is_crate_root_file,
        child_mod_dir,
    }
}

fn join_prefix(prefix: &str, tail: &str) -> String {
    if prefix.is_empty() {
        tail.to_string()
    } else {
        format!("{prefix}/{tail}")
    }
}

/// Returns the sorted, deduplicated `[package]`/`[lib]` names with `-` normalized to `_`.
fn parse_cargo_crate_names(content: &str) -> Vec<String> {
    let mut names = Vec::new();
    let mut section = "";
    for line in content.lines().map(str::trim) {
        if line.starts_with('[') {
            let header = line.split('#').next().unwrap_or_default();
            section = header
                .trim_end()
                .strip_prefix('[')
                .and_then(|h| h.strip_suffix(']'))
                .map_or("", str::trim);
        } else if matches!(section, "package" | "lib") {
            let name = line
                .strip_prefix("name")
                .and_then(|rest| rest.trim_start().strip_prefix('='))
                .map(str::trim_start)
                .and_then(|val| {
                    let quote = val.chars().next().filter(|c| matches!(c, '"' | '\''))?;
                    val[1..].split(quote).next()
                })
                .filter(|name| !name.is_empty());
            names.extend(name.map(|name| name.replace('-', "_")));
        }
    }
    names.sort();
    names.dedup();
    names
}

/// Reads a file as text. Invalid UTF-8 bytes (Latin-1 text in old C/C++) become `_`, one per
/// byte, so offsets, lines and columns stay unchanged; valid UTF-8 is not copied.
fn read_source(path: &Path) -> io::Result<String> {
    String::from_utf8(fs::read(path)?).or_else(|err| {
        let mut bytes = err.into_bytes();
        // Binary data (video named `.ts`, UTF-16 text) is not source: skip it as before.
        if bytes.contains(&0) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "stream did not contain valid UTF-8",
            ));
        }
        let mut at = 0;
        while let Err(e) = std::str::from_utf8(&bytes[at..]) {
            let start = at + e.valid_up_to();
            at = e.error_len().map_or(bytes.len(), |len| start + len);
            bytes[start..at].fill(b'_');
        }
        String::from_utf8(bytes).map_err(io::Error::other)
    })
}

/// Parses one file. The error is `(transient, warning)`: a transient failure (unreadable file,
/// parser failure) may succeed next time, so the scan must not be cached; an oversized or
/// binary file is skipped the same way every time.
fn parse_single_file(root: &Path, file: &FileInfo) -> Result<ExtractedFile, (bool, String)> {
    let extractor = extractor_for(file.language);
    if file.size > MAX_FILE_BYTES {
        return Err((
            false,
            format!(
                "skipping '{}' ({} bytes exceeds {} byte limit)",
                file.path, file.size, MAX_FILE_BYTES
            ),
        ));
    }

    let source = read_source(&root.join(&file.path)).map_err(|err| {
        let transient = err.kind() != io::ErrorKind::InvalidData;
        (transient, format!("cannot read '{}': {err}", file.path))
    })?;

    let mut parser = Parser::new();
    let is_cpp = file.language == Language::Cpp;
    let is_dot_h = file.language == Language::C && file.path.to_ascii_lowercase().ends_with(".h");
    if is_cpp || (is_dot_h && looks_like_cpp_header(&source)) {
        if let Some((_, ext)) = extract_cpp_best(file, &source, &mut parser) {
            return Ok(ext);
        }
        if is_cpp {
            return Err((true, format!("tree-sitter failed to parse '{}'", file.path)));
        }
    }

    parser
        .set_language(&extractor.ts_language())
        .map_err(|err| {
            let language = file.language.as_str();
            let msg = format!("cannot load {language} grammar for '{}': {err}", file.path);
            (true, msg)
        })?;
    let tree = parser
        .parse(&source, None)
        .ok_or_else(|| (true, format!("tree-sitter failed to parse '{}'", file.path)))?;

    // `.h` headers that didn't trip the C++ heuristic may still fail C parsing (e.g. macros,
    // templates, or C++ syntax); fall back to C++ when C++ parses with fewer errors.
    if is_dot_h && tree.root_node().has_error() {
        if let Some((cpp_tree, cpp_ext)) = extract_cpp_best(file, &source, &mut parser) {
            let cpp_root = cpp_tree.root_node();
            if !cpp_root.has_error()
                || count_tree_errors(cpp_root) < count_tree_errors(tree.root_node())
            {
                return Ok(cpp_ext);
            }
        }
    }

    Ok(extractor.extract(&file.path, &source, &tree))
}

/// Parses C++ source with `sanitize_cpp_macros`, and when sanitization modifies the file,
/// compares extracted definition counts against the raw parse so error-recovery regressions
/// (e.g. complex macro-heavy headers like `doctest.h`) never lose definitions.
fn extract_cpp_best(
    file: &FileInfo,
    source: &str,
    parser: &mut Parser,
) -> Option<(tree_sitter::Tree, ExtractedFile)> {
    parser
        .set_language(&ccpp::CppExtractor.ts_language())
        .ok()?;
    let mut parse = |text: &str| {
        let tree = parser.parse(text, None)?;
        let ext = ccpp::extract_ccpp(&file.path, source, &tree, file.language);
        Some((tree, ext))
    };
    let Some(sanitized) = sanitize_cpp_macros(source) else {
        return parse(source);
    };
    match (parse(&sanitized), parse(source)) {
        (Some(san), Some(raw)) => {
            let methods =
                |ext: &ExtractedFile| ext.defs.iter().filter(|d| d.container.is_some()).count();
            let raw_wins =
                raw.1.defs.len() > san.1.defs.len() && methods(&raw.1) >= methods(&san.1);
            Some(if raw_wins { raw } else { san })
        }
        (san, raw) => san.or(raw),
    }
}

/// Blanks out C++ export macros (`class MY_API Name`, `struct MY_API Name`) and bare Qt
/// meta-object macros (`Q_OBJECT`, `Q_GADGET`, `Q_NAMESPACE`) with same-length ASCII spaces
/// so `tree-sitter-cpp` parses the class body without error recovery while preserving all
/// byte offsets, line numbers, and column numbers 1:1. Operates strictly on ASCII bytes so
/// multibyte UTF-8 characters anywhere on a line never panic.
fn sanitize_cpp_macros(source: &str) -> Option<String> {
    let bytes = source.as_bytes();
    let mut out: Option<Vec<u8>> = None;
    let mut line_start = 0;
    for line in bytes.split(|&b| b == b'\n') {
        for range in export_macro_ranges(line) {
            let buf = out.get_or_insert_with(|| bytes.to_vec());
            buf[line_start + range.start..line_start + range.end].fill(b' ');
        }
        line_start += line.len() + 1;
    }
    out.map(|v| String::from_utf8(v).expect("ASCII space replacement preserves UTF-8"))
}

/// Byte ranges within one line that `sanitize_cpp_macros` blanks.
fn export_macro_ranges(line: &[u8]) -> Vec<Range<usize>> {
    let mut ranges = Vec::new();
    let ws = skip(line, 0, u8::is_ascii_whitespace);
    let rest = &line[ws..];
    if rest.is_empty() || rest[0] == b'#' || rest.starts_with(b"//") {
        return ranges;
    }

    // Standalone `Q_OBJECT` / `Q_GADGET` / `Q_NAMESPACE`, optionally followed by a comment.
    if let Some(qt) = ["Q_OBJECT", "Q_GADGET", "Q_NAMESPACE"]
        .into_iter()
        .find(|qt| rest.starts_with(qt.as_bytes()))
    {
        let after = ws + qt.len();
        let tail = line[after..].trim_ascii_start();
        if tail.is_empty() || tail.starts_with(b"//") || tail.starts_with(b"/*") {
            ranges.push(ws..after);
            return ranges;
        }
    }

    // `class MACRO Name` / `struct MACRO Name` / `union MACRO Name`.
    let mut i = ws;
    while i < line.len() {
        if line[i..].starts_with(b"//") {
            break;
        }
        let Some(keyword) = ["class", "struct", "union"]
            .into_iter()
            .find(|kw| line[i..].starts_with(kw.as_bytes()))
        else {
            i += 1;
            continue;
        };
        let after_keyword = i + keyword.len();
        let word_start = i == 0 || !is_ident_byte(&line[i - 1]);
        let space_follows = line.get(after_keyword).is_some_and(u8::is_ascii_whitespace);
        if !word_start || !space_follows {
            i += 1;
            continue;
        }
        i = export_macros_before_name(line, after_keyword, &mut ranges).unwrap_or(after_keyword);
    }
    ranges
}

/// Reads up to three tokens after a class keyword (`[MACRO1] [MACRO2] ClassName`), so an
/// all-caps class name like `class MY_API URL {` is the class name rather than a second macro.
/// When the name is followed by something that can continue a class head, pushes the macro
/// token ranges to blank onto `blank` and returns the end of the class name.
fn export_macros_before_name(
    line: &[u8],
    after_keyword: usize,
    blank: &mut Vec<Range<usize>>,
) -> Option<usize> {
    let mut tokens: Vec<Range<usize>> = Vec::new();
    let mut last_has_parens = false;
    let mut end = after_keyword;
    for _ in 0..3 {
        let start = skip(line, end, u8::is_ascii_whitespace);
        end = skip(line, start, is_ident_byte);
        let ident = &line[start..end];
        if ident.is_empty() || ident == b"final" || ident == b"alignas" {
            break;
        }
        let is_macro = is_export_macro(ident);
        if tokens.is_empty() && !is_macro {
            break;
        }
        last_has_parens = is_macro && line.get(end) == Some(&b'(');
        if last_has_parens {
            end = macro_args_end(line, end)?;
        }
        tokens.push(start..end);
        if !is_macro {
            break;
        }
    }

    let name = tokens
        .pop()
        .filter(|_| !tokens.is_empty() && !last_has_parens)?;
    let after_name = skip(line, name.end, u8::is_ascii_whitespace);
    let final_keyword = line[after_name..].starts_with(b"final")
        && line.get(after_name + 5).is_none_or(|b| !is_ident_byte(b));
    let continues = line
        .get(after_name)
        .is_none_or(|b| matches!(b, b'{' | b':' | b';' | b'<' | b'/'));
    (continues || final_keyword).then(|| {
        blank.extend(tokens);
        name.end
    })
}

/// End of the balanced `(...)` starting at `open`. The scan is bounded so repeated unclosed
/// `class AA(` stays O(N).
fn macro_args_end(line: &[u8], open: usize) -> Option<usize> {
    let mut depth = 0;
    for (offset, &b) in line[open..line.len().min(open + 256)].iter().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(open + offset + 1);
                }
            }
            _ => {}
        }
    }
    None
}

/// Index of the first byte at or after `from` that fails `pred`.
fn skip(line: &[u8], from: usize, pred: impl Fn(&u8) -> bool) -> usize {
    from + line[from..].iter().take_while(|b| pred(b)).count()
}

fn is_ident_byte(b: &u8) -> bool {
    b.is_ascii_alphanumeric() || *b == b'_'
}

/// `ALL_CAPS_WITH_DIGITS` identifiers of two or more characters, e.g. `MY_API`.
fn is_export_macro(ident: &[u8]) -> bool {
    ident.len() >= 2
        && ident.iter().any(u8::is_ascii_uppercase)
        && ident
            .iter()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || *b == b'_')
}

/// Heuristic for `.h` files that are really C++: looks for `::`, access specifiers,
/// `namespace`, `template`, `class`, etc. outside comments, strings and preprocessor lines.
fn looks_like_cpp_header(source: &str) -> bool {
    const LINE_PREFIXES: [&str; 11] = [
        "public:",
        "private:",
        "protected:",
        "namespace ",
        "namespace{",
        "template<",
        "template ",
        "using namespace ",
        "class ",
        "virtual ",
        "constexpr ",
    ];
    let mut in_block_comment = false;
    source.lines().any(|line| {
        let cleaned = strip_comments_and_literals(line, &mut in_block_comment);
        let code = cleaned.trim();
        !code.starts_with('#')
            && (code.contains("::")
                || code == "namespace"
                || code.contains(" class ")
                || LINE_PREFIXES.iter().any(|prefix| code.starts_with(prefix)))
    })
}

/// Drops comments from one line and replaces string/char literals with a single space.
/// `in_block_comment` carries an unterminated `/* ... */` over to the next line.
fn strip_comments_and_literals(line: &str, in_block_comment: &mut bool) -> String {
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let (b, next) = (bytes[i], bytes.get(i + 1));
        if *in_block_comment {
            if (b, next) == (b'*', Some(&b'/')) {
                *in_block_comment = false;
                out.push(' ');
                i += 1;
            }
        } else if (b, next) == (b'/', Some(&b'/')) {
            break;
        } else if (b, next) == (b'/', Some(&b'*')) {
            *in_block_comment = true;
            i += 1;
        } else if b == b'"' || b == b'\'' {
            out.push(' ');
            i += 1;
            while i < bytes.len() && bytes[i] != b {
                i += if bytes[i] == b'\\' { 2 } else { 1 };
            }
        } else {
            out.push(b as char);
        }
        i += 1;
    }
    out
}

/// Counts `ERROR`/`MISSING` nodes iteratively (deeply nested generated code would overflow
/// the stack if this recursed).
fn count_tree_errors(root: tree_sitter::Node<'_>) -> usize {
    let mut errors = 0;
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        if node.is_error() || node.is_missing() {
            errors += 1;
        } else if node.has_error() {
            stack.extend(node.children(&mut node.walk()).filter(|c| c.has_error()));
        }
    }
    errors
}

fn parse_go_module_path(content: &str) -> Option<String> {
    content.lines().find_map(|line| {
        let line = line.split("//").next().unwrap_or_default().trim();
        let rest = line.strip_prefix("module")?;
        if !rest.starts_with(char::is_whitespace) {
            return None;
        }
        let path = rest.trim().trim_matches('"').trim_matches('`').trim();
        (!path.is_empty()).then(|| path.to_string())
    })
}

pub(crate) fn node_text<'a>(node: TsNode<'_>, source: &'a str) -> &'a str {
    source.get(node.byte_range()).unwrap_or("")
}

/// `node_text` without surrounding whitespace.
pub(crate) fn text<'a>(node: TsNode<'_>, source: &'a str) -> &'a str {
    node_text(node, source).trim()
}

/// Trimmed text of `node`'s `field` child; `None` when the field is missing or empty.
pub(crate) fn field_text<'a>(node: TsNode<'_>, field: &str, source: &'a str) -> Option<&'a str> {
    let text = text(node.child_by_field_name(field)?, source);
    (!text.is_empty()).then_some(text)
}

/// The text of a definition's `name` field.
pub(crate) fn name_of<'a>(node: TsNode<'_>, source: &'a str) -> Option<&'a str> {
    field_text(node, "name", source)
}

pub(crate) fn named_children(node: TsNode<'_>) -> Vec<TsNode<'_>> {
    node.named_children(&mut node.walk()).collect()
}

/// The children of `node` that have children themselves. The walks only visit these: most nodes
/// are leaves, and an extractor that handles one on its own has to ask for it (like the C# one for
/// the `x` of `x => ...`).
pub(crate) fn inner_children<'t: 'c, 'c>(
    node: TsNode<'t>,
    cursor: &'c mut TreeCursor<'t>,
) -> impl Iterator<Item = TsNode<'t>> + 'c {
    // The children left to visit, and the nodes in them: once these are equally many, the rest
    // are leaves.
    let mut children = node.child_count() as usize;
    let mut nodes = node.descendant_count() - 1;
    if nodes > children {
        cursor.reset(node);
        cursor.goto_first_child();
    }
    std::iter::from_fn(move || {
        while nodes > children {
            let child = cursor.node();
            children -= 1;
            nodes -= child.descendant_count();
            if nodes > children {
                cursor.goto_next_sibling();
            }
            if child.child_count() > 0 {
                return Some(child);
            }
        }
        None
    })
}

/// Records the type `name` as declared in `scope` (an `ExtractedFile::defined_types` entry).
pub(crate) fn define_type(types: &mut HashMap<String, HashSet<String>>, scope: &str, name: &str) {
    types
        .entry(scope.to_string())
        .or_default()
        .insert(name.to_string());
}

/// `name` under the innermost scopes, joined with `sep`.
pub(crate) fn qualify(scopes: &[String], sep: &str, name: &str) -> String {
    if scopes.is_empty() {
        return name.to_string();
    }
    let start = scopes.len().saturating_sub(MAX_QUALIFIED_SCOPES);
    format!("{}{sep}{name}", scopes[start..].join(sep))
}

/// The dotted `path` and each path on the way to it, with what follows it: `a` and `.b`, `a.b`
/// and nothing.
pub(crate) fn path_heads(path: &str) -> impl Iterator<Item = (&str, &str)> {
    let dots = path.match_indices('.').map(|(dot, _)| dot);
    dots.chain([path.len()]).map(|end| path.split_at(end))
}

/// The dotted path `a.b`, or just the other one when either is empty.
pub(crate) fn join_dot(a: &str, b: &str) -> String {
    let dot = if a.is_empty() || b.is_empty() {
        ""
    } else {
        "."
    };
    format!("{a}{dot}{b}")
}

/// `raw` without surrounding whitespace and without one pair of any of the given `quotes`.
pub(crate) fn strip_quotes<'a>(raw: &'a str, quotes: &[char]) -> &'a str {
    let trimmed = raw.trim();
    quotes
        .iter()
        .find_map(|&q| trimmed.strip_prefix(q)?.strip_suffix(q))
        .unwrap_or(trimmed)
}

/// The first named child of `node` of the given kind.
pub(crate) fn named_child_of_kind<'a>(node: TsNode<'a>, kind: &str) -> Option<TsNode<'a>> {
    node.named_children(&mut node.walk())
        .find(|child| child.kind() == kind)
}

/// Source text of the definition `def` from the start of `span` (`def`, or the part of it that
/// names the function) to the start of its `body`. A `{` left in it (`interface{}`,
/// `({ x }) =>`, `= {}`) belongs to the signature; when the grammar exposes no body
/// (declarations) the text runs to the end of `span`.
pub(crate) fn header<'a>(
    source: &'a str,
    def: TsNode<'_>,
    span: TsNode<'_>,
    body: Option<TsNode<'_>>,
) -> &'a str {
    let start = span.start_byte();
    let end = body
        .map(|body| body.start_byte())
        .filter(|&end| end >= start)
        .unwrap_or(span.end_byte());
    let text = source.get(start..end).unwrap_or("");
    if !def.has_error() {
        return text;
    }
    // Error recovery can leave the real body's `{` in the header and report a later block (or
    // none) as the body. That brace is the outermost one still open at the first brace inside
    // an ERROR node (later braces may be closed by another function's), or at the header's end.
    let in_error = first_error_brace(def, source, start..end).map(|at| at - start);
    let mut open = Vec::new();
    for (at, byte) in text.bytes().enumerate() {
        match byte {
            b'{' => open.push(at),
            b'}' => drop(open.pop()),
            _ => {}
        }
        if in_error == Some(at) {
            break;
        }
    }
    open.first().map_or(text, |&at| &text[..at])
}

/// Byte offset of the first `{` that lies in an `ERROR` node of `def` and in `range`.
fn first_error_brace(def: TsNode<'_>, source: &str, range: Range<usize>) -> Option<usize> {
    let mut cursor = def.walk();
    loop {
        let node = cursor.node();
        // `has_error` is also true for `MISSING` nodes, which valid `Options o = {}` produces.
        let relevant = node.start_byte() < range.end && node.has_error();
        if relevant && node.is_error() {
            let from = node.start_byte().max(range.start);
            let text = source.get(from..node.end_byte().min(range.end));
            if let Some(at) = text.and_then(|text| text.find('{')) {
                return Some(from + at);
            }
        }
        if !(relevant && !node.is_error() && cursor.goto_first_child()) {
            while !cursor.goto_next_sibling() {
                if !cursor.goto_parent() {
                    return None;
                }
            }
        }
    }
}

/// Collapses a definition header (see `header`) to one line of at most `MAX_SIGNATURE_LEN`.
pub(crate) fn format_signature(raw: &str) -> String {
    let joined = raw
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" ");

    let trimmed = joined.trim_end_matches(':').trim_end_matches(';').trim();
    if trimmed.chars().count() <= MAX_SIGNATURE_LEN {
        trimmed.to_string()
    } else {
        let mut out: String = trimmed.chars().take(MAX_SIGNATURE_LEN - 3).collect();
        out.push_str("...");
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cargo_names_accept_valid_toml_spellings() {
        for text in [
            "[package]\nname = \"my-core\"\n",
            "[package]\nname = 'my-core'\n",
            "[package] # the crate\nname = \"my-core\" # trailing\n",
            "  [ package ]\n\tname\t=\t'my-core'\n",
            "[package]\nname=\"my-core\"\n",
        ] {
            assert_eq!(parse_cargo_crate_names(text), ["my_core"], "{text:?}");
        }
        assert_eq!(
            parse_cargo_crate_names(
                "[lib]\nname = 'b'\n[[bin]]\nname = 'c'\n[package.metadata]\nname = 'd'\n"
            ),
            ["b"]
        );
    }
}
