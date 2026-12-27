pub mod analyze;
pub mod cache;
pub mod schema;
pub mod walker;

use crate::analyze::RustWorkspaceInfo;
use crate::schema::{FileInfo, Graph, SCHEMA_VERSION};
use std::fs::File;
use std::io::{self, Take, Write};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

#[derive(Debug, Clone)]
pub struct ScanOptions {
    pub use_cache: bool,
    pub cache_dir: Option<PathBuf>,
}

impl Default for ScanOptions {
    fn default() -> Self {
        Self {
            use_cache: true,
            cache_dir: None,
        }
    }
}

/// Everything known about a project before choosing between the cache and a full analysis.
struct Project {
    root: PathBuf,
    root_str: String,
    files: Vec<FileInfo>,
    rust_crates: RustWorkspaceInfo,
    manifest_fp: String,
    cache_file: Option<PathBuf>,
}

impl Project {
    fn open(path: &Path, options: &ScanOptions) -> io::Result<Self> {
        let root = path.canonicalize().map_err(|err| {
            io::Error::new(
                err.kind(),
                format!("cannot access '{}': {err}", path.display()),
            )
        })?;
        if !root.is_dir() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("path is not a directory: {}", root.display()),
            ));
        }
        let Some(root_str) = root.to_str().map(str::to_owned) else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("root path is not valid UTF-8: {}", root.display()),
            ));
        };

        let files = walker::collect_files(&root)?;
        let (rust_crates, manifest_fp) = analyze::discover_rust_crates(&root, &files);
        let cache_file = options
            .cache_dir
            .clone()
            .or_else(cache::default_cache_dir)
            .filter(|_| options.use_cache)
            .map(|dir| cache::cache_path_for(&root, &dir));

        Ok(Self {
            root,
            root_str,
            files,
            rust_crates,
            manifest_fp,
            cache_file,
        })
    }

    /// The cached graph as compact JSON, if the cache is enabled and still fresh.
    fn cached_json(&self) -> Option<Take<File>> {
        let cache_file = self.cache_file.as_deref()?;
        cache::open_json_if_fresh(cache_file, &self.root_str, &self.files, &self.manifest_fp)
    }

    /// Uses the parsed cache entry when there is one, otherwise analyzes and refreshes the cache.
    fn into_graph(self, cached_json: Option<Take<File>>) -> Graph {
        if let Some(graph) = cached_json.and_then(cache::read_graph) {
            return graph;
        }

        let (nodes, edges, entry_points, complete) =
            analyze::analyze_files(&self.root, &self.files, &self.rust_crates);
        let graph = Graph {
            version: SCHEMA_VERSION,
            root: self.root_str,
            generated_at: SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_or(0, |d| d.as_secs()),
            files: self.files,
            nodes,
            edges,
            entry_points,
        };

        // A file that could not be read or parsed may succeed next time, so do not freeze the gap.
        if let Some(cache_file) = self.cache_file.as_ref().filter(|_| complete) {
            if let Err(err) = cache::save(cache_file, &graph, &self.manifest_fp) {
                walker::warn(format_args!(
                    "failed to write cache '{}': {err}",
                    cache_file.display()
                ));
            }
        }
        graph
    }
}

/// Scans a project once. Working memory is left to the exit of the process, so calling this again
/// and again in one process uses more and more memory.
pub fn scan_project(path: &Path, options: &ScanOptions) -> io::Result<Graph> {
    let project = Project::open(path, options)?;
    let cached = project.cached_json();
    Ok(project.into_graph(cached))
}

/// Scans a project and writes the graph as newline-terminated JSON.
///
/// A fresh cache entry is copied out as stored, without parsing and
/// re-serializing the graph. This is byte-identical to serializing the cached
/// graph, because the cache holds exactly that serialization.
pub fn write_scan(
    path: &Path,
    options: &ScanOptions,
    pretty: bool,
    out: &mut impl Write,
) -> io::Result<()> {
    let project = Project::open(path, options)?;
    let mut cached = project.cached_json();
    if let (Some(json), false) = (&mut cached, pretty) {
        return io::copy(json, out).map(|_| ());
    }

    let graph = project.into_graph(cached);
    if pretty {
        serde_json::to_writer_pretty(&mut *out, &graph)?;
    } else {
        serde_json::to_writer(&mut *out, &graph)?;
    }
    std::mem::forget(graph);
    writeln!(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schema::{Node, SymbolKind};
    use std::fs;
    use tempfile::TempDir;

    #[test]
    fn scan_returns_cached_sentinel_and_invalidates_when_files_change() {
        let project = TempDir::new().expect("project dir");
        let cache_dir = TempDir::new().expect("cache dir");
        fs::write(project.path().join("app.rs"), "fn main() {}\n").expect("write app.rs");

        let opts = ScanOptions {
            use_cache: true,
            cache_dir: Some(cache_dir.path().to_path_buf()),
        };

        let mut first = scan_project(project.path(), &opts).expect("first scan");
        assert_eq!(first.files.len(), 1);

        let canonical = project.path().canonicalize().expect("canonicalize");
        let cache_file = cache::cache_path_for(&canonical, cache_dir.path());
        let (_, fp) = analyze::discover_rust_crates(&canonical, &first.files);
        first.nodes.push(Node {
            id: "sentinel::hit".to_string(),
            name: "hit".to_string(),
            qualified_name: "hit".to_string(),
            kind: SymbolKind::Function,
            file: Some("app.rs".to_string()),
            line: 1,
            end_line: 1,
            col: 1,
            signature: "fn hit()".to_string(),
            is_entry_point: true,
            external: false,
        });
        cache::save(&cache_file, &first, &fp).expect("save sentinel");

        let second = scan_project(project.path(), &opts).expect("cached scan");
        assert!(second.nodes.iter().any(|n| n.id == "sentinel::hit"));

        let no_cache_opts = ScanOptions {
            use_cache: false,
            cache_dir: Some(cache_dir.path().to_path_buf()),
        };
        let bypassed = scan_project(project.path(), &no_cache_opts).expect("bypass scan");
        assert!(!bypassed.nodes.iter().any(|n| n.id == "sentinel::hit"));

        let still_cached = scan_project(project.path(), &opts).expect("sentinel intact");
        assert!(still_cached.nodes.iter().any(|n| n.id == "sentinel::hit"));

        fs::write(project.path().join("extra.py"), "def run(): pass\n").expect("write extra.py");
        let invalidated = scan_project(project.path(), &opts).expect("invalidated scan");
        assert_eq!(invalidated.files.len(), 2);
        assert!(!invalidated.nodes.iter().any(|n| n.id == "sentinel::hit"));
    }

    #[cfg(unix)]
    #[test]
    fn scan_with_unreadable_file_is_not_cached() {
        use std::os::unix::fs::PermissionsExt;

        let project = TempDir::new().expect("project dir");
        let cache_dir = TempDir::new().expect("cache dir");
        fs::write(project.path().join("a.py"), "def a(): pass\n").expect("write a.py");
        let b = project.path().join("b.py");
        fs::write(&b, "def b(): pass\n").expect("write b.py");
        fs::set_permissions(&b, fs::Permissions::from_mode(0o000)).expect("chmod");
        if fs::read(&b).is_ok() {
            return; // permissions are not enforced (e.g. running as root)
        }
        let opts = ScanOptions {
            use_cache: true,
            cache_dir: Some(cache_dir.path().to_path_buf()),
        };

        assert_eq!(scan_project(project.path(), &opts).unwrap().nodes.len(), 1);
        fs::set_permissions(&b, fs::Permissions::from_mode(0o644)).expect("chmod back");
        assert_eq!(scan_project(project.path(), &opts).unwrap().nodes.len(), 2);
    }

    #[test]
    fn cargo_toml_change_invalidates_cache() {
        let project = TempDir::new().expect("project dir");
        let cache_dir = TempDir::new().expect("cache dir");
        fs::create_dir_all(project.path().join("src")).expect("create src");
        fs::write(
            project.path().join("Cargo.toml"),
            "[package]\nname = \"old_pkg\"\n",
        )
        .expect("write Cargo.toml");
        fs::write(project.path().join("src/lib.rs"), "pub fn go() {}\n").expect("write lib.rs");
        fs::write(
            project.path().join("src/main.rs"),
            "fn main() { new_pkg::go(); }\n",
        )
        .expect("write main.rs");

        let opts = ScanOptions {
            use_cache: true,
            cache_dir: Some(cache_dir.path().to_path_buf()),
        };

        let first = scan_project(project.path(), &opts).expect("first scan");
        assert!(first
            .edges
            .iter()
            .any(|e| e.callee_id == "ext::new_pkg::go"));

        fs::write(
            project.path().join("Cargo.toml"),
            "[package]\nname = \"new_pkg\"\n",
        )
        .expect("rename package in Cargo.toml");

        let second = scan_project(project.path(), &opts).expect("second scan");
        assert!(second
            .edges
            .iter()
            .any(|e| e.callee_id == "src/lib.rs::go:1"));
    }

    #[test]
    fn nameless_cargo_toml_invalidates_cache() {
        let project = TempDir::new().expect("project dir");
        let cache_dir = TempDir::new().expect("cache dir");
        let write = |path: &str, text: &str| {
            let path = project.path().join(path);
            fs::create_dir_all(path.parent().unwrap()).expect("create dir");
            fs::write(path, text).expect("write file");
        };
        write("Cargo.toml", "[package]\nname = \"root\"\n");
        write("src/lib.rs", "pub fn h() {}\n");
        write(
            "tools/src/lib.rs",
            "pub fn h() {}\nfn m() { crate::h(); }\n",
        );
        let opts = ScanOptions {
            use_cache: true,
            cache_dir: Some(cache_dir.path().to_path_buf()),
        };

        let first = scan_project(project.path(), &opts).expect("first scan");
        assert!(first.edges.iter().any(|e| e.callee_id == "ext::crate::h"));

        write("tools/Cargo.toml", "[workspace]\n");
        let second = scan_project(project.path(), &opts).expect("second scan");
        assert!(second
            .edges
            .iter()
            .any(|e| e.callee_id == "tools/src/lib.rs::h:1"));
    }

    #[test]
    fn non_utf8_bytes_do_not_drop_the_file_or_shift_positions() {
        let project = TempDir::new().expect("project dir");
        let src =
            b"/* J\xf6rg */ int helper(void) { return 1; }\nint main(void) { return helper(); }\nint gr\xf6e(void) { return 0; }\n";
        fs::write(project.path().join("x.c"), src).expect("write x.c");
        let opts = ScanOptions {
            use_cache: false,
            ..ScanOptions::default()
        };

        let graph = scan_project(project.path(), &opts).expect("scan");
        let pos: Vec<_> = graph
            .nodes
            .iter()
            .map(|n| (&*n.name, n.line, n.col))
            .collect();
        assert_eq!(pos, [("helper", 1, 12), ("main", 2, 1), ("gr_e", 3, 1)]);
        assert!(graph.edges.iter().any(|e| e.callee_id == "x.c::helper:1"));
    }

    #[test]
    fn binary_file_is_skipped_and_the_scan_stays_cacheable() {
        let project = TempDir::new().expect("project dir");
        let cache_dir = TempDir::new().expect("cache dir");
        fs::write(
            project.path().join("video.ts"),
            b"\xff\0\nfunction f() {}\n",
        )
        .expect("write video.ts");
        let opts = ScanOptions {
            use_cache: true,
            cache_dir: Some(cache_dir.path().to_path_buf()),
        };

        assert!(scan_project(project.path(), &opts)
            .unwrap()
            .nodes
            .is_empty());
        let canonical = project.path().canonicalize().expect("canonicalize");
        assert!(cache::cache_path_for(&canonical, cache_dir.path()).exists());
    }

    #[test]
    fn no_cache_does_not_create_cache_file() {
        let project = TempDir::new().expect("project dir");
        let cache_dir = TempDir::new().expect("cache dir");
        fs::write(project.path().join("app.rs"), "fn main() {}\n").expect("write app.rs");

        let opts = ScanOptions {
            use_cache: false,
            cache_dir: Some(cache_dir.path().to_path_buf()),
        };
        scan_project(project.path(), &opts).expect("scan without cache");

        let canonical = project.path().canonicalize().expect("canonicalize");
        let cache_file = cache::cache_path_for(&canonical, cache_dir.path());
        assert!(!cache_file.exists());
    }

    #[test]
    fn scan_rejects_file_and_missing_paths_with_context() {
        let dir = TempDir::new().expect("dir");
        let file = dir.path().join("single.rs");
        fs::write(&file, "fn main() {}\n").expect("write file");

        let err = scan_project(&file, &ScanOptions::default()).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
        assert!(err.to_string().contains("single.rs"));

        let missing = dir.path().join("does-not-exist");
        let missing_err = scan_project(&missing, &ScanOptions::default()).unwrap_err();
        assert_eq!(missing_err.kind(), io::ErrorKind::NotFound);
        assert!(missing_err.to_string().contains("does-not-exist"));
    }

    #[test]
    fn write_scan_prints_cache_hits_identically_to_fresh_scans() {
        let project = TempDir::new().expect("project dir");
        let cache_dir = TempDir::new().expect("cache dir");
        fs::write(project.path().join("app.rs"), "fn main() {}\n").expect("write app.rs");
        let opts = ScanOptions {
            use_cache: true,
            cache_dir: Some(cache_dir.path().to_path_buf()),
        };
        let scan = |pretty| {
            let mut out = Vec::new();
            write_scan(project.path(), &opts, pretty, &mut out).expect("write scan");
            out
        };

        let fresh = scan(false);
        assert!(fresh.ends_with(b"}\n"));
        assert_eq!(scan(false), fresh, "raw cache hit");

        let pretty = scan(true);
        let compact: Graph = serde_json::from_slice(&fresh).expect("compact json");
        assert_eq!(serde_json::from_slice::<Graph>(&pretty).unwrap(), compact);
        assert_eq!(pretty, scan(true), "pretty cache hit");
    }
}
