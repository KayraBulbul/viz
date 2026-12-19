pub mod analyze;
pub mod cache;
pub mod schema;
pub mod walker;

use crate::schema::{Graph, SCHEMA_VERSION};
use std::io::{self, Write};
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

pub fn scan_project(path: &Path, options: &ScanOptions) -> io::Result<Graph> {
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

    let root_str = root
        .to_str()
        .ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("root path is not valid UTF-8: {}", root.display()),
            )
        })?
        .to_string();

    let files = walker::collect_files(&root)?;
    let (rust_crates, manifest_fp) = analyze::discover_rust_crates(&root, &files);

    let cache_path = if options.use_cache {
        options
            .cache_dir
            .clone()
            .or_else(cache::default_cache_dir)
            .map(|dir| cache::cache_path_for(&root, &dir))
    } else {
        None
    };

    if let Some(ref cache_file) = cache_path {
        if let Some(cached) = cache::load_if_fresh(cache_file, &root_str, &files, &manifest_fp) {
            return Ok(cached);
        }
    }

    let (nodes, edges, entry_points) = analyze::analyze_files(&root, &files, &rust_crates);

    let generated_at = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);

    let graph = Graph {
        version: SCHEMA_VERSION,
        root: root_str,
        generated_at,
        files,
        nodes,
        edges,
        entry_points,
    };

    if let Some(ref cache_file) = cache_path {
        if let Err(err) = cache::save(cache_file, &graph, &manifest_fp) {
            let _ = writeln!(
                io::stderr(),
                "viz: warning: failed to write cache '{}': {err}",
                cache_file.display()
            );
        }
    }

    Ok(graph)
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
}
