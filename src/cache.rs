use crate::schema::{FileInfo, Graph, ANALYZER_VERSION, SCHEMA_VERSION};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Serialize, Deserialize)]
struct CacheEnvelope {
    analyzer_version: String,
    #[serde(default)]
    manifest_fingerprint: String,
    graph: Graph,
}

pub fn default_cache_dir() -> Option<PathBuf> {
    resolve_cache_dir(env::var_os("XDG_CACHE_HOME"), env::var_os("HOME"))
}

fn resolve_cache_dir(
    xdg_cache_home: Option<std::ffi::OsString>,
    home: Option<std::ffi::OsString>,
) -> Option<PathBuf> {
    if let Some(xdg) = xdg_cache_home {
        let path = PathBuf::from(xdg);
        if path.is_absolute() {
            return Some(path.join("viz"));
        }
    }
    if let Some(home_dir) = home {
        let path = PathBuf::from(home_dir);
        if path.is_absolute() {
            return Some(path.join(".cache").join("viz"));
        }
    }
    None
}

pub fn cache_path_for(root: &Path, cache_dir: &Path) -> PathBuf {
    let mut hasher = Sha256::new();
    hasher.update(os_str_bytes(root.as_os_str()));
    let digest = hasher.finalize();
    let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    cache_dir.join(format!("{hex}.json"))
}

fn os_str_bytes(value: &OsStr) -> &[u8] {
    value.as_encoded_bytes()
}

pub fn load_if_fresh(
    cache_path: &Path,
    expected_root: &str,
    current_files: &[FileInfo],
    manifest_fingerprint: &str,
) -> Option<Graph> {
    if current_files
        .iter()
        .any(|f| f.mtime_secs.is_none() || f.mtime_nanos.is_none())
    {
        return None;
    }
    let raw = fs::read_to_string(cache_path).ok()?;
    let envelope: CacheEnvelope = serde_json::from_str(&raw).ok()?;
    if envelope.analyzer_version != ANALYZER_VERSION {
        return None;
    }
    if envelope.manifest_fingerprint != manifest_fingerprint {
        return None;
    }
    if envelope.graph.version != SCHEMA_VERSION {
        return None;
    }
    if envelope.graph.root != expected_root {
        return None;
    }
    if envelope.graph.files != current_files {
        return None;
    }
    Some(envelope.graph)
}

pub fn save(cache_path: &Path, graph: &Graph, manifest_fingerprint: &str) -> io::Result<()> {
    let parent = cache_path
        .parent()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "cache path has no parent"))?;
    fs::create_dir_all(parent)?;

    let envelope = CacheEnvelope {
        analyzer_version: ANALYZER_VERSION.to_string(),
        manifest_fingerprint: manifest_fingerprint.to_string(),
        graph: graph.clone(),
    };
    let serialized = serde_json::to_vec(&envelope)
        .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))?;

    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_name = format!(
        ".{}.tmp.{}.{}",
        cache_path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("cache"),
        std::process::id(),
        seq
    );
    let tmp_path = parent.join(tmp_name);

    if let Err(err) = fs::write(&tmp_path, serialized) {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }
    if let Err(err) = fs::rename(&tmp_path, cache_path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schema::Language;
    use std::ffi::OsString;
    use tempfile::TempDir;

    fn sample_files() -> Vec<FileInfo> {
        vec![FileInfo {
            path: "main.rs".to_string(),
            language: Language::Rust,
            mtime_secs: Some(10),
            mtime_nanos: Some(0),
            size: 32,
        }]
    }

    fn sample_graph(root: &str, files: Vec<FileInfo>) -> Graph {
        Graph {
            version: SCHEMA_VERSION,
            root: root.to_string(),
            generated_at: 123,
            files,
            nodes: Vec::new(),
            edges: Vec::new(),
            entry_points: Vec::new(),
        }
    }

    #[test]
    fn resolve_cache_dir_follows_xdg_precedence_and_requires_absolute_paths() {
        assert_eq!(
            resolve_cache_dir(
                Some(OsString::from("/var/cache")),
                Some(OsString::from("/home/user"))
            ),
            Some(PathBuf::from("/var/cache/viz"))
        );
        assert_eq!(
            resolve_cache_dir(
                Some(OsString::from("relative/cache")),
                Some(OsString::from("/home/user"))
            ),
            Some(PathBuf::from("/home/user/.cache/viz"))
        );
        assert_eq!(
            resolve_cache_dir(None, Some(OsString::from("relative/home"))),
            None
        );
        assert_eq!(resolve_cache_dir(None, None), None);
    }

    #[test]
    fn loads_fresh_cache_and_invalidates_on_size_mtime_or_deletion() {
        let dir = TempDir::new().expect("temp dir");
        let root = Path::new("/tmp/project-a");
        let path = cache_path_for(root, dir.path());

        let files = sample_files();
        let graph = sample_graph("/tmp/project-a", files.clone());
        save(&path, &graph, "fp1").expect("save cache");

        assert_eq!(
            load_if_fresh(&path, "/tmp/project-a", &files, "fp1"),
            Some(graph)
        );
        assert_eq!(load_if_fresh(&path, "/tmp/project-a", &files, "fp2"), None);

        let mut size_changed = files.clone();
        size_changed[0].size += 1;
        assert_eq!(
            load_if_fresh(&path, "/tmp/project-a", &size_changed, "fp1"),
            None
        );

        let mut mtime_changed = files.clone();
        mtime_changed[0].mtime_secs = Some(11);
        assert_eq!(
            load_if_fresh(&path, "/tmp/project-a", &mtime_changed, "fp1"),
            None
        );

        assert_eq!(load_if_fresh(&path, "/tmp/project-a", &[], "fp1"), None);
    }

    #[test]
    fn invalidates_on_root_schema_analyzer_corrupt_or_missing_mtime() {
        let dir = TempDir::new().expect("temp dir");
        let path = cache_path_for(Path::new("/tmp/project-b"), dir.path());
        let files = sample_files();
        let graph = sample_graph("/tmp/project-b", files.clone());
        save(&path, &graph, "fp1").expect("save cache");

        assert_eq!(load_if_fresh(&path, "/tmp/other", &files, "fp1"), None);

        let mut unknown_mtime = files.clone();
        unknown_mtime[0].mtime_secs = None;
        assert_eq!(
            load_if_fresh(&path, "/tmp/project-b", &unknown_mtime, "fp1"),
            None
        );

        let mut bad_schema = graph.clone();
        bad_schema.version = SCHEMA_VERSION + 1;
        save(&path, &bad_schema, "fp1").expect("save bad schema");
        assert_eq!(load_if_fresh(&path, "/tmp/project-b", &files, "fp1"), None);

        let old_envelope = serde_json::json!({
            "analyzer_version": "0.0.0-old",
            "manifest_fingerprint": "fp1",
            "graph": graph,
        });
        fs::write(&path, old_envelope.to_string()).expect("write old analyzer");
        assert_eq!(load_if_fresh(&path, "/tmp/project-b", &files, "fp1"), None);

        fs::write(&path, "{\"analyzer_version\":").expect("write corrupt");
        assert_eq!(load_if_fresh(&path, "/tmp/project-b", &files, "fp1"), None);
    }

    #[cfg(unix)]
    #[test]
    fn distinct_non_utf8_roots_produce_distinct_cache_paths() {
        use std::os::unix::ffi::OsStrExt;

        let dir = TempDir::new().expect("temp dir");
        let root_a = Path::new(OsStr::from_bytes(b"/tmp/r\xff"));
        let root_b = Path::new(OsStr::from_bytes(b"/tmp/r\xfe"));
        assert_ne!(
            cache_path_for(root_a, dir.path()),
            cache_path_for(root_b, dir.path())
        );
    }
}
