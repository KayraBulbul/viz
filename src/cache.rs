use crate::schema::{FileInfo, Graph, ANALYZER_VERSION, SCHEMA_VERSION};
use rayon::prelude::*;
use sha2::{Digest, Sha256};
use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{self, BufWriter, Read, Seek, SeekFrom, Take, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Length of the hex SHA-256 key that ends every cache file.
const KEY_LEN: u64 = 64;

/// The stored JSON is hashed in blocks of this size, in parallel.
const BLOCK_LEN: u64 = 1 << 20;

/// Hex digest of everything a cached graph depends on, including the first `json_len` bytes
/// of the file at `path`: the stored JSON itself.
///
/// A cache file is the compact graph JSON, a newline, then this key. Checking
/// freshness is therefore one hash plus a compare, and a hit can be printed as
/// stored without parsing it; a damaged body no longer matches its key.
fn freshness_key(
    version: u32,
    root: &str,
    files: &[FileInfo],
    fingerprint: &str,
    path: &Path,
    json_len: u64,
) -> io::Result<String> {
    let inputs = serde_json::to_vec(&(ANALYZER_VERSION, version, root, fingerprint, files))?;
    let blocks: Vec<_> = (0..json_len.div_ceil(BLOCK_LEN))
        .into_par_iter()
        .map_init(Vec::new, |buf, block| {
            let start = block * BLOCK_LEN;
            let len = BLOCK_LEN.min(json_len - start);
            let mut file = File::open(path)?;
            file.seek(SeekFrom::Start(start))?;
            buf.clear();
            file.take(len).read_to_end(buf)?;
            Ok(Sha256::digest(buf))
        })
        .collect::<io::Result<_>>()?;
    let mut hasher = Sha256::new();
    hasher.update(inputs);
    hasher.update(blocks.concat());
    Ok(format!("{:x}", hasher.finalize()))
}

pub fn default_cache_dir() -> Option<PathBuf> {
    resolve_cache_dir(std::env::var_os("XDG_CACHE_HOME"), std::env::var_os("HOME"))
}

fn resolve_cache_dir(xdg_cache_home: Option<OsString>, home: Option<OsString>) -> Option<PathBuf> {
    let absolute = |dir: Option<OsString>| dir.map(PathBuf::from).filter(|p| p.is_absolute());
    absolute(xdg_cache_home)
        .map(|dir| dir.join("viz"))
        .or_else(|| absolute(home).map(|dir| dir.join(".cache/viz")))
}

pub fn cache_path_for(root: &Path, cache_dir: &Path) -> PathBuf {
    let digest = Sha256::digest(root.as_os_str().as_encoded_bytes());
    cache_dir.join(format!("{digest:x}.json"))
}

/// Opens the cached graph as compact, newline-terminated JSON if it is still fresh.
pub fn open_json_if_fresh(
    cache_path: &Path,
    expected_root: &str,
    current_files: &[FileInfo],
    manifest_fingerprint: &str,
) -> Option<Take<File>> {
    if current_files
        .iter()
        .any(|f| f.mtime_secs.is_none() || f.mtime_nanos.is_none())
    {
        return None;
    }
    let mut file = File::open(cache_path).ok()?;
    let json_len = file.metadata().ok()?.len().checked_sub(KEY_LEN)?;
    let key = freshness_key(
        SCHEMA_VERSION,
        expected_root,
        current_files,
        manifest_fingerprint,
        cache_path,
        json_len,
    )
    .ok()?;
    let mut stored_key = String::new();
    file.seek(SeekFrom::Start(json_len)).ok()?;
    file.read_to_string(&mut stored_key).ok()?;
    if stored_key != key {
        return None;
    }
    file.rewind().ok()?;
    Some(file.take(json_len))
}

/// Parses the JSON of a cache hit.
pub fn read_graph(mut json: Take<File>) -> Option<Graph> {
    let mut bytes = Vec::new();
    json.read_to_end(&mut bytes).ok()?;
    serde_json::from_slice(&bytes).ok()
}

/// A scan killed while saving leaves its temp file behind: deletes those in `dir` that start with
/// `prefix` and that nobody has written to for a minute.
fn remove_abandoned(dir: &Path, prefix: &str) {
    for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
        let is_temp = entry.file_name().to_string_lossy().starts_with(prefix);
        let modified = entry.metadata().and_then(|meta| meta.modified()).ok();
        if is_temp && modified.and_then(|time| time.elapsed().ok()) > Some(Duration::from_secs(60))
        {
            let _ = fs::remove_file(entry.path());
        }
    }
}

pub fn save(cache_path: &Path, graph: &Graph, manifest_fingerprint: &str) -> io::Result<()> {
    let parent = cache_path
        .parent()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "cache path has no parent"))?;
    fs::create_dir_all(parent)?;

    // Write to a unique temp file and rename so readers never see a partial cache.
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_path = cache_path.with_extension(format!("tmp.{}.{seq}", std::process::id()));
    if let Some(name) = cache_path.file_stem() {
        remove_abandoned(parent, &format!("{}.tmp.", name.to_string_lossy()));
    }
    // `create_new`: the process id is not unique across containers that share a cache folder.
    let mut file = BufWriter::new(File::create_new(&tmp_path)?);
    let mut write = || {
        graph.write_json(&mut file)?;
        file.write_all(b"\n")?;
        let json_len = file.stream_position()?; // flushes
        let key = freshness_key(
            graph.version,
            &graph.root,
            &graph.files,
            manifest_fingerprint,
            &tmp_path,
            json_len,
        )?;
        file.write_all(key.as_bytes())?;
        file.flush()?;
        fs::rename(&tmp_path, cache_path)
    };
    let result = write();
    if result.is_err() {
        let _ = fs::remove_file(&tmp_path);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schema::Language;
    use tempfile::TempDir;

    fn load_if_fresh(path: &Path, root: &str, files: &[FileInfo], fp: &str) -> Option<Graph> {
        open_json_if_fresh(path, root, files, fp).and_then(read_graph)
    }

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

    #[test]
    fn damaged_cache_body_is_a_miss() {
        let dir = TempDir::new().expect("temp dir");
        let path = cache_path_for(Path::new("/tmp/project-c"), dir.path());
        let files = sample_files();
        save(&path, &sample_graph("/tmp/project-c", files.clone()), "fp1").expect("save cache");
        let hit = || open_json_if_fresh(&path, "/tmp/project-c", &files, "fp1").is_some();
        assert!(hit());

        let mut raw = fs::read(&path).expect("read cache");
        raw[10] ^= 1;
        fs::write(&path, raw).expect("damage cache");
        assert!(!hit());
    }

    #[test]
    fn saving_removes_only_the_abandoned_temp_files_of_the_project() {
        let dir = TempDir::new().expect("temp dir");
        let path = cache_path_for(Path::new("/tmp/project-d"), dir.path());
        let other = cache_path_for(Path::new("/tmp/project-e"), dir.path());
        let hour_ago = std::time::SystemTime::now() - Duration::from_secs(3600);
        let temp = |cache: &Path, name: &str, modified| {
            let path = cache.with_extension(name);
            let file = File::create(&path).expect("create temp file");
            file.set_modified(modified).expect("set mtime");
            path
        };
        let abandoned = temp(&path, "tmp.1.0", hour_ago);
        let in_use = temp(&path, "tmp.2.0", std::time::SystemTime::now());
        let elsewhere = temp(&other, "tmp.1.0", hour_ago);

        save(
            &path,
            &sample_graph("/tmp/project-d", sample_files()),
            "fp1",
        )
        .expect("save cache");
        assert!(!abandoned.exists());
        assert!(in_use.exists() && elsewhere.exists() && path.exists());
    }

    #[cfg(unix)]
    #[test]
    fn distinct_non_utf8_roots_produce_distinct_cache_paths() {
        use std::ffi::OsStr;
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
