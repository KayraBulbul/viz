use std::fs;
use std::process::{Command, Stdio};
use tempfile::TempDir;
use viz::schema::{Graph, SCHEMA_VERSION};

fn viz_bin() -> Command {
    Command::new(env!("CARGO_BIN_EXE_viz"))
}

#[test]
fn cli_scans_directory_and_prints_valid_json() {
    let project = TempDir::new().expect("project dir");
    let cache_dir = TempDir::new().expect("cache dir");
    fs::write(project.path().join("main.rs"), "fn main() {}\n").expect("write main.rs");

    let output = viz_bin()
        .args([
            "scan",
            project.path().to_str().expect("utf8 path"),
            "--cache-dir",
            cache_dir.path().to_str().expect("utf8 cache"),
            "--pretty",
        ])
        .output()
        .expect("run viz");

    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let graph: Graph = serde_json::from_slice(&output.stdout).expect("parse stdout json");
    assert_eq!(graph.version, SCHEMA_VERSION);
    assert_eq!(graph.files.len(), 1);
    assert_eq!(graph.files[0].path, "main.rs");
}

#[test]
fn cli_exits_nonzero_with_path_on_missing_directory() {
    let dir = TempDir::new().expect("dir");
    let missing = dir.path().join("missing-project");

    let output = viz_bin()
        .args(["scan", missing.to_str().expect("utf8 path"), "--no-cache"])
        .output()
        .expect("run viz");

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("missing-project"), "stderr was: {stderr}");
}

#[test]
fn cli_warns_on_malformed_gitignore_and_still_scans() {
    let project = TempDir::new().expect("project dir");
    fs::write(project.path().join(".gitignore"), "{bad\n").expect("write malformed gitignore");
    fs::write(project.path().join("ok.rs"), "fn ok() {}\n").expect("write ok.rs");

    let output = viz_bin()
        .args([
            "scan",
            project.path().to_str().expect("utf8 path"),
            "--no-cache",
        ])
        .output()
        .expect("run viz");

    assert!(output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("warning:"), "stderr was: {stderr}");
    let graph: Graph = serde_json::from_slice(&output.stdout).expect("parse stdout json");
    assert_eq!(graph.files.len(), 1);
    assert_eq!(graph.files[0].path, "ok.rs");
}

#[test]
fn cli_warns_when_cache_save_fails() {
    let project = TempDir::new().expect("project dir");
    fs::write(project.path().join("ok.rs"), "fn ok() {}\n").expect("write ok.rs");
    let blocker = TempDir::new().expect("blocker dir");
    let bad_cache = blocker.path().join("file-not-dir");
    fs::write(&bad_cache, "not a directory").expect("write blocker file");

    let output = viz_bin()
        .args([
            "scan",
            project.path().to_str().expect("utf8 path"),
            "--cache-dir",
            bad_cache.to_str().expect("utf8 path"),
        ])
        .output()
        .expect("run viz");

    assert!(output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("failed to write cache"),
        "stderr was: {stderr}"
    );
}

#[cfg(unix)]
#[test]
fn cli_exits_cleanly_on_broken_pipe() {
    let project = TempDir::new().expect("project dir");
    for idx in 0..200 {
        fs::write(
            project.path().join(format!("file_{idx:03}.rs")),
            "fn f() {}\n",
        )
        .expect("write file");
    }

    let mut child = viz_bin()
        .args([
            "scan",
            project.path().to_str().expect("utf8 path"),
            "--no-cache",
            "--pretty",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn viz");

    // Drop stdout immediately so the child hits EPIPE while writing JSON.
    drop(child.stdout.take());
    let output = child.wait_with_output().expect("wait viz");
    assert!(
        output.status.success(),
        "expected exit 0 on broken pipe, got {:?}, stderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
}

#[cfg(unix)]
#[test]
fn cli_rejects_non_utf8_root_and_warns_on_non_utf8_file() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let outer = TempDir::new().expect("outer dir");
    let bad_root = outer.path().join(OsStr::from_bytes(b"root_\xff"));
    fs::create_dir(&bad_root).expect("create non-utf8 root");

    let output = viz_bin()
        .arg("scan")
        .arg(&bad_root)
        .arg("--no-cache")
        .output()
        .expect("run viz on bad root");
    assert!(!output.status.success());

    let project = TempDir::new().expect("project dir");
    fs::write(project.path().join("good.rs"), "fn ok() {}\n").expect("write good.rs");
    let bad_file = project.path().join(OsStr::from_bytes(b"bad_\xff.rs"));
    fs::write(&bad_file, "fn bad() {}\n").expect("write bad file");

    let output = viz_bin()
        .args([
            "scan",
            project.path().to_str().expect("utf8 path"),
            "--no-cache",
        ])
        .output()
        .expect("run viz");
    assert!(output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("non-UTF-8"), "stderr was: {stderr}");
    let graph: Graph = serde_json::from_slice(&output.stdout).expect("parse json");
    assert_eq!(graph.files.len(), 1);
    assert_eq!(graph.files[0].path, "good.rs");
}

#[cfg(unix)]
#[test]
fn cli_prints_warnings_sorted_by_path() {
    use std::os::unix::fs::PermissionsExt;

    let project = TempDir::new().expect("project dir");
    let mut paths = Vec::new();
    for idx in 0..40 {
        let path = project.path().join(format!("f{idx:02}.py"));
        fs::write(&path, "def f(): pass\n").expect("write file");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o000)).expect("chmod");
        paths.push(path);
    }
    if fs::read(&paths[0]).is_ok() {
        return; // permissions are not enforced (e.g. running as root)
    }

    let output = viz_bin()
        .args(["scan", project.path().to_str().expect("utf8"), "--no-cache"])
        .output()
        .expect("run viz");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let warnings: Vec<&str> = stderr.lines().collect();
    assert_eq!(warnings.len(), 40, "stderr was: {stderr}");
    assert!(warnings.is_sorted(), "stderr was: {stderr}");
}
