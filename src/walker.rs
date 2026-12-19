use crate::schema::{FileInfo, Language};
use ignore::WalkBuilder;
use std::fs;
use std::io::{self, Write};
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

const ALWAYS_SKIPPED_DIRS: &[&str] = &[
    ".git",
    "node_modules",
    "__pycache__",
    ".venv",
    ".tox",
    ".direnv",
];

fn warn(msg: impl std::fmt::Display) {
    let _ = writeln!(io::stderr(), "viz: warning: {msg}");
}

fn has_git_ancestor(root: &Path) -> bool {
    root.ancestors().any(|dir| dir.join(".git").exists())
}

pub fn collect_files(root: &Path) -> io::Result<Vec<FileInfo>> {
    fs::read_dir(root).map_err(|err| {
        io::Error::new(
            err.kind(),
            format!("cannot read '{}': {err}", root.display()),
        )
    })?;

    let in_git_repo = has_git_ancestor(root);
    let mut files = Vec::new();
    let mut builder = WalkBuilder::new(root);
    builder
        .standard_filters(true)
        .hidden(false)
        .require_git(in_git_repo)
        .parents(in_git_repo)
        .filter_entry(|entry| {
            if entry.depth() == 0 {
                return true;
            }
            if entry.file_type().is_some_and(|ft| ft.is_dir()) {
                return !should_skip_dir(entry.path());
            }
            true
        });

    for result in builder.build() {
        let entry = match result {
            Ok(entry) => entry,
            Err(err) => {
                if err.depth() == Some(0) {
                    return Err(io::Error::other(format!(
                        "cannot scan '{}': {err}",
                        root.display()
                    )));
                }
                warn(err);
                continue;
            }
        };
        if let Some(err) = entry.error() {
            warn(err);
        }
        if !entry.file_type().is_some_and(|ft| ft.is_file()) {
            continue;
        }
        let path = entry.path();
        let Some(language) = Language::from_path(path) else {
            continue;
        };
        let Ok(rel) = path.strip_prefix(root) else {
            continue;
        };
        let Some(rel_str) = normalize_rel_path(rel) else {
            warn(format!("skipping non-UTF-8 path {}", path.display()));
            continue;
        };
        let meta = match entry.metadata() {
            Ok(meta) => meta,
            Err(err) => {
                warn(format!(
                    "cannot read metadata for '{}': {err}",
                    path.display()
                ));
                continue;
            }
        };
        let (mtime_secs, mtime_nanos) = meta
            .modified()
            .ok()
            .map(system_time_to_unix)
            .unwrap_or((None, None));

        files.push(FileInfo {
            path: rel_str,
            language,
            mtime_secs,
            mtime_nanos,
            size: meta.len(),
        });
    }

    files.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(files)
}

fn should_skip_dir(path: &Path) -> bool {
    let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
        return false;
    };
    if ALWAYS_SKIPPED_DIRS.contains(&name) {
        return true;
    }
    if path.join("pyvenv.cfg").is_file() {
        return true;
    }
    if name == "target" {
        if path.join("CACHEDIR.TAG").is_file() {
            return true;
        }
        if let Some(parent) = path.parent() {
            if parent.join("Cargo.toml").is_file() {
                return true;
            }
        }
    }
    false
}

fn system_time_to_unix(time: SystemTime) -> (Option<i64>, Option<u32>) {
    match time.duration_since(UNIX_EPOCH) {
        Ok(d) => match i64::try_from(d.as_secs()) {
            Ok(secs) => (Some(secs), Some(d.subsec_nanos())),
            Err(_) => (None, None),
        },
        Err(err) => {
            let d = err.duration();
            let Ok(secs) = i64::try_from(d.as_secs()) else {
                return (None, None);
            };
            if d.subsec_nanos() == 0 {
                (Some(-secs), Some(0))
            } else {
                (
                    secs.checked_neg().and_then(|s| s.checked_sub(1)),
                    Some(1_000_000_000 - d.subsec_nanos()),
                )
            }
        }
    }
}

fn normalize_rel_path(path: &Path) -> Option<String> {
    let mut parts = Vec::new();
    for component in path.components() {
        parts.push(component.as_os_str().to_str()?);
    }
    Some(parts.join("/"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;
    use tempfile::TempDir;

    #[test]
    fn respects_gitignore_without_git_dir_including_nested_and_negation() {
        let dir = TempDir::new().expect("temp dir");
        fs::write(dir.path().join(".gitignore"), "*.py\n!keep.py\n").expect("write gitignore");
        fs::write(dir.path().join("ignored.py"), "def nope(): pass\n").expect("write ignored");
        fs::write(dir.path().join("keep.py"), "def ok(): pass\n").expect("write keep");

        fs::create_dir(dir.path().join("sub")).expect("create sub");
        fs::write(dir.path().join("sub/.gitignore"), "skip.rs\n").expect("write nested gitignore");
        fs::write(dir.path().join("sub/skip.rs"), "fn no() {}\n").expect("write skip.rs");
        fs::write(dir.path().join("sub/use.rs"), "fn yes() {}\n").expect("write use.rs");

        let files = collect_files(dir.path()).expect("collect files");
        let paths: Vec<&str> = files.iter().map(|f| f.path.as_str()).collect();
        assert_eq!(paths, vec!["keep.py", "sub/use.rs"]);
    }

    #[test]
    fn ignores_parent_gitignore_above_git_and_non_git_roots() {
        let outer = TempDir::new().expect("outer dir");
        fs::write(outer.path().join(".gitignore"), "*\n").expect("write outer gitignore");

        let git_proj = outer.path().join("git-proj");
        fs::create_dir_all(git_proj.join(".git")).expect("create git repo");
        fs::write(git_proj.join("a.rs"), "fn a() {}\n").expect("write a.rs");

        let plain_proj = outer.path().join("plain-proj");
        fs::create_dir_all(&plain_proj).expect("create plain dir");
        fs::write(plain_proj.join("b.rs"), "fn b() {}\n").expect("write b.rs");

        let git_files = collect_files(&git_proj).expect("collect git files");
        assert_eq!(
            git_files
                .iter()
                .map(|f| f.path.as_str())
                .collect::<Vec<_>>(),
            vec!["a.rs"]
        );

        let plain_files = collect_files(&plain_proj).expect("collect plain files");
        assert_eq!(
            plain_files
                .iter()
                .map(|f| f.path.as_str())
                .collect::<Vec<_>>(),
            vec!["b.rs"]
        );
    }

    #[test]
    fn includes_hidden_source_files_while_skipping_dot_git() {
        let dir = TempDir::new().expect("temp dir");
        fs::create_dir(dir.path().join(".git")).expect("create .git");
        fs::write(dir.path().join(".git/hook.py"), "def h(): pass\n").expect("write git hook");
        fs::create_dir_all(dir.path().join(".config/nvim")).expect("create .config/nvim");
        fs::write(dir.path().join(".config/nvim/init.lua"), "local x = 1\n").expect("write lua");
        fs::create_dir(dir.path().join(".storybook")).expect("create .storybook");
        fs::write(
            dir.path().join(".storybook/main.ts"),
            "export const x = 1\n",
        )
        .expect("write ts");

        let files = collect_files(dir.path()).expect("collect files");
        let paths: Vec<&str> = files.iter().map(|f| f.path.as_str()).collect();
        assert_eq!(paths, vec![".config/nvim/init.lua", ".storybook/main.ts"]);
    }

    #[test]
    fn skips_build_and_env_dirs_without_dropping_real_source_modules() {
        let dir = TempDir::new().expect("temp dir");

        for name in ["node_modules", "__pycache__", ".venv", ".tox", ".direnv"] {
            fs::create_dir(dir.path().join(name)).expect("create skip dir");
            fs::write(dir.path().join(name).join("x.py"), "def x(): pass\n").expect("write x");
        }

        fs::write(
            dir.path().join("Cargo.toml"),
            "[package]\nname = \"demo\"\n",
        )
        .expect("write cargo");
        fs::create_dir(dir.path().join("target")).expect("create cargo target");
        fs::write(dir.path().join("target/gen.rs"), "fn gen() {}\n").expect("write gen");

        fs::create_dir_all(dir.path().join("src/target")).expect("create src/target");
        fs::write(dir.path().join("src/target/mod.rs"), "pub fn run() {}\n").expect("write mod.rs");

        // Any directory containing pyvenv.cfg should be skipped
        fs::create_dir(dir.path().join("env")).expect("create env");
        fs::write(dir.path().join("env/pyvenv.cfg"), "home = /usr/bin\n").expect("write cfg");
        fs::write(dir.path().join("env/site.py"), "def s(): pass\n").expect("write site");

        fs::create_dir_all(dir.path().join("src/venv")).expect("create src/venv");
        fs::write(dir.path().join("src/venv/helper.py"), "def h(): pass\n").expect("write helper");

        let files = collect_files(dir.path()).expect("collect files");
        let paths: Vec<&str> = files.iter().map(|f| f.path.as_str()).collect();
        assert_eq!(paths, vec!["src/target/mod.rs", "src/venv/helper.py"]);
    }

    #[test]
    fn distinguishes_pre_epoch_timestamps() {
        let t1 = UNIX_EPOCH - Duration::new(100, 250_000_000);
        let t2 = UNIX_EPOCH - Duration::new(50, 0);
        assert_eq!(system_time_to_unix(t1), (Some(-101), Some(750_000_000)));
        assert_eq!(system_time_to_unix(t2), (Some(-50), Some(0)));
        assert_ne!(system_time_to_unix(t1), system_time_to_unix(t2));
    }

    #[cfg(unix)]
    #[test]
    fn errors_on_unreadable_root_directory() {
        use std::os::unix::fs::PermissionsExt;

        let dir = TempDir::new().expect("temp dir");
        let locked = dir.path().join("locked");
        fs::create_dir(&locked).expect("create locked");
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).expect("chmod 000");

        // Skip assertion when running as root where mode 000 remains readable.
        if fs::read_dir(&locked).is_ok() {
            fs::set_permissions(&locked, fs::Permissions::from_mode(0o755)).expect("chmod 755");
            return;
        }

        let result = collect_files(&locked);
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o755)).expect("chmod 755");
        assert!(result.is_err());
    }
}
