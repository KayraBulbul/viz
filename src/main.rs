use clap::{Parser, Subcommand};
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process;
use viz::{write_scan, ScanOptions};

/// Parsing on many threads allocates a lot, and system allocators are slow at that.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[derive(Debug, Parser)]
#[command(
    name = "viz",
    version,
    about = "Scan a project and print its call graph as JSON"
)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Debug, Subcommand)]
enum Commands {
    /// Scan a project directory and emit call graph JSON to stdout
    Scan {
        /// Project directory to scan
        #[arg(default_value = ".")]
        path: PathBuf,

        /// Bypass reading and writing the cache
        #[arg(long)]
        no_cache: bool,

        /// Override the cache directory
        #[arg(long)]
        cache_dir: Option<PathBuf>,

        /// Pretty-print the JSON output
        #[arg(long)]
        pretty: bool,
    },
}

/// Tree-sitter does not check for null, so a failed allocation must not return.
unsafe extern "C" fn allocation_failed(_: std::ffi::c_int, _: *mut std::ffi::c_void) {
    eprintln!("viz: memory allocation failed");
    process::abort();
}

fn main() {
    // SAFETY: nothing has used Tree-sitter yet, all four functions belong to mimalloc, and the
    // handler keeps them from returning null.
    unsafe {
        libmimalloc_sys::mi_register_error(Some(allocation_failed), std::ptr::null_mut());
        tree_sitter::set_allocator(Some(tree_sitter::Allocator {
            malloc: libmimalloc_sys::mi_malloc,
            calloc: libmimalloc_sys::mi_calloc,
            realloc: libmimalloc_sys::mi_realloc,
            free: libmimalloc_sys::mi_free,
        }));
    }
    let Commands::Scan {
        path,
        no_cache,
        cache_dir,
        pretty,
    } = Cli::parse().command;
    let options = ScanOptions {
        use_cache: !no_cache,
        cache_dir,
    };

    if let Err(err) = run_scan(&path, &options, pretty) {
        if err.kind() == io::ErrorKind::BrokenPipe {
            process::exit(0);
        }
        let _ = writeln!(io::stderr(), "viz: {err}");
        process::exit(1);
    }
}

fn run_scan(path: &Path, options: &ScanOptions, pretty: bool) -> io::Result<()> {
    let mut writer = BufWriter::with_capacity(1 << 16, io::stdout().lock());
    write_scan(path, options, pretty, &mut writer)?;
    writer.flush()
}
