use clap::{Parser, Subcommand};
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process;
use viz::{scan_project, ScanOptions};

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

fn main() {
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
    let graph = scan_project(path, options)?;
    let mut writer = BufWriter::with_capacity(1 << 16, io::stdout().lock());
    if pretty {
        serde_json::to_writer_pretty(&mut writer, &graph)?;
    } else {
        serde_json::to_writer(&mut writer, &graph)?;
    }
    writeln!(writer)?;
    writer.flush()
}
