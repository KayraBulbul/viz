use clap::{Parser, Subcommand};
use std::io::{self, BufWriter, Write};
use std::path::PathBuf;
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
    let cli = Cli::parse();
    let result = match cli.command {
        Commands::Scan {
            path,
            no_cache,
            cache_dir,
            pretty,
        } => run_scan(path, no_cache, cache_dir, pretty),
    };

    if let Err(err) = result {
        if is_broken_pipe(err.as_ref()) {
            process::exit(0);
        }
        let _ = writeln!(io::stderr(), "viz: {err}");
        process::exit(1);
    }
}

fn is_broken_pipe(err: &(dyn std::error::Error + 'static)) -> bool {
    if let Some(io_err) = err.downcast_ref::<io::Error>() {
        return io_err.kind() == io::ErrorKind::BrokenPipe;
    }
    if let Some(json_err) = err.downcast_ref::<serde_json::Error>() {
        return json_err.io_error_kind() == Some(io::ErrorKind::BrokenPipe);
    }
    false
}

fn run_scan(
    path: PathBuf,
    no_cache: bool,
    cache_dir: Option<PathBuf>,
    pretty: bool,
) -> Result<(), Box<dyn std::error::Error>> {
    let options = ScanOptions {
        use_cache: !no_cache,
        cache_dir,
    };
    let graph = scan_project(&path, &options)?;
    let stdout = io::stdout();
    let mut writer = BufWriter::new(stdout.lock());
    if pretty {
        serde_json::to_writer_pretty(&mut writer, &graph)?;
    } else {
        serde_json::to_writer(&mut writer, &graph)?;
    }
    writeln!(writer)?;
    writer.flush()?;
    Ok(())
}
