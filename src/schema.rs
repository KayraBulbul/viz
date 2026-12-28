use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::io::{self, Write};
use std::path::Path;

pub const SCHEMA_VERSION: u32 = 1;
pub const ANALYZER_VERSION: &str = "0.1.0-ts-17";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LanguageFamily {
    Rust,
    Python,
    JsTs,
    Go,
    Lua,
    CCpp,
    Odin,
    CSharp,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Language {
    Rust,
    Python,
    TypeScript,
    Tsx,
    JavaScript,
    Jsx,
    Go,
    Lua,
    C,
    Cpp,
    Odin,
    CSharp,
}

impl Language {
    pub fn from_path(path: &Path) -> Option<Self> {
        // Longest known extension is 4 bytes: lowercase on the stack, not the heap.
        let ext = path.extension()?.to_str()?;
        let mut buf = [0u8; 4];
        let lower = buf.get_mut(..ext.len())?;
        lower.copy_from_slice(ext.as_bytes());
        lower.make_ascii_lowercase();
        match &*lower {
            b"rs" => Some(Self::Rust),
            b"py" => Some(Self::Python),
            b"ts" | b"mts" | b"cts" => Some(Self::TypeScript),
            b"tsx" => Some(Self::Tsx),
            b"js" | b"mjs" | b"cjs" => Some(Self::JavaScript),
            b"jsx" => Some(Self::Jsx),
            b"go" => Some(Self::Go),
            b"lua" => Some(Self::Lua),
            b"odin" => Some(Self::Odin),
            b"cs" => Some(Self::CSharp),
            b"c" | b"h" => Some(Self::C),
            b"cc" | b"cpp" | b"cxx" | b"hh" | b"hpp" | b"hxx" => Some(Self::Cpp),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::Python => "python",
            Self::TypeScript => "typescript",
            Self::Tsx => "tsx",
            Self::JavaScript => "javascript",
            Self::Jsx => "jsx",
            Self::Go => "go",
            Self::Lua => "lua",
            Self::C => "c",
            Self::Cpp => "cpp",
            Self::Odin => "odin",
            Self::CSharp => "csharp",
        }
    }

    pub fn family(self) -> LanguageFamily {
        match self {
            Self::Rust => LanguageFamily::Rust,
            Self::Python => LanguageFamily::Python,
            Self::TypeScript | Self::Tsx | Self::JavaScript | Self::Jsx => LanguageFamily::JsTs,
            Self::Go => LanguageFamily::Go,
            Self::Lua => LanguageFamily::Lua,
            Self::C | Self::Cpp => LanguageFamily::CCpp,
            Self::Odin => LanguageFamily::Odin,
            Self::CSharp => LanguageFamily::CSharp,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FileInfo {
    pub path: String,
    pub language: Language,
    pub mtime_secs: Option<i64>,
    pub mtime_nanos: Option<u32>,
    pub size: u64,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SymbolKind {
    #[default]
    Function,
    Method,
    Closure,
    External,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Confidence {
    Exact,
    Heuristic,
    External,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Node {
    pub id: String,
    pub name: String,
    pub qualified_name: String,
    pub kind: SymbolKind,
    pub file: Option<String>,
    pub line: usize,
    pub end_line: usize,
    pub col: usize,
    pub signature: String,
    pub is_entry_point: bool,
    pub external: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Edge {
    pub caller_id: String,
    pub callee_id: String,
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub confidence: Confidence,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Graph {
    pub version: u32,
    pub root: String,
    pub generated_at: u64,
    pub files: Vec<FileInfo>,
    pub nodes: Vec<Node>,
    pub edges: Vec<Edge>,
    pub entry_points: Vec<String>,
}

impl Graph {
    /// Writes the same bytes as `serde_json::to_writer`, but serializes the lists in parallel.
    pub fn write_json(&self, out: &mut impl Write) -> io::Result<()> {
        let root = serde_json::to_string(&self.root)?;
        let (version, generated_at) = (self.version, self.generated_at);
        write!(
            out,
            r#"{{"version":{version},"root":{root},"generated_at":{generated_at},"files":"#
        )?;
        write_list(&self.files, out)?;
        out.write_all(br#","nodes":"#)?;
        write_list(&self.nodes, out)?;
        out.write_all(br#","edges":"#)?;
        write_list(&self.edges, out)?;
        out.write_all(br#","entry_points":"#)?;
        write_list(&self.entry_points, out)?;
        out.write_all(b"}")
    }
}

/// Writes `items` as a JSON list, a batch of chunks at a time to keep little of it in memory.
fn write_list<T: Serialize + Sync>(items: &[T], out: &mut impl Write) -> io::Result<()> {
    let mut separator = b"[";
    for batch in items.chunks(1 << 16) {
        let chunks: Vec<_> = batch
            .par_chunks(1 << 9)
            .map(serde_json::to_vec)
            .collect::<Result<_, _>>()?;
        for chunk in chunks {
            out.write_all(separator)?;
            out.write_all(&chunk[1..chunk.len() - 1])?;
            separator = b",";
        }
    }
    out.write_all(if items.is_empty() { b"[]" } else { b"]" })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn maps_extensions_to_languages() {
        assert_eq!(
            Language::from_path(Path::new("src/main.rs")),
            Some(Language::Rust)
        );
        assert_eq!(
            Language::from_path(Path::new("app.PY")),
            Some(Language::Python)
        );
        assert_eq!(
            Language::from_path(Path::new("ui.tsx")),
            Some(Language::Tsx)
        );
        assert_eq!(
            Language::from_path(Path::new("index.mjs")),
            Some(Language::JavaScript)
        );
        assert_eq!(
            Language::from_path(Path::new("plugin.lua")),
            Some(Language::Lua)
        );
        assert_eq!(
            Language::from_path(Path::new("engine.hpp")),
            Some(Language::Cpp)
        );
        assert_eq!(
            Language::from_path(Path::new("main.ODIN")),
            Some(Language::Odin)
        );
        assert_eq!(
            Language::from_path(Path::new("Program.cs")),
            Some(Language::CSharp)
        );
        assert_eq!(Language::from_path(Path::new("README.md")), None);
    }

    #[test]
    fn graph_round_trips_json() {
        let graph = Graph {
            version: SCHEMA_VERSION,
            root: "/tmp/demo".to_string(),
            generated_at: 1_700_000_000,
            files: vec![FileInfo {
                path: "src/main.rs".to_string(),
                language: Language::Rust,
                mtime_secs: Some(100),
                mtime_nanos: Some(42),
                size: 512,
            }],
            nodes: vec![Node {
                id: "src/main.rs::main:1".to_string(),
                name: "main".to_string(),
                qualified_name: "main".to_string(),
                kind: SymbolKind::Function,
                file: Some("src/main.rs".to_string()),
                line: 1,
                end_line: 3,
                col: 1,
                signature: "fn main()".to_string(),
                is_entry_point: true,
                external: false,
            }],
            edges: vec![Edge {
                caller_id: "src/main.rs::main:1".to_string(),
                callee_id: "ext::println!".to_string(),
                file: "src/main.rs".to_string(),
                line: 2,
                col: 5,
                confidence: Confidence::External,
            }],
            entry_points: vec!["src/main.rs::main:1".to_string()],
        };

        let json = serde_json::to_string(&graph).expect("serialize graph");
        let parsed: Graph = serde_json::from_str(&json).expect("deserialize graph");
        assert_eq!(parsed, graph);

        let mut parallel = Vec::new();
        graph.write_json(&mut parallel).expect("write graph");
        assert_eq!(String::from_utf8(parallel).unwrap(), json);
    }
}
