use crate::analyze::{ExtractedFile, LanguageExtractor};
use crate::schema::Language;
use tree_sitter::Tree;

pub struct OdinExtractor;

impl LanguageExtractor for OdinExtractor {
    fn ts_language(&self) -> tree_sitter::Language {
        tree_sitter_odin::LANGUAGE.into()
    }

    fn extract(&self, path: &str, source: &str, _tree: &Tree) -> ExtractedFile {
        ExtractedFile::new(path, Language::Odin, source)
    }
}
