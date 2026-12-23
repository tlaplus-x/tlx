//! tlx-front: TLA+ front end (see docs/design.md §3).
//!
//! Pipeline: source text --(tree-sitter-tlaplus)--> CST --(parse)--> surface AST
//! (name resolution to HIR happens in tlx-sema). `cfg` parses TLC model
//! configuration files.

pub mod ast;
pub mod cfg;
pub mod parse;

use ast::Span;

#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub span: Span,
    pub message: String,
}

impl std::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}:{}: {}", self.span.line, self.span.col, self.message)
    }
}

/// The character the escape `\c` decodes to in TLA+ and `.cfg` string literals,
/// or `None` when `c` is not one of the six supported escapes (`\"`, `\\`, `\n`,
/// `\t`, `\r`, `\f`).
pub(crate) fn unescape(c: char) -> Option<char> {
    Some(match c {
        '"' => '"',
        '\\' => '\\',
        'n' => '\n',
        't' => '\t',
        'r' => '\r',
        'f' => '\u{c}',
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::unescape;

    #[test]
    fn decodes_the_six_supported_escapes() {
        let cases = [('"', '"'), ('\\', '\\'), ('n', '\n'), ('t', '\t'), ('r', '\r'), ('f', '\u{c}')];
        for (c, want) in cases {
            assert_eq!(unescape(c), Some(want), "escape for {c:?}");
        }
    }

    #[test]
    fn rejects_every_other_character() {
        for c in ['q', 's', 'b', '0', '/', '\'', ' ', '\n', '\t', 'F', 'N'] {
            assert_eq!(unescape(c), None, "character {c:?} must not decode");
        }
    }
}
