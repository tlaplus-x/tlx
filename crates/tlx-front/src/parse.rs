//! CST (tree-sitter-tlaplus) -> surface AST lowering.
//!
//! The work is split into:
//! - `ops`: operator-symbol node kind -> canonical operator name;
//! - `lower`: the actual CST walk producing `ast` values;
//! - `sexp`: a compact s-expression printer for the AST (tests / debugging);
//! - `syntax`: diagnostics for tree-sitter ERROR / MISSING nodes.

mod lower;
mod ops;
pub mod sexp;
mod syntax;

use crate::ast::{FileId, Module, Span};
use crate::Diagnostic;
use tree_sitter::{Node, Parser, Tree};

/// The allocation functions of the parser's C library (tree-sitter).
pub use tree_sitter::Allocator;

/// Have the parser's C library allocate with `a` (by default it uses the C
/// library's `malloc`): with the program's allocator, the memory of the
/// syntax trees, freed after lowering, serves the rest of the run instead
/// of staying with a separate heap (on Linux, glibc keeps it in the arena
/// of the parsing thread: about 3 MiB).
///
/// # Safety
/// The four functions must be one allocator's (as `malloc`, `calloc`,
/// `realloc` and `free`), never return null for a non-zero size, and
/// align as `malloc` does; the call must come before any parse, while no
/// other thread parses.
pub unsafe fn set_allocator(a: Allocator) {
    // SAFETY: the caller's contract is tree-sitter's.
    unsafe { tree_sitter::set_allocator(Some(a)) }
}

/// `src` with the text of its comments (`\* ...` to the end of the line and
/// nested `(* ... *)`) replaced by spaces; newlines stay, so every byte
/// offset, line and column is unchanged. The parser lexes a comment much more
/// slowly than whitespace, and the bundled modules are mostly comments: each
/// run parses them, so they are parsed blanked (their comments carry nothing
/// a run reads: the lowering, the token texts and the syntax checks skip
/// them). Strings (`"..."`, with `\` escapes) are kept. A lexer, not the
/// grammar: use it only on texts whose result is checked, as the bundled
/// modules are (`tlx-sema`'s `bundled_modules_parse_the_same_blanked`).
pub fn blank_comments(src: &str) -> String {
    let b = src.as_bytes();
    let mut out = b.to_vec();
    let (mut i, mut depth) = (0, 0usize);
    let blank = |out: &mut Vec<u8>, i: usize| {
        if out[i] != b'\n' {
            out[i] = b' ';
        }
    };
    while i < b.len() {
        let two = |c0: u8, c1: u8| b[i] == c0 && b.get(i + 1) == Some(&c1);
        if depth > 0 {
            if two(b'(', b'*') {
                depth += 1;
            } else if two(b'*', b')') {
                depth -= 1;
            } else {
                blank(&mut out, i);
                i += 1;
                continue;
            }
            blank(&mut out, i);
            blank(&mut out, i + 1);
            i += 2;
        } else if two(b'(', b'*') {
            depth = 1;
            blank(&mut out, i);
            blank(&mut out, i + 1);
            i += 2;
        } else if two(b'\\', b'*') {
            while i < b.len() && b[i] != b'\n' {
                blank(&mut out, i);
                i += 1;
            }
        } else if b[i] == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' && b[i] != b'\n' {
                if b[i] == b'\\' {
                    i += 1;
                    if i < b.len() && b[i] != b'\n' {
                        i += 1;
                    }
                } else {
                    i += 1;
                }
            }
            if i < b.len() && b[i] == b'"' {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    // (Only ASCII bytes were replaced by spaces, outside multi-byte
    // sequences: a comment's non-ASCII bytes all become spaces.)
    String::from_utf8(out).expect("blanking keeps UTF-8 valid")
}

/// Run tree-sitter-tlaplus on `src` and return the raw CST.
pub fn parse_cst(src: &str) -> Option<Tree> {
    let mut parser = Parser::new();
    parser.set_language(&tree_sitter_tlaplus::LANGUAGE.into()).expect("tree-sitter-tlaplus language version mismatch");
    parser.parse(src, None)
}

/// Whether a parse collects the file's token texts for a consumer.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TokenDemand {
    /// Lower the AST only; do not run the token-only neutralization or leaf
    /// extraction.
    Skip,
    /// Also return the token texts a tree built here can supply.
    Collect,
}

/// Parse the text of a `.tla` file and lower its first top-level module.
/// Text outside the module (and PlusCal in comments) is ignored.
pub fn parse_module(src: &str, file: FileId) -> Result<Module, Vec<Diagnostic>> {
    parse_modules_with_demand(src, file, TokenDemand::Skip).0.map(|mut ms| ms.swap_remove(0))
}

/// Parse the text of a `.tla` file and lower all of its top-level modules
/// (a file may contain several, e.g. a spec followed by a helper module).
/// AST-only callers do not collect token texts.
pub fn parse_modules(src: &str, file: FileId) -> Result<Vec<Module>, Vec<Diagnostic>> {
    parse_modules_with_demand(src, file, TokenDemand::Skip).0
}

/// `parse_modules`, and also the file's `token_texts` when one of the syntax
/// trees parsing built is the tree `token_texts` would build: tree-sitter is
/// deterministic, so a tree of the same text gives the same tokens, and the
/// caller need not parse the file once more for them. `None`: no such tree
/// (call `token_texts`).
pub fn parse_modules_with_tokens(src: &str, file: FileId) -> (Result<Vec<Module>, Vec<Diagnostic>>, Option<TokenTexts>) {
    parse_modules_with_demand(src, file, TokenDemand::Collect)
}

fn parse_modules_with_demand(src: &str, file: FileId, demand: TokenDemand) -> (Result<Vec<Module>, Vec<Diagnostic>>, Option<TokenTexts>) {
    let original = src;
    let collect_tokens = demand == TokenDemand::Collect;
    // The text `token_texts` parses (only for callers requesting them).
    let token_text = collect_tokens.then(|| token_text_input(original));
    // Parse a preprocessed copy (tabs expanded, operator symbols ending
    // subexpression paths replaced); spans are mapped back to `src`.
    let (expanded, map, raw_tree) = preprocess(src, collect_tokens);
    let mut tokens = None;
    if let (Some(token_text), Some(tree)) = (&token_text, &raw_tree) {
        if token_text.as_ref() == original {
            tokens = Some(tree_token_texts(tree, original));
        }
    }
    let src: &str = &expanded;
    // PlusCal is irrelevant to us, but the grammar parses `--algorithm` blocks
    // inside comments, and a malformed algorithm can derail the parse of the
    // whole module. So first parse with the markers neutralized (same byte
    // length, so all offsets stay valid; lowering reads text from the original
    // `src`). If that fails, retry on the original text, which differs only
    // when a comment relies on PlusCal-aware lexing (e.g. a `"*)"` string).
    let fields = neutralize_field_names(src);
    let neutral = neutralize_pluscal(&fields);
    let mut attempt = check_syntax(&neutral, file, &map);
    if let Some(token_text) = &token_text {
        if tokens.is_none() && neutral.as_ref() == token_text.as_ref() {
            if let Ok(tree) = &attempt {
                tokens = Some(tree_token_texts(tree, original));
            }
        }
    }
    if attempt.is_err() && neutral != fields {
        if let ok @ Ok(_) = check_syntax(&fields, file, &map) {
            attempt = ok;
        }
    }
    let tree = match attempt {
        Ok(t) => t,
        Err(e) => return (Err(e), tokens),
    };
    let root = tree.root_node();
    let mut c = root.walk();
    let modules: Vec<_> = root.named_children(&mut c).filter(|n| n.kind() == "module").collect();
    if modules.is_empty() {
        return (Err(vec![file_start_diag(file, "no `---- MODULE Name ----` found")]), tokens);
    }

    let mut cx = lower::Lower::new(src, file, &map);
    let ms: Vec<Module> = modules.into_iter().map(|m| cx.module(m)).collect();
    if cx.diags.is_empty() {
        (Ok(ms), tokens)
    } else {
        (Err(cx.diags), tokens)
    }
}

/// Parse `text` and return the tree if its modules (or the whole file,
/// when no module is recognized) have no ERROR / MISSING nodes.
fn check_syntax(text: &str, file: FileId, map: &SrcMap) -> Result<Tree, Vec<Diagnostic>> {
    let Some(tree) = parse_cst(text) else {
        return Err(vec![file_start_diag(file, "tree-sitter failed to parse the file")]);
    };
    let mut diags = Vec::new();
    {
        let root = tree.root_node();
        let mut c = root.walk();
        let last = root.named_children(&mut c).filter(|n| n.kind() == "module").last();
        let limit = last.map_or(usize::MAX, |m| m.end_byte());
        syntax::collect_syntax_errors(root, text, file, map, limit, &mut diags);
    }
    if diags.is_empty() {
        Ok(tree)
    } else {
        Err(diags)
    }
}

/// The neutralized text `token_texts` parses: field names respelled where the
/// grammar would lex keywords, then PlusCal markers made inert.
fn token_text_input(src: &str) -> std::borrow::Cow<'_, str> {
    match neutralize_field_names(src) {
        std::borrow::Cow::Borrowed(original) => neutralize_pluscal(original),
        std::borrow::Cow::Owned(fields) => std::borrow::Cow::Owned(neutralize_pluscal(&fields).into_owned()),
    }
}

/// Replace `--algorithm` / `--fair` by `--xlgorithm` / `--xair`. Outside
/// comments these spellings can only occur as `--` followed by an identifier,
/// which tokenizes identically either way.
fn neutralize_pluscal(src: &str) -> std::borrow::Cow<'_, str> {
    if !src.contains("--algorithm") && !src.contains("--fair") {
        return std::borrow::Cow::Borrowed(src);
    }
    let mut b = src.as_bytes().to_vec();
    let mut i = 0;
    while i + 2 < b.len() {
        if b[i] == b'-' && b[i + 1] == b'-' && (b[i + 2..].starts_with(b"algorithm") || b[i + 2..].starts_with(b"fair")) {
            b[i + 2] = b'x';
            i += 3;
        } else {
            i += 1;
        }
    }
    std::borrow::Cow::Owned(String::from_utf8(b).expect("ASCII-only substitution keeps UTF-8 valid"))
}

/// The grammar lexes `Nat`, `Int` and `Real` as keywords, but in TLA+ they
/// are ordinary names (defined in Naturals, Integers and Reals), so they can
/// also be record fields: `[Nat |-> 1]`, `[Nat : S]`, `r.Nat` (SANY accepts
/// them, with a lint warning). Respell them in those positions as an
/// identifier of the same length; lowering reads names from the original
/// text, so the spelling never reaches the AST.
fn neutralize_field_names(src: &str) -> std::borrow::Cow<'_, str> {
    const WORDS: [&str; 3] = ["Nat", "Int", "Real"];
    let b = src.as_bytes();
    let is_word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let skip_ws_back = |mut j: usize| {
        while j > 0 && b[j - 1].is_ascii_whitespace() {
            j -= 1;
        }
        j
    };
    let skip_ws = |mut j: usize| {
        while j < b.len() && b[j].is_ascii_whitespace() {
            j += 1;
        }
        j
    };
    let mut hits = Vec::new();
    for w in WORDS {
        for (i, _) in src.match_indices(w) {
            let end = i + w.len();
            if (i > 0 && is_word(b[i - 1])) || b.get(end).is_some_and(|&c| is_word(c)) {
                continue;
            }
            let j = skip_ws_back(i);
            let field = match j.checked_sub(1).map(|p| b[p]) {
                // `r.Nat` (not `1..Nat`)
                Some(b'.') => j < 2 || b[j - 2] != b'.',
                // `[Nat |-> e, ...]` / `[a : S, Nat : T]`
                Some(b'[' | b',') => {
                    let rest = &b[skip_ws(end)..];
                    rest.starts_with(b"|->") || (rest.starts_with(b":") && !matches!(rest.get(1), Some(b':' | b'=' | b'>')))
                }
                _ => false,
            };
            if field {
                hits.push(end - 1);
            }
        }
    }
    if hits.is_empty() {
        return std::borrow::Cow::Borrowed(src);
    }
    let mut out = b.to_vec();
    for h in hits {
        out[h] = b'_';
    }
    std::borrow::Cow::Owned(String::from_utf8(out).expect("ASCII-only substitution keeps UTF-8 valid"))
}

/// A diagnostic located at the start of the file.
fn file_start_diag(file: FileId, message: &str) -> Diagnostic {
    Diagnostic { span: Span { file, start: 0, end: 0, line: 1, col: 1 }, message: message.into() }
}

/// Maps byte offsets of the preprocessed text (see `preprocess`) back to the
/// original text, and records the operator symbols that were replaced by
/// identifiers.
#[derive(Default)]
pub(crate) struct SrcMap {
    /// For each expanded tab, sorted: (offset in the expanded text, number
    /// of spaces it became, offset of the tab in the original text).
    tabs: Vec<(usize, usize, usize)>,
    /// (offset in the preprocessed text, canonical operator name) of each
    /// operator symbol replaced by an identifier, sorted.
    ops: Vec<(usize, &'static str)>,
}

impl SrcMap {
    fn orig(&self, p: usize) -> usize {
        let i = self.tabs.partition_point(|t| t.0 < p);
        if i == 0 {
            return p;
        }
        let (e, w, o) = self.tabs[i - 1];
        if p < e + w {
            o + 1
        } else {
            p - (e + w) + o + 1
        }
    }

    /// The operator name of an identifier at `p` that stands for a replaced
    /// operator symbol.
    pub(crate) fn op_at(&self, p: usize) -> Option<&'static str> {
        self.ops.binary_search_by_key(&p, |o| o.0).ok().map(|i| self.ops[i].1)
    }
}

/// ASCII spellings of the operator symbols that can end a subexpression
/// path (`Def!++`). Not included: those clashing with selectors or other
/// uses of `!` (`<<`, `>>`, `@@`, `..`, `...`, `!!`, `(+)`-style forms).
pub(crate) const PATH_SYMBOLS: &[&str] = &[
    "=>",
    "-+->",
    "\\equiv",
    "<=>",
    "~>",
    "/\\",
    "\\land",
    "\\/",
    "\\lor",
    ":=",
    "::=",
    "=",
    "/=",
    "#",
    "<",
    ">",
    "<=",
    "=<",
    "\\leq",
    ">=",
    "\\geq",
    "\\approx",
    "|-",
    "|=",
    "-|",
    "=|",
    "\\asymp",
    "\\cong",
    "\\doteq",
    "\\gg",
    "\\ll",
    "\\in",
    "\\notin",
    "\\prec",
    "\\succ",
    "\\preceq",
    "\\succeq",
    "\\propto",
    "\\sim",
    "\\simeq",
    "\\sqsubset",
    "\\sqsupset",
    "\\sqsubseteq",
    "\\sqsupseteq",
    "\\subset",
    "\\supset",
    "\\subseteq",
    "\\supseteq",
    ":>",
    "<:",
    "\\",
    "\\cap",
    "\\intersect",
    "\\cup",
    "\\union",
    "+",
    "++",
    "\\oplus",
    "\\ominus",
    "%",
    "%%",
    "|",
    "||",
    "-",
    "--",
    "&",
    "&&",
    "\\odot",
    "\\oslash",
    "\\otimes",
    "*",
    "**",
    "/",
    "//",
    "\\bigcirc",
    "\\bullet",
    "\\div",
    "\\o",
    "\\circ",
    "\\star",
    "##",
    "$",
    "$$",
    "??",
    "\\sqcap",
    "\\sqcup",
    "\\uplus",
    "\\X",
    "\\times",
    "\\wr",
    "\\cdot",
    "^",
    "^^",
    "~",
    "\\lnot",
    "\\neg",
    "-.",
    "[]",
    "<>",
    "^+",
    "^*",
    "^#",
];

/// The operator symbol (one of `PATH_SYMBOLS`) that ends a subexpression
/// path at byte `i` of `b` (just after a `!`), if any: the longest match,
/// not followed by `(` or `!` (those forms are handled by the grammar).
fn path_symbol_at(b: &[u8], i: usize) -> Option<&'static str> {
    if b[i..].starts_with(b"<<") || b[i..].starts_with(b">>") {
        return None;
    }
    let sym = PATH_SYMBOLS
        .iter()
        .filter(|s| b[i..].starts_with(s.as_bytes()))
        .filter(|s| {
            // `\in` must not match a prefix of `\inter`.
            let word = s.len() > 1 && s.as_bytes()[1].is_ascii_alphabetic();
            !word || !b.get(i + s.len()).is_some_and(|c| c.is_ascii_alphanumeric())
        })
        .max_by_key(|s| s.len())?;
    let next = b[i + sym.len()..].iter().find(|c| !c.is_ascii_whitespace());
    if matches!(next, Some(b'(' | b'!')) {
        return None;
    }
    Some(sym)
}

/// The canonical operator name of an operator symbol, as the grammar
/// classifies it (by parsing it as an operator argument; with spaces, as
/// `(+)` would be `\oplus`).
pub(crate) fn canonical_symbol(sym: &str) -> Option<&'static str> {
    let text = format!("---- MODULE M ----\nX == F( {sym} )\n====\n");
    let tree = parse_cst(&text)?;
    let at = text.find(&format!("( {sym} )"))? + 2;
    let mut n = tree.root_node().descendant_for_byte_range(at, at + sym.len())?;
    loop {
        if let Some(name) = ops::any_name(n.kind()) {
            return Some(name);
        }
        n = n.parent()?;
    }
}

/// Rewrite `src` into what tree-sitter-tlaplus parses like SANY:
/// - every tab outside string literals becomes spaces up to the next
///   multiple-of-8 column (junction lists are aligned by column; SANY counts
///   a tab that way, tree-sitter as one column; columns count characters);
/// - an operator symbol ending a subexpression path (`Def!++`, which the
///   grammar rejects) becomes an identifier of the same length, recorded in
///   the map.
fn preprocess(src: &str, keep_tree: bool) -> (std::borrow::Cow<'_, str>, SrcMap, Option<Tree>) {
    let b = src.as_bytes();
    let path_syms: Vec<usize> = (2..b.len())
        .filter(|&i| {
            b[i - 1] == b'!'
                && !matches!(b[i - 2], b' ' | b'\t' | b'\n' | b'\r' | b',' | b'[' | b'(' | b'!')
                && path_symbol_at(b, i).is_some()
        })
        .collect();
    if !src.contains('\t') && path_syms.is_empty() {
        return (std::borrow::Cow::Borrowed(src), SrcMap::default(), None);
    }
    // String literals (and, for symbols, comments) stay as they are.
    let mut keep = Vec::new();
    let raw_tree = parse_cst(src);
    if let Some(tree) = &raw_tree {
        let mut stack = vec![tree.root_node()];
        while let Some(n) = stack.pop() {
            if matches!(n.kind(), "string" | "comment" | "block_comment") {
                keep.push((n.byte_range(), n.kind() == "string"));
                continue;
            }
            let mut c = n.walk();
            stack.extend(n.children(&mut c));
        }
    }
    let kept = |o: usize, strings_only: bool| keep.iter().any(|(r, is_str)| (*is_str || !strings_only) && r.contains(&o));
    let mut out = String::with_capacity(src.len() + 64);
    let mut map = SrcMap::default();
    let mut col = 0usize;
    let mut syms = path_syms.into_iter().peekable();
    let mut skip_to = 0;
    for (o, ch) in src.char_indices() {
        if o < skip_to {
            continue;
        }
        if syms.peek() == Some(&o) {
            syms.next();
            let sym = path_symbol_at(b, o).expect("checked above");
            if let (false, Some(name)) = (kept(o, false), canonical_symbol(sym)) {
                map.ops.push((out.len(), name));
                out.push('X');
                out.extend(std::iter::repeat_n('_', sym.len() - 1));
                col += sym.len();
                skip_to = o + sym.len();
                continue;
            }
        }
        match ch {
            '\t' if !kept(o, true) => {
                let w = 8 - col % 8;
                map.tabs.push((out.len(), w, o));
                out.extend(std::iter::repeat_n(' ', w));
                col += w;
            }
            '\n' => {
                out.push(ch);
                col = 0;
            }
            _ => {
                out.push(ch);
                col += 1;
            }
        }
    }
    (std::borrow::Cow::Owned(out), map, if keep_tree { raw_tree } else { None })
}

pub(crate) fn node_span(n: Node, file: FileId, map: &SrcMap) -> Span {
    let p = n.start_position();
    let start = map.orig(n.start_byte());
    let line_start = map.orig(n.start_byte() - p.column);
    Span { file, start: start as u32, end: map.orig(n.end_byte()) as u32, line: p.row as u32 + 1, col: (start - line_start) as u32 + 1 }
}

/// Token texts of a `.tla` file: `tokens`, then `strings` (see `token_texts`).
pub type TokenTexts = (Vec<String>, Vec<String>);

/// Token texts of a `.tla` file in source order, for reproducing TLC's string
/// intern order (tlc-semantics.md §1.3): `tokens` are all non-string,
/// non-comment tokens (identifiers, keywords, operators); `strings` are the
/// decoded contents of string literals. (`parse_modules_with_tokens` returns
/// them too, without parsing the file again.)
pub fn token_texts(src: &str) -> TokenTexts {
    let neutral = token_text_input(src);
    match parse_cst(&neutral) {
        Some(tree) => tree_token_texts(&tree, src),
        None => (Vec::new(), Vec::new()),
    }
}

#[cfg(test)]
thread_local! {
    static TOKEN_COLLECTIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The token texts of `tree`, a tree of `src` or of a text of the same length
/// that differs from it only in what `neutralize_field_names` and
/// `neutralize_pluscal` change (texts are read from `src`).
fn tree_token_texts(tree: &Tree, src: &str) -> TokenTexts {
    #[cfg(test)]
    TOKEN_COLLECTIONS.with(|n| n.set(n.get() + 1));
    let mut tokens = Vec::new();
    let mut strings = Vec::new();
    let mut stack = vec![tree.root_node()];
    while let Some(n) = stack.pop() {
        match n.kind() {
            "comment" | "block_comment" | "extramodular_text" => continue,
            "string" => {
                if let Some(t) = src.get(n.start_byte()..n.end_byte()) {
                    strings.push(lower::decode_string(t).0);
                }
                continue;
            }
            _ => {}
        }
        if n.child_count() == 0 {
            if let Some(t) = src.get(n.start_byte()..n.end_byte()) {
                if !t.is_empty() {
                    tokens.push(t.to_string());
                }
            }
            continue;
        }
        let mut c = n.walk();
        let kids: Vec<_> = n.children(&mut c).collect();
        stack.extend(kids.into_iter().rev());
    }
    (tokens, strings)
}

#[cfg(test)]
mod token_reuse_tests {
    use super::*;

    /// Each text takes one path of `parse_modules_with_tokens`: no
    /// preprocessing, a tab (the preprocessing tree), a field named `Nat` and
    /// a PlusCal marker in a comment (`token_texts` parses a different text
    /// than the parse), and an operator symbol ending a subexpression path.
    #[test]
    fn kept_token_texts_are_token_texts() {
        let texts = [
            "---- MODULE A ----\nVARIABLE x\nInit == x = \"a\"\n====\n",
            "---- MODULE B ----\nVARIABLE x\nInit ==\n\t/\\ x = \"b\"\n\t/\\ TRUE\n====\n",
            "---- MODULE C ----\nVARIABLE x\nInit == x = [Nat |-> 1]\n====\n",
            "---- MODULE D ----\n(* --algorithm a { skip } *)\nVARIABLE x\nInit == x = 1\n====\n",
            "---- MODULE E ----\nVARIABLE x\nOp(a) == a + 1\nInit == x = Op(1)\nT == Op!+\n====\n",
            "---- MODULE F ----\nVARIABLE x\nInit ==\n\t/\\ x = [Nat |-> \"\\t\"]\n====\n",
        ];
        for (i, src) in texts.iter().enumerate() {
            let (parsed, tokens) = parse_modules_with_tokens(src, FileId(0));
            assert!(parsed.is_ok(), "text {i}: {parsed:?}");
            if let Some(t) = tokens {
                assert_eq!(t, token_texts(src), "text {i}");
            }
        }
        // The common cases keep them.
        assert!(parse_modules_with_tokens(texts[0], FileId(0)).1.is_some());
        assert!(parse_modules_with_tokens(texts[1], FileId(0)).1.is_some());
    }

    #[test]
    fn ast_only_parsing_collects_no_tokens() {
        let complex = "---- MODULE A ----\nVARIABLE x\nInit ==\n\t/\\ x = [Nat |-> 1]\n====\n";
        let reusable = "---- MODULE B ----\nVARIABLE x\nInit == x = 1\n====\n";
        TOKEN_COLLECTIONS.with(|n| n.set(0));
        assert!(parse_modules(complex, FileId(0)).is_ok());
        assert!(parse_module(complex, FileId(0)).is_ok());
        assert_eq!(TOKEN_COLLECTIONS.with(|n| n.get()), 0, "AST-only parses collected token texts");
        let (parsed, tokens) = parse_modules_with_tokens(reusable, FileId(0));
        assert!(parsed.is_ok());
        assert!(tokens.is_some());
        assert_eq!(TOKEN_COLLECTIONS.with(|n| n.get()), 1);
    }

    /// The token/string sequence is written out independently of
    /// `token_texts`: nested and adjacent modules in order, UTF-8 string
    /// literals decoded into `strings`, and extramodular text skipped.
    #[test]
    fn token_texts_nested_adjacent_utf8_and_extramodular() {
        let src = "ignored header __OUTSIDE__ = \"ignored\"\n---- MODULE Outer ----\nVARIABLE x\nInit == x = \"héllo 🌍\"\n---- MODULE Inner ----\nInside == \"né\"\n====\n====\ntrailing __BETWEEN__ \"ignored too\"\n---- MODULE Next ----\nY == 2\n====\n";
        let expected = (
            [
                "----", "MODULE", "Outer", "----", "VARIABLE", "x", "Init", "==", "x", "=", "----", "MODULE", "Inner", "----", "Inside",
                "==", "====", "====", "----", "MODULE", "Next", "----", "Y", "==", "2", "====",
            ]
            .into_iter()
            .map(str::to_string)
            .collect::<Vec<_>>(),
            ["héllo 🌍", "né"].into_iter().map(str::to_string).collect::<Vec<_>>(),
        );
        assert_eq!(token_texts(src), expected);
        let (parsed, kept) = parse_modules_with_tokens(src, FileId(2));
        let names: Vec<_> = parsed.unwrap().iter().map(|m| m.name.name.to_string()).collect();
        assert_eq!(names, ["Outer", "Next"]);
        assert_eq!(kept.as_ref(), Some(&expected));
        let ast_only = parse_modules(src, FileId(2)).unwrap();
        assert_eq!(ast_only.iter().map(|m| m.name.name.to_string()).collect::<Vec<_>>(), names);
    }

    /// An expanded tab changes the parsed text and a neutralized field name
    /// changes the token text, so neither tree is the tree `token_texts`
    /// builds: the parse returns `None` and the lazy fallback computes the
    /// token texts from the original bytes.
    #[test]
    fn tab_and_neutralized_field_force_token_fallback() {
        let src = "---- MODULE Fallback ----\nVARIABLE x\nInit ==\n\t/\\ x = [Nat |-> 1]\n====\n";
        let (parsed, kept) = parse_modules_with_tokens(src, FileId(0));
        assert!(parsed.is_ok(), "{parsed:?}");
        assert!(kept.is_none(), "expanded tab plus neutralized field must fall back to token_texts");
        let expected = (
            ["----", "MODULE", "Fallback", "----", "VARIABLE", "x", "Init", "==", "/\\", "x", "=", "[", "Nat", "|->", "1", "]", "===="]
                .into_iter()
                .map(str::to_string)
                .collect::<Vec<_>>(),
            Vec::<String>::new(),
        );
        assert_eq!(token_texts(src), expected);
    }

    #[test]
    fn malformed_utf8_module_diagnostics_match_both_entry_points() {
        let src = "---- MODULE Broken ----\nX == \"日本語🌍\"\nBad == 1 + \"日本語🌍\" 2\n====\n";
        let ast_only = parse_modules(src, FileId(7)).unwrap_err();
        let (with_tokens, _) = parse_modules_with_tokens(src, FileId(7));
        let with_tokens = with_tokens.unwrap_err();
        assert!(!ast_only.is_empty());
        assert_eq!(format!("{ast_only:?}"), format!("{with_tokens:?}"));
    }
}
