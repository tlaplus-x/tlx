#!/usr/bin/env python3
"""Reconcile Lean certificate modules and reduction rule labels with owning docs.

The check is lexical and deliberately fail-closed within its declared scope:

* Every `crates/tlx-sema/src/optimize/*Certificate.lean` module must be named in
  `docs/optimization.md` (ignoring lines carrying `doccheck: ignore`).
* Every user-visible reduction rule literal passed to
  `AppliedReductionStage::new(...)` or paired in a `candidates` table under
  `crates/tlx-eval/src/model/optimization.rs` / `optimization/*.rs` must appear
  in `docs/configuration.md` and in at least one of `docs/optimization.md` or
  `docs/reductions.md`. Rust comments are blanked through
  `knobs_check.blank_rust_comments`, and `#[cfg(test)]` items are ignored.

Partial synthetic checkouts skip a section when its source or owning documents
are absent. The check establishes documentation coverage only, never that the
prose matches the implementation.
"""
import argparse
from pathlib import Path
import re

from knobs_check import blank_rust_comments
from rust_lex import OTHER, attributed_items, tokens

ROOT = Path(__file__).resolve().parents[1]
IGNORE_MARK = 'doccheck: ' + 'ignore'
OPTIMIZE_DIR = 'crates/tlx-sema/src/optimize'
MODEL_DIR = 'crates/tlx-eval/src/model'
CONFIG_DOC = 'docs/configuration.md'
OPTIMIZATION_DOC = 'docs/optimization.md'
REDUCTIONS_DOC = 'docs/reductions.md'

RULE_LITERAL = r'"([a-z][a-z0-9]*(?:-[a-z0-9]+)+)"'
STAGE_NEW = re.compile(
    r'(?:AppliedReductionStage\s*::\s*new|install_automatic_projection)\s*\(\s*' + RULE_LITERAL
)
CANDIDATES_START = re.compile(r'\blet\s+candidates\s*=')
CANDIDATES_ENTRY = re.compile(r'\(\s*' + RULE_LITERAL + r'\s*,')
CFG_TEST_ATTR = re.compile(r'#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]')


def _blank_cfg_test(source):
    """Blank exact `#[cfg(test)]` items while retaining line structure."""
    chars = list(source)
    for item in attributed_items(source):
        if not any(CFG_TEST_ATTR.fullmatch(source[start:end])
                   for start, end in item.attributes):
            continue
        start = item.attributes[0][0]
        for index in range(start, item.item_end):
            if chars[index] != '\n':
                chars[index] = ' '
    return ''.join(chars)


def _statement_end(source, start):
    """Offset of the semicolon ending the statement at `start`, or None."""
    depth = 0
    for token in tokens(source[start:]):
        if token.kind != OTHER:
            continue
        char = source[start + token.start]
        if char in '([{':
            depth += 1
        elif char in ')]}':
            depth = max(depth - 1, 0)
        elif char == ';' and depth == 0:
            return start + token.end
    return None


def extract_rules(source):
    """Reduction rule literals in one Rust source after comment/test blanking."""
    cleaned = _blank_cfg_test(blank_rust_comments(source))
    rules = set(STAGE_NEW.findall(cleaned))
    for match in CANDIDATES_START.finditer(cleaned):
        end = _statement_end(cleaned, match.end())
        if end is None:
            continue
        rules.update(CANDIDATES_ENTRY.findall(cleaned[match.end():end]))
    return rules


def _doc_texts(path):
    """Non-ignored lines of a documentation file, joined for token checks."""
    return '\n'.join(line for line in path.read_text(encoding='utf-8', errors='replace').splitlines()
                     if IGNORE_MARK not in line)


def _mentions(text, identifier):
    pattern = r'(?<![A-Za-z0-9_-])' + re.escape(identifier) + r'(?![A-Za-z0-9_-])'
    return re.search(pattern, text) is not None


def _source_files(root):
    model = root / MODEL_DIR
    files = []
    main = model / 'optimization.rs'
    if main.is_file():
        files.append(main)
    nested = model / 'optimization'
    if nested.is_dir():
        files.extend(sorted(path for path in nested.rglob('*.rs') if path.is_file()))
    return files


def check(root):
    """Return diagnostics and scanned inventory counts without printing."""
    root = Path(root)
    problems = []
    counts = {'certificates': 0, 'rules': 0}

    optimize_dir = root / OPTIMIZE_DIR
    optimization_doc = root / OPTIMIZATION_DOC
    if optimize_dir.is_dir() and optimization_doc.is_file():
        optimization_text = _doc_texts(optimization_doc)
        for path in sorted(optimize_dir.glob('*Certificate.lean')):
            counts['certificates'] += 1
            if not _mentions(optimization_text, path.stem):
                problems.append(f'{OPTIMIZATION_DOC}: missing coverage entry for '
                                f'{OPTIMIZE_DIR}/{path.name}')

    model_dir = root / MODEL_DIR
    config_doc = root / CONFIG_DOC
    reductions_doc = root / REDUCTIONS_DOC
    if model_dir.is_dir() and config_doc.is_file() and optimization_doc.is_file() and reductions_doc.is_file():
        rules = set()
        for path in _source_files(root):
            rules.update(extract_rules(path.read_text(encoding='utf-8', errors='replace')))
        config_text = _doc_texts(config_doc)
        optimization_text = _doc_texts(optimization_doc)
        reductions_text = _doc_texts(reductions_doc)
        for rule in sorted(rules):
            counts['rules'] += 1
            if not _mentions(config_text, rule):
                problems.append(f'{CONFIG_DOC}: missing reduction rule {rule}')
            if not (_mentions(optimization_text, rule) or _mentions(reductions_text, rule)):
                problems.append(f'{OPTIMIZATION_DOC}: missing reduction rule {rule} '
                                f'(not in {OPTIMIZATION_DOC} or {REDUCTIONS_DOC})')
    return problems, counts


def summary(counts):
    return 'reduction inventory: ' + ' '.join(f'{key}={value}' for key, value in counts.items())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', nargs='?', default='.')
    args = parser.parse_args()
    problems, counts = check(args.root)
    print(summary(counts))
    for problem in problems:
        print(problem)
    return bool(problems)


if __name__ == '__main__':
    raise SystemExit(main())
