#!/usr/bin/env python3
"""Reconcile Lean certificate modules and reduction rule labels with owning docs.

The check is lexical and deliberately fail-closed within its declared scope:

* Every `crates/tlx-sema/src/optimize/*Certificate.lean` module must be named in
  `docs/optimization.md` (ignoring lines carrying `doccheck: ignore`).
* Every user-visible reduction rule literal supplied to
  `AppliedReductionStage::new(...)`, `AppliedReductionStage::with_preserved(...)`,
  or `install_automatic_projection(...)`, paired in a `candidates` table under
  `crates/tlx-eval/src/model/optimization.rs` / `optimization/*.rs`, or returned
  literally by `SequentialProjectionResult::rule_name` in
  `crates/tlx-sema/src/optimize/phase/compose/mod.rs` must appear in
  `docs/configuration.md` and in at least one of `docs/optimization.md` or
  `docs/reductions.md`. The composition producer is read structurally inside its
  production `impl`/method body, not by scanning arbitrary hyphenated strings.
  Rust comments are blanked through `knobs_check.blank_rust_comments`, and
  `#[cfg(test)]` items are ignored.

Partial synthetic checkouts skip a section when its source or owning documents
are absent. The check establishes documentation coverage only, never that the
prose matches the implementation.
"""
import argparse
from pathlib import Path
import re

from knobs_check import blank_rust_comments
from rust_lex import IDENT, OTHER, STRING, attributed_items, matching_token, tokens, top_level_indices

ROOT = Path(__file__).resolve().parents[1]
IGNORE_MARK = 'doccheck: ' + 'ignore'
OPTIMIZE_DIR = 'crates/tlx-sema/src/optimize'
COMPOSE_SOURCE = OPTIMIZE_DIR + '/phase/compose/mod.rs'
MODEL_DIR = 'crates/tlx-eval/src/model'
CONFIG_DOC = 'docs/configuration.md'
OPTIMIZATION_DOC = 'docs/optimization.md'
REDUCTIONS_DOC = 'docs/reductions.md'

RULE_LITERAL = re.compile(r'"([a-z][a-z0-9]*(?:-[a-z0-9]+)+)"')
STAGE_CONSTRUCTORS = frozenset({'new', 'with_preserved'})
PRODUCER_IMPL = 'SequentialProjectionResult'
PRODUCER_METHOD = 'rule_name'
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


def _significant_tokens(source):
    """Non-whitespace lexical tokens as ``(kind, text)`` pairs."""
    return [(token.kind, source[token.start:token.end])
            for token in tokens(source)
            if not (token.kind == OTHER and source[token.start:token.end].isspace())]


def _literal_label(token):
    """Rule label from a normal string literal token, or None."""
    kind, text = token
    if kind != STRING:
        return None
    match = RULE_LITERAL.fullmatch(text)
    return match.group(1) if match else None


def _call_rules(significant):
    """Labels passed to stage constructors and automatic-projection installers."""
    rules = set()
    for index, (kind, text) in enumerate(significant):
        if kind != IDENT:
            continue
        if text == 'AppliedReductionStage':
            rest = significant[index + 1:index + 6]
            if (len(rest) == 5
                    and rest[0] == (OTHER, ':') and rest[1] == (OTHER, ':')
                    and rest[2][0] == IDENT and rest[2][1] in STAGE_CONSTRUCTORS
                    and rest[3] == (OTHER, '(')):
                rule = _literal_label(rest[4])
                if rule is not None:
                    rules.add(rule)
        elif text == 'install_automatic_projection':
            rest = significant[index + 1:index + 3]
            if len(rest) == 2 and rest[0] == (OTHER, '('):
                rule = _literal_label(rest[1])
                if rule is not None:
                    rules.add(rule)
    return rules


def _candidate_rules(significant):
    """Rule labels paired in a `let candidates = ...` table statement."""
    rules = set()
    count = len(significant)
    for index in range(count - 2):
        if (significant[index][0] == IDENT and significant[index][1] == 'let'
                and significant[index + 1][0] == IDENT and significant[index + 1][1] == 'candidates'
                and significant[index + 2] == (OTHER, '=')):
            end = None
            for cursor in top_level_indices(significant, index + 3, count):
                if significant[cursor] == (OTHER, ';'):
                    end = cursor
                    break
            if end is None:
                continue
            for cursor in range(index + 3, end - 2):
                if (significant[cursor] == (OTHER, '(')
                        and significant[cursor + 2] == (OTHER, ',')):
                    rule = _literal_label(significant[cursor + 1])
                    if rule is not None:
                        rules.add(rule)
    return rules


def extract_rules(source):
    """Reduction rule literals in one model source after comment/test blanking."""
    cleaned = _blank_cfg_test(blank_rust_comments(source))
    significant = _significant_tokens(cleaned)
    return _call_rules(significant) | _candidate_rules(significant)


def _find_branch_brace(significant, start, end):
    """First top-level `{` after an `if`/`match` keyword, or None."""
    for index in top_level_indices(significant, start, end):
        token = significant[index]
        if token == (OTHER, '{'):
            return index
        if token == (OTHER, ';'):
            return None
    return None


def _impl_method_bodies(significant):
    """Token ranges `(start, end)` inside `impl Production { fn method { ... } }`."""
    bodies = []
    count = len(significant)
    index = 0
    while index < count:
        if significant[index] != (IDENT, 'impl'):
            index += 1
            continue
        cursor = index + 1
        if cursor < count and significant[cursor] == (OTHER, '<'):
            depth = 0
            while cursor < count:
                kind, text = significant[cursor]
                if kind == OTHER and text == '<':
                    depth += 1
                elif kind == OTHER and text == '>':
                    depth -= 1
                    if depth == 0:
                        cursor += 1
                        break
                cursor += 1
        if cursor >= count or significant[cursor] != (IDENT, PRODUCER_IMPL):
            index += 1
            continue
        body_start = _find_branch_brace(significant, cursor, count)
        if body_start is None:
            index += 1
            continue
        impl_end = matching_token(significant, body_start, '{', '}')
        if impl_end is None:
            index += 1
            continue
        for token_index in top_level_indices(significant, body_start + 1, impl_end):
            if (significant[token_index] == (IDENT, 'fn')
                    and token_index + 1 < impl_end
                    and significant[token_index + 1] == (IDENT, PRODUCER_METHOD)):
                method_body = _find_branch_brace(significant, token_index + 2, impl_end)
                if method_body is not None:
                    method_end = matching_token(significant, method_body, '{', '}')
                    if method_end is not None:
                        bodies.append((method_body + 1, method_end))
                break
        index = impl_end + 1
    return bodies


def _return_literals_in_if(significant, start, end, rules):
    """Collect literal returns from all branches of an `if` expression."""
    body = _find_branch_brace(significant, start + 1, end)
    if body is None:
        return
    body_end = matching_token(significant, body, '{', '}')
    if body_end is None:
        return
    _return_literals_in_block(significant, body + 1, body_end, rules)
    cursor = body_end + 1
    if cursor < end and significant[cursor] == (IDENT, 'else'):
        cursor += 1
        if cursor >= end:
            return
        if significant[cursor] == (OTHER, '{'):
            else_end = matching_token(significant, cursor, '{', '}')
            if else_end is not None:
                _return_literals_in_block(significant, cursor + 1, else_end, rules)
        elif significant[cursor] == (IDENT, 'if'):
            _return_literals_in_if(significant, cursor, end, rules)


def _return_literals_in_match(significant, start, end, rules):
    """Collect literal returns from every arm of a `match` expression."""
    body = _find_branch_brace(significant, start + 1, end)
    if body is None:
        return
    arms_end = matching_token(significant, body, '{', '}')
    if arms_end is None:
        return
    cursor = body + 1
    while cursor < arms_end:
        arrow = None
        for scan in top_level_indices(significant, cursor, arms_end):
            if (significant[scan] == (OTHER, '=')
                    and scan + 1 < arms_end
                    and significant[scan + 1] == (OTHER, '>')):
                arrow = scan
                break
        if arrow is None:
            break
        expr_start = arrow + 2
        if expr_start >= arms_end:
            break
        if significant[expr_start] == (OTHER, '{'):
            close = matching_token(significant, expr_start, '{', '}')
            if close is None or close >= arms_end:
                break
            _return_literals_in_block(significant, expr_start + 1, close, rules)
            cursor = close + 1
            if cursor < arms_end and significant[cursor] == (OTHER, ','):
                cursor += 1
            continue
        expr_end = arms_end
        for index in top_level_indices(significant, expr_start, arms_end):
            token = significant[index]
            if token == (OTHER, ','):
                expr_end = index
                break
            if token[0] == OTHER and token[1] in ')]}':
                expr_end = index
                break
        _return_literals_in_expr(significant, expr_start, expr_end, rules)
        cursor = expr_end + 1 if expr_end < arms_end and significant[expr_end] == (OTHER, ',') else expr_end


def _return_literals_in_expr(significant, start, end, rules):
    """Collect literal values of a return-position expression."""
    if start >= end:
        return
    if end - start == 1:
        rule = _literal_label(significant[start])
        if rule is not None:
            rules.add(rule)
        return
    kind, text = significant[start]
    if kind == OTHER and text == '(':
        close = matching_token(significant, start, '(', ')')
        if close == end - 1:
            _return_literals_in_expr(significant, start + 1, close, rules)
            return
    if kind == OTHER and text == '{':
        close = matching_token(significant, start, '{', '}')
        if close is not None and close < end:
            _return_literals_in_block(significant, start + 1, close, rules)
            return
    if kind == IDENT and text == 'if':
        _return_literals_in_if(significant, start, end, rules)
    elif kind == IDENT and text == 'match':
        _return_literals_in_match(significant, start, end, rules)


def _if_end(significant, start, end):
    """Index of the closing brace ending an `if` expression and its `else` chain."""
    body = _find_branch_brace(significant, start + 1, end)
    if body is None:
        return None
    then_end = matching_token(significant, body, '{', '}')
    if then_end is None:
        return None
    cursor = then_end + 1
    if cursor < end and significant[cursor] == (IDENT, 'else'):
        cursor += 1
        if cursor < end:
            if significant[cursor] == (IDENT, 'if'):
                return _if_end(significant, cursor, end)
            if significant[cursor] == (OTHER, '{'):
                else_end = matching_token(significant, cursor, '{', '}')
                if else_end is not None:
                    return else_end
    return then_end


def _block_like_end(significant, start, end):
    """Closing brace index of a block-like expression starting at `start`, or None."""
    kind, text = significant[start]
    if kind == IDENT and text == 'if':
        return _if_end(significant, start, end)
    if kind == IDENT and text in ('match', 'loop', 'while', 'for'):
        body = _find_branch_brace(significant, start + 1, end)
        return matching_token(significant, body, '{', '}') if body is not None else None
    if kind == IDENT and text == 'unsafe' and start + 1 < end and significant[start + 1] == (OTHER, '{'):
        return matching_token(significant, start + 1, '{', '}')
    if kind == OTHER and text == '{':
        return matching_token(significant, start, '{', '}')
    return None


def _block_tail_start(significant, start, end):
    """Start of the implicit tail expression after top-level block statements."""
    cursor = start
    while cursor < end:
        item_start = cursor
        item_end = _block_like_end(significant, cursor, end)
        if item_end is not None:
            cursor = item_end + 1
            had_semicolon = False
            if cursor < end and significant[cursor] == (OTHER, ';'):
                cursor += 1
                had_semicolon = True
            if cursor >= end:
                return end if had_semicolon else item_start
            continue
        next_cursor = None
        for index in top_level_indices(significant, cursor, end):
            token = significant[index]
            if token == (OTHER, ';'):
                next_cursor = index + 1
                break
            if token[0] == OTHER and token[1] in ')]}':
                break
        if next_cursor is None:
            return item_start
        cursor = next_cursor
    return end


def _return_literals_in_block(significant, start, end, rules):
    """Collect literals from a block's final tail expression."""
    tail_start = _block_tail_start(significant, start, end)
    _return_literals_in_expr(significant, tail_start, end, rules)


def _collect_return_statements(significant, start, end, rules):
    """Collect literal values of explicit `return` expressions in a method body."""
    for index in range(start, end):
        if significant[index] != (IDENT, 'return'):
            continue
        cursor = index + 1
        if cursor >= end:
            continue
        expr_end = end
        for token_index in top_level_indices(significant, cursor, end):
            token = significant[token_index]
            if token == (OTHER, ';'):
                expr_end = token_index
                break
            if token[0] == OTHER and token[1] in ')]}':
                expr_end = token_index
                break
        _return_literals_in_expr(significant, cursor, expr_end, rules)


def extract_composed_rules(source):
    """Literal return values of `SequentialProjectionResult::rule_name`."""
    cleaned = _blank_cfg_test(blank_rust_comments(source))
    significant = _significant_tokens(cleaned)
    rules = set()
    for start, end in _impl_method_bodies(significant):
        _collect_return_statements(significant, start, end, rules)
        _return_literals_in_block(significant, start, end, rules)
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

    config_doc = root / CONFIG_DOC
    reductions_doc = root / REDUCTIONS_DOC
    model_dir = root / MODEL_DIR
    compose_source = root / COMPOSE_SOURCE
    if (model_dir.is_dir() or compose_source.is_file()) and config_doc.is_file() and optimization_doc.is_file() and reductions_doc.is_file():
        rules = set()
        for path in _source_files(root):
            rules.update(extract_rules(path.read_text(encoding='utf-8', errors='replace')))
        if compose_source.is_file():
            rules.update(extract_composed_rules(compose_source.read_text(encoding='utf-8', errors='replace')))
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
