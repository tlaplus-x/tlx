#!/usr/bin/env python3
"""Reconcile Rust unsafe-containing files with the register in docs/unsafe-audit.md.

Scan every crates/**/*.rs, including untracked additions, tests, build scripts and
inactive cfg branches. This is lexical file coverage, not a Rust safety proof:
macro bodies count, but comments, literals and raw identifiers do not. Generated C,
dependencies and generated OUT_DIR artifacts are outside this source-file boundary.
"""
import argparse
from pathlib import Path
import re

from rust_lex import IDENT, tokens

BEGIN = '<!-- unsafe-inventory:start -->'
END = '<!-- unsafe-inventory:end -->'
AUDIT = 'docs/unsafe-audit.md'
ROW = re.compile(r'^\| `(?P<path>crates/[A-Za-z0-9_./-]+\.rs)` \| '
                 r'(?P<status>reviewed|excluded) \| (?P<reason>[^|]+) \|$')


def unsafe_lines(source):
    """Return 1-based lines with `unsafe` identifier tokens.

    The shared `rust_lex` iterator decides the token boundaries (nested block
    comments, escaped literals, raw/byte/C strings, raw identifiers and
    combining marks), so this scan only selects the keyword.
    """
    found, line = [], 1
    for token in tokens(source):
        if token.kind == IDENT and source[token.start:token.end] == 'unsafe':
            if not found or found[-1] != line:
                found.append(line)
        line += source.count('\n', token.start, token.end)
    return found


def check(root):
    """Return diagnostics and explicit file counts, without printing or changing cwd."""
    root = Path(root)
    files = sorted((root / 'crates').rglob('*.rs'))
    actual = {}
    for path in files:
        lines = unsafe_lines(path.read_text(encoding='utf-8'))
        if lines:
            actual[path.relative_to(root).as_posix()] = lines
    counts = dict(scanned=len(files), unsafe=len(actual), reviewed=0, excluded=0)
    audit = root / AUDIT
    problems, registered = [], {}
    if not files:
        problems.append('unsafe inventory: no Rust source files under crates/ (check the repository root)')
    if not audit.is_file():
        # Minimal doccheck fixtures without any unsafe source need no register.
        return problems + ([f'{AUDIT}: missing register'] if actual else []), counts
    text = audit.read_text(encoding='utf-8')
    if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(BEGIN) >= text.index(END):
        return [f'{AUDIT}: require exactly one ordered inventory marker pair'], counts
    body = text.split(BEGIN, 1)[1].split(END, 1)[0]
    for line in body.splitlines():
        if not line.strip() or line in ('| File | Disposition | Review / exclusion reason |', '|---|---|---|'):
            continue
        match = ROW.fullmatch(line)
        if not match or not match['reason'].strip():
            problems.append(f'{AUDIT}: invalid inventory row (explicit path, disposition and reason required): {line}')
            continue
        path, status = match['path'], match['status']
        if '..' in Path(path).parts or Path(path).as_posix() != path:
            problems.append(f'{AUDIT}: noncanonical inventory path: {path}')
        elif path in registered:
            problems.append(f'{AUDIT}: duplicate inventory file: {path}')
        else:
            registered[path] = status
            counts[status] += 1
    for path in sorted(actual.keys() - registered.keys()):
        problems.append(f'{path}:{actual[path][0]}: unregistered unsafe; review and add an explicit inventory row')
    for path in sorted(registered.keys() - actual.keys()):
        problems.append(f'{AUDIT}: stale inventory file (missing or no unsafe tokens): {path}')
    return problems, counts


def summary(counts):
    return 'unsafe inventory: ' + ' '.join(f'{key}={value}' for key, value in counts.items())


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
