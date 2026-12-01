"""Attributable temporary directories; completion never guesses another worker's owner.

The marker ``.tlx-temp-owner.json`` (``{"root": <checkout>, "pid": <pid>}``) is written
by :func:`mkdtemp` / :class:`TemporaryDirectory` here and by ``tlx_testkit::TempDir``
(``crates/tlx-testkit/src/lib.rs``). ``problems`` reports a leftover directory only when
the marker names the checked checkout, so a worker never claims another worker's dirs.

``check_rust_test_tempdirs`` is the CODE-22 source check: Rust test targets and
``#[cfg(test)]`` regions must not call ``env::temp_dir``. The reviewed exceptions are
the exact paths in :data:`RUST_TEMP_DIR_ALLOWLIST`; a call outside it and a stale
allowlist entry are both errors.
"""
import argparse
import json
from pathlib import Path
import os
import re
import shlex
import tempfile

from rust_lex import NON_CODE, tokens

ROOT = Path(__file__).resolve().parents[1]
MARKER = '.tlx-temp-owner.json'


def owner_metadata(owner_root):
    """The marker body naming the resolved ``owner_root`` as the owner."""
    return {'root': str(Path(owner_root).resolve()), 'pid': os.getpid()}


def mark(directory, owner_root):
    (Path(directory) / MARKER).write_text(json.dumps(owner_metadata(owner_root)))
    return directory


def owner(directory):
    """The metadata ``directory`` records, or None when it carries no usable
    marker (absent, unreadable or malformed)."""
    try:
        metadata = json.loads((Path(directory) / MARKER).read_text())
    except (OSError, ValueError):
        return None
    return metadata if isinstance(metadata, dict) else None


def mkdtemp(*args, owner_root=ROOT, **kwargs):
    directory = tempfile.mkdtemp(*args, **kwargs)
    try:
        return mark(directory, owner_root)
    except BaseException:
        import shutil
        shutil.rmtree(directory)
        raise


class TemporaryDirectory(tempfile.TemporaryDirectory):
    def __init__(self, *args, owner_root=ROOT, **kwargs):
        super().__init__(*args, **kwargs)
        try:
            mark(self.name, owner_root)
        except BaseException:
            self.cleanup()
            raise


def candidates(root, tmp_root=None):
    """Every temporary directory this checkout could be blamed for, right now.

    The same scan ``problems`` reports from, in the same order; ``snapshot`` is
    this as a set, and it exists so a caller can hold one and ask later which of
    these it can be blamed for.
    """
    root = Path(root).resolve()
    found = []
    target = root / 'target'
    # Legacy directories inside this worktree are attributable without a marker.
    if target.is_dir():
        for directory in target.glob('tlx-*'):
            if (directory.is_dir() and not directory.is_symlink()
                    and (directory.name.startswith(('tlx-mutants', 'tlx-gate-specs'))
                         or (directory / MARKER).is_file())):
                found.append(directory)
    temporary = Path(tmp_root or tempfile.gettempdir())
    candidates_ = temporary.iterdir() if temporary.is_dir() else ()
    for directory in candidates_:
        if not directory.name.startswith(('tlx-', 'tlc-')) or not directory.is_dir() or directory.is_symlink():
            continue
        metadata = owner(directory)  # Unmarked or malformed markers have no proven owner.
        if metadata is not None and metadata.get('root') == str(root):
            found.append(directory)
    return found


def snapshot(root, tmp_root=None):
    """The directories ``problems`` would consider, as of now.

    Take it before the work that starts tools of its own and pass it back as
    ``problems(..., seen=...)``: what appeared afterwards belongs to a run that
    is still going, not to whatever the caller is checking (H-03 item 5).
    """
    return set(candidates(root, tmp_root))


def problems(root, tmp_root=None, *, seen=None):
    """Leftover directories of ``root``, each with its cleanup command.

    ``seen`` is an earlier ``snapshot``: with it, only a directory that already
    existed when the snapshot was taken is reported. A directory created after
    that point belongs to a tool that is still running - a spectest's private
    binary under ``target/``, a gate's private spec copy - and reporting it made
    two runs of the same completion check disagree: the first blamed the worker
    for the tool in front of it, the second (after the tool had cleaned up)
    passed (H-03 item 5). Without ``seen`` every owned directory is reported,
    which is the module's own contract and what its tests drive.

    A directory whose owner marker names a pid is reported with that pid, so the
    reader can tell which process wrote it; ownership is never inferred from a
    missing or malformed marker (``root`` is the only claim a directory makes).
    """
    root = Path(root).resolve()
    report = []
    for directory in candidates(root, tmp_root):
        if seen is not None and directory not in seen:
            continue
        metadata = owner(directory)
        pid = metadata.get('pid') if metadata else None
        where = f' (owner pid {pid})' if isinstance(pid, int) else ''
        report.append(f'leftover temporary directory {directory}{where}; '
                      f'clean with: rm -rf -- {shlex.quote(str(directory))}')
    return sorted(report)


#: Rust files that may still call ``env::temp_dir``: matched by exact
#: repo-relative path. Reconcile both directions (``scripts/unsafe_inventory.py``
#: does the same for ``unsafe``): an unlisted call is an error and so is a listed
#: file that no longer contains one (CODE-22).
RUST_TEMP_DIR_ALLOWLIST = frozenset({
    'crates/tlx-testkit/src/lib.rs',
    'crates/tlx-runtime/src/io/tests.rs',
    'crates/tlx-native/src/build.rs',
    'crates/tlx-native/tests/bench_native.rs',
    'crates/tlx-native/tests/cache_prune.rs',
    'crates/tlx-native/tests/concurrent_build.rs',
    'crates/tlx-native/tests/failed_build.rs',
    'crates/tlx-native/tests/mixed.rs',
    'crates/tlx-native/tests/native.rs',
    'crates/tlx-native/tests/sanitizer_selftest.rs',
})

_TEMP_DIR = re.compile(r'\benv\s*::\s*temp_dir\b')
_CFG_ATTR = re.compile(r'#[ \t]*\[[ \t]*cfg[ \t]*\(')


def strip_rust(source):
    """``source`` with comments and string/char literals blanked.

    The shared `rust_lex` iterator owns the Rust token boundaries. Newlines are
    kept, so offsets and line numbers do not move and a `#[path = "..."]`
    lookup can read the raw source at the same span.
    """
    out = list(source)
    for token in tokens(source):
        if token.kind in NON_CODE:
            for k in range(token.start, token.end):
                if out[k] != '\n':
                    out[k] = ' '
    return ''.join(out)


def _matching(text, start, opening, closing):
    depth = 0
    for index in range(start, len(text)):
        if text[index] == opening:
            depth += 1
        elif text[index] == closing:
            depth -= 1
            if depth == 0:
                return index
    return -1


def _cfg_test_regions(code):
    """1-based ``(first, last)`` lines of items under a ``cfg`` attribute naming test."""
    regions = []
    for attr in _CFG_ATTR.finditer(code):
        bracket = code.find('[', attr.start())
        close = _matching(code, bracket, '[', ']')
        if close < 0 or not re.search(r'\btest\b', code[attr.start():close + 1]):
            continue
        first = code.count('\n', 0, attr.start()) + 1
        item = close + 1
        while True:
            while item < len(code) and code[item].isspace():
                item += 1
            if code.startswith('#[', item):
                inner = _matching(code, item + 1, '[', ']')
                if inner < 0:
                    break
                item = inner + 1
            else:
                break
        brace = code.find('{', item)
        semi = code.find(';', item)
        if brace < 0 or (0 <= semi < brace):
            if semi < 0:
                continue
            end = semi
        else:
            end = _matching(code, brace, '{', '}')
            if end < 0:
                continue
        regions.append((first, code.count('\n', 0, end) + 1))
    return regions


def _rust_files(root):
    """The Rust files the CODE-22 scan covers: test targets and crate sources."""
    crates = Path(root) / 'crates'
    if not crates.is_dir():
        return []
    files = set(crates.glob('**/tests/**/*.rs'))
    files.update(crates.glob('**/src/**/*.rs'))
    return sorted(path for path in files if path.is_file())


#: An out-of-line `mod name;` declaration (an inline `mod name { ... }` has no
#: semicolon and is scanned in place by `_cfg_test_regions`).
_OUT_OF_LINE_MOD = re.compile(r'(?:pub(?:\s*\([^)]*\))?\s+)?mod\s+(\w+)\s*;')
_ATTR_TAIL = re.compile(r'#\s*\[[^\]]*\]\s*$')
_CFG_TEST_ATTR = re.compile(r'#\s*\[\s*cfg\s*\([^)]*\btest\b')
_PATH_ATTR = re.compile(r'#\s*\[\s*path\s*=\s*"([^"]+)"\s*\]')


def _attribute_spans_before(code, pos):
    """Character spans of the contiguous `#[...]` attributes before `pos`, outermost last."""
    spans = []
    while True:
        before = code[:pos].rstrip()
        match = _ATTR_TAIL.search(before)
        if not match:
            return spans
        spans.append((match.start(), len(before)))
        pos = match.start()


def _test_module_files(root, files):
    """Absolute paths of out-of-line `#[cfg(test)] mod name;` test modules.

    A test module written in `src/tests.rs` (or `src/name/tests.rs`) is a whole
    test file, exactly like `src/lib.rs`'s inline `mod tests { ... }` body.
    Rust 2018 resolves a declaration in `src/lib.rs`, `src/main.rs` or
    `src/mod.rs` beside that file, and a declaration in `src/bar.rs` under
    `src/bar/`. An explicit `#[path = "..."]` attribute overrides that and is
    relative to the declaring file's directory. The attribute block is
    inspected as a whole, so `#[cfg(test)] #[path = "..."] mod tests;` is
    resolved to the file Rust actually loads.
    """
    found = set()
    for path in files:
        rel = path.relative_to(root).as_posix()
        if '/tests/' in f'/{rel}':
            continue  # integration targets are whole files already
        text = path.read_text(encoding='utf-8', errors='replace')
        code = strip_rust(text)
        if '#[cfg' not in code:
            continue
        for match in _OUT_OF_LINE_MOD.finditer(code):
            attrs = _attribute_spans_before(code, match.start())
            if not any(_CFG_TEST_ATTR.search(code[start:end]) for start, end in attrs):
                continue
            # `strip_rust` blanks the `#[path = "..."]` literal, so read the
            # value from the raw source at the same (length-preserving) span.
            explicit = next((m.group(1) for start, end in attrs for m in [_PATH_ATTR.search(text[start:end])] if m), None)
            if explicit is not None:
                candidate = path.parent / explicit
                if candidate.is_file():
                    found.add(candidate.resolve())
                continue
            name = match.group(1)
            if path.name in ('lib.rs', 'main.rs', 'mod.rs'):
                base = path.parent
            else:
                base = path.parent / path.stem
            for candidate in (base / f'{name}.rs', base / name / 'mod.rs'):
                if candidate.is_file():
                    found.add(candidate.resolve())
    return found


def _whole_file_scope(rel, path, out_of_line):
    """Whether `rel` is scanned whole: an integration target, testkit source,
    or an out-of-line `#[cfg(test)]` module file."""
    return ('/tests/' in f'/{rel}'
            or rel.startswith('crates/tlx-testkit/src/')
            or path.resolve() in out_of_line)


def _scoped_tempdir(code, whole):
    """Whether `code` calls `env::temp_dir` in its scanned scope."""
    regions = [(1, code.count('\n') + 1)] if whole else _cfg_test_regions(code)
    for match in _TEMP_DIR.finditer(code):
        line = code.count('\n', 0, match.start()) + 1
        if any(first <= line <= last for first, last in regions):
            return True
    return False


def scan_rust_test_tempdirs(root, allowlist=None):
    """Return ``(problems, counts)`` for raw ``env::temp_dir`` calls in Rust tests.

    The scope is ``crates/**/tests/**/*.rs``, ``crates/tlx-testkit/src/**/*.rs``
    and out-of-line ``#[cfg(test)] mod name;`` files (whole files) plus the
    items under a test ``cfg`` in ``crates/**/src/**/*.rs``. Comments and
    literals are stripped first. ``allowlist`` defaults to
    :data:`RUST_TEMP_DIR_ALLOWLIST`; tests override it for synthetic trees.
    """
    root = Path(root)
    allow = frozenset(RUST_TEMP_DIR_ALLOWLIST if allowlist is None else allowlist)
    files = _rust_files(root)
    out_of_line = _test_module_files(root, files)
    hits = set()
    stripped = {}
    for path in files:
        rel = path.relative_to(root).as_posix()
        text = path.read_text(encoding='utf-8', errors='replace')
        if 'temp_dir' not in text:
            continue
        code = strip_rust(text)
        stripped[rel] = code
        if _scoped_tempdir(code, _whole_file_scope(rel, path, out_of_line)):
            hits.add(rel)
    problems = []
    present = [rel for rel in allow if (root / rel).is_file()]
    if present:
        # A partial checkout (a doccheck fixture) has none of the reviewed files;
        # it then has no allowlist to audit, only the scan above.
        for rel in sorted(set(allow) - set(present)):
            problems.append(f'{rel}: allowlisted Rust test file is missing')
        for rel in sorted(present):
            code = stripped.get(rel)
            if code is None:
                code = strip_rust((root / rel).read_text(encoding='utf-8', errors='replace'))
            path = root / rel
            if not _scoped_tempdir(code, _whole_file_scope(rel, path, out_of_line)):
                problems.append(f'{rel}: stale allowlist entry (no scoped env::temp_dir call)')
    for rel in sorted(hits - allow):
        problems.append(f'{rel}: unallowlisted env::temp_dir call in a Rust test; use tlx_testkit::TempDir')
    counts = dict(files=len(files), hits=len(hits), allowlist=len(allow), out_of_line=len(out_of_line))
    return problems, counts


def check_rust_test_tempdirs(root, allowlist=None):
    """The problems of :func:`scan_rust_test_tempdirs` (the CODE-22 test entry point)."""
    return scan_rust_test_tempdirs(root, allowlist)[0]


def rust_tempdir_summary(counts):
    return 'tempdirs: ' + ' '.join(f'{key}={value}' for key, value in counts.items())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', nargs='?', default='.')
    args = parser.parse_args()
    problems, counts = scan_rust_test_tempdirs(args.root)
    print(rust_tempdir_summary(counts))
    for problem in problems:
        print(problem)
    return bool(problems)


if __name__ == '__main__':
    raise SystemExit(main())
