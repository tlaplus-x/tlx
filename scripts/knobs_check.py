#!/usr/bin/env python3
"""Check the registered environment names in source and scripts (or the index)."""
import argparse
import json
from pathlib import Path
import re
from harness.git import run as run_git
from rust_lex import BLOCK_COMMENT, LINE_COMMENT, tokens

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = "crates/tlx-base/src/knobs.rs"
ALLOWLIST = "scripts/knobs_allowlist.json"
NAME = re.compile(r"\bTLX_[A-Z0-9_]+\b")
DECLARATION = re.compile(r'(?<![\w.])(?:Knob::new|flag|flag_on|num|opt_num|text)\(\s*"(TLX_[A-Z0-9_]+)"')


def git(root, *args):
    return run_git(*args, cwd=root, text=False, check=True).stdout


def blank_rust_comments(text):
    """Blank Rust comments, preserving offsets and line numbers."""
    pieces, last = [], 0
    for token in tokens(text):
        if token.kind in (LINE_COMMENT, BLOCK_COMMENT):
            pieces.append(text[last:token.start])
            pieces.append("".join("\n" if char == "\n" else " "
                                  for char in text[token.start:token.end]))
            last = token.end
    pieces.append(text[last:])
    return "".join(pieces)


def declared_names(text):
    """The TLX_* names declared by the knob registry source `text`."""
    return set(DECLARATION.findall(blank_rust_comments(text)))


def index_texts(root, names):
    """Read index blobs in one process, including filenames containing whitespace."""
    refs = [":" + name for name in names]
    data = run_git("cat-file", "--batch", cwd=root, input=("\n".join(refs) + "\n").encode(),
                   text=False, check=True).stdout
    out, offset = {}, 0
    for name in names:
        end = data.index(b"\n", offset)
        header = data[offset:end].split()
        if header[-1] == b"missing":
            raise ValueError(f"missing staged file: {name}")
        size = int(header[-1])
        blob = data[end + 1:end + 1 + size]
        offset = end + size + 2
        try:
            out[name] = blob.decode("utf-8")
        except UnicodeDecodeError:
            pass
    return out


def check(root=ROOT, staged=False):
    root = Path(root)
    names = git(root, "ls-files", "-z", "--", "crates", "scripts").decode().split("\0")
    names = [name for name in names if name and (name.endswith((".rs", ".py", ".sh")) or name == ALLOWLIST)]
    if staged:
        texts = index_texts(root, names)
    else:
        texts = {}
        for name in names:
            try:
                texts[name] = (root / name).read_text()
            except (UnicodeDecodeError, FileNotFoundError):
                continue
    if REGISTRY not in texts:
        return [f"missing knob registry: {REGISTRY}"]
    # Only declaration rows count, never examples/unknown-name tests in the registry.
    registered = declared_names(texts[REGISTRY])
    allowed = json.loads(texts.get(ALLOWLIST, "{}"))
    symbols = allowed.get("_symbols", {})
    file_entries = {name: entries for name, entries in allowed.items() if name != "_symbols"}
    problems = []
    hits_by_file = {}
    for name, text in texts.items():
        if name == ALLOWLIST or not name.endswith((".rs", ".py", ".sh")):
            continue
        scanned = blank_rust_comments(text) if name.endswith(".rs") else text
        hits = set(NAME.findall(scanned))
        hits_by_file[name] = hits
        exemptions = set(symbols) | set(file_entries.get(name, {}))
        unknown = hits - registered - exemptions
        if not unknown:
            continue
        for lineno, line in enumerate(scanned.splitlines(), 1):
            for knob in sorted(set(NAME.findall(line)) & unknown):
                problems.append(f"{name}:{lineno}: {knob} is not registered in {REGISTRY}; "
                                "the TLX_ prefix is reserved for registered environment knobs. "
                                "Rename other identifiers (including TLA+ constants); register real knobs in the registry and docs/configuration.md")
    actual = set().union(*hits_by_file.values()) if hits_by_file else set()
    for symbol in sorted(symbols):
        if symbol not in actual:
            problems.append(f"{ALLOWLIST}: stale _symbols entry {symbol}: it matches no source occurrence")
    for name, entries in sorted(file_entries.items()):
        for symbol in sorted(entries):
            if symbol not in hits_by_file.get(name, set()):
                problems.append(f"{ALLOWLIST}: stale entry {name}: {symbol}: it matches no source occurrence")
    return problems


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--staged", action="store_true", help="check the exact Git index")
    a = ap.parse_args()
    problems = check(staged=a.staged)
    print("\n".join(problems) if problems else "knobs: all source names are registered")
    return bool(problems)


if __name__ == "__main__":
    raise SystemExit(main())
