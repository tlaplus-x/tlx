#!/usr/bin/env python3
"""Classify changed paths to decide which CI checks and heavy test jobs must run.

On pushes to `main`, manual `workflow_dispatch` runs, or any diff/checkout error,
all checks are enabled (fail-closed). On pull requests, heavy jobs (`rust-test`,
`spectest`, `lean`) and Rust build/lint steps inside `quality` only run when the
PR touches paths that can affect them.
"""
import argparse
import os
import posixpath
import subprocess
import sys
from pathlib import Path

#: Output keys written to GITHUB_OUTPUT and consumed by `.github/workflows/ci.yml`.
SCOPE_KEYS = (
    "rust_fmt",
    "rust_clippy",
    "doc_examples",
    "rust_test",
    "spectest",
    "lean",
)

#: Paths whose changes always trigger the entire CI suite.
FULL_CI_FILES = frozenset({
    ".github/workflows/ci.yml",
    "scripts/ci_scope.py",
    "Cargo.toml",
    "Cargo.lock",
    "rust-toolchain.toml",
})

#: Prefix triggers for Rust source code (affects every CI check and heavy job).
FULL_CI_PREFIXES = (
    "crates/",
)

#: Files that only require `cargo fmt --check`.
RUST_FMT_FILES = frozenset({
    "rustfmt.toml",
})

#: Scripts used to fetch test dependencies in `rust-test` and `spectest`.
TEST_DEPS_FILES = frozenset({
    "scripts/fetch-deps.sh",
    "scripts/dependencies.py",
})

#: Scripts directly or transitively used by `scripts/spectest.py`.
SPECTEST_FILES = frozenset({
    "scripts/spectest.py",
    "scripts/contract.py",
    "scripts/tlc.py",
    "scripts/tlxlib.py",
    "scripts/tracecheck.py",
    "scripts/tempdirs.py",
    "scripts/rust_lex.py",
})

SPECTEST_PREFIXES = (
    "scripts/modelcheck/",
    "scripts/harness/",
)

#: Files that require building `tlx` to run `doccheck.py --require-examples`.
DOC_EXAMPLE_FILES = frozenset({
    "README.md",
    "CONTRIBUTING.md",
    "SECURITY.md",
    "scripts/doccheck.py",
    "scripts/doc_tla.py",
})

#: Directories whose `.md` files are parse-checked by `doccheck.py --require-examples`.
DOC_EXAMPLE_MD_PREFIXES = (
    "docs/",
    "bench/",
    ".agents/skills/",
)


def all_enabled() -> dict[str, bool]:
    """Return a scope dictionary with every CI check enabled."""
    return {key: True for key in SCOPE_KEYS}


def all_disabled() -> dict[str, bool]:
    """Return a scope dictionary with every optional/heavy CI check disabled."""
    return {key: False for key in SCOPE_KEYS}


def normalize_path(raw: str) -> str:
    """Normalize a repository-relative path to POSIX form without leading `./`."""
    path = raw.replace("\\", "/")
    if path.startswith("./"):
        path = posixpath.normpath(path)
    return path.lstrip("/")


def classify_paths(paths: list[str] | tuple[str, ...]) -> dict[str, bool]:
    """Map changed repository-relative paths to required CI scope flags."""
    scope = all_disabled()
    for raw in paths:
        path = normalize_path(raw)
        if not path:
            continue

        if path in FULL_CI_FILES or path.startswith(FULL_CI_PREFIXES):
            return all_enabled()

        if path in RUST_FMT_FILES:
            scope["rust_fmt"] = True

        # `crates/tlx-cli/tests/` and `crates/tlx-sema/tests/` embed fixtures
        # from `proofs/` via `include_str!`, so proof edits affect Clippy and
        # `rust-test` in addition to Lean certificate verification.
        if path.startswith("proofs/"):
            scope["lean"] = True
            scope["rust_test"] = True
            scope["rust_clippy"] = True

        # `crates/tlx-sema/tests/` embeds fixtures from `tests/specs/` via
        # `include_str!`, and both `rust-test` and `spectest` consume `tests/`.
        if path.startswith("tests/"):
            scope["rust_test"] = True
            scope["spectest"] = True
            scope["rust_clippy"] = True

        if path in TEST_DEPS_FILES:
            scope["rust_test"] = True
            scope["spectest"] = True

        if path in SPECTEST_FILES or path.startswith(SPECTEST_PREFIXES):
            scope["spectest"] = True

        if path in DOC_EXAMPLE_FILES or (
            path.endswith(".md") and path.startswith(DOC_EXAMPLE_MD_PREFIXES)
        ):
            scope["doc_examples"] = True

    return scope


def git_changed_paths(base_ref: str, head_ref: str = "HEAD", cwd: str | Path | None = None) -> list[str]:
    """Return repository-relative paths changed between `base_ref` and `head_ref`.

    Uses `--no-renames` so a rename out of a code directory still reports the
    deleted source path, and `-z` so special characters are never quoted.
    """
    if not base_ref:
        raise ValueError("base_ref is empty")
    result = subprocess.run(
        ["git", "diff", "-z", "--name-only", "--no-renames", f"{base_ref}...{head_ref}"],
        cwd=cwd,
        capture_output=True,
        check=False,
    )
    if result.returncode != 0:
        err = result.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"git diff failed (exit {result.returncode}): {err}")
    raw = result.stdout.decode("utf-8", errors="surrogateescape")
    return [p for p in raw.split("\0") if p]


def decide_scope(
    event_name: str,
    base_ref: str,
    head_ref: str = "HEAD",
    cwd: str | Path | None = None,
) -> tuple[dict[str, bool], str]:
    """Compute CI scope flags and a human-readable reason for the current event."""
    if event_name not in ("pull_request", "pull_request_target"):
        return all_enabled(), f"full CI for event '{event_name or 'unknown'}'"
    try:
        paths = git_changed_paths(base_ref, head_ref=head_ref, cwd=cwd)
    except (OSError, ValueError, RuntimeError) as exc:
        return all_enabled(), f"fail-closed full CI ({exc})"
    scope = classify_paths(paths)
    return scope, f"classified {len(paths)} changed path(s) against {base_ref[:12]}"


def format_github_output(scope: dict[str, bool]) -> str:
    """Format scope flags as `key=true|false` lines for `$GITHUB_OUTPUT`."""
    lines = []
    for key in SCOPE_KEYS:
        val = "true" if scope[key] else "false"
        lines.append(f"{key}={val}")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--event", default=os.environ.get("GITHUB_EVENT_NAME", ""),
                        help="GitHub Actions event name (default: $GITHUB_EVENT_NAME)")
    parser.add_argument("--base", default="",
                        help="Base commit SHA or ref for pull_request diffs")
    parser.add_argument("--head", default="HEAD",
                        help="Head commit SHA or ref (default: HEAD)")
    parser.add_argument("--github-output", default="",
                        help="Optional path to append key=value outputs (e.g. $GITHUB_OUTPUT)")
    args = parser.parse_args(argv)

    scope, reason = decide_scope(args.event, args.base, head_ref=args.head)
    output_text = format_github_output(scope)

    print(f"ci_scope: {reason}")
    for line in output_text.splitlines():
        print(f"  {line}")

    if args.github_output:
        with open(args.github_output, "a", encoding="utf-8") as fh:
            fh.write(output_text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
