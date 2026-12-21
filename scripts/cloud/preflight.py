"""Prelaunch local checks: Clippy and the release binary build.

These run before an instance is provisioned so a lint error or a failed release
build refuses the launch with its cause instead of after paying for a VM
(``HARNESS-08``).  They are pure enough to unit-test with injected runners,
builders, markers and stale lookups.
"""
import json
import os
import re
import shutil
import subprocess
import sys

from tlxlib import ROOT, git

# The release Clippy that verify.py's build suite and bench_script run on the
# instance rejects a lint error only after an instance has been paid for
# (2026-10-08: items_after_test_module burned a launch). cloud_verify runs the
# same command here first, at the shared machine's job budget.
CLIPPY_JOBS = 3


def local_toolchain():
    """The toolchain pinned in rust-toolchain.toml (so that both compile with
    the same compiler: a newer one may warn where this one does not), or
    stable when the file is missing or has no channel."""
    try:
        with open(os.path.join(ROOT, "rust-toolchain.toml")) as f:
            m = re.search(r'^\s*channel\s*=\s*"([^"]+)"', f.read(), re.M)
        return m.group(1) if m else "stable"
    except OSError:
        return "stable"


def workspace_lints(root=ROOT):
    """Whether the revision declares [workspace.lints] in its root Cargo.toml:
    only such revisions run Clippy in the build suite, so only they need the
    preflight (the predicate verify.py's has_workspace_lints uses)."""
    try:
        with open(os.path.join(root, "Cargo.toml"), encoding="utf-8") as f:
            return any(line.strip().startswith("[workspace.lints") for line in f)
    except OSError:
        return False


def clean_worktree(root=ROOT):
    """True when no tracked file differs from HEAD, so what a local Clippy
    compiles is the tree a marker or commit describes, not uncommitted edits."""
    try:
        return subprocess.run(["git", "diff", "HEAD", "--quiet"], cwd=root,
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
    except OSError:
        return False


def full_gate_marker(root=ROOT):
    """The merge_gate marker when it authorizes exactly this checked-out tree
    with scope=full, else None: that gate already ran release Clippy with
    warnings denied, so the same tree does not pay for it twice. A narrower
    marker says nothing about Clippy and is not accepted."""
    try:
        path = os.path.join(root, git("rev-parse", "--git-path", "tlx-merge-gate", cwd=root))
        with open(path, encoding="utf-8") as f:
            marker = json.load(f)
        if (marker.get("version") == 1 and marker.get("scope") == "full"
                and clean_worktree(root)
                and marker.get("tree") == git("write-tree", cwd=root)
                and marker.get("head") == git("rev-parse", "HEAD", cwd=root)):
            return marker
    except (OSError, ValueError, TypeError, subprocess.SubprocessError):
        pass
    return None


def clippy_preflight(root=ROOT, rev=None, runner=None, marker=None, jobs=CLIPPY_JOBS, dry_run=False):
    """Run the build suite's Clippy before an instance is provisioned, so a lint
    error cannot consume a launch (HARNESS-08). Returns (ok, note, ran). A dry
    run, a revision without [workspace.lints], a launch of a revision other than
    the checked-out tree, a tree already covered by a full-scope merge_gate
    marker and a machine without a local cargo are skipped with a note rather
    than refused: none of them can be linted here, and the remote suite still
    checks the last two before it runs anything. `ran` states whether that
    exact command is known to have covered this tree here (it passed, or a
    full-scope marker records it), so a bench instance can skip paying for it
    again (`remote_clippy_needed`). `runner` (argv, cwd) -> exit status is a
    test double."""
    if dry_run:
        return True, "prelaunch clippy skipped: a dry run provisions nothing", False
    if not workspace_lints(root):
        return True, "prelaunch clippy skipped: this revision declares no [workspace.lints]", False
    if rev is not None and rev != git("rev-parse", "HEAD", cwd=root):
        return True, f"prelaunch clippy skipped: revision {str(rev)[:12]} is not this worktree's HEAD", False
    if marker is None:
        marker = full_gate_marker(root)
    if marker:
        return True, f"prelaunch clippy skipped: merge_gate marker covers tree {str(marker.get('tree'))[:12]} (scope=full)", True
    cargo = shutil.which("cargo")
    if cargo is None and runner is None:
        return True, "prelaunch clippy skipped: no local cargo; the remote build suite still checks it", False
    cmd = [cargo or "cargo", "clippy", "--workspace", "--release", "--all-targets",
           "-j", str(jobs), "--", "-D", "warnings"]
    run = _run_status if runner is None else runner
    rc = run(cmd, cwd=root)
    if rc == 0:
        return True, "prelaunch clippy passed", True
    return False, (f"prelaunch clippy failed (exit {rc}); the remote build suite would refuse this tree "
                   "after the instance was paid for"), False


def remote_clippy_needed(ran, platform=None):
    """Whether a bench instance still has to run the build suite's Clippy.

    `ran` is clippy_preflight's verdict (it passed here, or a full-scope
    merge_gate marker records it) on the revision that is uploaded, so the same
    command on the same tree cannot report anything new there -- except across
    operating systems: lints behind `cfg(target_os = "linux")` are invisible to
    a macOS Clippy, and letting one reach the timed run is exactly what the
    instance's own check prevents. A preflight that was skipped (no cargo,
    another revision, a dry run, no [workspace.lints]) never stands in for it.
    `platform` (sys.platform) is injectable for the test."""
    platform = sys.platform if platform is None else platform
    return not (ran and platform.startswith("linux"))


def _run_status(argv, cwd):
    """The exit status of `argv`, its output left on this terminal so a lint
    failure can be read without unpacking a captured result."""
    return subprocess.run(argv, cwd=cwd).returncode


def _stale_release(binary):
    """The first source under crates/ newer than `binary` (or `binary` itself
    when it is missing): whether `bench.py` would refuse to measure it."""
    from benchmarking import machine as bench_machine   # a leaf library: no CLI, no cloud
    return binary if not os.path.exists(binary) else bench_machine.stale_source(binary)


def release_preflight(root=ROOT, build=None, dry_run=False, binary=None, stale=None):
    """Bring target/release/tlx up to date before an instance is provisioned.

    Bench mode never measures a binary older than the sources under crates/:
    `benchmarking.machine.require_fresh` (and the bench smoke's own guard for a
    missing binary) builds first and then stops with "still older than ... after
    cargo build --release" when that build did not help. That message carries no
    exit status of the build, so a build that failed after a crates-touching
    merge read as a stale tree, and the launch attempt was wasted without naming
    the cause (2026-10-10).

    This is that one build, before anything is provisioned and with its exit
    status checked: a tree that cannot build refuses the launch with the build's
    own error, and a tree that can is left fresh for every later check.
    Returns (ok, note). A dry run provisions nothing, so it builds nothing.
    """
    if dry_run:
        return True, "prelaunch build skipped: a dry run provisions nothing"
    if binary is None:
        from benchmarking import machine as bench_machine
        binary = bench_machine.TLX
    older = (stale or _stale_release)(binary)
    if older is None:
        return True, "prelaunch build skipped: target/release/tlx is up to date"
    cargo = shutil.which("cargo")
    if cargo is None and build is None:
        return True, f"prelaunch build skipped: no local cargo (target/release/tlx is older than {older})"
    argv = [cargo or "cargo", "build", "--release", "-p", "tlx"]
    rc = _run_status(argv, root) if build is None else build(argv)
    if rc != 0:
        return False, (f"the release build failed (exit {rc}); nothing was provisioned. Fix the build "
                       "(cargo build --release -p tlx), or launch a revision that compiles")
    still = (stale or _stale_release)(binary)
    if still:
        return False, (f"target/release/tlx is still older than {still} after cargo build --release: cargo "
                       "does not track that file as an input of the binary, so the build cannot cover it")
    return True, "prelaunch build ok"
