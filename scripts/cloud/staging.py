"""Remote staging scripts, upload, detached jobs and result fetching.

Rust/crates bootstrap, package scripts shared by Linux providers, the whole
harness upload, detached remote job start/output stream, and required or
best-effort result copies.  All shell-script text is produced by pure helpers
here so providers and tests share one definition.
"""
import concurrent.futures
import contextlib
import hashlib
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
import urllib.request
import uuid

import dependencies
from tlxlib import ROOT, fmt_secs
from harness.git import run as run_git
from harness.process import capture as capture_proc
from cloud.config import (
    BENCH_THIRD_PARTY_FILTER, InfraError, ORACLE_FILES, RSPROXY, RUST_MIRRORS, THIRD_PARTY_FILTER,
    TRIPLES, log, warning,
)
from cloud.receipt import BENCH_BINS, HEAD_BINARY
from cloud.transport import (
    NETWORK_RETRY_SECS, RESULT_TRANSFER_RETRY_SECS, RetryClock, copy_back, network_deadline,
)



# --- Remote setup scripts (pure: unit-tested) ---------------------------------

ENV_FILE = "~/tlx-env.sh"   # sourced before verify.py runs


RUSTUP_UPSTREAM = "https://sh.rustup.rs"
CURL_TIMEOUT_FLAGS = "--connect-timeout 15 --max-time 60"
RUSTUP_KILL_GRACE_SECS = 10
RUSTUP_MIRROR_ATTEMPT_SECS = 90
RUSTUP_UPSTREAM_ATTEMPT_SECS = 240
assert (
    len(RUST_MIRRORS) * (RUSTUP_MIRROR_ATTEMPT_SECS + RUSTUP_KILL_GRACE_SECS)
    + RUSTUP_UPSTREAM_ATTEMPT_SECS + RUSTUP_KILL_GRACE_SECS
    <= NETWORK_RETRY_SECS
)
GIT_SEED_ATTEMPT_SECS = 90
GIT_CHUNK_BYTES = 1 << 20
GIT_CHUNK_WORKERS = 8
GIT_CHUNK_ATTEMPTS = 3
SHA_RE = re.compile(r"^[0-9a-f]{40}$")


def rust_script(source, toolchain, arch, tarball=None):
    """Remote shell installing Rust `toolchain` and writing ~/tlx-env.sh.
    source: 'upstream' (rustup from static.rust-lang.org), 'mirror' (rustup
    through ordered China mainland mirrors, falling back to upstream when every
    mirror fails or times out), 'upload' (the standalone tarball `tarball`,
    already copied to ~, installed without rustup).

    A mirror answer that is empty (e.g. 0 bytes) reads as success to
    `curl | sh` and installs nothing, so the download is written to a file and
    required to be non-empty first; each mirror attempt (curl + installer
    together) is bounded by timeout(1) so all mirrors plus the upstream
    fallback fit strictly inside `NETWORK_RETRY_SECS`, writing only the winning
    environment to ~/tlx-env.sh so no later rustup call revisits a broken
    mirror. The components of rust-toolchain.toml come with the toolchain, so
    that the first cargo run does not have to fetch them (rustup auto-installs
    missing components of the pinned toolchain, which would stall the
    verification mid-run)."""
    if source == "upload":
        name = os.path.basename(tarball)
        d = name[:-len(".tar.xz")]
        return ("set -e\ncd ~ && tar xJf " + shlex.quote(name) + "\n"
                f"./{d}/install.sh --prefix=$HOME/rust --without=rust-docs --disable-ldconfig >/dev/null\n"
                f"rm -rf {shlex.quote(d)} {shlex.quote(name)}\n"
                f"echo 'export PATH=$HOME/rust/bin:$PATH' > {ENV_FILE}\n"
                f". {ENV_FILE} && rustc --version\n")
    if source not in ("upstream", "mirror"):
        raise ValueError(f"unknown Rust source {source!r}")
    install = ("-y -q --profile minimal --default-toolchain " + toolchain
               + " -c rustfmt -c clippy")
    s = ["set -e",
         "init=$(mktemp)",
         "errlog=$(mktemp)",
         "trap 'rm -f \"$init\" \"$errlog\"' EXIT"]
    if source == "upstream":
        s += [f'if ! (curl -sSfL {CURL_TIMEOUT_FLAGS} {RUSTUP_UPSTREAM} -o "$init" 2>"$errlog"'
              f' && [ -s "$init" ] && sh "$init" {install} >>"$errlog" 2>&1); then',
              '  tail -n 40 "$errlog" >&2',
              "  exit 1",
              "fi"]
    else:
        inner = (f'curl -sSfL {CURL_TIMEOUT_FLAGS} "$1" -o "$2" 2>"$3"'
                 f' && [ -s "$2" ]'
                 f' && sh "$2" {install} >>"$3" 2>&1')
        s += ["try_rustup() {",
              '  url="$1"; dist="$2"; root="$3"; limit="$4"',
              '  rm -f "$init"',
              '  if [ -n "$dist" ]; then',
              '    export RUSTUP_DIST_SERVER="$dist" RUSTUP_UPDATE_ROOT="$root"',
              '    cand_exports="export RUSTUP_DIST_SERVER=$dist RUSTUP_UPDATE_ROOT=$root"',
              "  else",
              "    unset RUSTUP_DIST_SERVER RUSTUP_UPDATE_ROOT",
              "    cand_exports=''",
              "  fi",
              f'  if timeout --signal=TERM --kill-after={RUSTUP_KILL_GRACE_SECS} "$limit"'
              f' sh -c {shlex.quote(inner)} _ "$url" "$init" "$errlog"; then',
              '    env_exports="$cand_exports"',
              "    return 0",
              "  fi",
              '  rm -rf "$HOME/.rustup/tmp"',
              '  echo "WARNING (not a stop condition): $url failed or timed out; trying next Rust source" >&2',
              "  return 1",
              "}"]
        attempts = [
            f"try_rustup {shlex.quote(m['rustup_init'])} {shlex.quote(m['dist'])} {shlex.quote(m['update_root'])} {RUSTUP_MIRROR_ATTEMPT_SECS}"
            for m in RUST_MIRRORS
        ] + [f"try_rustup {shlex.quote(RUSTUP_UPSTREAM)} '' '' {RUSTUP_UPSTREAM_ATTEMPT_SECS}"]
        s += ["if " + " || ".join(attempts) + "; then",
              "  :",
              "else",
              '  tail -n 40 "$errlog" >&2',
              "  exit 1",
              "fi"]
    # (Only the source that installed the toolchain goes into the environment
    # file; a fallback must not leave a broken mirror to a later rustup.)
    s += [f": > {ENV_FILE}",
          f"if [ -n \"${{env_exports:-}}\" ]; then printf '%s\\n' \"$env_exports\" >> {ENV_FILE}; fi",
          f"echo '. ~/.cargo/env' >> {ENV_FILE}",
          f". {ENV_FILE} && rustc --version"]
    return "\n".join(s) + "\n"


def cargo_config(source, vendor_dir=None):
    """~/.cargo/config.toml for the crates source: 'upstream' (none),
    'mirror' (rsproxy.cn sparse index), 'vendor' (`vendor_dir`)."""
    if source == "upstream":
        return None
    if source == "mirror":
        return ("[source.crates-io]\nreplace-with = 'rsproxy-sparse'\n"
                f"[source.rsproxy-sparse]\nregistry = \"{RSPROXY['index']}\"\n")
    if source == "vendor":
        return f"[source.crates-io]\nreplace-with = 'vendored-sources'\n[source.vendored-sources]\ndirectory = \"{vendor_dir}\"\n"
    raise ValueError(f"unknown crates source {source!r}")


def bench_script(home, cc, machine, bins, cmds, deadline_at=None, skip_head_build=False, skip_remote_clippy=False):
    """Remote shell of a bench run in ~/tlx (pure): record the machine, build
    the binaries the commands run, drop the cached TLC -workers N results that
    came with corpus/out (they were measured on another machine), then run
    scripts/bench.py once per entry of `cmds` (argument strings). Exit status 1
    if any of them failed.

    `CARGO_TARGET_DIR` is the uploaded tree's own `target/`, so the third-party
    crates compile once for the tree and every `--bench-bin` worktree (`bins`,
    [(name, sha, features)]) instead of once per worktree with its own empty
    target/ -- and every consumer that assumes cargo's default target dir keeps
    working (`bench_machine.TLX`, `tlxlib.build_tlx`, the release rlibs
    `bench_liveness.probe` links, `coverage`'s `test-release` build).

    The worktrees are built first, each copied out to BENCH_BINS/<name>/tlx
    immediately, and the uploaded revision last: its build then owns
    target/release/tlx and the newest `deps/libtlx_*.rlib`. `skip_head_build`
    (from head_binary_needed) drops that last build and removes
    target/release/tlx, so no `--bench-bin` binary is left at HEAD's path.
    `skip_remote_clippy` (from `remote_clippy_needed`) drops the instance's
    Clippy: the prelaunch one already covered this exact tree on Linux."""
    q = shlex.quote
    target = '"$CARGO_TARGET_DIR/release/tlx"'
    s = ["set -u", f". {ENV_FILE}", f"cd {home}/tlx",
         f"export TLX_CLOUD_HOST=1 CC={q(cc)} TLX_JAVA=$(command -v java) TLX_BENCH_MACHINE={q(machine)}",
         f"export CARGO_TARGET_DIR={home}/tlx/target",
         "mkdir -p bench",
         # (Retired instructions for the suite's history: best effort; a VM often has no usable counters.)
         "command -v perf >/dev/null 2>&1 || sudo -n apt-get install -y -qq linux-tools-common \"linux-tools-$(uname -r)\" >/dev/null 2>&1 || true",
         "sudo -n sysctl -qw kernel.perf_event_paranoid=-1 >/dev/null 2>&1 || true",
         "{ echo \"machine: $TLX_BENCH_MACHINE\"; lscpu; echo; free -h; echo; java -version 2>&1; rustc --version; "
         "$CC --version | head -1; } > bench/machine.txt 2>&1",
         "cat bench/machine.txt",
         "rm -f corpus/out/bench-tlc.json",
         "rc=0"]
    if skip_remote_clippy:
        s += ["echo '== cargo clippy skipped: the local prelaunch Clippy covered this tree'"]
    else:
        # Bench mode skips verify.py's build suite. Check native Linux
        # warnings here before any timed work, rather than merely claiming
        # the local cross-Clippy skip is covered by the cloud build suite.
        s += ["echo '== cargo clippy --workspace --release --all-targets'",
              "cargo clippy --workspace --release --all-targets -- -D warnings || exit 1"]
    # (The worktrees come first: each build replaces the shared target dir's
    # release/tlx, so it is copied to the path its commands name before the
    # next build; the uploaded revision is built last and owns that path.)
    for name, sha, features in bins:
        src = f"{home}/bench-src/{name}"
        feat = f" --features {q(features)}" if features else ""
        s += [f"echo {q(f'== bench binary {name}: {sha[:12]}' + (f' (features {features})' if features else ''))}",
              f"git worktree add -q -f --detach {src} {sha} || exit 1",
              f"(cd {src} && cargo build -q --release -p tlx{feat}) || exit 1",
              f"mkdir -p {BENCH_BINS}/{name} && cp {target} {BENCH_BINS}/{name}/tlx"]
    if skip_head_build:
        # (No command runs it, and a later build's binary must not be left
        # where HEAD's is expected.)
        s += [f"echo '== cargo build skipped: no --bench command runs {HEAD_BINARY}'",
              f"rm -f {HEAD_BINARY}"]
    else:
        # (A no-op for the uploaded tree -- CARGO_TARGET_DIR is its own target/
        # -- and it leaves target/release/{tlx,deps} holding this revision.)
        s += ["echo '== cargo build --release'",
              "cargo build -q --release -p tlx || exit 1"]
    for c in cmds:
        deadline = f" --deadline-at {deadline_at}" if deadline_at is not None else ""
        s += [f"echo {q('== scripts/bench.py ' + c)}", f"python3 -u scripts/bench.py {c}{deadline} || rc=1"]
    s.append("exit $rc")
    return "\n".join(s) + "\n"


def oracle_script(home, cmds):
    """Remote bash script of the oracle passes in ~/tlx (pure): run
    scripts/corpus.py once per entry of `cmds` (argument strings, e.g. "tlc
    --source external --tier medium -j 8"), all at the same time (give each
    its share of the CPUs with -j and --tlc-workers), each writing its TLC
    results to corpus/out/; output lines are prefixed with [oracle N]. Exit
    status 1 if any of them failed."""
    q = shlex.quote
    s = ["set -u", f". {ENV_FILE}", f"cd {home}/tlx", "export TLX_CLOUD_HOST=1 TLX_JAVA=$(command -v java)",
         "java -version 2>&1 | head -1",
         'run() { n=$1; shift; python3 scripts/corpus.py "$@" 2>&1 | sed -u "s/^/[oracle $n] /"; return ${PIPESTATUS[0]}; }',
         "pids=()"]
    for i, c in enumerate(cmds, 1):
        s += [f"echo {q(f'== [oracle {i}] scripts/corpus.py ' + c)}", f"run {i} {c} &", "pids+=($!)"]
    s += ["rc=0", 'for p in "${pids[@]}"; do wait "$p" || rc=1; done', "exit $rc"]
    return "\n".join(s) + "\n"


def fetch_oracle_results(m, local_dir, quiet=False, deadline=None):
    """The TLC result files (corpus/out/tlc*.json) of the instance and the oracle pass's output
    (`quiet`: the periodic best-effort copies; the final copy is a required receipt)."""
    os.makedirs(local_dir, exist_ok=True)
    rsync = ["rsync", "-az", "-e", m.ssh_transport()]
    copy_back(m, rsync + ["--include=" + ORACLE_FILES, "--exclude=*", m.remote("tlx/corpus/out/"), local_dir + "/"],
              "oracle result files", quiet, deadline)
    copy_back(m, rsync + [m.remote("verify.out"), os.path.join(local_dir, "oracle.out")], "oracle output", quiet, deadline)


def rust_tarball_url(toolchain, arch):
    if not re.fullmatch(r"\d+\.\d+\.\d+", toolchain):
        raise InfraError(f"--rust-from upload needs a numbered toolchain, not {toolchain!r}")
    return f"https://static.rust-lang.org/dist/rust-{toolchain}-{TRIPLES[arch]}.tar.xz"


# --- The launched machine ------------------------------------------------------

def run_bg(fn, name, errors, timings):
    """Run `fn()` (returns a status line or None) in a thread; record its
    duration in `timings[name]`, append a message to `errors` when it raises."""
    def body():
        t0 = time.time()
        try:
            msg = fn()
            timings[name] = time.time() - t0
            log(f"{name} done ({fmt_secs(timings[name])}){(': ' + msg) if msg else ''}")
        except Exception as e:  # noqa: BLE001 - collected and reported by the caller
            errors.append(f"{name} failed: {e}")
    t = threading.Thread(target=body, daemon=True)
    t.start()
    return t


def checked(m, cmd, name, **kw):
    p = m.run(cmd, ssh_step=name, **{"capture_output": True, "text": True, **kw})
    if p.returncode != 0:
        out = (p.stdout or "") + (p.stderr or "")
        raise InfraError(f"{name} (exit {p.returncode}): {out[-800:]}"
                         + (f"\n{p.ssh_diagnosis}" if hasattr(p, "ssh_diagnosis") else ""))
    return p.stdout.strip().splitlines()[-1] if p.stdout and p.stdout.strip() else None


def fetch_rust_tarball(toolchain, arch):
    """The local path of the standalone Rust tarball (downloaded once into ~/.cache/tlx-cloud)."""
    url = rust_tarball_url(toolchain, arch)
    path = os.path.join(os.path.expanduser("~/.cache/tlx-cloud"), os.path.basename(url))
    if not os.path.exists(path):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        log(f"downloading {url}")
        t0 = time.time()
        with urllib.request.urlopen(url, timeout=60) as r, open(path + ".part", "wb") as f:
            while chunk := r.read(1 << 20):
                f.write(chunk)
        os.rename(path + ".part", path)
        log(f"downloaded {os.path.getsize(path) >> 20} MB ({fmt_secs(time.time() - t0)})")
    return path


def vendor_crates(sha):
    """A local `cargo vendor` directory for the Cargo.lock of `sha` (cached by its hash)."""
    import hashlib, tempfile
    lock = run_git("show", f"{sha}:Cargo.lock", cwd=ROOT, check=True, text=False).stdout
    out = os.path.join(ROOT, "target", "cloud-cache", "vendor-" + hashlib.sha256(lock).hexdigest()[:16])
    if os.path.isdir(out):
        return out
    with tempfile.TemporaryDirectory() as tmp:
        archive = run_git("archive", sha, cwd=ROOT, check=True, text=False).stdout
        subprocess.run(["tar", "x", "-C", tmp], input=archive, check=True)
        subprocess.run(["cargo", "vendor", "--locked", "-q", out + ".part"], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
    os.rename(out + ".part", out)
    return out


def harness_files(root=ROOT):
    """Every harness module (scripts/**/*.py) and scripts/fetch-deps.sh of this tree,
    relative to `root`, sorted.

    Relative paths preserve the package layout across the upload (HARNESS-13):
    a nested scripts/<package>/mod.py lands at tlx/scripts/<package>/mod.py.
    A flat scripts/*.py glob (and a flat rsync) would drop it once modules move
    into packages. The bootstrap shell script travels with the Python modules so
    remote checkouts of older revisions still get the current pinned fetch."""
    d = os.path.join(root, "scripts")
    files = []
    for base, dirs, names in os.walk(d):
        dirs[:] = [name for name in dirs if name != "__pycache__"]
        for name in names:
            if name.endswith(".py") or (base == d and name == "fetch-deps.sh"):
                files.append(os.path.relpath(os.path.join(base, name), root))
    return sorted(files)


def remote_third_party_script(tests_only=False):
    """Remote shell installing the pinned third_party/ store from its upstream pins.

    The checkout and harness overlay of this tree are already in ~/tlx; the
    script fetches the pinned Examples, tools and external corpora itself from
    GitHub over the instance's datacenter ingress instead of uploading the
    multi-gigabyte local store over the coordinator's slow outbound link. When
    `tests_only` is True (non-corpus suites such as `build`, `cargo-test*`,
    `spectest*`, `tlcsuite`, or `fuzz*`), omit `Examples` and external corpora."""
    if tests_only:
        return "set -e\ncd ~/tlx\nbash scripts/fetch-deps.sh --tests-only\n"
    return ("set -e\ncd ~/tlx\nbash scripts/fetch-deps.sh\n"
            "python3 scripts/fetch-external.py\n")


def local_third_party_problems(root=ROOT, tests_only=False):
    """Why the local third_party/ store cannot seed the remote fallback; [] if valid.

    Checks every pinned baseline the store must own (Examples, the TLC oracle and
    CommunityModules jars, the Apalache/tlapm/community module directories) and
    the pinned external corpora of corpus/external.json (skipping Examples and
    external corpora when `tests_only` is True). A partial or drifted store is
    refused before any bytes are copied so an automatic fallback never
    publishes stale files over a verified remote tree."""
    tp = os.path.realpath(os.path.join(root, "third_party"))
    if not os.path.isdir(tp):
        return [f"no local third_party directory at {tp}"]
    problems = []

    def verified(label, path, verifier):
        try:
            verifier(path)
        except (SystemExit, OSError) as e:
            problems.append(f"{label}: {str(e)}")

    if not tests_only:
        verified("Examples", os.path.join(tp, "Examples"), dependencies.verify_examples)
    verified("tla2tools.jar", os.path.join(tp, "tla2tools.jar"), dependencies.verify_tla2tools)
    verified("community/modules.jar", os.path.join(tp, "community", "modules.jar"),
             dependencies.verify_community_modules)
    for rel in ("apalache/Apalache.tla", "apalache/Variants.tla", "apalache/Option.tla"):
        if not os.path.isfile(os.path.join(tp, rel)):
            problems.append(f"missing required corpus module {rel}")
    def has_tla(directory):
        return any(name.endswith(".tla")
                   for _, _, names in os.walk(directory) for name in names)

    if not os.path.isdir(os.path.join(tp, "community")) or not has_tla(os.path.join(tp, "community")):
        problems.append("missing required corpus modules under community/")
    library = os.path.join(tp, "tlapm", "library")
    if not os.path.isdir(library) or not has_tla(library):
        problems.append("missing required corpus modules under tlapm/library/")
    if tests_only:
        return problems
    manifest_path = os.path.join(root, "corpus", "external.json")
    try:
        with open(manifest_path, encoding="utf-8") as source:
            manifest = json.load(source)
    except (OSError, ValueError) as e:
        problems.append(f"cannot read external corpus manifest {manifest_path}: {e}")
        return problems
    for name, spec in sorted(manifest.get("repos", {}).items()):
        dest = os.path.join(tp, "external", name)
        if not os.path.isdir(dest):
            problems.append(f"missing external corpus {name}")
            continue
        receipt = os.path.join(dest, ".fetched")
        try:
            with open(receipt, encoding="utf-8") as source:
                fields = source.read().split()
        except OSError:
            problems.append(f"external corpus {name} has no completion receipt")
            continue
        actual = fields[0] if fields else "missing"
        if actual != spec["commit"]:
            problems.append(f"external corpus {name} is at {actual}, manifest pins {spec['commit']}")
    seen = set()
    for model in manifest.get("models", []):
        base = os.path.join(tp, "external", model["repo"])
        for key in ("tla", "cfg"):
            rel = model.get(key)
            if not rel:
                continue
            path = os.path.join(base, rel)
            if path in seen or os.path.isfile(path):
                continue
            seen.add(path)
            problems.append(f"external corpus {model['repo']} missing required model file {rel}")
    return problems


def tla2tools_seed(root=ROOT):
    """The local verified tla2tools.jar that can seed the remote checkout, or None."""
    for rel in ("tests/deps/tla2tools.jar", "third_party/tla2tools.jar"):
        path = os.path.join(root, rel)
        if not os.path.isfile(path):
            continue
        try:
            dependencies.verify_tla2tools(path)
        except (SystemExit, OSError):
            continue
        return path
    return None


def checkout_has_tla2tools(sha, root=ROOT):
    """Whether commit `sha` already tracks tests/deps/tla2tools.jar."""
    return run_git("cat-file", "-e", f"{sha}:tests/deps/tla2tools.jar", cwd=root,
                   check=False).returncode == 0


def seed_tla2tools(m, sha, timings, root=ROOT):
    """Upload the verified pinned tla2tools.jar when the checkout lacks it.

    Upstream re-uploaded the v1.8.0 asset, so relying on its URL can refuse the
    re-downloaded bytes; seeding the verified ~4 MB jar into tests/deps lets
    fetch-deps.sh use them without a network fetch."""
    if checkout_has_tla2tools(sha, root):
        return False
    seed = tla2tools_seed(root)
    if seed is None:
        return False
    t0 = time.time()
    checked(m, ["rsync", "-az", "-e", m.ssh_transport(), seed,
                m.remote("tlx/tests/deps/tla2tools.jar")], "tla2tools seed")
    timings["tla2tools seed"] = time.time() - t0
    return True


def remote_origin_url(root=ROOT):
    """Public credential-free HTTP(S) fetch URL of `origin`, or None."""
    p = run_git("remote", "get-url", "origin", cwd=root, check=False)
    if p.returncode != 0:
        return None
    url = (p.stdout or "").strip()
    parsed = urllib.parse.urlsplit(url)
    if parsed.scheme not in ("https", "http") or not parsed.netloc or parsed.username or parsed.password:
        return None
    return url


def commit_on_origin(sha, root=ROOT):
    """Whether `sha` is reachable from a local `origin/*` tracking branch."""
    if not SHA_RE.fullmatch(sha):
        return False
    p = run_git("branch", "-r", "--list", "origin/*", "--contains", sha, cwd=root, check=False)
    return p.returncode == 0 and bool((p.stdout or "").strip())


def origin_merge_base(sha, root=ROOT):
    """Nearest ancestor of `sha` on `origin/main` or `origin/HEAD`, or None."""
    if not SHA_RE.fullmatch(sha):
        return None
    for ref in ("origin/main", "origin/HEAD"):
        p = run_git("merge-base", sha, ref, cwd=root, check=False)
        base = (p.stdout or "").strip() if p.returncode == 0 else ""
        if SHA_RE.fullmatch(base):
            return base
    return None


def build_shallow_repo_tar(refspecs, root=ROOT):
    """Build a shallow bare-repo tar containing only the commits in `refspecs`.

    Returns `(tar_bytes, sha256_hex)`. Keeping only depth-1 snapshots shrinks
    transfer size from full repo history to the target commit(s) while
    preserving exact commit SHAs for `verify.py` / `git worktree`.
    """
    entries = [spec.split(":", 1) for spec in refspecs]
    by_sha = {}
    for target_sha, ref in entries:
        by_sha.setdefault(target_sha, []).append(ref)
    with tempfile.TemporaryDirectory(prefix="tlx-shallow-seed-") as tmp:
        bare = os.path.join(tmp, "seed.git")
        run_git("init", "--bare", "-q", bare, cwd=tmp, check=True)
        src = "file://" + os.path.realpath(root)
        for target_sha, refs in by_sha.items():
            run_git("-C", bare, "fetch", "-q", "--no-tags", "--depth=1", src, target_sha, cwd=tmp, check=True)
            for ref in refs:
                run_git("-C", bare, "update-ref", ref, "FETCH_HEAD", cwd=tmp, check=True)
        tar_path = os.path.join(tmp, "seed.tar")
        subprocess.run(["tar", "-cf", tar_path, "-C", bare, "."], check=True)
        with open(tar_path, "rb") as f:
            data = f.read()
    return data, hashlib.sha256(data).hexdigest()


def _remaining_budget(deadline, what):
    """Seconds remaining until monotonic `deadline` (or NETWORK_RETRY_SECS when None)."""
    if deadline is None:
        return NETWORK_RETRY_SECS
    left = deadline - time.monotonic()
    if left <= 0:
        raise InfraError(f"{what}: deadline expired before starting")
    return left


def _upload_chunked_tar(m, data, subdir, tar_name, step_prefix, deadline=None):
    """Upload `data` to `~/<subdir>/<tar_name>` via parallel retriable 1 MiB SSH chunks.

    Returns `(digest, chunk_count)` after verifying the reassembled file's
    SHA-256 on the remote host. Over high-RTT, packet-loss cross-border links
    (e.g. US -> China mainland), splitting across concurrent SSH channels
    multiplies aggregate throughput and retries only individual dropped chunks.
    """
    _remaining_budget(deadline, f"{step_prefix} upload")
    digest = hashlib.sha256(data).hexdigest()
    chunks = [data[i:i + GIT_CHUNK_BYTES] for i in range(0, len(data), GIT_CHUNK_BYTES)] or [b""]
    qsub = shlex.quote(subdir)
    qtar = shlex.quote(tar_name)
    m.ssh(f'rm -rf "$HOME"/{qsub} && mkdir -p "$HOME"/{qsub}', step=f"prepare {step_prefix} dir", deadline=deadline)

    def send_chunk(idx, payload):
        remote_cmd = f'cat > "$HOME"/{qsub}/{idx:04d}.part'
        last_err = ""
        for attempt in range(1, GIT_CHUNK_ATTEMPTS + 1):
            if deadline is not None:
                left = deadline - time.monotonic()
                if left <= 0:
                    raise InfraError(f"{step_prefix} upload deadline expired")
                chunk_timeout = min(180, left)
            else:
                chunk_timeout = 180
            try:
                p = m.run(m.ssh_cmd() + [remote_cmd], ssh_step=f"{step_prefix} {idx + 1}/{len(chunks)}",
                          ssh_deadline=deadline, input=payload, capture_output=True, timeout=chunk_timeout)
            except subprocess.TimeoutExpired:
                last_err = f"chunk {idx + 1}/{len(chunks)} attempt {attempt} timed out"
                continue
            if p.returncode == 0:
                return
            stderr = p.stderr.decode(errors="replace") if isinstance(p.stderr, bytes) else (p.stderr or "")
            last_err = f"chunk {idx + 1}/{len(chunks)} attempt {attempt} exit {p.returncode}: {stderr[-300:]}"
        raise InfraError(f"{step_prefix} upload failed: {last_err}")

    workers = min(GIT_CHUNK_WORKERS, len(chunks))
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(send_chunk, i, chunk) for i, chunk in enumerate(chunks)]
        for fut in futs:
            fut.result()

    m.ssh(
        "set -e\n"
        f'cat "$HOME"/{qsub}/*.part > "$HOME"/{qsub}/{qtar}\n'
        f'printf "%s  %s/%s/%s\\n" {shlex.quote(digest)} "$HOME" {qsub} {qtar} | sha256sum -c - >/dev/null\n',
        step=f"verify {step_prefix} archive",
        deadline=deadline,
    )
    return digest, len(chunks)


def upload_shallow_git(m, refspecs, timings, root=ROOT):
    """Upload a shallow bare-repo tar via parallel retriable 1 MiB SSH chunks."""
    t0 = time.time()
    deadline = network_deadline(getattr(m, "dead_at", None))
    _remaining_budget(deadline, "git shallow upload")
    data, _ = build_shallow_repo_tar(refspecs, root=root)
    _, nchunks = _upload_chunked_tar(m, data, "tlx-seed", "seed.tar", "git chunk", deadline=deadline)
    verify_shas = sorted({spec.split(":", 1)[0] for spec in refspecs})
    verify_cmds = " && ".join(
        f'[ "$(git -C ~/tlx rev-parse --verify {shlex.quote(s)}^{{commit}})" = {shlex.quote(s)} ]'
        for s in verify_shas
    )
    m.ssh(
        "set -e\n"
        "rm -rf ~/tlx/.git && mkdir -p ~/tlx/.git\n"
        "tar -xf ~/tlx-seed/seed.tar -C ~/tlx/.git\n"
        "git -C ~/tlx config --bool core.bare false\n"
        "git -C ~/tlx config receive.denyCurrentBranch ignore\n"
        f"{verify_cmds}\n"
        "rm -rf ~/tlx-seed\n",
        step="unpack shallow git repo",
        deadline=deadline,
    )
    elapsed = time.time() - t0
    timings["git upload"] = elapsed
    log(f"git shallow upload done ({fmt_secs(elapsed)}; {len(data) / 1048576:.1f} MiB in {nchunks} chunks)")


def _tests_only_cache_key(root=ROOT):
    """Cache key over the pinned CommunityModules digest and shared installer recipe."""
    pin = dependencies.declared_pin(dependencies.COMMUNITY_MODULES_PIN,
                                    dependencies.COMMUNITY_PIN_OVERRIDE_ENV)
    h = hashlib.sha256()
    h.update(pin["sha256"].encode())
    with open(os.path.join(root, "scripts", "fetch-deps.sh"), "rb") as f:
        h.update(b"\0fetch-deps.sh\0")
        h.update(f.read())
    return h.hexdigest()[:16]


def build_tests_only_third_party_tar(root=ROOT, cache_dir=None, deadline=None):
    """Build (and cache) a tar of tests-only third_party modules for mainland upload.

    Delegates downloading, verification, empty-download rejection and extraction
    to the single shared installer (`scripts/fetch-deps.sh --tests-only --dest`,
    with optional read-only `--seed-from <root>/third_party`), then archives
    `community/`, `tlapm/library/`, and `apalache/` (~5.4 MiB). `tla2tools.jar`
    is copied from `tests/deps/tla2tools.jar` on the instance. Never mutates
    `root/third_party/` (HARNESS-15), bounds the installer and its child process
    group to `deadline` (HARNESS-08), and invalidates cached archives whenever
    the CommunityModules pin or `scripts/fetch-deps.sh` changes (CODE-08).
    """
    _remaining_budget(deadline, "tests-only third_party staging")
    key = _tests_only_cache_key(root=root)
    cache_root = cache_dir or os.path.expanduser("~/.cache/tlx-cloud")
    cache_path = os.path.join(cache_root, f"tests-only-tp-{key}.tar")
    if os.path.isfile(cache_path):
        with open(cache_path, "rb") as f:
            return f.read()
    os.makedirs(cache_root, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="tlx-tp-stage-") as tmp:
        stage = os.path.join(tmp, "tp")
        cmd = ["bash", os.path.join(root, "scripts", "fetch-deps.sh"), "--tests-only", "--dest", stage]
        local_tp = os.path.realpath(os.path.join(root, "third_party"))
        if os.path.isdir(local_tp):
            cmd += ["--seed-from", local_tp]
        fetch_timeout = _remaining_budget(deadline, "fetch-deps.sh --tests-only")
        try:
            p = capture_proc(cmd, timeout=fetch_timeout, cwd=root, start_new_session=True)
        except subprocess.TimeoutExpired as e:
            raise InfraError(f"fetch-deps.sh --tests-only timed out after {fmt_secs(fetch_timeout)}") from e
        if p.returncode != 0:
            detail = ((p.stdout or "") + (p.stderr or "")).strip()[-800:]
            raise InfraError(f"fetch-deps.sh --tests-only failed (exit {p.returncode}): {detail}")
        tar_timeout = _remaining_budget(deadline, "tar tests-only third_party")
        part = f"{cache_path}.{os.getpid()}.part"
        try:
            tar_p = capture_proc(["tar", "-cf", part, "-C", stage, "community", "tlapm/library", "apalache"],
                                 timeout=tar_timeout, start_new_session=True)
            if tar_p.returncode != 0:
                detail = ((tar_p.stdout or "") + (tar_p.stderr or "")).strip()[-800:]
                raise InfraError(f"tar tests-only third_party failed (exit {tar_p.returncode}): {detail}")
            os.replace(part, cache_path)
        except subprocess.TimeoutExpired as e:
            if os.path.exists(part):
                os.unlink(part)
            raise InfraError(f"tar tests-only third_party timed out after {fmt_secs(tar_timeout)}") from e
        except BaseException:
            if os.path.exists(part):
                os.unlink(part)
            raise
    with open(cache_path, "rb") as f:
        return f.read()


def upload_tests_only_third_party(m, sha, timings, root=ROOT, cache_dir=None):
    """Upload verified tests-only third_party modules via parallel chunks (mainland)."""
    t0 = time.time()
    deadline = network_deadline(getattr(m, "dead_at", None))
    _remaining_budget(deadline, "tests-only third_party upload")
    seeded = seed_tla2tools(m, sha, timings, root=root)
    if not seeded and not checkout_has_tla2tools(sha, root):
        raise InfraError("missing pinned tla2tools.jar for mainland tests-only third_party upload")
    data = build_tests_only_third_party_tar(root=root, cache_dir=cache_dir, deadline=deadline)
    _, nchunks = _upload_chunked_tar(m, data, "tlx-tp-seed", "tp.tar", "third_party chunk", deadline=deadline)
    m.ssh(
        "set -e\n"
        "mkdir -p ~/tlx/third_party\n"
        "tar -xf ~/tlx-tp-seed/tp.tar -C ~/tlx/third_party\n"
        "cp ~/tlx/tests/deps/tla2tools.jar ~/tlx/third_party/tla2tools.jar\n"
        "cd ~/tlx\n"
        "python3 scripts/dependencies.py verify-jar third_party/tla2tools.jar >/dev/null\n"
        "python3 scripts/dependencies.py verify-community third_party/community/modules.jar >/dev/null\n"
        "rm -rf ~/tlx-tp-seed\n",
        step="unpack tests-only third_party",
        deadline=deadline,
    )
    elapsed = time.time() - t0
    timings["third_party (upload)"] = elapsed
    log(f"third_party (tests-only) uploaded ({fmt_secs(elapsed)}; {len(data) / 1048576:.1f} MiB in {nchunks} chunks)")


def seed_remote_git(m, refspecs, timings, root=ROOT):
    """Seed ~/tlx directly from public HTTPS `origin` using shallow fetches.

    Returns the subset of `refspecs` that still need to be pushed over SSH.
    Commits already on `origin/*` are fetched directly by exact SHA and verified
    against FETCH_HEAD, skipping `git push` completely; local unpushed commits
    seed their `origin` merge-base so the subsequent `git push` transfers only
    the small local delta. Any failure falls back to pushing `refspecs` over
    SSH without aborting setup.
    """
    url = remote_origin_url(root)
    if not url:
        return list(refspecs)
    exact_refs = {}
    base_shas = []
    for spec in refspecs:
        target_sha, ref = spec.split(":", 1)
        if commit_on_origin(target_sha, root):
            exact_refs.setdefault(target_sha, []).append(ref)
        else:
            base = origin_merge_base(target_sha, root)
            if base and base not in exact_refs and base not in base_shas:
                base_shas.append(base)
    fetch_plan = [(s, refs) for s, refs in exact_refs.items()] + [
        (b, [f"refs/remotes/seed/{b[:12]}"]) for b in base_shas
    ]
    if not fetch_plan:
        return list(refspecs)
    qurl = shlex.quote(url)
    lines = [
        "export GIT_TERMINAL_PROMPT=0",
        "seed_one() {",
        '  sha="$1"; shift',
        f"  if timeout --signal=TERM --kill-after=15 {GIT_SEED_ATTEMPT_SECS}"
        f" git -C ~/tlx fetch -q --no-tags --depth=1 {qurl} \"$sha\""
        f" && [ \"$(git -C ~/tlx rev-parse FETCH_HEAD)\" = \"$sha\" ]; then",
        '    ok=1; for r in "$@"; do git -C ~/tlx update-ref "$r" FETCH_HEAD || ok=0; done',
        '    if [ "$ok" = 1 ]; then printf \'SEEDED %s\\n\' "$sha"; return 0; fi',
        "  fi",
        "  return 1",
        "}",
    ]
    for seed_sha, refs in fetch_plan:
        args = " ".join(shlex.quote(x) for x in [seed_sha, *refs])
        lines.append(f"seed_one {args} || true")
    t0 = time.time()
    p = m.run(m.ssh_cmd() + ["\n".join(lines) + "\n"], ssh_step="git seed", capture_output=True, text=True)
    elapsed = time.time() - t0
    seeded = set()
    if p.returncode == 0:
        for line in (p.stdout or "").splitlines():
            parts = line.split()
            if len(parts) == 2 and parts[0] == "SEEDED" and SHA_RE.fullmatch(parts[1]):
                seeded.add(parts[1])
    if seeded:
        timings["git seed"] = elapsed
        log(f"git seed done ({fmt_secs(elapsed)}; {len(seeded)}/{len(fetch_plan)} commit(s))")
    else:
        detail = (p.stderr or "").strip()[-200:]
        suffix = f" ({detail})" if detail else ""
        warning(f"remote git seed from {url} failed{suffix}; falling back to git push over SSH")
    done_exact = set(exact_refs) & seeded
    return [spec for spec in refspecs if spec.split(":", 1)[0] not in done_exact]


def _provision_remote_third_party(m, sha, java, rsync, tp, timings, errors,
                                  *, third_party_tests_only, is_mainland):
    """Provision `~/tlx/third_party` remotely (or via chunked upload on mainland)."""
    if is_mainland and third_party_tests_only:
        try:
            upload_tests_only_third_party(m, sha, timings, root=ROOT)
            return True, False
        except (Exception, dependencies.InstallError) as e:  # noqa: BLE001 - reported with setup errors
            errors.append(f"tests-only third_party upload failed: {e}")
            return False, False
    t0 = time.time()
    remote_ok = False
    fallback_ok = False
    remote_error = None
    try:
        seed_tla2tools(m, sha, timings)
        checked(m, m.ssh_cmd() + [remote_third_party_script(tests_only=third_party_tests_only)],
                "third_party (remote)")
        remote_ok = True
    except Exception as e:  # noqa: BLE001 - fall back to the local store below
        remote_error = f"{type(e).__name__}: {e}"
    finally:
        timings["third_party (remote)"] = time.time() - t0
    if remote_ok:
        log(f"third_party fetched remotely ({fmt_secs(timings['third_party (remote)'])})")
        return True, False
    problems = local_third_party_problems(ROOT, tests_only=third_party_tests_only)
    if problems:
        fallback_error = "invalid local third_party/ store: " + "; ".join(problems)
        warning(f"remote third_party provisioning failed ({remote_error}); "
                f"local fallback rejected: {fallback_error}")
    else:
        warning(f"remote third_party provisioning failed ({remote_error}); "
                "falling back to uploading the local third_party/ store")
        t1 = time.time()
        try:
            checked(m, rsync + (BENCH_THIRD_PARTY_FILTER if java else THIRD_PARTY_FILTER)
                    + [tp + "/", m.remote("tlx/third_party/")], "rsync")
            timings["third_party upload"] = time.time() - t1
            fallback_ok = True
        except Exception as e:  # noqa: BLE001 - reported with the remote failure
            fallback_error = f"{type(e).__name__}: {e}"
    if not fallback_ok:
        errors.append(f"remote third_party provisioning failed ({remote_error}); "
                      f"local upload fallback failed ({fallback_error})")
    return remote_ok, fallback_ok


def setup_remote(m, sha, toolchain, arch, rust_from, crates_from, timings, bench_refs=None, extra_refs=None, oracle=False,
                 tlc=False, third_party_from="remote", third_party_tests_only=False):
    """Install packages and Rust, upload the revision, third_party and corpus/out.
    With `bench_refs` ({name: sha}, possibly empty; None: not a bench run)
    also Java and the TLC jars, those revisions (as refs/bench/<name>), and
    this tree's scripts/bench.py and scripts/tlc.py. `extra_refs` ({name:
    sha}): more revisions to push (as refs/extra/<name>, e.g. for --then).
    With `oracle` also Java and the TLC jars, and this tree's
    scripts/corpus.py and scripts/tlc.py (for --oracle). With `tlc` (a
    verify.py pass runs TLC: the fuzz suites) also Java and the TLC jars.
    `third_party_from` selects how the instance gets third_party/: `remote`
    fetches the pinned baseline on the instance after the checkout and harness
    overlay are in place (falling back to uploading the local store if that
    fails), `upload` preserves the direct rsync upload."""
    if third_party_from not in ("remote", "upload"):
        raise ValueError(f"unknown third_party_from {third_party_from!r}")
    bench = bench_refs is not None
    java = bench or oracle or tlc
    errors = []
    home = m.provider.home
    jobs = []
    rsync = ["rsync", "-az", "-e", m.ssh_transport()]
    # Rust only needs curl/tar (both in the images): it runs while the package manager installs the rest.
    if rust_from == "upload":
        def rust():
            tarball = fetch_rust_tarball(toolchain, arch)
            t0 = time.time()
            checked(m, ["rsync", "-a", "--partial", "-e", m.ssh_transport(), tarball, m.remote("")], "toolchain upload")
            timings["toolchain upload"] = time.time() - t0
            return checked(m, m.ssh_cmd() + [rust_script("upload", toolchain, arch, tarball)], "rust install")
    else:
        def rust():
            return checked(m, m.ssh_cmd() + [rust_script(rust_from, toolchain, arch)], "rustup")
    jobs.append(run_bg(rust, f"rust ({rust_from})", errors, timings))
    if crates_from == "vendor":
        def crates():
            d = vendor_crates(sha)
            return checked(m, rsync + ["--delete", d + "/", m.remote("vendor/")], "vendor upload")
        jobs.append(run_bg(crates, "crates (vendor)", errors, timings))
    config = cargo_config(crates_from, f"{home}/vendor")
    t0 = time.time()
    m.ssh(m.provider.packages_script() + (m.provider.java_script() if java else "") +
          "git init -q ~/tlx\ngit -C ~/tlx config receive.denyCurrentBranch ignore\n"
          "mkdir -p ~/tlx/third_party ~/tlx/tests/deps ~/tlx/corpus/out ~/.cargo\n" +
          (f"cat > ~/.cargo/config.toml <<'EOF'\n{config}EOF\n" if config else ""), step="install packages and initialize checkout")
    timings["packages"] = time.time() - t0
    log(f"packages installed ({fmt_secs(timings['packages'])})")
    tp = os.path.realpath(os.path.join(ROOT, "third_party"))
    out = os.path.realpath(os.path.join(ROOT, "corpus", "out"))
    if os.path.isdir(out):
        jobs.append(run_bg(lambda: checked(m, rsync + [out + "/", m.remote("tlx/corpus/out/")], "rsync"),
                           "corpus/out upload", errors, timings))
    if third_party_from == "upload":
        jobs.append(run_bg(
            lambda: checked(m, rsync + (BENCH_THIRD_PARTY_FILTER if java else THIRD_PARTY_FILTER)
                            + [tp + "/", m.remote("tlx/third_party/")], "rsync"),
            "third_party upload", errors, timings))
    refspecs = ([f"{sha}:refs/heads/verify"] + [f"{s}:refs/bench/{n}" for n, s in (bench_refs or {}).items()]
                + [f"{s}:refs/extra/{n}" for n, s in (extra_refs or {}).items()])
    is_mainland = bool(getattr(m, "region", None)
                       and callable(getattr(m.provider, "mainland", None))
                       and m.provider.mainland(m.region) is True)
    pushed = False
    if is_mainland:
        try:
            upload_shallow_git(m, refspecs, timings, root=ROOT)
            pushed = True
        except Exception as e:  # noqa: BLE001 - reported with setup errors
            errors.append(f"git shallow upload failed: {e}")
    else:
        remaining_refspecs = seed_remote_git(m, refspecs, timings, root=ROOT)
        if remaining_refspecs:
            t0 = time.time()
            p = m.run(["git", "push", "-q", f"ssh://{m.user}@{m.ip}{home}/tlx", *remaining_refspecs],
                      cwd=ROOT, env=dict(m.env, GIT_SSH_COMMAND=m.ssh_transport()), capture_output=True, text=True)
            pushed = p.returncode == 0
            if not pushed:
                errors.append(f"git push failed: {(p.stderr or '')[-800:]}"
                              + (f"\n{p.ssh_diagnosis}" if hasattr(p, "ssh_diagnosis") else ""))
            else:
                timings["git push"] = time.time() - t0
                log(f"git push done ({fmt_secs(timings['git push'])})")
        else:
            pushed = True
    if pushed:
        m.ssh(f"git -C ~/tlx checkout -q --detach {sha}")
    # The whole harness (scripts/**/*.py plus scripts/fetch-deps.sh) of this tree, as when
    # verifying an older revision locally: a partial overlay mixed bench.py of this tree with
    # an older bench_profile.py and crashed a measurement run (2026-10-07). The checked engine
    # stays the revision's. -R keeps the source-relative layout, so nested packages land at
    # tlx/scripts/<package>/ instead of being flattened into tlx/scripts/ (HARNESS-13).
    checked(m, ["rsync", "-z", "-aR", "-e", m.ssh_transport(), *harness_files(), m.remote("tlx/")],
            "harness upload", cwd=ROOT)
    remote_ok = False
    fallback_ok = False
    if third_party_from == "remote" and pushed:
        remote_ok, fallback_ok = _provision_remote_third_party(
            m, sha, java, rsync, tp, timings, errors,
            third_party_tests_only=third_party_tests_only, is_mainland=is_mainland)
    for t in jobs:
        t.join()
    if errors:
        raise InfraError("setup failed:\n" + "\n".join(errors))
    if not remote_ok and not third_party_tests_only and (bench or oracle or fallback_ok):
        # third_party/ is uploaded from the shared store of the main checkout (its
        # realpath) or from a failed remote fetch: apply the checked-out revision's
        # corpus/external/ overlays over it, as a fetch would (2026-10-09: a kraft
        # oracle lane ran the pre-fix cfg of its model).
        t0 = time.time()
        p = m.ssh("cd ~/tlx && python3 scripts/fetch-external.py --overlay-only", capture=True, step="external overlays")
        timings["external overlays"] = time.time() - t0
        for line in (p.stdout or "").splitlines():
            if line.strip():
                log(f"  | {line.strip()}")


# A remote job ends this long before the dead-man's switch shuts the
# instance down, so that its results can still be copied back.
FETCH_MARGIN_SECS = 300

# The exit status of a remote job stopped at its deadline (timeout(1)).
DEADLINE_RC = 124


def remote_deadline(m, now):
    """Seconds the next remote job of `m` may run (None: no limit known):
    until FETCH_MARGIN_SECS before the dead-man's switch (`m.dead_at`).
    Zero or less means no time is left: the caller must not start a job that
    could not copy its results back before the switch. (On 2026-10-07 a
    benchmark ran into the shutdown and every result on the instance was
    lost: bench mode copied them only at the end. A 60 s floor below the
    margin started exactly such a doomed job.)"""
    dead_at = getattr(m, "dead_at", None)
    if dead_at is None:
        return None
    return int(dead_at - FETCH_MARGIN_SECS - now)


def remote_start_script(cmd, token, deadline_at=None):
    """A replayable detached start, identified once per pass.

    The remote lock covers the job, and the ready marker is permanent for this
    token. An SSH failure after dispatch can replay this exact start without
    running a second benchmark or removing the first job's result files.
    Python's flock is available on all supported Linux images.
    """
    marker = f"verify-start-{token}.ready"
    program = f"""import fcntl, pathlib, subprocess, time
home = pathlib.Path.home()
with (home / 'verify.lock').open('w') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    ready = home / {marker!r}
    if ready.exists():
        raise SystemExit(0)
    (home / 'verify.rc').unlink(missing_ok=True)
    with (home / 'verify.out').open('w') as out:
        ready.touch()
        command = ['sh', '-c', {('. ' + ENV_FILE + '; ' + cmd)!r}]
        deadline_at = {deadline_at!r}
        remaining = None if deadline_at is None else int(deadline_at - time.time())
        if remaining is not None and remaining <= 0:
            code = {DEADLINE_RC}
        else:
            if remaining is not None:
                command = ['timeout', '--signal=TERM', '--kill-after=30', str(remaining) + 's'] + command
            code = subprocess.call(command, cwd=home / 'tlx', stdout=out, stderr=out)
    (home / 'verify.rc').write_text(str(code))
"""
    launcher = "python3 -c " + shlex.quote(program)
    return ("export TLX_CLOUD_HOST=1 PYTHONUNBUFFERED=1; J=$(command -v java) && export TLX_JAVA=$J; "
            f"if [ ! -e ~/{marker} ]; then (nohup sh -c {shlex.quote(launcher)} > ~/verify-start-{token}.log 2>&1 < /dev/null &); fi; "
            f"n=0; while [ ! -e ~/{marker} ] && [ $n -lt 500 ]; do sleep 0.1; n=$((n+1)); done; "
            f"test -e ~/{marker} || {{ cat ~/verify-start-{token}.log >&2; exit 1; }}")


@contextlib.contextmanager
def remote_output_stream(m, lines, remaining):
    """Bound the local SSH stream too, even if no output or EOF arrives."""
    child = subprocess.Popen(m.ssh_cmd() + [
        f"while [ ! -e ~/verify.out ]; do sleep 1; done; tail -n +{lines + 1} -f ~/verify.out & T=$!; "
        "while [ ! -e ~/verify.rc ]; do sleep 2; done; sleep 2; kill $T"],
        stdout=subprocess.PIPE, text=True, env=m.env)
    timer = threading.Timer(max(0, remaining), child.terminate)
    timer.daemon = True
    timer.start()
    try:
        yield child.stdout
    finally:
        timer.cancel()
        if child.poll() is None:
            child.terminate()
        try:
            child.wait(timeout=5)
        except subprocess.TimeoutExpired:
            child.kill()
            child.wait()
        close = getattr(child.stdout, "close", None)
        if close is not None:
            close()


def run_remote_verify(m, args, on_logdir=None, *, now=None, sleep=None):
    """Start verify.py detached on the instance, stream its output; returns (exit code, remote log dir).
    The job is stopped at `remote_deadline` (exit DEADLINE_RC), before the dead-man's switch;
    an already expired deadline (InfraError) starts nothing, so the instance is still released
    with the time left to fetch what earlier passes produced. `on_logdir` (a callback) is
    told the remote log directory as soon as the stream announces it, so a periodic copy can
    follow a still-running pass."""
    # `m.dead_at` is a wall-clock instant (t_launch + max_minutes), so the
    # default clock is time.time; `now`/`sleep` are injectable for tests (a
    # retry loop that reads time.time directly can only be tested with real
    # time). RetryClock carries both through one object.
    clock = RetryClock(time.time if now is None else now, sleep)
    secs = remote_deadline(m, clock.now())
    if secs is not None and secs <= 0:
        raise InfraError("no time left to start a remote job: the dead-man's switch is closer than the "
                         f"{fmt_secs(FETCH_MARGIN_SECS)} reserved for fetching its results back")
    if secs is not None:
        log(f"remote job deadline: {fmt_secs(secs)} (the dead-man's switch is {fmt_secs(m.dead_at - clock.now())} away)")
    cmd = " ".join(shlex.quote(a) for a in args)
    # (TLX_JAVA: the installed java, for the passes that run TLC; verify.py keeps it.)
    start = remote_start_script(cmd, uuid.uuid4().hex,
                                deadline_at=m.dead_at - FETCH_MARGIN_SECS if secs is not None else None)
    m.ssh(start, step="start detached verification pass",
          deadline=time.monotonic() + (secs if secs is not None else RESULT_TRANSFER_RETRY_SECS))
    lines = 0
    logdir = None
    # The remote job owns its exit code. A transport event cannot prove job
    # failure, even when streams repeatedly close immediately or SSH stays down
    # for hours. Reserve the final fetch before the instance's dead-man switch.
    dead_at = getattr(m, "dead_at", None)
    reconnect_until = (dead_at - FETCH_MARGIN_SECS if dead_at is not None
                       else clock.now() + RESULT_TRANSFER_RETRY_SECS)
    reconnects = 0
    while True:
        stream_start = clock.now()
        with remote_output_stream(m, lines, reconnect_until - clock.now()) as output:
            for line in output:
                lines += 1
                sys.stdout.write("  | " + line)
                sys.stdout.flush()
                if mm := re.match(r"logs: (\S+)", line):
                    logdir = mm.group(1)
                    if on_logdir is not None:
                        on_logdir(logdir)
        stream_secs = clock.now() - stream_start
        rc = m.ssh("cat ~/verify.rc 2>/dev/null || true", check=False, capture=True,
                   deadline=time.monotonic() + max(0, reconnect_until - clock.now()))
        if rc.returncode == 0 and rc.stdout.strip():
            code = int(rc.stdout.strip())
            if code == DEADLINE_RC and secs is not None:
                warning(f"the remote job was stopped at its deadline ({fmt_secs(secs)}), before the dead-man's switch")
            return code, logdir
        reconnects += 1
        if clock.now() >= reconnect_until:
            raise InfraError(f"ssh reconnect stopped for final result fetch before the dead-man's switch; "
                             f"instance {m.id}; reconnects: {reconnects}; "
                             f"{getattr(rc, 'ssh_diagnosis', 'provider state: not queried')}")
        access = getattr(m, "access", None)
        if access is not None and access.last_state in ("gone", "stopped"):
            raise InfraError(f"ssh reconnect stopped: provider state: {access.last_state}; reconnects: {reconnects}")
        warning(f"output stream ended early after {stream_secs:.0f}s, reconnecting "
                f"(attempt {reconnects}; ssh exit {rc.returncode})")
        clock.sleep(min(5, max(0, reconnect_until - clock.now())))


def fetch_bench_results(m, local_dir, quiet=False, deadline=None):
    """bench/ of the remote checkout (history/, ab results,
    machine.txt), the TLC -workers N cache and the run's output (`quiet`: the
    periodic best-effort copies; the final copies are required receipts, except
    the optional TLC cache, which may be absent)."""
    os.makedirs(local_dir, exist_ok=True)
    rsync = ["rsync", "-az", "-e", m.ssh_transport()]
    copy_back(m, rsync + [m.remote("tlx/bench/"), os.path.join(local_dir, "bench") + "/"], "bench results", quiet, deadline)
    # (Absent when no TLC -workers N ran: optional, so it never fails a run.)
    m.run(rsync + [m.remote("tlx/corpus/out/bench-tlc.json"), local_dir + "/"], check=False, capture_output=True)
    copy_back(m, rsync + [m.remote("verify.out"), os.path.join(local_dir, "bench.out")], "bench output", quiet, deadline)


def fetch_results(m, logdir, local_dir, quiet=False, deadline=None):
    """A pass's log directory and output back on this machine: the final copy
    is a required receipt, a periodic copy (`quiet`) keeps only what already
    arrived (`logdir` is None before the pass has announced one)."""
    os.makedirs(local_dir, exist_ok=True)
    rsync = ["rsync", "-az", "-e", m.ssh_transport()]
    if logdir:
        copy_back(m, rsync + [m.remote(f"{logdir}/"), local_dir + "/"], "log directory", quiet, deadline)
    copy_back(m, rsync + [m.remote("verify.out"), os.path.join(local_dir, "verify.out")], "run output", quiet, deadline)


# ------------------------------------------------------- bench result receipts
# HARNESS-06 and HARNESS-12: `scripts/bench.py track` decides what to record


def ubuntu_packages_script(sudo):
    """The Ubuntu package bootstrap shared by the Tencent and Aliyun images."""
    prefix = "sudo -E " if sudo else ""
    return ("set -e\nexport DEBIAN_FRONTEND=noninteractive NEEDRESTART_SUSPEND=1\n"
            "cloud-init status --wait >/dev/null 2>&1 || true\n"
            f"{prefix}apt-get -o DPkg::Lock::Timeout=600 update -qq >/dev/null\n"
            f"{prefix}apt-get -o DPkg::Lock::Timeout=600 install -y -qq git gcc clang make rsync python3 curl unzip xz-utils >/dev/null\n")


def ubuntu_java_script(sudo):
    """The headless JRE 21 install shared by the Tencent and Aliyun images."""
    prefix = "sudo -E " if sudo else ""
    return (f"{prefix}apt-get -o DPkg::Lock::Timeout=600 install -y -qq --no-install-recommends openjdk-21-jre-headless >/dev/null\n"
            "java -version 2>&1 | head -1\n")
