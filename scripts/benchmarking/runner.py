"""The runners and history-file helpers every bench pass shares.

`scripts/bench.py` used to own these and the subcommand passes in
`benchmarking/commands/` reached them back through the entry point, which made
`bench` and the passes one import cycle (`scripts/check_imports.py`,
HARNESS-03) and made a pass load a second module identity of the entry point. The
helpers live here so that a pass, a driver or a test imports a library: this
module imports no entry point and no pass.

What belongs here is one run of a tool (tlx or TLC) with its measured cost, and
the `bench/history` naming a pass writes it under. Anything that decides what to
measure stays with the pass that decides it.
"""
import json
import os
import re
import shutil
import sys

from benchmarking import bench_budget
from benchmarking import machine as bench_machine
from benchmarking import measurement as bench_measure
from benchmarking import models as bench_models
import tempdirs
from tlxlib import ROOT, build_tlx, interp_args, run_proc

#: Where a runner's raw output lives (`bench.py run`, `tlcbase`, `suite`,
#: `scale`, `disk`, ...). Committed beside the rows it produced, so
#: `bench.py report --check` can re-derive them.
HISTORY = os.path.join(ROOT, "bench", "history")

#: A discarded run that builds the C library synchronously, so that the timed
#: runs after it find it in the cache.
WARMUP_ENV = {"TLX_NATIVE_SYNC": "1"}


def read_json(path, default=None):
    """The JSON of `path`, or `default` when it is absent; the handle is always
    closed (an unclosed `open()` is a ResourceWarning, and the drivers escalate
    warnings to errors)."""
    try:
        with open(path) as stream:
            return json.load(stream)
    except FileNotFoundError:
        return default


def tlx_cmd(m, args, exe=None):
    """The argv of one tlx run of model `m` (binary `exe`, default
    target/release/tlx), after checking that the binary is not stale."""
    binary = exe or bench_machine.TLX
    bench_machine.require_fresh(binary)
    return bench_measure.check_argv(binary, m, args)


@bench_budget.model_pass
def tlx(m, args, timeout, exe=None, env=None, wrap=(), raw=False):
    """One run of tlx (binary `exe`, default target/release/tlx; extra
    environment `env`): the parsed result with wall and CPU time and the
    peak resident memory (MiB). `wrap`: a command prefix (e.g. perf stat).

    `raw`: also keep the child's exact output and exit code under `raw`, for a
    run whose parsed verdict alone would hide a crash (bpa-abi: an exit-101
    panic printed `unknown/None` and looked like a missing performance sample).
    The child runs with `rusage=True`, which folds its stderr into stdout, so
    `output` is the whole stream and `stderr` is kept only for callers that do
    not use rusage."""
    # (A model that writes files gets a scratch copy of its spec directory.)
    exe = bench_measure.binary_path(exe)
    with bench_measure.staged_run(m, "tlx-bench-") as (m, cwd, _):
        p = run_proc([*wrap, *tlx_cmd(m, args, exe)], timeout, cwd=cwd, env=bench_measure.measured_env(env),
                     rusage=True, raise_timeout=False, start_new_session=True)
        # (The child's own deadline result: a run killed by anything else - the
        # OOM killer - is not a timeout, and a run that failed at its own pace
        # after the deadline is not one either.)
        r = bench_measure.result_of(p, timeout)
        if raw:
            r["raw"] = {"output": p.stdout, "stderr": p.stderr, "exit": p.returncode}
    ru = p.rusage
    r["cpu_s"] = bench_measure.cpu_seconds(ru)
    r["maxrss_mib"] = bench_measure.rss_mib(ru)
    return r


@bench_budget.model_pass
def _collect_tlc(m, workers, timeout):
    """One run of TLC on model `m` with `workers` (and the model's simulation
    flags, seed 1): the parsed result with wall and CPU time and peak RSS.

    The CPU time and peak RSS are this child's own wait4 usage. A process-wide
    RUSAGE_CHILDREN delta around the call would fold in every other child
    reaped meanwhile, and bench_ttfr runs its lanes in parallel (HARNESS-09)."""
    from tlc import tlc_cmd
    args = ["-config", m["cfg"], "-workers", str(workers)]
    if m.get("flags"):
        args += m["flags"] + ["-seed", "1"]
    args += bench_models.oracle_tlc_args(m)
    spec = os.path.abspath(m["tla"])
    with bench_measure.staged_tlc_run(m) as (cwd, module):
        cmd = tlc_cmd(spec, args, m.get("features") or (), module=module)
        p = run_proc(cmd, timeout, cwd=cwd, rusage=True, raise_timeout=False, start_new_session=True)
    r = bench_measure.result_of(p, timeout)
    if not p.timed_out:
        # (This child's own CPU and peak RSS; a timed-out run is recorded
        # without them, as before: the record's usage is unmeasured rather
        # than a partial number.)
        r["cpu_s"] = bench_measure.cpu_seconds(p.rusage)
        r["maxrss_mib"] = bench_measure.rss_mib(p.rusage)
    return r


def tlc(m, workers, timeout):
    """One TLC run of model `m`, cached under the baseline key."""
    from benchmarking.baselines import cached_tlc
    return cached_tlc(m, workers, lambda: _collect_tlc(m, workers, timeout))


def mode_args(mode, workers, m, exe=None):
    """Select the execution tier, including older A/B binaries."""
    a = ["-workers", str(workers)]
    if mode == "compile":
        a.append("-compile")
    elif mode == "tlc":
        a.append("-tlc")
    elif mode == "interp":
        a += interp_args(exe or bench_machine.TLX)
    return a + bench_models.bench_flags(m)


def _lane_file(name):
    """Per-slice TLC baseline file, named `<baseline>-lane<slice>.json`."""
    return bool(re.search(r"-lane[^/]*\.json$", name))


def history_path(x):
    """The history file `x` names: a path, or a name under `HISTORY`."""
    if os.path.exists(x):
        return x
    p = os.path.join(HISTORY, f"{x}.json")
    if os.path.exists(p):
        return p
    cands = sorted(f for f in os.listdir(HISTORY) if f.startswith(x)) if os.path.isdir(HISTORY) else []
    # A baseline may exist both as its canonical file and as per-slice lane files
    # (`tlc-<ver>-lane<s>.json`). Prefer the canonical file, but never guess
    # between lanes: several lane files matching one name stay an error.
    primary = [f for f in cands if not _lane_file(f)]
    cands = primary or cands
    if len(cands) == 1:
        return os.path.join(HISTORY, cands[0])
    sys.exit(f"no (unique) history file for {x}")


def build_release(prefix):
    """build_tlx of the release binary (benchmarks never use the fast profile).
    cloud_verify.py --bench runs this file with an older revision's tlxlib,
    whose build_tlx has no `profile` and builds release by default."""
    try:
        return build_tlx(profile="release", prefix=prefix)
    except TypeError:
        return build_tlx(prefix=prefix)


def wait_builds(cache):
    """Wait for the C builds still running in TLX_CACHE directory `cache`
    (started by a tlx run that has exited): each holds the advisory lock of
    its slot's build.lock (tlx-native/src/build.rs)."""
    import fcntl
    for d, _, files in os.walk(cache):
        if "build.lock" in files:
            with open(os.path.join(d, "build.lock"), "a") as f:
                fcntl.flock(f, fcntl.LOCK_EX)
                fcntl.flock(f, fcntl.LOCK_UN)


def tlx_cold(m, args, timeout, exe=None, env=None):
    """One run of tlx with an empty TLX_CACHE (as a user's first run), then
    waiting for its background C build outside the measured time."""
    cache = tempdirs.mkdtemp(prefix="tlx-bench-cold-")
    try:
        r = tlx(m, args, timeout, exe=exe, env={**(env or {}), "TLX_CACHE": cache})
        wait_builds(cache)
    finally:
        shutil.rmtree(cache, ignore_errors=True)
    return r


def finish_bench(result):
    """The exit status of a bench pass: its own result, or whether the shared
    budget refused or failed a run."""
    return result or int(bool(bench_budget.current().failures or bench_budget.current().skipped))
