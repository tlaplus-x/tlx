"""The TLC baseline library: measured TLC runs keyed in the record store.

`bench.py tlcbase`, `tlcbase-merge` and `tlcbase-report` are the passes
(`benchmarking/commands/tlcbase.py`); the measurement, the slice planner and the
baseline lookup they share with `bench.py scale`/`ab`/`report` live here. This
module imports no entry point and no pass (HARNESS-03).
"""
import os, re, shutil, sys

from benchmarking import bench_budget
from benchmarking import machine as bench_machine, models as bench_models
from benchmarking import measurement as bench_measure
from benchmarking.runner import history_path, read_json
from tlc import parse
from tlxlib import TLC_JVM_DEFAULT_HEAP, heap_pinned, run_proc


# ---- TLC baseline (tlcbase): TLC measured once per machine type, reused as
# the TLC side of table/report/ab (--tlc-baseline FILE).

TLCBASE_KIND = "tlc-baseline"
# TLC prints "Finished in <ms>ms" with this property (human-readable minutes and
# seconds otherwise); it changes nothing else.
TLC_MS_PROP = "-Dtlc2.TLC.asMilliSeconds=true"
DEFAULT_TIMEOUT_S = 1800


def manifest_timeouts():
    """Map suite model ids to their manifest `timeout_s`, or {} if manifest is absent."""
    from benchmarking.suite import SUITE, load_manifest
    if not os.path.isfile(SUITE):
        return {}
    return {m["id"]: m["timeout_s"] for m in load_manifest(SUITE)["models"]}


def model_timeout(mid, explicit_timeout, suite_timeouts=None):
    """Per-model TLC timeout: explicit --timeout, else manifest timeout_s, else 1800s."""
    if explicit_timeout is not None:
        return explicit_timeout
    if suite_timeouts is None:
        suite_timeouts = manifest_timeouts()
    return suite_timeouts.get(mid, DEFAULT_TIMEOUT_S)


def classify_baseline(entry, *, timeout, min_repetitions=1):
    """Classify a stored TLC baseline entry for `tlcbase --missing`.

    Returns `'satisfied'` (reusable with >= `min_repetitions` samples),
    `'bounded-timeout'` (stored timeout whose measured `wall_s >= timeout`),
    `'tlc-error'` (stored non-reusable `error`), or `'unmeasured'`.
    """
    from benchmarking.baselines import completed_repetitions, reusable
    if entry is None:
        return "unmeasured"
    if reusable(entry):
        return "satisfied" if completed_repetitions(entry) >= min_repetitions else "unmeasured"
    m = entry["measurement"]
    result = (m.get("counts") or {}).get("result")
    if result == "timeout":
        wall = (m.get("metrics") or {}).get("wall_s") or 0
        return "bounded-timeout" if wall >= timeout else "unmeasured"
    if result == "error":
        return "tlc-error"
    return "unmeasured"




def workers_list(s):
    return [int(w) for w in str(s).split(",") if w.strip()]




def tlcbase_models(a):
    """The models of a baseline run: {id: model}, every model of the oracle
    (corpus/out/tlc.json) plus, unless --no-large, the large tier (manifest
    runtime --large-min..--large-max seconds, no oracle results), narrowed by
    --models / --filter and --slice."""
    import corpus
    requested = a.models.split(",") if a.models else []
    if getattr(a, "missing", False) and not requested:
        from benchmarking.suite import load_manifest
        requested = [m["id"] for m in load_manifest()["models"] if not a.no_large or m["size"] in ("small", "medium")]
    d = bench_models.oracle(requested)
    for mid in requested:
        if mid not in d:
            try:
                d.update(bench_models.scale_models([mid]))
            except (SystemExit, KeyError):
                pass
    if requested and not a.models:
        d = {k: v for k, v in d.items() if k in requested}
    ms = {k: {**m, "source": "corpus"} for k, m in d.items()}
    if not a.no_large:
        for m in corpus.models(a.large_max, a.large_min):
            ms.setdefault(m["id"], {**m, "source": "large", "tlc": {}})
    if a.models:
        keys = [k.strip() for k in a.models.split(",") if k.strip()]
        missing = [k for k in keys if k not in ms]
        if missing:
            sys.exit(f"unknown model(s): {', '.join(missing)}")
    else:
        keys = sorted(ms)
    keys = [k for k in keys if a.filter in k]
    if a.slice:
        try:
            i, n = bench_budget.parse_slice(a.slice)
        except ValueError as e:
            sys.exit(str(e))
        timeout = a.timeout if a.timeout is not None else DEFAULT_TIMEOUT_S
        suite_timeouts = None if a.timeout is not None else manifest_timeouts()
        keys = tlcbase_slices({k: ms[k] for k in keys}, n, timeout, workers_list(a.workers),
                              timeouts=suite_timeouts)[i - 1]
    return {k: ms[k] for k in keys}



def tlcbase_estimate(m, timeout, workers):
    """Expected seconds of a model's baseline runs (for balancing slices):
    the oracle's 1-worker wall time times 1.5 (the cloud core is slower) or,
    without one, 3× the manifest runtime; a quarter of that (at least 1.5s
    of JVM start-up) for each multi-worker run; each capped at the timeout."""
    import corpus
    w = (m.get("tlc") or {}).get("wall_s")
    one = min(timeout, 1.5 * w if w else 3 * corpus.secs(m.get("runtime")))
    return sum(one if n == 1 else min(timeout, max(1.5, one / 4)) for n in workers)



def tlcbase_slices(ms, n, timeout, workers, *, timeouts=None):
    """`ms` ({id: model}) split into `n` lists of about equal estimated time
    (longest first onto the least loaded slice; deterministic), each in id
    order."""
    def est(k):
        t = timeouts.get(k, timeout) if timeouts else timeout
        return tlcbase_estimate(ms[k], t, workers)
    return bench_budget.balance_slices(ms, n, est)



def measured_jvm_options(jvm_extra=(), default_heap=True):
    """The JVM options of a measured TLC run: `jvm_extra`, plus the request for
    the JVM's default heap when the caller pinned no heap and `default_heap`.
    Every measured TLC run wants the default heap (the oracle's method); only a
    driver that measures a specific heap (bench.py scale/ab) pins one, and then
    its `-Xmx` is what the run and its baseline key are about."""
    opts = list(jvm_extra)
    if default_heap and not heap_pinned(opts):
        opts.append(TLC_JVM_DEFAULT_HEAP)
    return opts


@bench_budget.model_pass



def _collect_tlc_measured(m, workers, timeout, jvm_extra=(), default_heap=True):
    """One TLC run of the baseline, as the oracle runs TLC (scripts/tlc.py:
    same JVM options and TLC flags; the model's simulation flags with seed 1)
    plus TLC's own run time in milliseconds: the parsed result with process
    wall time, TLC's "Finished in" time (finished_s), CPU time (user+sys of
    the JVM), peak RSS and TLC's description of its memory, fingerprint set
    and queue (tlc_memory). A run killed at `timeout` has result "timeout"
    and its last progress report under "at_timeout". `jvm_extra`: further
    JVM options (e.g. -Xmx; it wins over `default_heap`)."""
    from tlc import metadir, tlc_cmd
    args = (["-config", m["cfg"], "-workers", str(workers)] + bench_models.bench_flags(m)
            + bench_models.oracle_tlc_args(m))
    load0 = os.getloadavg()[0]
    spec = os.path.abspath(m["tla"])
    with bench_measure.staged_tlc_run(m) as (cwd, module):
        cmd = tlc_cmd(spec, args, m.get("features") or (), module=module,
                      jvm_extra=[TLC_MS_PROP, *measured_jvm_options(jvm_extra, default_heap)])
        p = run_proc(cmd, timeout, cwd=cwd, rusage=True, raise_timeout=False, start_new_session=True)
        wall, text, ru = p.wall, p.stdout, p.rusage
    # (A killed JVM leaves its states directory behind; the next run starts afresh anyway.)
    shutil.rmtree(metadir(), ignore_errors=True)
    r = parse(text, wall, p.returncode)
    if p.timed_out:
        partial = {x: r[x] for x in ("generated", "distinct", "left", "depth", "init") if x in r}
        r = {"result": "timeout", "wall_s": r["wall_s"], "exit": r["exit"], **({"at_timeout": partial} if partial else {})}
    if mm := re.search(r"Finished in (\d+)ms at", text):
        r["finished_s"] = int(mm.group(1)) / 1000
    if mm := re.search(r"workers? on \d+ cores with (.*?) \[pid: \d+\] \((.*)\)", text):
        # (e.g. "2048MB heap and 2048MB offheap memory; Linux ..., MSBDiskFPSet, DiskStateQueue")
        r["tlc_memory"] = f"{mm.group(1)}; {mm.group(2)}"
    r["cpu_s"] = bench_measure.cpu_seconds(ru)
    r["maxrss_mib"] = bench_measure.rss_mib(ru)
    r["load"] = [round(load0, 2), round(os.getloadavg()[0], 2)]
    return r



def tlc_measured(m, workers, timeout, jvm_extra=(), default_heap=True, *, repetitions=1, min_repetitions=1):
    """One measured TLC run, cached under the baseline key.

    `jvm_extra` is the heap/direct-memory the caller asked for, and it is what
    the key commits to: no `-Xmx` means the JVM's default heap (the collected
    baselines' method), so a run measured with a pinned heap can never satisfy
    a default-heap key (the marker `measured_jvm_options` adds is deliberately
    outside the digest)."""
    from benchmarking.baselines import cached_tlc
    keyed = {**m, "measurement_constraints": list(jvm_extra)} if jvm_extra else m
    return cached_tlc(keyed, workers,
                      lambda: _collect_tlc_measured(m, workers, timeout, jvm_extra, default_heap),
                      repetitions=repetitions, min_repetitions=min_repetitions)




def load_tlc_baseline(x):
    """A TLC baseline file (path or bench/history name prefix): (header,
    {(model, workers): run})."""
    h = read_json(history_path(x))
    if h.get("kind") != TLCBASE_KIND:
        sys.exit(f"{x} is not a TLC baseline file (bench.py tlcbase)")
    runs = {(k, int(w)): r for k, m in h.get("models", {}).items() for w, r in m.get("runs", {}).items()}
    cpu = bench_machine.cpu_model()
    if cpu and cpu not in (h.get("machine") or ""):
        print(f"warning: the TLC baseline was measured on {h.get('machine')}; this machine is {bench_machine.machine_desc()}", file=sys.stderr)
    return h, runs



def tlc_mismatch(rec, w):
    """How a baseline model's `w`-worker run differs from the oracle, or ''.
    Simulations: the result only; violations with several workers: result
    and violated name (the counts depend on the workers' interleaving); else
    also distinct, generated and depth."""
    r, o = rec.get("runs", {}).get(str(w)), rec.get("oracle")
    if not r or not o or r.get("result") == "timeout" or o.get("result") in (None, "error"):
        return ""
    keys = ["result"] if rec.get("flags") else ["result", "violated"] + (["distinct", "generated", "depth"] if w == 1 or r.get("result") == "success" else [])
    return ", ".join(f"{x} {o.get(x)} -> {r.get(x)}" for x in keys if o.get(x) != r.get(x))
