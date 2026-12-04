"""Measuring, judging and recording one local run of the benchmark suite.

`bench.py suite` runs here: the interleaved A/B samples, the history record, the
verdict and the retry, and the exit status the caller maps. The manifest, the
run selection and `--missing` matching are `benchmarking/suite.py`; the cloud
`track` and shard `merge` are `benchmarking/suite_track.py`.
"""
import contextlib
import json
import math
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from benchmarking import bench_budget
from benchmarking import machine as bench_machine
from benchmarking import runner
from benchmarking.legacy import ingest
from benchmarking.policy import redact
from benchmarking.records import instance_info, load_records
from benchmarking.report import compare_runs
from benchmarking.suite import (UNFINISHED, cost_indices, model_digests, target_arch, check_counts,
                                entries, estimate_entry_cost, filter_missing_entries, load_manifest,
                                mode_expect, order_entries_shortest_first, resolve_model,
                                sample_deviations, sample_record, slice_entries)
from cloud.cloud_common import VERDICT_EXITS
from tlxlib import ROOT, git, json_update
import tempdirs

# Exit statuses of `suite` and `track`: the verdict statuses a completed run
# produces, the one table `cloud_common` also reads before recording (HARNESS-12).
PASS, REGRESSION, INCONCLUSIVE = VERDICT_EXITS


# ---------------------------------------------------------------- measuring


def perf_instructions_available():
    """Whether `perf stat -e instructions:u` works here (Linux, permitted)."""
    if not shutil.which("perf"):
        return False
    with tempfile.NamedTemporaryFile() as f:
        p = subprocess.run(["perf", "stat", "-x,", "-e", "instructions:u", "-o", f.name, "--", "true"], capture_output=True)
        with open(f.name) as perf:
            return p.returncode == 0 and instructions_of(perf.read()) is not None


def instructions_of(text):
    """The instruction count of `perf stat -x,` output, or None."""
    for line in text.splitlines():
        f = line.split(",")
        if len(f) > 2 and f[2].startswith("instructions") and f[0].strip().isdigit():
            return int(f[0])
    return None


def measure_once(m, entry, exe, instr, env=None, slow=1.0, collect_native=False):
    """One run of tlx: the parsed result with wall/cpu/rss and instructions
    (None without perf). `slow` > 1 stretches the run by that factor (the
    forced-regression test hook: the extra time is slept and added to wall and
    cpu, as if the program were slower)."""
    args = runner.mode_args(entry["mode"], entry["workers"], m, exe=exe) + entry.get("args", [])
    wrap, path = (), None
    stats_tmp = tempdirs.TemporaryDirectory(prefix="tlx-native-stats-") if collect_native else None
    stats_path = os.path.join(stats_tmp.name, "stats.json") if stats_tmp else None
    if stats_path:
        args += ["-stats", f"json={stats_path}"]
    if instr:
        fd, path = tempfile.mkstemp(prefix="tlx-perf-")
        os.close(fd)
        wrap = ["perf", "stat", "-x,", "-e", "instructions:u", "-o", path, "--"]
    try:
        if entry.get("cgroup_mib"):
            from benchmarking.bench_disk import run_tlx
            r = run_tlx(m, exe, args, entry["timeout_s"], env or {}, cg_mib=entry["cgroup_mib"])
        else:
            r = runner.tlx(m, args, entry["timeout_s"], exe=exe, env=env, wrap=wrap)
        with open(path) if path else contextlib.nullcontext() as perf:
            r["instructions"] = instructions_of(perf.read()) if perf else None
        if stats_path and os.path.isfile(stats_path):
            from coverage import dynamic_report
            with open(stats_path) as f:
                native = dynamic_report(json.load(f))
            # Tracking needs bounded per-run summaries; the census driver owns
            # full function/region tables, which can be megabytes per model.
            fields = ('native_share', 'evaluations', 'fully_native', 'host_time_share',
                      'host_time_s', 'host_calls', 'search_thread_s_est')
            r['native_coverage'] = {k: native[k] for k in fields}
            r['native_coverage']['diagnostic'] = True
    finally:
        if stats_tmp:
            stats_tmp.cleanup()
        if path:
            os.unlink(path)
    if slow > 1 and r.get("result") != "timeout":
        extra = r["wall_s"] * (slow - 1)
        time.sleep(extra)
        r["wall_s"] = round(r["wall_s"] + extra, 3)
        r["cpu_s"] = round(r["cpu_s"] + extra, 3)
        if r.get("instructions"):
            r["instructions"] = int(r["instructions"] * slow)
    return r


def record_of(entry, rs, load, expect_check=True, warmups=(), *, cold_cache=False):
    """The history record (bench.py's format, plus rss/instructions) of the
    measured runs `rs` and the discarded warm-ups `warmups`: the aggregate (the
    times of `rs`, and the counts, result and compatibility of its last sample)
    plus `samples` and `warmups`, every completed run's own mode-contract fields.
    The mode contract is checked for each of them; a mismatch of an earlier run
    is reported next to the aggregate's, never erased by a later success."""
    walls = [r["wall_s"] for r in rs]
    last = rs[-1] if rs else {"result": "skipped"}
    rec = {
        "tool": "tlx", "tier": entry["size"], "model": entry["model"], "mode": entry["mode"], "workers": entry["workers"],
        "walls": walls, "min": min(walls) if walls else 0, "median": statistics.median(walls) if walls else 0,
        "cpu": [r.get("cpu_s") for r in rs], "rss_mib": [r.get("maxrss_mib") for r in rs],
        "instructions": [r.get("instructions") for r in rs],
        "distinct": last.get("distinct"), "generated": last.get("generated"), "depth": last.get("depth"),
        "compatibility": last.get("compatibility"),
        "result": last.get("result"), "load": load,
        "samples": [sample_record(r) for r in rs], "warmups": [sample_record(r) for r in warmups],
    }
    native = [r['native_coverage'] for r in warmups if r.get('native_coverage') and r.get('result') not in UNFINISHED]
    if native:
        rec['native_coverage'] = native[-1]
    if "cache" in last:
        rec["cache"] = last["cache"]
    if cold_cache:
        rec["variant"] = "cold"
    if entry.get("tlc_1w_s"):
        rec["tlc_1w_s"] = entry["tlc_1w_s"]
    rec.update(args=entry.get("args", []), category=entry.get("category", []), cgroup_mib=entry.get("cgroup_mib"),
               env=entry.get("env"))
    if expect_check and (rs or warmups):
        rec["count_problems"] = (check_counts(rec, mode_expect(entry, rec)) if rs else []) \
            + sample_deviations(entry, rs, warmups, last if rs else None)
    return rec


def measure_entry(m, entry, bins, repeat, instr, slow_for, *, budget=None, checkpoint=None,
                  isolate_cache=False, cold_cache=False):
    if cold_cache:
        records = _measure_entry(m, entry, bins, repeat, instr, slow_for,
                                 budget=budget, checkpoint=checkpoint, caches=None, cold_cache=True)
        for rec in records.values():
            rec.setdefault('cache', {'mode': 'cold-per-sample', 'initial_state': 'empty', 'warmup': False})
        return records
    from benchmarking.measurement import cache_environment
    with contextlib.ExitStack() as stack:
        caches = {name: stack.enter_context(cache_environment(isolate_cache, entry.get('env'), warmup=True))
                  for name, _ in bins}
        records = _measure_entry(m, entry, bins, repeat, instr, slow_for,
                                 budget=budget, checkpoint=checkpoint, caches=caches)
        for name, rec in records.items():
            rec['cache'] = caches[name][1]
        return records


def _measure_entry(m, entry, bins, repeat, instr, slow_for, *, budget=None, checkpoint=None,
                   caches, cold_cache=False):
    """Interleaved A/B samples; checkpoint each completed warmup or measured run."""
    budget = budget or bench_budget.current()
    # The entry's own environment (a pinned adaptive tier) is part of what is
    # measured, so the warm-up and every sample carry it.
    run_env = dict(entry.get("env") or {})
    warm_env = {"TLX_NATIVE_SYNC": "1", **run_env} if entry["mode"] != "interp" else (run_env or None)
    load0 = os.getloadavg()[0]
    res = {name: [] for name, _ in bins}
    warm = {name: [] for name, _ in bins}
    skipped = False
    stopped = None

    def sample(name, exe, round_number, warmup=False):
        nonlocal skipped, stopped
        key = entry['key'] + '#' + name
        if stopped:
            budget.skipped.append({'model': key, 'reason': stopped})
            print(f'SKIP {key}: {stopped}', flush=True)
            timeout = None
        else:
            timeout = budget.admit(key, entry['timeout_s'], estimate=entry.get('estimate_s') or entry.get('tlc_1w_s'))
        if timeout is None:
            skipped = True
            if checkpoint:
                checkpoint({'model': entry['model'], 'variant': name, 'round': round_number,
                            'warmup': warmup, 'result': 'skipped', 'reason': stopped or 'deadline'}, res)
            return
        limited = {**entry, 'timeout_s': timeout}
        if cold_cache:
            from benchmarking.measurement import cold_sample_environment
            with cold_sample_environment(entry.get('env')) as (sample_env, cache_meta):
                try:
                    r = measure_once(m, limited, exe, instr,
                                     env=sample_env or None,
                                     slow=slow_for(entry) if name == bins[-1][0] else 1.0,
                                     collect_native=False)
                except subprocess.TimeoutExpired as error:
                    r = {'result': 'timeout', 'wall_s': timeout, 'cpu_s': 0, 'error': str(error)}
            cache_info = dict(cache_meta)
        else:
            try:
                r = measure_once(m, limited, exe, False if warmup else instr,
                                 env=({**(warm_env or {}), **caches[name][0]} if warmup else caches[name][0]) or None,
                                 slow=slow_for(entry) if not warmup and name == bins[-1][0] else 1.0,
                                 collect_native=warmup)
            except subprocess.TimeoutExpired as error:
                r = {'result': 'timeout', 'wall_s': timeout, 'cpu_s': 0, 'error': str(error)}
            cache_info = caches[name][1]
        if r.get('result') in ('timeout', 'skipped'):
            stopped = 'sample timeout' if r['result'] == 'timeout' else 'deadline'
            skipped = True
        r['cache'] = cache_info
        budget.observe(key, r.get('wall_s', timeout))
        (warm if warmup else res)[name].append(r)
        print(f"sample {entry['model']} {name} {'warmup' if warmup else 'round ' + str(round_number)}: "
              f"{r.get('wall_s', 0):.3f}s {r.get('result')}", flush=True)
        if checkpoint:
            checkpoint({'model': entry['model'], 'variant': name, 'round': round_number,
                        'warmup': warmup, **r}, res)

    if not cold_cache:
        for name, exe in bins:
            sample(name, exe, 0, warmup=True)
    for i in range(repeat):
        for name, exe in bins if i % 2 == 0 else bins[::-1]:
            sample(name, exe, i + 1)
    load = [round(load0, 2), round(os.getloadavg()[0], 2)]
    records = {name: record_of(entry, rs, load, expect_check=(name == bins[-1][0]),
                               warmups=warm[name], cold_cache=cold_cache)
               for name, rs in res.items()}
    if skipped:
        for rec in records.values():
            rec.update(result='skipped', skipped=stopped or 'deadline', completed_samples=len(rec['walls']))
    return records



# ---------------------------------------------------------------- verdict


def judge(base_runs, runs, entries_done, skipped, compare):
    """The verdict of a run: count problems and timing regressions (naming
    models), inconclusive timings, skipped runs. `compare(ra, rb)` is
    bench.compare_runs. Returns a dict; outcome in PASS/BASELINE/REGRESSION/INCONCLUSIVE."""
    v = {"count_failures": [], "regressions": [], "inconclusive": [], "skipped": list(skipped), "improvements": []}
    for k, rec in sorted(runs.items()):
        if rec.get("count_problems"):
            v["count_failures"].append({"key": k, "problems": rec["count_problems"]})
    if base_runs:
        c = compare(base_runs, runs)
        rows = {r["key"]: r for r in c["rows"]}
        for k in c["regress"]:
            r = rows.get(k, {})
            v["regressions"].append({"key": k, "ratio": r.get("ratio"), "a": r.get("a"), "b": r.get("b"),
                                     **({"distinct": list(r["distinct"])} if "distinct" in r else {})})
        v["inconclusive"] = [{"key": k, "reasons": rows[k].get("reasons", [])} for k in c["inconclusive"]]
        v["improvements"] = c["better"]
        for key, rec in sorted(runs.items()):
            old = base_runs.get(key, {}).get('native_coverage', {}).get('native_share')
            new = rec.get('native_coverage', {}).get('native_share')
            if old is None or rec.get('result') in UNFINISHED:
                continue
            if new is None:
                v['inconclusive'].append({'key': key, 'reasons': ['missing dynamic native-share measurement']})
            elif new < old - 1e-6:
                v['regressions'].append({'key': key, 'metric': 'native_share', 'a': old, 'b': new})
    if v["count_failures"] or v["regressions"]:
        v["outcome"] = "REGRESSION"
    elif v["inconclusive"] or v["skipped"]:
        v["outcome"] = "INCONCLUSIVE"
    else:
        v["outcome"] = "PASS" if base_runs else "BASELINE"
    return v


def exit_status(verdict):
    return {"REGRESSION": REGRESSION, "INCONCLUSIVE": INCONCLUSIVE}.get(verdict["outcome"], PASS)


def commit_range(base, rev):
    """Commit hashes in base..rev; private backlog names stay in git history."""
    try:
        out = git("log", "--format=%h", "--no-decorate", f"{base}..{rev.split('-dirty')[0]}", check=False)
    except Exception:
        return []
    # Commit subjects may name a private backlog task ID, which tracked files
    # must not contain (the pre-commit hook refused a history file, 2026-10-07).
    # The policy is the production owner's, not a test module's (HARNESS-03).
    from benchmarking.policy import redact
    return [redact(l) for l in (out or "").splitlines() if l][:60]


def print_verdict(h, v):
    base = (h.get("base") or {}).get("commit")
    rev = h.get("commit") or "unknown"
    print(f"\nverdict: {v['outcome']}  ({(base + '..') if base else 'baseline, '}{rev}; {len(h['runs'])} runs on {h['machine']})")
    for f in v["count_failures"]:
        print(f"  COUNT MISMATCH {f['key']}: {'; '.join(f['problems'])}")
    for r in v["regressions"]:
        if r.get('metric') == 'native_share':
            print(f"  NATIVE COVERAGE REGRESSION {r['key']}: {100*r['a']:.4f}% -> {100*r['b']:.4f}%")
        if r.get("ratio") is not None:
            print(f"  REGRESSION {r['key']}: {r['a']:.2f}s -> {r['b']:.2f}s (x{r['ratio']:.2f})"
                  + (f", distinct {r['distinct'][0]} -> {r['distinct'][1]}" if r.get("distinct") else ""))
    for r in v["inconclusive"]:
        print(f"  inconclusive {r['key']}: {'; '.join(r['reasons'])}")
    for k in v["skipped"]:
        print(f"  skipped (time budget) {k}")
    if v["regressions"] and h.get("range"):
        print(f"commit range {base}..{rev}:")
        for l in h["range"]:
            print(f"  {l}")


# ---------------------------------------------------------------- the run


def _source_rel(path, root):
    try:
        return Path(path).resolve().relative_to(Path(root).resolve()).as_posix()
    except ValueError:
        return None


def _suite_out_path(a, *, rev, slice_spec, missing_only, records, root=ROOT, cold_cache=False):
    """Choose the history output path and protect prior records under `--missing`.

    `legacy.ingest` replaces a source file's canonical records atomically
    (HARNESS-18). Overwriting a history file that already owns records skipped
    by `--missing` would delete those records from `bench/records/`.
    """
    owned_sources = {(r.get("provenance") or {}).get("source") for r in records or ()}

    def occupied(path):
        rel = _source_rel(path, root)
        return os.path.exists(path) or (rel is not None and rel in owned_sources)

    if a.out:
        if missing_only and occupied(a.out):
            sys.exit(f"suite --missing refuses to overwrite existing history file {a.out} "
                     "(would drop previously ingested records); pass a fresh --out path")
        return a.out
    history_dir = (runner.HISTORY if Path(root).resolve() == Path(ROOT).resolve()
                   else os.path.join(root, "bench", "history"))
    cold_suffix = "-cold" if cold_cache else ""
    slice_suffix = f"-slice{slice_spec.replace('/', 'of')}" if slice_spec else ""
    stem = f"{rev or 'external'}{cold_suffix}{slice_suffix}"
    candidate = os.path.join(history_dir, f"{stem}.json")
    if not missing_only or not occupied(candidate):
        return candidate
    suffix = 1
    while True:
        candidate = os.path.join(history_dir, f"{stem}-missing-{suffix}.json")
        if not occupied(candidate):
            return candidate
        suffix += 1


def run_suite(a, *, resolve=None, man=None, root=ROOT):
    """`bench.py suite`. Returns the exit status. `resolve` (model id -> bench
    model dict) and `man` can be given by tests."""
    man = man or load_manifest(a.manifest)
    with_companion = getattr(a, "with_tlc_companion", False)
    isolate_cache = getattr(a, "isolate_cache", False)
    cold_cache = getattr(a, "cold_cache", False)
    missing_only = getattr(a, "missing", False)
    slice_spec = getattr(a, "slice", "") or ""
    bin_rev = getattr(a, "bin_rev", "") or ""
    instance_type = getattr(a, "instance_type", "") or ""
    dry_run = getattr(a, "dry_run", False)

    if cold_cache and isolate_cache:
        sys.exit("suite: --cold-cache and --isolate-cache are mutually exclusive")
    if cold_cache and with_companion:
        sys.exit("suite: --cold-cache cannot be combined with --with-tlc-companion")
    if bin_rev and not a.bin and not dry_run:
        sys.exit("--bin-rev requires --bin (or --dry-run for planning)")
    if missing_only and a.bin and not bin_rev:
        sys.exit("suite --missing with --bin requires --bin-rev")
    if slice_spec:
        try:
            bench_budget.parse_slice(slice_spec)
        except ValueError as e:
            sys.exit(str(e))

    es = entries(man, a.sizes, a.models, getattr(a, "modes", ""), getattr(a, "pin_adapt", ""),
                 with_tlc_companion=with_companion, workers=getattr(a, "workers", ""))
    if not es:
        sys.exit("no benchmark runs selected")

    from benchmarking.records import instance_info, load_records
    actual_info = instance_info(bench_machine.machine_desc())
    actual_instance = actual_info["type"]
    target_instance = instance_type or actual_instance
    if instance_type and not dry_run and instance_type != actual_instance:
        sys.exit("suite --instance-type differs from this host; pass --dry-run for planning or run on the target instance")

    records = load_records(root)
    runner_commit = bench_machine.git_commit()
    target_rev = (bin_rev or None) if a.bin else (bin_rev or runner_commit)
    if missing_only:
        model_ids = list(dict.fromkeys(e["model"] for e in es))
        digests = model_digests(model_ids, resolve=resolve, stage=not dry_run, dry_run=dry_run, root=root)
        instance_arch = target_arch(target_instance, actual_info, records)
        target_tlc_version = bench_machine.tla2tools_info().get("revision")
        es, satisfied = filter_missing_entries(
            es, records, revision=target_rev, instance_type=target_instance, digests=digests,
            with_tlc_companion=with_companion, isolate_cache=isolate_cache,
            cold_cache=cold_cache,
            instance_arch=instance_arch, tlc_version=target_tlc_version)
        print(f"suite --missing: {len(es)} missing run(s) ({satisfied} satisfied) "
              f"for {target_rev or 'unknown'} on {target_instance or 'unknown'}", flush=True)
        if not es:
            return PASS

    if slice_spec:
        es = slice_entries(es, slice_spec, records=records)
        if not es:
            print(f"suite --slice {slice_spec}: 0 runs in slice", flush=True)
            return PASS

    es = order_entries_shortest_first(es, records=records)
    if dry_run:
        tlx_walls, tlc_walls = cost_indices(records)
        header = f"suite --dry-run: {len(es)} run(s)" + (f" (slice {slice_spec})" if slice_spec else "")
        print(header, flush=True)
        for e in es:
            est = estimate_entry_cost(e, tlx_walls=tlx_walls, tlc_walls=tlc_walls)
            extra = (" " + " ".join(e["args"])) if e.get("args") else ""
            print(f"  {e['key']}  est={est:.1f}s{extra}", flush=True)
        return PASS

    out = _suite_out_path(a, rev=target_rev, slice_spec=slice_spec,
                          missing_only=missing_only, records=records, root=root,
                          cold_cache=cold_cache)
    resolve = resolve or (lambda mid: resolve_model(mid))
    slow = {}
    for s in a.inject_slow or []:
        k, _, f = s.rpartition("=")
        slow[k] = float(f)
    slow_for = lambda e: next((f for k, f in slow.items() if k in e["model"]), 1.0)
    cleanup = None
    if a.bin:
        binary = os.path.abspath(a.bin)
    else:
        cleanup = runner.build_release("tlx-bench-")
        binary = cleanup.__enter__()
    try:
        return _run_suite(a, resolve, es, binary, slow_for, out=out, root=root)
    finally:
        if cleanup:
            cleanup.__exit__(None, None, None)


def _run_suite(a, resolve, es, binary, slow_for, *, out=None, root=ROOT):
    base_bin = os.path.abspath(a.base_bin) if a.base_bin else None
    bins = ([("base", base_bin)] if base_bin else []) + [("new", binary)]
    instr = perf_instructions_available() and not a.no_instructions
    runner_commit = bench_machine.git_commit()
    bin_rev = getattr(a, "bin_rev", "") or ""
    rev = (bin_rev or None) if a.bin else runner_commit
    slice_spec = getattr(a, "slice", "") or ""
    cold_cache = getattr(a, "cold_cache", False)
    cold_suffix = "-cold" if cold_cache else ""
    slice_suffix = f"-slice{slice_spec.replace('/', 'of')}" if slice_spec else ""
    out = out or a.out or os.path.join(runner.HISTORY, f"{rev or 'external'}{cold_suffix}{slice_suffix}.json")
    h = {"suite": True, "tla2tools": bench_machine.tla2tools_info(), "commit": rev,
         "date": time.strftime("%Y-%m-%d %H:%M:%S"), "machine": bench_machine.machine_desc(),
         "instructions": instr, "repeat": a.repeat, "sizes": a.sizes, "runs": {},
         "judgement": {"threshold": a.threshold, "max_noise": a.max_noise, "min_delta": a.min_delta}}
    if a.bin:
        h["bin"] = binary
        h["runner_commit"] = runner_commit
        if bin_rev:
            h["bin_revs"] = {"new": bin_rev}
    if slice_spec:
        h["slice"] = slice_spec
    base = {"commit": a.base_rev or "unknown", "runs": {}} if base_bin else None
    if base:
        h["base"] = base
    deadline = time.time() + a.max_minutes * 60 if a.max_minutes else None
    inherited = bench_budget.current().remaining()
    limits = ([deadline] if deadline is not None else []) + ([time.time() + inherited] if math.isfinite(inherited) else [])
    budget = bench_budget.Budget(deadline_at=min(limits) if limits else None)
    h["samples"] = []
    skipped = []

    def save():
        h["budget"] = {"skipped": budget.skipped}
        os.makedirs(os.path.dirname(out) or ".", exist_ok=True)
        json_update(out, lambda _: h)

    print(f"suite on {h['machine']}: {len(es)} runs, {a.repeat} repeats, "
          f"{'A/B against ' + base['commit'] if base else 'baseline (no previous revision)'}"
          f"{', instructions via perf' if instr else ''}", flush=True)
    def measure(e, m, repeats):
        def checkpoint(sample, samples):
            h['samples'].append({'entry': e['key'], **sample})
            for name, rs in samples.items():
                target = h['runs'] if name == 'new' else base['runs']
                if rs:
                    target[e['key']] = record_of(e, rs, [], expect_check=name == 'new', cold_cache=cold_cache)
            save()
        return measure_entry(m, e, bins, repeats, instr, slow_for, budget=budget, checkpoint=checkpoint,
                             isolate_cache=getattr(a, "isolate_cache", False), cold_cache=cold_cache)

    for e in es:
        if budget.remaining() <= 0:
            skipped.append(e["key"])
            continue
        m = resolve(e["model"])
        recs = measure(e, m, a.repeat)
        if any(r.get("skipped") for r in recs.values()):
            skipped.append(e["key"])
        from benchmarking.baselines import content_digest
        recs["new"]["content_digest"] = content_digest(m) if m.get("tla") and m.get("cfg") else None
        recs["new"]["tlc_version"] = h["tla2tools"].get("revision")
        h["runs"][e["key"]] = recs["new"]
        if base:
            base["runs"][e["key"]] = recs["base"]
        show(e, recs)
        save()
    compare = lambda ra, rb: compare_runs(ra, rb, metric="wall", threshold=a.threshold, max_noise=a.max_noise, min_delta=a.min_delta,
                                                  distinct_success_only=True)
    v = judge(base["runs"] if base else None, h["runs"], es, skipped, compare)
    # Retry once what is inconclusive or regressed (a noisy sample or a one-off
    # slow run), with two more repeats; the retry's samples are final.
    retry = sorted({r["key"] for r in v["regressions"] if r.get("ratio") is not None} | {r["key"] for r in v["inconclusive"]} - set(skipped))
    if base and retry:
        print(f"\nretrying {len(retry)} run(s) with {a.repeat + 2} repeats: {', '.join(retry)}", flush=True)
        for e in es:
            if e["key"] in retry and budget.remaining() > 0:
                recs = measure(e, resolve(e["model"]), a.repeat + 2)
                if any(r.get("skipped") for r in recs.values()):
                    skipped.append(e["key"])
                from benchmarking.baselines import content_digest
                m = resolve(e["model"])
                recs["new"]["content_digest"] = content_digest(m) if m.get("tla") and m.get("cfg") else None
                recs["new"]["tlc_version"] = h["tla2tools"].get("revision")
                h["runs"][e["key"]], base["runs"][e["key"]] = recs["new"], recs["base"]
                show(e, recs)
        v = judge(base["runs"], h["runs"], es, skipped, compare)
        v["retried"] = retry
    h["verdict"] = v
    h["range"] = commit_range(base["commit"], rev) if base and base["commit"] != "unknown" and rev else []
    save()
    print_verdict(h, v)
    ingest(out, root=root)
    print(f"recorded in {os.path.relpath(out, root)}")
    return exit_status(v)


def show(e, recs):
    new, base = recs["new"], recs.get("base")
    line = f"{e['key']:<86} min {new['min']:8.2f}s cpu {min((c or 0 for c in new['cpu']), default=0):8.2f}s {new['result']} {new['distinct']}"
    if base:
        line += f"  base {base['min']:8.2f}s  x{new['min'] / base['min'] if base['min'] else float('nan'):.3f}"
    if new.get("count_problems"):
        line += "  COUNT MISMATCH: " + "; ".join(new["count_problems"])
    print(line, flush=True)
