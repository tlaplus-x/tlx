"""`bench.py tlcbase`, `tlcbase-merge` and `tlcbase-report`: the TLC baseline passes.

`benchmarking/cli.py` owns the parser and `scripts/bench.py` dispatches; the
measurement, slice planner and baseline lookup they use have one library owner,
`benchmarking/tlcbase.py`, which they import directly. This pass owns only the
command surfaces and the reports they print (CODE-03)."""

import json, os, sys, time

from benchmarking import machine as bench_machine
from benchmarking.records import COMPLETE, evidence_of
from benchmarking import runner
from benchmarking.tlcbase import (DEFAULT_TIMEOUT_S, TLCBASE_KIND, TLC_MS_PROP, classify_baseline, load_tlc_baseline,
                                  manifest_timeouts, model_timeout, tlc_measured, tlc_mismatch, tlcbase_models,
                                  workers_list)
from tlxlib import ROOT, TP


def metric_text(value, width=8, precision=2):
    """Keep missing resource observations visibly unavailable."""
    return f"{value:{width}.{precision}f}" if value is not None else f"{'n/a':>{width}}"


def accepted_timing(run):
    return run.get('result') in COMPLETE and not run.get('count_problems') and run.get('wall_s') is not None


def cmd_tlcbase(a):
    from benchmarking import baselines
    from tlc import JVM_OPTS
    ws = workers_list(a.workers)
    ms = tlcbase_models(a)
    suite_timeouts = {} if a.timeout is not None else manifest_timeouts()
    min_reps = getattr(a, "min_repetitions", 1)
    retry_incomplete = getattr(a, "retry_incomplete", False)
    reps = max(getattr(a, "tlc_repetitions", 1), min_reps)
    selected = None
    if a.missing:
        from benchmarking.records import instance_info
        version = bench_machine.tla2tools_info().get("revision") or bench_machine.tla2tools_info().get("short")
        actual_instance = instance_info(bench_machine.machine_desc())["type"]
        instance = getattr(a, "instance_type", "") or actual_instance
        if a.collect and instance != actual_instance:
            sys.exit("baseline collection instance differs from --instance-type; collect on the target cloud instance")
        unmeasured, bounded_timeouts, tlc_errors = [], [], []
        for k, m in ms.items():
            target_timeout = model_timeout(k, a.timeout, suite_timeouts)
            for w in ws:
                b = baselines.stored_baseline(m, w, version=version, instance=instance)
                status = classify_baseline(b, timeout=target_timeout, min_repetitions=min_reps)
                if status == "unmeasured":
                    unmeasured.append((k, w))
                elif status == "bounded-timeout":
                    bounded_timeouts.append((k, w))
                elif status == "tlc-error":
                    tlc_errors.append((k, w))
        if retry_incomplete:
            wanted = set(unmeasured) | set(bounded_timeouts) | set(tlc_errors)
            to_collect = [(k, w) for k in ms for w in ws if (k, w) in wanted]
        else:
            to_collect = unmeasured
        for k, w in to_collect:
            print(f"missing/stale: {k} {w}w TLC {version} {instance}")
        summary = f"{len(unmeasured)} unmeasured/stale, {len(bounded_timeouts)} bounded-timeout, {len(tlc_errors)} tlc-error"
        if retry_incomplete:
            print(f"{len(to_collect)} baseline keys to collect ({summary}; --retry-incomplete)")
        else:
            print(summary)
        selected = set(to_collect)
        if not a.collect or not selected:
            return
    name = f"tlc-{bench_machine.tla2tools_info().get('short') or 'unknown'}" + (f"-slice{a.slice.replace('/', 'of')}" if a.slice else "")
    out = a.out or os.path.join(runner.HISTORY, name + ".json")
    h = runner.read_json(out, {})
    if h and h.get("kind") != TLCBASE_KIND:
        sys.exit(f"{out} is not a TLC baseline file")
    header_timeout = (a.timeout if a.timeout is not None
                      else max((model_timeout(k, None, suite_timeouts) for k in ms), default=DEFAULT_TIMEOUT_S))
    h.update({"kind": TLCBASE_KIND, "date": h.get("date") or time.strftime("%Y-%m-%d %H:%M:%S"), "machine": bench_machine.machine_desc(),
              "bench_machine": os.environ.get("TLX_BENCH_MACHINE", ""), "commit": bench_machine.git_commit(), "tla2tools": bench_machine.tla2tools_info(),
              "community_modules_sha256": bench_machine.sha256_short(os.path.join(TP, "community", "modules.jar")),
              "jvm": {**bench_machine.jvm_info(), "options": JVM_OPTS + [TLC_MS_PROP], "heap": "jvm-default",
                      "note": "no -Xmx and no -fpmem: the JVM's default max heap and TLC's default fpmem, as the oracle"},
              "timeout_s": header_timeout, "workers": ws, "slice": a.slice or None})
    models = h.setdefault("models", {})
    model_count = len({k for k, _ in selected}) if selected is not None else len(ms)
    print(f"TLC baseline on {h['machine']}: {model_count} models, workers {','.join(map(str, ws))}, timeout {header_timeout}s -> "
          f"{os.path.relpath(out, ROOT)}", flush=True)
    for k, m in ms.items():
        ws_for_model = [w for w in ws if selected is None or (k, w) in selected]
        if not ws_for_model:
            continue
        timeout = model_timeout(k, a.timeout, suite_timeouts)
        rec = models.setdefault(k, {})
        rec.update({"source": m["source"], "flags": m.get("flags") or [],
                    "oracle": {x: m["tlc"].get(x) for x in ("result", "violated", "distinct", "generated", "depth", "wall_s")} if m.get("tlc") else None,
                    "manifest": {"runtime": m.get("runtime"), "result": m.get("result"), "distinct": m.get("distinct"), "total": m.get("total")}})
        runs = rec.setdefault("runs", {})
        for w in ws_for_model:
            # Never trust a raw history row to decide freshness; tlc_measured
            # reuses the canonical key or collects this stale/missing key once.
            r = tlc_measured(m, w, timeout, repetitions=reps, min_repetitions=min_reps)
            r.setdefault("date", time.strftime("%Y-%m-%d %H:%M:%S"))
            runs[str(w)] = r
            print(f"  {k:<60} {w:>2}w {r['result']:<16} {str(r.get('distinct', '-')):>10} wall {metric_text(r.get('wall_s'))}s "
                  f"TLC {metric_text(r.get('finished_s'))}s cpu {metric_text(r.get('cpu_s'))}s rss {metric_text(r.get('maxrss_mib'), 7, 0)}M", flush=True)
            h["date_end"] = time.strftime("%Y-%m-%d %H:%M:%S")
            os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
            with open(out, "w") as stream:
                json.dump(h, stream, indent=1, sort_keys=True)
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, "w") as stream:
        json.dump(h, stream, indent=1, sort_keys=True)
    from benchmarking.legacy import ingest
    ingest(out)
    print(f"recorded in {os.path.relpath(out, ROOT)}")



def cmd_tlcbase_merge(a):
    """Merge baseline slices (same TLC revision) into one baseline file.

    A slice covers part of the corpus and a run measures the worker counts it
    was asked for, so the merged baseline covers the union of the inputs'
    workers. Per model and worker count the merged file keeps the run that
    proves most, not the last one read: a completed run over a timeout, and
    between two timeouts the longer bound (the policy the store's `evidence`
    applies to the same rows)."""
    hs = [runner.read_json(p) for p in a.inputs]
    for p, h in zip(a.inputs, hs):
        if h.get("kind") != TLCBASE_KIND:
            sys.exit(f"{p} is not a TLC baseline file")
        if h.get("tla2tools") != hs[0].get("tla2tools"):
            sys.exit(f"{p}: other tla2tools than {a.inputs[0]}")
    out = {k: v for k, v in hs[0].items() if k not in ("models", "slice", "date", "date_end", "bench_machine")}
    out["workers"] = sorted({int(w) for h in hs for w in h.get("workers") or []})
    out["slices"] = [{"file": os.path.basename(p), "slice": h.get("slice"), "machine": h.get("machine"), "bench_machine": h.get("bench_machine"),
                      "date": h.get("date"), "date_end": h.get("date_end"), "models": len(h.get("models", {}))} for p, h in zip(a.inputs, hs)]
    for kv in a.set:
        k, eq, v = kv.partition("=")
        if not eq:
            sys.exit(f"--set expects K=V, got {kv!r}")
        out[k] = v
    out["date"] = min(h.get("date") or "" for h in hs)
    out["date_end"] = max(h.get("date_end") or "" for h in hs)
    models = {}
    for p, h in zip(a.inputs, hs):
        for k, m in h.get("models", {}).items():
            prev = models.get(k)
            if prev is None:
                models[k] = {**m, "runs": dict(m.get("runs") or {})}
                continue
            runs = dict(prev.get("runs") or {})
            for w, run in (m.get("runs") or {}).items():
                if w in runs and evidence_of(run.get("result"), run.get("wall_s"),
                                             run.get("date")) <= evidence_of(runs[w].get("result"),
                                                                             runs[w].get("wall_s"),
                                                                             runs[w].get("date")):
                    print(f"{k} {w}w: {p} proves no more than {a.inputs[0]}; keeping the stronger run", file=sys.stderr)
                    continue
                runs[w] = run
            models[k] = {**prev, "runs": runs}
            for key, value in m.items():
                if key != "runs" and value is not None and prev.get(key) is None:
                    models[k][key] = value
    out["models"] = models
    with open(a.out, "w") as stream:
        json.dump(out, stream, indent=1, sort_keys=True)
    print(f"{len(models)} models, workers {out['workers']} from {len(hs)} files -> {a.out}")


def cmd_tlcbase_report(a):
    h, _ = load_tlc_baseline(a.baseline)
    ms = h["models"]
    ws = h.get("workers", [1])
    tla, jvm = h.get("tla2tools", {}), h.get("jvm", {})
    print(f"TLC {tla.get('short')} ({tla.get('version')}) on {h.get('machine')}; JVM {(jvm.get('version') or ['?'])[0]}, "
          f"max heap {jvm.get('max_heap_mib')} MiB; {len(ms)} models; timeout {h.get('timeout_s')}s")
    inf = float("inf")
    for w in ws:
        rs = {k: m["runs"][str(w)] for k, m in ms.items() if str(w) in m.get("runs", {})}
        done = {k: r for k, r in rs.items() if accepted_timing(r)}
        tos = sorted(k for k, r in rs.items() if r.get('result') == 'timeout')
        rejected = sorted(set(rs) - set(done) - set(tos))
        def total(field):
            values = [r.get(field) for r in done.values()]
            return sum(values) if all(v is not None for v in values) else None
        print(f"\n{w} worker(s): {len(rs)} runs, {len(tos)} timeouts, {len(rejected)} rejected; "
              f"accepted timings: wall {metric_text(total('wall_s'), 0, 0)}s, "
              f"TLC 'Finished in' {metric_text(total('finished_s'), 0, 0)}s, CPU {metric_text(total('cpu_s'), 0, 0)}s")
        for k in tos:
            print(f"  timeout: {k}")
        for k in rejected:
            print(f"  rejected: {k}")
        buckets = [(0, 1), (1, 5), (5, 15), (15, 60), (60, 300), (300, inf)]
        print("  wall time distribution: " + ", ".join(
            f"{lo:g}-{hi:g}s: {sum(lo <= r['wall_s'] < hi for r in done.values())}" if hi != inf else
            f">={lo:g}s: {sum(r['wall_s'] >= lo for r in done.values())}" for lo, hi in buckets) + f", timeout: {len(tos)}")
    print(f"\nthe {a.top} slowest models (1 worker wall; timeouts first):")
    w1 = {k: m["runs"].get("1", {}) for k, m in ms.items()}
    order = sorted(w1, key=lambda k: (w1[k].get("result") != "timeout", -(w1[k].get("wall_s") or 0)))
    print(f"  {'model':<60} {'result':<16} {'distinct':>11} " + " ".join(f"{str(w) + 'w wall':>10} {str(w) + 'w cpu':>10}" for w in ws) + f" {'1w rss':>8}")
    for k in order[:a.top]:
        rr = ms[k]["runs"]
        cells = " ".join(f"{metric_text(rr.get(str(w), {}).get('wall_s'), 10, 1)} {metric_text(rr.get(str(w), {}).get('cpu_s'), 10, 1)}" for w in ws)
        print(f"  {k:<60} {str(w1[k].get('result')):<16} {str(w1[k].get('distinct', '-')):>11} {cells} {metric_text(w1[k].get('maxrss_mib'), 7, 0)}M")
    print("\nmismatches against the oracle (corpus/out/tlc.json; the large models have no oracle):")
    n = 0
    for k, m in sorted(ms.items()):
        for w in ws:
            if diff := tlc_mismatch(m, w):
                n += 1
                print(f"  {k} {w}w: {diff}")
        rs = [m["runs"].get(str(w), {}) for w in ws]
        if not m.get("flags") and all(r.get("result") == "success" for r in rs) and len({(r.get("distinct"), r.get("depth")) for r in rs}) > 1:
            n += 1
            print(f"  {k}: distinct/depth differ between worker counts: {[(r.get('distinct'), r.get('depth')) for r in rs]}")
    print(f"  {n} mismatch(es)")
