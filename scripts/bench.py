#!/usr/bin/env python3
"""Benchmarks of tlx: tiers of corpus models, a history per commit, and a
comparison that flags regressions; also the tlx-vs-TLC table, which can be
updated a subset of models at a time.

usage:
  scripts/bench.py tiers [--per-tier N]
      List the tiers and the models chosen for each.
  scripts/bench.py run [--tiers a,b,...] [--models id,...] [--modes compile,interp]
                       [--repeat R] [--per-tier N] [--timeout S] [--stats] [--tlc] [--out FILE]
                       [--external small,medium,...] [--workers 1,max] [--tlc-workers 1,max]
                       [--tlc-timeout S] [--resume]
      Run the tiers; record into bench/history/<commit>.json (merged with
      what is already there, so tiers can be run one at a time). With --tlc
      TLC is measured too (once per model and worker count, one JVM at a
      time; mode `tlc`, at 1 worker and at the tier's largest worker count,
      or --tlc-workers), so that `report` can compare against TLC on the
      same machine. --external runs the external models (corpus/external.json,
      ids ext/<repo>/<name>; --models may name them too) of these manifest
      tiers as bench tiers ext-<tier>; models without a TLC oracle result
      are checked against the TLC run of --tlc. --workers sets the tlx worker
      counts (max: the number of CPUs). Every tlx run's result kind and, for a
      complete search, distinct states are checked against TLC 1w (this
      run's, else the oracle). --resume skips the runs already recorded in
      the history file (TLC runs by model and worker count, whatever the
      tier), so that several invocations can share one file.
  scripts/bench.py report HISTORY [--top N] [--markdown]
      Speedups of a history file over TLC (needs a run with --tlc): per
      tier the geometric mean of TLC time / tlx time (min wall and CPU),
      the N models slowest relative to TLC, and the scaling of the
      multi-worker runs. --markdown: a table per model (TLC 1w and Nw, tlx
      interpreter 1w, -compile 1w and Nw, speedups, counts check), the
      geometric means per tier and per TLC 1w time bucket, and the models
      where -compile 1w is less than 3x faster than TLC (TLC >= 2 s).
  scripts/bench.py ab --bin NAME=PATH --bin NAME=PATH [...] --models id,...
                      [--args "-compile -workers 1"] [--env NAME:K=V] [--bin-args NAME:ARGS] [--hog N] [--repeat R]
                      [--timeout S] [--out FILE]
      A/B comparison of tlx binaries on the same models, interleaved (each
      round runs every model with every binary, the binaries' order
      rotating), after one discarded warm-up run per binary and model (C
      builds, page cache). Prints min/median CPU and wall, median peak RSS
      per binary and the ratios of median CPU and wall to the first
      binary's; --out writes every run as JSON. --env sets an environment
      variable for one binary's runs (the same PATH may be given twice
      under two names, e.g. to compare an allocator option), and
      --bin-args NAME:ARGS more tlx arguments (e.g. tlc:-tlc, to compare
      the default mode with -tlc on one binary); --hog N keeps
      N processes spinning (one core each) during the runs, to measure an
      oversubscribed machine. That is load the shared machine must not carry, so
      only a cloud instance may run it (cloud_verify.py sets TLX_CLOUD_HOST) and
      a local `--hog` is refused (section 1 of docs/cloud-verification.md).
      --stats adds `-stats json` to every run and
      records its search time, host region evaluations, value store
      operations and bytes and the states expanded again (restarts,
      resumes), with their medians and ratios in the summary. --interp runs
      every binary with the interpreter; --no-warmup skips the warm-up runs.
      TLC's times (the speedup table) come from --tlc-baseline or else from
      the keyed TLC baseline store for this machine type (never re-timed).
  scripts/bench.py perf --bin NAME=PATH [--bin NAME=PATH ...] --models id,... [--args "-workers 1"]
                        [--seconds S] [--freq HZ] [--timeout S] [--tlc] [--out DIR]
      Linux hardware profile (needs `perf`; installed with apt on a cloud
      host): per model and binary the counters of a whole run (`perf stat`:
      cycles, instructions, branch and cache misses) and the flat profile
      of its first S seconds (`perf report` by symbol), with --tlc also the
      counters of TLC -workers 1, as text files in DIR (default bench/perf/).
  scripts/bench.py layout --bin NAME=PATH [--bin NAME=PATH ...] [--models id,...] [--filter S]
                          [--args "-compile -workers 1"] [--jobs J] [--timeout S] [--out FILE]
      The compiled tier's start-up decisions over the corpus (default: every
      model of corpus/out/tlc.json), each binary once per model with
      `-stats json`: pre-run time and states, layout-miss restarts, resumed
      searches, restarts from scratch, fallbacks to dynamic values, total
      time and distinct states. Prints the sums per binary and every model
      whose counts differ from the first binary's; --out writes every run as
      JSON. J models run in parallel (default 1; the counts do not depend
      on it, the times do).
  scripts/bench.py compare A B [--threshold 0.05] [--min-delta 0.05] [--max-noise 0.05] [--metric wall|cpu]
      Compare two history files (commit ids or paths): per run the min
      wall (or CPU) time of B over A's; exit 0 for pass, 1 for regression,
      2 for inconclusive (no regression proved, but noisy/incomplete samples).
  scripts/bench.py suite | suite-check | suite-report | suite-merge | track
      Continuous performance tracking over the fixed suite bench/suite.json
      (A/B against the previous recorded revision, bench/history/<rev>.json;
      `track` runs it on one cloud instance): see
      scripts/benchmarking/bench_suite.py and docs/benchmarking.md.
      `suite`/`track --with-tlc-companion` also measure a same-instance `-tlc`
      twin of every default-mode run (same model, workers, arguments, environment
      and cache policy), so a reduced row has a like-for-like unreduced timing;
      the report pairs the two by model, instance, revision, workers, input
      digest and configuration. `track --slice I/N` measures one LPT-balanced
      model shard of the suite on that instance; `suite-merge OUT IN...` joins
      the shards' histories into one (like `tlcbase-merge`).
  scripts/bench.py release [TAG] [--prev-tag TAG|auto|none] [--report-only]
                           [--instance-type TYPE] [--markdown OUT] [--top N]
                           [--threshold F] [--min-delta S] [--slices N] [--slots S]
                           [--provider P] [--sizes LIST] [--models id,...] [--repeat R]
                           [--tlc-repetitions N] [--tlc-workers LIST] [--max-minutes M]
                           [--setup-minutes M] [--dry-run]
      Cross-release comparison (scripts/benchmarking/release.py): TAG (default: the
      newest v*.*.* tag) against --prev-tag (default auto: the release before it, or
      `none`) and TLC, on the machine class --instance-type names. --report-only
      renders it from the canonical records and launches nothing: the cohort summary
      (mode/workers: paired models, median and geometric-mean prev/new wall speedup,
      prev/new peak RSS, TLC/new wall and RSS, models with newly recorded
      optimizations), the wall-time regressions (above --threshold and --min-delta
      vs. the previous release) beside the largest gains and memory reductions, and
      the flagship open-source models (ext/*, Raft, Zab, Mongo); --markdown also
      writes it to a file. Rows are paired only on the same model, machine and
      architecture, mode, workers, arguments, environment, memory limit, input
      digest and TLC version, so a row of another machine or input shows `—`. The
      campaign mode collects the missing TLC baselines and runs --slices suite
      shards, one cloud_verify.py launch each (--slots concurrent instances,
      --provider tencent), imports what each launch returned, regenerates the
      report and publishes the comparison; a suite verdict of 1 or 2 is a result,
      any other exit records nothing. --dry-run prints the launches without running
      them.
  scripts/bench.py table
      Regenerate the fixed report docs/performance.md from the canonical
      records (bench/records); it measures nothing. Also the default without
      a subcommand. The report replaced the ad-hoc historical Markdown table,
      so the measurement options of that entry point are retired: passing
      --models, --filter, --workers, --timeout, --no-tlc, --measure-tlc,
      --repeat, --out, --tlc-baseline or --no-tier-columns is refused with
      the usage that replaces it (bench.py run / suite / track) instead of
      being silently ignored.
  scripts/bench.py tlcbase [--models id,...] [--filter S] [--slice I/N] [--workers 1,16]
                           [--no-large] [--timeout S] [--min-repetitions N] [--retry-incomplete] [--force] [--out FILE]
      The TLC baseline: TLC alone on every corpus model (corpus/out/tlc.json
      plus the large tier of the manifests, runtime 61-700s, which has no
      oracle), once per worker count, one JVM at a time, as the oracle runs
      it (scripts/tlc.py; simulations with seed 1). Records per run the
      process wall time, TLC's own "Finished in" time, CPU time and peak RSS
      of the JVM, the counts and the result (timeouts as such), with the
      machine, JVM version and default heap, and tla2tools.jar's revision,
      into bench/history/tlc-<tla2tools rev>[-sliceIofN].json (resumable:
      runs already there are skipped unless --force). --slice I/N runs the
      I-th of N slices of about equal estimated time (oracle times), for
      several machines in parallel.
  scripts/bench.py tlcbase-merge OUT IN... [--set K=V]
      Merge baseline slices into one file (--set adds header fields, e.g.
      instance_type=ecs.c8y.4xlarge).
  scripts/bench.py tlcbase-report FILE [--top N]
      A baseline's totals, time distribution and timeouts per worker count,
      the N slowest models, and the runs whose results or counts differ
      from the oracle (corpus/out/tlc.json).
  scripts/bench.py scale [--models id,...] [--workers 1,16,64,128,max] [--tlc-workers LIST]
                         [--tlc-1w all|none|id,...] [--no-tlc] [--tlc-mem 0.4] [--repeat 2] [--repeat-1w 1]
                         [--stats] [--timeout 3600] [--tlc-timeout S] [--force] [--out FILE]
      Many-core scaling on large models (default SCALE_DEFAULT: >= 20M
      distinct states; bench/<name> ids are bench/scaling/<name>.cfg, larger
      constants of a corpus spec): per model a warm-up run (tlx -compile at
      the most workers, C library built synchronously; its counts are
      checked too), then tlx -compile (default tiering, warm cache) at each
      worker count (min of --repeat runs, --repeat-1w at 1 worker), then
      TLC at each --tlc-workers count (one JVM at a time; the 1-worker run
      only for the --tlc-1w models) with -Xmx and -XX:MaxDirectMemorySize
      of --tlc-mem times the physical memory (TLC's off-heap fingerprint
      set; -fpmem stays at TLC's default). Records the machine with its
      topology (sockets, cores, SMT, NUMA from lscpu), the JVM and every
      run into bench/history/scale-<commit>.json (resumable: runs already
      there are skipped unless --force) and prints scale-report.
  scripts/bench.py scale-report FILE [--tlc-baseline FILE]
      Markdown of a scaling file: per model and worker count the wall
      times of tlx and TLC, tlx's speedup over TLC at the same count, the
      parallel efficiency of each (T1 / (w * Tw); TLC relative to its
      smallest measured count without a 1-worker run), the counts check
      (every tlx run against TLC), and geometric means.
  scripts/bench.py disk --models id,... [--bin NAME=PATH]... [--workers N] [--plan ITEMS]
                        [--ref-mib ID=MIB] [--env NAME:K=V] [--timeout S] [--tlc-timeout S] [--out FILE]
      State spaces beyond memory (scripts/benchmarking/bench_disk.py; its module doc
      lists the plan items): tlx in memory (peak RSS P), with -maxmem F*P,
      in a control group of F*P (a machine with that much memory, page
      cache included; cgroup v2 and sudo), and TLC with the same memory.
      Samples RSS, process I/O bytes, the control group's memory, spill
      directory size and progress once a second; checks counts; records
      bench/history/disk-<commit>.json and prints a Markdown report.
  scripts/bench.py profile --models id[@interp],... [--workers 1,4,8,16] [--record W,...]
                           [--c2c MODEL@W] [--bin PATH] [--dir bench/profile]
      Where the time per state goes as the worker count grows: per model
      and worker count a run under `perf stat` (Linux; installed on a
      cloud host), a -stats run (sampled with `perf record` at --record),
      the symbols whose samples per state grew most, annotated
      (scripts/benchmarking/bench_profile.py).
  table/report/ab --tlc-baseline FILE
      Take the TLC side from a baseline file instead of running TLC (table:
      the TLC 1w and Nw columns; report: instead of the history's TLC runs;
      ab: TLC's time and the speedup of each binary at the -workers of
      --args). FILE is a path or a bench/history name prefix (tlc-1813307).
      Meaningful only on the baseline's machine type (a warning otherwise).

Ordinary tiers (chosen from corpus/out/tlc.json by TLC's 1-worker wall time and
by features found in the .cfg; the N models of a tier are spread evenly
over its range of TLC times, so the choice is deterministic):
  startup    TLC < 1s: tlx start-up (front end, pre-run, C build/dlopen)
  medium     TLC 1-15s
  large      TLC 15-150s (compiled tier only by default)
  scaling    >= 100k distinct states, compiled tier with 1/4/8/18 workers
             (capped at the number of cores)
  liveness   temporal PROPERTYs (cfg has PROPERTY/PROPERTIES)
  symmetry   cfg has SYMMETRY
  simulation -simulate / -generate models (fixed seed)
  stress     fixed ClockSettles liveness and full MultiPaxos_MC layout cases
             (compiled, 1 worker; not sampled by TLC time or --per-tier)
Each tier runs in modes `compile` (tlx -compile) and `interp` (tlx -interp,
the interpreter) unless restricted (--modes) or the tier says otherwise;
`--modes default` runs without a tier flag (the compiled tier).

A run of a model is repeated R times (default 3); its record keeps every
wall time, the min and median, CPU time (user+sys of the child), the
distinct states and the result, and the load average around it. With
--stats a further run with `-stats json=...` records tlx's own breakdown
(phases, time per category, fallbacks; see `tlx -stats`).

Comparison: for each run key (tier:model:mode:workers),
ratio = min(B) / min(A) (wall times, or CPU times with --metric cpu:
multi-worker CPU time includes spinning, so prefer wall on an idle
machine). Noise is the relative range of its repeats ((max - min) / min),
including isolated slow samples. Noise above --max-noise (default 0.05),
fewer than three samples, unequal sample counts, missing keys/metric samples,
and unfinished runs are inconclusive: re-run on an idle machine. Noise never
widens the regression threshold: a regression is a ratio above 1 + threshold
with an absolute slowdown above --min-delta seconds; improvements likewise.
A changed number of distinct states is always flagged as a regression, even
with inconclusive timings. Regression takes precedence over inconclusive in
the exit status. Per tier the geometric mean of conclusive ratios is printed.

Benchmarks of record need an idle machine (check `uptime`); otherwise
compare CPU times, or mark the numbers as taken under load.

The machine is recorded as architecture, CPU model and core count, plus
TLX_BENCH_MACHINE when set (e.g. the cloud instance type, which
scripts/cloud_verify.py --bench sets).

Environment: TLX_JAVA (see scripts/tlc.py); TLX_* variables are passed on
to tlx.
"""
from benchmarking import measurement as bench_measure
from benchmarking import models as bench_models, machine as bench_machine
from benchmarking import cli as bench_cli
from benchmarking import bench_budget
from benchmarking import runner

import os, shutil, subprocess, sys, tempfile

from tlxlib import ROOT, run_proc


# This module parses the command line and dispatches a subcommand; the passes
# live in `benchmarking/commands/` and the benchmark libraries. The runners and
# history-file helpers they all share have one library owner
# (`benchmarking/runner.py`), and no pass imports this entry point back
# (HARNESS-03): `scripts/bench.py` is one module identity, not a namespace the
# rest of the tree reaches through.
from benchmarking.commands.ab import cmd_ab
from benchmarking.commands.layout import cmd_layout
from benchmarking.commands.run import cmd_run
from benchmarking.commands.history import cmd_compare, cmd_history_report
from benchmarking.commands.tlcbase import cmd_tlcbase, cmd_tlcbase_merge, cmd_tlcbase_report
from benchmarking.commands.scale import cmd_scale, cmd_scale_report


def perf_report(budget, key, perf, data, timeout=900, estimate=120):
    """The flat profile of one perf record file, as text: `perf report` is a
    child of its own, so it goes through the shared deadline like the measured
    passes (HARNESS-08); a refusal or a failure returns a note instead."""
    seconds = budget.admit(key, timeout, estimate=estimate)
    if seconds is None:
        return "perf report skipped: benchmark deadline\n"
    try:
        p = subprocess.run([perf, "report", "-i", data, "--stdio", "--no-children", "--sort", "dso,symbol", "--percent-limit", "0.2"],
                           capture_output=True, text=True, timeout=seconds)
        return p.stdout
    except (OSError, subprocess.TimeoutExpired) as error:
        return f"perf report failed: {error}\n"


def cmd_perf(a):
    """Hardware counters (perf stat) and a flat profile (perf record) of tlx
    runs, per binary and model, and optionally the counters of TLC on the
    same models, into --out (default bench/perf/)."""
    from benchmarking import bench_profile
    perf = bench_profile.ensure_perf()
    if not perf:
        sys.exit("perf is not available")
    bins = []
    for b in a.bin:
        name, _, path = b.partition("=")
        if not name or not path or not os.access(os.path.abspath(path), os.X_OK):
            sys.exit(f"--bin expects NAME=PATH of an executable, got {b!r}")
        bins.append((name, os.path.abspath(path)))
    keys = [k.strip() for k in a.models.split(",") if k.strip()]
    d = bench_models.oracle(keys)
    for k in keys:
        if k not in d:
            sys.exit(f"unknown model {k}")
    out = a.out or os.path.join(ROOT, "bench", "perf")
    os.makedirs(out, exist_ok=True)
    events = "task-clock,cycles,instructions,branches,branch-misses,cache-references,cache-misses,L1-dcache-loads,L1-dcache-load-misses"
    env = bench_measure.measured_env()
    budget = bench_budget.current()

    def measured_cmd(k, exe):
        # (Built only when a pass is admitted: tlx_cmd may rebuild a stale binary.)
        return runner.tlx_cmd(d[k], a.args.split() + bench_models.bench_flags(d[k]), exe)

    print(f"perf on {bench_machine.machine_desc()}: {perf}; {', '.join(f'{n}={p}' for n, p in bins)}; args {a.args}", flush=True)
    for k in keys:
        slug = k.replace("/", "_")
        for n, exe in bins:
            # (HARNESS-08: every perf pass is admitted through the one deadline
            # budget; a refused pass is named and skipped, never started - not
            # even the tlx_cmd path, which may rebuild a stale binary.)
            # (SIGINT: perf stops the run and still writes its output.)
            key = f"perf:{slug}:{n}"
            stat = os.path.join(out, f"{slug}.{n}.stat.txt")
            seconds = budget.admit(key, a.timeout)
            if seconds is None:
                print(f"  {k} {n}: stat skipped (deadline)", flush=True)
            else:
                p = run_proc(["timeout", "-s", "INT", str(seconds), perf, "stat", "-e", events, "-o", stat, "--"] + measured_cmd(k, exe), seconds + 60,
                             env=env, raise_timeout=False)
                budget.observe(key, p.wall)
            data = os.path.join(out, f"{slug}.{n}.data")
            seconds = budget.admit(key, a.seconds)
            if seconds is None:
                print(f"  {k} {n}: record skipped (deadline)", flush=True)
            else:
                run_proc(["timeout", "-s", "INT", str(seconds), perf, "record", "-F", str(a.freq), "-o", data, "--"] + measured_cmd(k, exe), seconds + 60,
                         env=env, raise_timeout=False)
                with open(os.path.join(out, f"{slug}.{n}.report.txt"), "w") as f:
                    f.write(perf_report(budget, f"{key}:report", perf, data))
                if os.path.exists(data):
                    os.remove(data)
            print(f"  {k} {n}: done", flush=True)
        if a.tlc:
            from tlc import tlc_cmd
            seconds = budget.admit(f"perf:{slug}:tlc", a.timeout)
            if seconds is None:
                print(f"  {k} tlc: stat skipped (deadline)", flush=True)
                continue
            with tempfile.TemporaryDirectory(prefix="tlx-perf-tlc-") as tmp:
                spec_dir = os.path.join(tmp, "spec")
                shutil.copytree(os.path.dirname(d[k]["tla"]), spec_dir)
                # (-Xmx given: the heap guard would insert it after perf.)
                cmd = tlc_cmd(d[k]["tla"], ["-workers", "1", "-config", os.path.basename(d[k]["cfg"])], d[k].get("features") or [],
                              jvm_extra=["-Xmx" + (os.environ.get("TLX_TLC_XMX") or "8g")], state_dir=os.path.join(tmp, "states"))
                stat = os.path.join(out, f"{slug}.tlc.stat.txt")
                run_proc(["timeout", "-s", "INT", str(seconds), perf, "stat", "-e", events, "-o", stat, "--"] + cmd, seconds + 60,
                         cwd=spec_dir, raise_timeout=False)
            print(f"  {k} tlc: done", flush=True)
    print(f"recorded in {out}")


def cmd_tiers(a):
    sel = bench_models.select(list(bench_models.TIERS), a.per_tier)
    d = bench_models.oracle([k for ks in sel.values() for k in ks])
    for t, ks in sel.items():
        desc, modes, workers = bench_models.TIERS[t]
        print(f"{t}: {desc}; modes {','.join(modes)}; workers {','.join(map(str, workers))}")
        for k in ks:
            wall = d[k]["tlc"].get("wall_s")
            timing = f"{wall:8.2f}s" if wall is not None else "unmeasured"
            print(f"  {k:<60} TLC {timing}  {d[k]['tlc'].get('distinct') or '-'} states")


def cmd_table(a):
    from benchmarking.bench_records import generate
    generate()
    print("table is now the fixed docs/performance.md; record new measurements via bench.py suite/track")


def main():
    argv = sys.argv[1:]
    # Cloud verification runs bench commands; keep the census implementation
    # and argument contract in coverage.py, with this single forwarding entry.
    if argv and argv[0] == "coverage":
        import coverage
        from benchmarking import bench_smoke
        return coverage.main(argv[1:], smoke=bench_smoke.run)
    ap, a = bench_cli.parse_args(argv, __doc__)
    try:
        bench_budget.configure(a)
    except ValueError as error:
        ap.error(str(error))
    # Any spinning process is artificial load on a machine many agents share, so
    # the boundary is zero, not "a few": the policy owner is section 1 of
    # docs/cloud-verification.md, and only a cloud instance may oversubscribe
    # itself (cloud_verify.py sets the marker). Refused here, before the smoke
    # path and before anything is built, so a refusal creates no load (HARNESS-20).
    if getattr(a, "hog", 0) > 0 and os.environ.get("TLX_CLOUD_HOST") != "1":
        sys.exit("STOP: local --hog is refused (artificial load on a shared machine); "
                 "measure oversubscription on cloud_verify.py")
    # Before the smoke/preflight path too: a retired option is refused however the
    # subcommand is reached, not only through the direct handler.
    bench_cli.refuse_retired_table_options(a)
    if a.cmd in ("report", "migrate"):
        from benchmarking import bench_records, legacy
        if a.cmd == "migrate":
            # The command's entry, not the library transaction: migration writes
            # the store, so a checkout that has none is refused before that
            # (bench_records.migrate_command).
            records = bench_records.migrate_command()
            bench_records.generate()
            print(f"migrated {len(records)} measurements; original records retained")
        elif a.check:
            if a.ingest_standalone:
                sys.exit("bench.py report: --ingest-standalone cannot be combined with --check")
            errors = bench_records.check()
            print("\n".join(errors) if errors else "performance report: 0 problems")
            return int(bool(errors))
        else:
            for path in a.ingest_standalone:
                legacy.ingest(path, standalone=True)
            bench_records.generate(refresh=a.refresh_ages)
        return 0
    if a.smoke:
        from benchmarking import bench_smoke
        return bench_smoke.run(a)
    # The subcommand modules this dispatch names; bench_cli.build_parser imports the
    # same ones for their arguments, and a subcommand neither list has is unreachable.
    from benchmarking import bench_disk
    from benchmarking import bench_liveness
    from benchmarking import bench_profile
    from benchmarking import bench_suite
    from benchmarking import bench_ttfr
    from benchmarking import release as bench_release
    if a.cmd in ("suite", "suite-check", "suite-report", "suite-judge", "suite-merge", "track"):
        return runner.finish_bench(bench_suite.dispatch(a))
    result = {"tiers": cmd_tiers, "run": cmd_run, "compare": cmd_compare, "history-report": cmd_history_report, "ab": cmd_ab, "perf": cmd_perf,
              "layout": cmd_layout, "table": cmd_table,
              "tlcbase": cmd_tlcbase, "tlcbase-merge": cmd_tlcbase_merge, "tlcbase-report": cmd_tlcbase_report, "scale": cmd_scale,
              "scale-report": cmd_scale_report, "liveness": bench_liveness.run, "disk": bench_disk.run,
              "profile": bench_profile.run, "ttfr": bench_ttfr.run, "ttfr-report": bench_ttfr.run_report,
              "release": bench_release.cmd_release}[a.cmd](a)
    return runner.finish_bench(result)


if __name__ == "__main__":
    sys.exit(main())
