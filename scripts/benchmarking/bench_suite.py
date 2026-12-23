"""`bench.py suite*` and `bench.py track`: the suite's command surface.

One parser and one dispatch for the fixed benchmark suite. The responsibilities
behind it are split: `benchmarking/suite.py` owns the manifest, selection and
sharding; `benchmarking/suite_run.py` measures and judges a local run;
`benchmarking/suite_track.py` runs the cloud `track` and joins shard
`suite-merge` histories. This module registers their arguments and dispatches to
them; it holds no measurement, selection or receipt code itself.

See docs/benchmarking.md, "Continuous performance tracking".
"""
import json
import os
import sys

from harness.storage import atomic_json_replace

from benchmarking import models as bench_models
from benchmarking import runner
from benchmarking.report import compare_runs
from benchmarking.suite import (DEFAULT_SIZES, SIZES, SUITE, entries, load_manifest,
                                load_oracles, oracle_problems, resolve_models)
from benchmarking.suite_run import exit_status, judge, print_verdict, run_suite
from benchmarking.suite_track import cmd_suite_merge, cmd_track, load_history


def cmd_judge(a):
    """`suite-judge FILE`: the verdict of a recorded run again (e.g. with other thresholds); prints it, rewrites FILE with --write."""
    with open(a.file) as source:
        h = json.load(source)
    compare = lambda ra, rb: compare_runs(ra, rb, metric="wall", threshold=a.threshold, max_noise=a.max_noise, min_delta=a.min_delta,
                                          distinct_success_only=True)
    old = (h.get("verdict") or {}).get("outcome")
    v = judge((h.get("base") or {}).get("runs"), h["runs"], [], (h.get("verdict") or {}).get("skipped", []), compare)
    v["rejudged"] = {"from": old, "threshold": a.threshold, "max_noise": a.max_noise, "min_delta": a.min_delta}
    print_verdict(h, v)
    if a.write:
        h["verdict"] = v
        atomic_json_replace(a.file, h, indent=1, sort_keys=True)
    return exit_status(v)


def cmd_report(a):
    from benchmarking.legacy import ingest
    from benchmarking.bench_records import generate
    for h in load_history(a.history):
        ingest(os.path.join(a.history, h["_file"]))
    generate(refresh=True)
    print("wrote docs/performance.md from canonical measurements")


def add_args(sub):
    p = sub.add_parser("suite-check", help="validate bench/suite.json")
    p.add_argument("--manifest", default=SUITE)
    p.add_argument("--oracle", action="store_true", help="compare tlc-oracle expectations with corpus/out")
    p = sub.add_parser("suite", help="run the benchmark suite (A/B against the previous recorded revision)")
    p.add_argument("--manifest", default=SUITE)
    p.add_argument("--sizes", default=DEFAULT_SIZES, help=f"comma-separated of {', '.join(SIZES)}, or all (default {DEFAULT_SIZES})")
    p.add_argument("--models", default="", help="only models whose id equals or contains one of these")
    p.add_argument("--modes", default="", help="only these run modes: default,compile,interp,tlc (default: all)")
    p.add_argument("--workers", default="", help="only these worker counts, comma-separated (default: all)")
    p.add_argument("--bin", default="", help="tlx binary under test (default: build target/release)")
    p.add_argument("--bin-rev", default="", help="the revision of --bin (recorded on the history and used by --missing)")
    p.add_argument("--base-bin", default="", help="tlx binary of the previous recorded revision (A/B)")
    p.add_argument("--base-rev", default="", help="the revision of --base-bin (recorded, names the commit range)")
    p.add_argument("--missing", action="store_true",
                   help="skip runs already satisfied by an eligible record in bench/records/ (for this revision, instance and input digest)")
    p.add_argument("--instance-type", default="",
                   help="target instance type for --missing checks (execution requires this host; pair with --dry-run for local planning)")
    p.add_argument("--slice", default="",
                   help="I/N: the I-th of N load-balanced slices by estimated model cost (groups all runs of a model together)")
    p.add_argument("--dry-run", action="store_true",
                   help="print the selected, sliced and shortest-first scheduled runs without building or running tlx")
    p.add_argument("--isolate-cache", action="store_true", help="fresh TLX_CACHE per configuration and binary, shared by its samples")
    p.add_argument("--cold-cache", action="store_true",
                   help="0 warmups and a fresh empty TLX_CACHE and TLX_PROOF_DIR per timed sample (records variant='cold')")
    p.add_argument("--with-tlc-companion", action="store_true",
                   help="also measure a same-instance `-tlc` twin of every default-mode run unless already covered by `compile` + `[\"-tlc\"]` (same model, workers, arguments, environment and cache policy)")
    p.add_argument("--repeat", type=int, default=3)
    p.add_argument("--max-minutes", type=int, default=0, help="stop starting new runs after M minutes (the rest is reported as skipped: inconclusive)")
    p.add_argument("--threshold", type=float, default=0.05)
    p.add_argument("--max-noise", type=float, default=0.25, help="maximum relative sample range; the ratio of the minima is robust "
                   "(identical binaries stayed within -5%%..+1.3%% on a cloud instance), so the gate is looser than bench.py compare's")
    p.add_argument("--min-delta", type=float, default=0.05)
    p.add_argument("--no-instructions", action="store_true", help="do not record retired instructions with perf")
    p.add_argument("--inject-slow", action="append", default=[], metavar="MODEL=FACTOR",
                   help="forced-regression test: the new binary's runs of models whose id contains MODEL take FACTOR times as long")
    p.add_argument("--pin-adapt", nargs="?", const="marked", default="", choices=["", "marked", "all"],
                   help="pin the adaptive tier chooser (TLX_MIXED_ADAPT=0) for compiled and default runs: "
                        "'marked' (the default when given) only for the manifest's tier-determined families, "
                        "'all' for every model. Recorded as configuration.env, so it is part of the run's key")
    p.add_argument("--out", default="", help="history file (default bench/history/<rev>.json)")
    p = sub.add_parser("suite-judge", help="judge a recorded run again")
    p.add_argument("file")
    p.add_argument("--threshold", type=float, default=0.05)
    p.add_argument("--max-noise", type=float, default=0.25)
    p.add_argument("--min-delta", type=float, default=0.05)
    p.add_argument("--write", action="store_true")
    p = sub.add_parser("suite-report", help="re-ingest bench/history and regenerate docs/performance.md")
    p.add_argument("--history", default=runner.HISTORY)
    p = sub.add_parser("suite-merge", help="join the --slice I/N histories of one suite run into one history")
    p.add_argument("out")
    p.add_argument("inputs", nargs="+")
    p.add_argument("--set", action="append", default=[], metavar="K=V", help="a header field of the merged file (repeatable)")
    p = sub.add_parser("track", help="run the suite on a cloud instance and record it (the coordinator's command after merges)")
    p.add_argument("--rev", default="HEAD")
    p.add_argument("--base", default="auto", help="auto (the previous recorded revision), a revision, or none")
    p.add_argument("--sizes", default=DEFAULT_SIZES)
    p.add_argument("--models", default="")
    p.add_argument("--slice", default="",
                   help="I/N: run the I-th of N load-balanced model slices of the suite on this instance "
                        "(pass every slice, then join them with suite-merge)")
    p.add_argument("--isolate-cache", action="store_true", help="fresh TLX_CACHE per configuration and binary, shared by its samples")
    p.add_argument("--cold-cache", action="store_true",
                   help="0 warmups and a fresh empty TLX_CACHE and TLX_PROOF_DIR per timed sample (records variant='cold')")
    p.add_argument("--with-tlc-companion", action="store_true",
                   help="also measure a same-instance `-tlc` twin of every default-mode run (same model, workers, arguments, environment and cache policy)")
    p.add_argument("--repeat", type=int, default=3)
    p.add_argument("--max-minutes", type=int, default=40, help="the suite's own budget (default 40)")
    p.add_argument("--setup-minutes", type=int, default=20, help="added to --max-minutes for the instance's dead-man switch (default 20)")
    p.add_argument("--provider", default="tencent")
    p.add_argument("--instance-type", default="")
    p.add_argument("--inject-slow", action="append", default=[], metavar="MODEL=FACTOR")
    p.add_argument("--pin-adapt", nargs="?", const="marked", default="", choices=["", "marked", "all"],
                   help="pin the adaptive tier chooser for compiled and default runs ('marked': the manifest's "
                        "tier-determined families; 'all': every model). Part of the run's key, so a pinned judgement "
                        "sits beside the adaptive one instead of moving it")
    p.add_argument("--dry-run", action="store_true")


def resolution_problems(man, available, *, examples_present=True):
    problems = []
    for m in man['models']:
        mid = m['id']
        if mid in available:
            continue
        if not examples_present and not mid.startswith(("bench/", bench_models.EXTERNAL_PREFIX)):
            continue
        problems.append(f"{mid}: benchmark model cannot be resolved from the corpus/stress manifests")
    return problems


def run_check(a):
    man = load_manifest(a.manifest)
    ids = [m["id"] for m in man["models"]]
    available = resolve_models(ids, stage=False)
    from modelcheck import manifest
    examples_present = os.path.isdir(os.path.join(manifest.EX, "specifications"))
    problems = resolution_problems(man, available, examples_present=examples_present)
    if problems:
        print("\n".join(problems))
        return 1
    n = len(entries(man, "all"))
    note = "" if examples_present else " (third_party/Examples absent; corpus resolution skipped)"
    print(f"{a.manifest}: {len(man['models'])} models, {n} runs{note}")
    if a.oracle:
        probs = oracle_problems(man, load_oracles())
        for p in probs:
            print("  " + p)
        if probs:
            return 1
    return 0


def dispatch(a):
    if a.cmd == "suite-check":
        sys.exit(run_check(a))
    if a.cmd == "suite":
        sys.exit(run_suite(a))
    if a.cmd == "suite-judge":
        sys.exit(cmd_judge(a))
    if a.cmd == "suite-report":
        return cmd_report(a)
    if a.cmd == "suite-merge":
        sys.exit(cmd_suite_merge(a))
    if a.cmd == "track":
        sys.exit(cmd_track(a))