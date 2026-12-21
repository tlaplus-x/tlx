"""Cloud `track` and shard `suite-merge` for the benchmark suite.

`bench.py track` runs one suite shard on a cloud instance and records what the
launch's own receipt authorizes; `bench.py suite-merge` joins the shards of one
run. The receipt validation is `cloud/receipt.py`'s `select_bench_receipt`
(the release campaign uses the same one), and the copy-into-`bench/history`
transaction is `benchmarking.legacy.install_history`.

The local `suite` and the manifest are `benchmarking/suite_run.py` and
`benchmarking/suite.py`.
"""
import json
import math
import os
import subprocess
import sys

from benchmarking import bench_budget
from benchmarking import runner
from benchmarking.bench_records import generate
from benchmarking.legacy import install_history
from benchmarking.records import COMPLETE, evidence_of, same_revision
from benchmarking.report import compare_runs
from benchmarking.suite_run import INCONCLUSIVE, exit_status, judge, print_verdict
from cloud import receipt as cloud_receipt
from tlxlib import ROOT, git

#: The committed history a suite row is recorded under (`bench/history`).
HISTORY = runner.HISTORY
#: Where `cloud_verify.py --bench` leaves each launch's result directory.
BENCH_RESULTS = os.path.join(ROOT, *cloud_receipt.BENCH_RESULTS)


def load_history(directory=None):
    directory = HISTORY if directory is None else directory
    """The suite histories (bench/history/*.json with "suite"), oldest first."""
    hs = []
    if os.path.isdir(directory):
        for f in sorted(os.listdir(directory)):
            if not f.endswith(".json"):
                continue
            try:
                with open(os.path.join(directory, f)) as source:
                    h = json.load(source)
            except (OSError, ValueError):
                continue
            if isinstance(h, dict) and h.get("suite"):
                h["_file"] = f
                hs.append(h)
    return sorted(hs, key=lambda h: h.get("date", ""))


def previous_recorded(rev, hists, is_ancestor=None):
    """The newest suite history before `rev` whose commit is an ancestor of it."""
    is_ancestor = is_ancestor or (lambda c, r: subprocess.run(["git", "merge-base", "--is-ancestor", c, r], cwd=ROOT, capture_output=True).returncode == 0)
    for h in reversed(hists):
        commit = h.get("commit")
        if not commit:
            continue
        c = commit.split("-dirty")[0]
        if c != rev[:len(c)] and is_ancestor(c, rev):
            return c
    return None


def remote_args(a, base):
    """The bench.py argument string of the remote run."""
    parts = ["suite", f"--sizes {a.sizes}", f"--repeat {a.repeat}", f"--max-minutes {a.max_minutes}"]
    if getattr(a, "slice", ""):
        parts.append(f"--slice {a.slice}")
    if getattr(a, "isolate_cache", False):
        parts.append("--isolate-cache")
    if getattr(a, "cold_cache", False):
        parts.append("--cold-cache")
    if getattr(a, "with_tlc_companion", False):
        parts.append("--with-tlc-companion")
    if getattr(a, "deadline_min", None):
        parts.append(f"--deadline-min {a.deadline_min}")
    if getattr(a, "pin_adapt", ""):
        # The base binary is measured under the same pin in the same launch, so
        # both sides of the comparison are reproducible.
        parts.append(f"--pin-adapt {a.pin_adapt}")
    if a.models:
        parts.append(f"--models {a.models}")
    if base:
        parts.append(f"--base-bin target/bench-bins/base/tlx --base-rev {base}")
    for s in a.inject_slow or []:
        parts.append(f"--inject-slow {s}")
    return " ".join(parts)


def cloud_command(a, rev, base, args):
    cmd = [sys.executable, os.path.join(ROOT, "scripts", "cloud_verify.py"), rev, "--provider", a.provider, "--bench", args,
           "--max-minutes", str(a.max_minutes + a.setup_minutes)]
    if a.instance_type:
        cmd += ["--instance-type", a.instance_type]
    if base:
        cmd += ["--bench-bin", f"base={base}"]
    return cmd


def track_history(directory, rev, base, slice_spec=""):
    """The suite history file a receipt directory holds for this run, or None:
    `bench/history/<rev>[-sliceIofN].json`, the file the remote `bench.py suite`
    wrote, read back so its own `commit`, `base` and `slice` are checked against
    the run. A history file of another revision, another base or another shard
    never gets recorded, whatever its file name is (HARNESS-06, HARNESS-12)."""
    hist = os.path.join(directory, "bench", "history")
    names = sorted(os.listdir(hist)) if os.path.isdir(hist) else []
    for name in names:
        if not name.endswith(".json"):
            continue
        try:
            with open(os.path.join(hist, name)) as source:
                h = json.load(source)
        except (OSError, ValueError):
            continue
        if not isinstance(h, dict) or not h.get("suite"):
            continue
        if not same_revision(h.get("commit"), rev, base_commit=True):
            continue
        have = (h.get("base") or {}).get("commit")
        # A baseline run must carry no base; an A/B run must carry the requested one.
        matched = same_revision(have, base, base_commit=True) if base else not have
        if matched and (h.get("slice") or "") == (slice_spec or ""):
            return os.path.join(hist, name)
    return None


def cmd_track(a):
    cold_cache = getattr(a, "cold_cache", False)
    if cold_cache and getattr(a, "isolate_cache", False):
        sys.exit("track: --cold-cache and --isolate-cache are mutually exclusive")
    if cold_cache and getattr(a, "with_tlc_companion", False):
        sys.exit("track: --cold-cache cannot be combined with --with-tlc-companion")
    slice_spec = getattr(a, "slice", "") or ""
    if slice_spec:
        # The remote suite validates the shard too; syntax errors are cheapest
        # to refuse here, before a cloud instance is started.
        try:
            bench_budget.parse_slice(slice_spec)
        except ValueError as e:
            sys.exit(str(e))
    rev = git("rev-parse", "--short=12", a.rev)
    hists = load_history()
    base = None if a.base == "none" else previous_recorded(rev, hists) if a.base == "auto" else git("rev-parse", "--short=12", a.base)
    args = remote_args(a, base)
    cmd = cloud_command(a, rev, base, args)
    print(f"track {rev}" + (f" slice {slice_spec}" if slice_spec else "") + f": base {base or 'none (baseline)'}\n  " + " ".join(cmd), flush=True)
    if a.dry_run:
        return 0
    bins = [("base", base, "")] if base else []
    # What is already there belongs to an earlier invocation; only the receipt
    # this launch writes may authorize it (HARNESS-06).
    before = cloud_receipt.receipt_names(BENCH_RESULTS)
    rc = subprocess.run(cmd, cwd=ROOT).returncode
    # A non-zero cloud_verify exit that is not a suite status produced no verdict
    # to record: a stale PASS file of an earlier run (or a partial copy this run
    # left behind) must not turn an infrastructure refusal, failure or the
    # deadline into a recorded pass (HARNESS-06).
    if not cloud_receipt.is_verdict_exit(rc):
        print(f"cloud_verify exited {rc}: not a suite status (0, 1 or 2), nothing recorded; "
              f"results and receipt, if any, stay in {BENCH_RESULTS}", file=sys.stderr)
        return 3
    d, _, problem = cloud_receipt.select_bench_receipt(BENCH_RESULTS, rev, bins, rc,
                                                      bench=[args], exclude=before)
    if problem:
        print(f"cloud_verify exited {rc} but no receipt authorizes recording it: {problem}", file=sys.stderr)
        return 3
    src = track_history(d, rev, base, slice_spec)
    if not src:
        # `track` never requests `--missing`, so an exit-0 launch must have
        # written its history; only the release campaign's `--missing` launches
        # have a completed no-op. Without the matching artifact there is no
        # result to record (`HARNESS-06`).
        print(f"receipt {os.path.join(d, 'cloud.json')} holds no suite history for {rev}"
              + (f" (base {base})" if base else "")
              + (f" slice {slice_spec}" if slice_spec else ""), file=sys.stderr)
        return 3
    print(f"track {rev}: receipt {os.path.relpath(d, ROOT)}, history {os.path.relpath(src, ROOT)}", flush=True)
    dst = install_history(src, history=HISTORY)
    with open(dst) as source:
        h = json.load(source)
    generate(refresh=True)
    print(f"copied {os.path.relpath(dst, ROOT)}, regenerated docs/performance.md; commit history, records, baselines, policy and report")
    v = h.get("verdict") or {"outcome": "INCONCLUSIVE", "count_failures": [], "regressions": [], "inconclusive": [], "skipped": []}
    print_verdict(h, v)
    return exit_status(v) if h.get("verdict") else INCONCLUSIVE


# ---------------------------------------------------------------- merge

# The header fields every slice of one suite run must agree on: the revision,
# the machine's instance type and architecture (checked separately: its launch
# identity names the zone and price, which differ between the spot instances a
# campaign uses), the measurement protocol (repeat count, selected sizes, TLC
# version, binaries) and the judgement thresholds (also separate, because a
# history written before that field existed used the suite defaults). A merged
# file is those slices' rows under one header, so a difference would make one
# file claim a protocol its rows were not produced under.
SUITE_MERGE_FIELDS = ("commit", "repeat", "sizes", "tla2tools", "bin", "runner_commit", "bin_revs")


def _machine_identity(h):
    """The hardware a history's rows were measured on: its parsed instance type
    and architecture, or the whole `machine` string when either cannot be
    parsed (a local or synthetic machine, which has no spot launch identity)."""
    from benchmarking.records import instance_info
    info = instance_info(h.get("machine") or "")
    if info["type"] and info["arch"]:
        return (info["type"], info["arch"])
    return h.get("machine")


def _judgement(h):
    """The thresholds a history was judged with; a history written before the
    field existed used the suite defaults (`suite` has no threshold options)."""
    return h.get("judgement") or {"threshold": 0.05, "max_noise": 0.25, "min_delta": 0.05}


def _base_commit(h):
    base = h.get("base") or {}
    return base.get("commit") or None


def run_evidence(run):
    """How much a run proves, in the store's `evidence` order.

    A completed run (newest first on a tie) over a timeout (by the bound it
    measured), over a run with expectation problems or no verdict (which proves
    only its date). The measured minimum is the final tie-break between two
    completed runs of the same key, because the suite's timing is the minimum of
    its repeats; `records.evidence_of` owns the tier order itself.
    """
    run = run or {}
    result = run.get("result")
    wall = run.get("min")
    wall = wall if isinstance(wall, (int, float)) and not isinstance(wall, bool) and math.isfinite(wall) else None
    tie = (-wall,) if result in COMPLETE and wall is not None and not run.get("count_problems") else (0.0,)
    return evidence_of(result, wall, run.get("date") or "",
                       count_problems=bool(run.get("count_problems")), tie=tie)


def _suite_pair_evidence(new, base):
    """Order two candidate measurements of one A/B key.

    `new` and `base` are selected together, so the pair a shard measured on one
    instance is never mixed with another shard's base run (the interleaved A/B
    contract of section 1). A pair whose two sides both completed proves most,
    then the new run's own evidence orders the candidates, then the base run's.
    "Completed" is `records.COMPLETE` with no expectation problems - not the
    report's looser `ok_result`, which counts a `skipped`/`killed` stub as
    finished and would let an empty pair beat a real measurement."""
    new_ev, base_ev = run_evidence(new), run_evidence(base or {})
    both = base is not None and new_ev[0] == 2 and base_ev[0] == 2
    return (both, new_ev, base_ev)


def cmd_suite_merge(a):
    """`suite-merge OUT IN...`: join the `--slice I/N` histories of one suite run.

    Slicing keeps every run of a model in one shard, so the slices are disjoint
    and the merged file is their union: all `runs`, every slice's `base.runs`,
    and the samples of each shard. A duplicate A/B key keeps the `(new, base)`
    pair one shard measured interleaved on one instance, never a new run from
    one shard with a base run from another. The verdict is judged again over
    the union with the thresholds the slices state (equal across inputs), so it
    describes the whole revision rather than any one shard. Like
    `tlcbase-merge`, the command writes the merged history; `suite-report`
    ingests it."""
    hs = []
    for p in a.inputs:
        h = runner.read_json(p)
        if not isinstance(h, dict) or not h.get("suite"):
            sys.exit(f"{p} is not a suite history file")
        hs.append(h)
    first = hs[0]
    for field in SUITE_MERGE_FIELDS:
        values = [h.get(field) for h in hs]
        if any(v != values[0] for v in values[1:]):
            sys.exit(f"{a.out}: the inputs disagree on {field} ({values!r}); merge slices of one suite run")
    machines = [_machine_identity(h) for h in hs]
    if any(m != machines[0] for m in machines[1:]):
        sys.exit(f"{a.out}: the inputs were measured on different machines ({machines!r}); "
                 "merge slices of one suite run")
    if any(_base_commit(h) != _base_commit(first) for h in hs):
        sys.exit(f"{a.out}: the inputs disagree on the A/B base revision "
                 f"({[_base_commit(h) for h in hs]!r}); merge slices of one suite run")
    judgements = [_judgement(h) for h in hs]
    if any(j != judgements[0] for j in judgements[1:]):
        sys.exit(f"{a.out}: the inputs were judged with different thresholds ({judgements!r})")

    out = {k: v for k, v in first.items()
           if k not in ("runs", "base", "samples", "verdict", "slices", "slice", "budget", "date", "date_end")}
    out["slices"] = [{"file": os.path.basename(p), "slice": h.get("slice"), "date": h.get("date"),
                      "date_end": h.get("date_end"), "runs": len(h.get("runs") or {}),
                      "machine": h.get("machine"), "budget": h.get("budget"),
                      "verdict": (h.get("verdict") or {}).get("outcome")} for p, h in zip(a.inputs, hs)]
    for kv in a.set:
        k, eq, v = kv.partition("=")
        if not eq:
            sys.exit(f"--set expects K=V, got {kv!r}")
        out[k] = v
    out["date"] = min(h.get("date") or "" for h in hs)
    out["date_end"] = max((h.get("date_end") or h.get("date") or "") for h in hs)
    # The shards' hardware agrees; their launch identities differ by zone and
    # price, so the merged header states one deterministically and each shard's
    # own string stays in `slices`.
    out["machine"] = min(h.get("machine") or "" for h in hs)
    out["runs"], base_runs, samples, origin = {}, {}, [], {}
    ab = bool(_base_commit(first))
    for p, h in zip(a.inputs, hs):
        shard_base = (h.get("base") or {}).get("runs") or {}
        for key, run in (h.get("runs") or {}).items():
            if not ab:
                if key in out["runs"] and run_evidence(run) <= run_evidence(out["runs"][key]):
                    print(f"{key}: {p} proves no more than {origin[key]}; keeping the stronger run", file=sys.stderr)
                    continue
                out["runs"][key], origin[key] = run, p
                continue
            # An A/B row is the pair this shard measured interleaved on one
            # instance: selecting the new run and its base run separately could
            # divide one shard's new timing by another shard's base timing.
            current = (out["runs"][key], base_runs.get(key)) if key in out["runs"] else None
            if current is not None and _suite_pair_evidence(run, shard_base.get(key)) <= _suite_pair_evidence(*current):
                print(f"{key}: {p} proves no more than {origin[key]}; keeping the interleaved pair", file=sys.stderr)
                continue
            out["runs"][key], origin[key] = run, p
            if key in shard_base:
                base_runs[key] = shard_base[key]
            else:
                # The selected shard did not measure a base for this entry, so
                # no base run of another shard may stand in for it.
                base_runs.pop(key, None)
        for sample in h.get("samples") or []:
            if isinstance(sample, dict):
                samples.append(sample)
    if _base_commit(first):
        out["base"] = {"commit": _base_commit(first), "runs": base_runs}
    out["samples"] = sorted(samples, key=lambda s: json.dumps(s, sort_keys=True))
    skipped = []
    for h in hs:
        skipped += list((h.get("verdict") or {}).get("skipped") or [])
    skipped = [k for k in dict.fromkeys(skipped) if (out["runs"].get(k) or {}).get("result") not in COMPLETE]
    j = judgements[0]
    compare = lambda ra, rb: compare_runs(ra, rb, metric="wall", threshold=j["threshold"], max_noise=j["max_noise"],
                                                min_delta=j["min_delta"], distinct_success_only=True)
    v = judge(base_runs if _base_commit(first) else None, out["runs"], [], skipped, compare)
    out["verdict"] = v
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    with open(a.out, "w") as stream:
        json.dump(out, stream, indent=1, sort_keys=True)
    print(f"{len(out['runs'])} runs ({len(skipped)} skipped) from {len(hs)} slices -> {a.out}", flush=True)
    print_verdict(out, v)
    return exit_status(v)
