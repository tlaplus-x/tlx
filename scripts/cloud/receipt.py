"""Cloud receipt validation, atomic receipt publication and bench path parsing.

A completed benchmark launch leaves ``cloud.json`` next to its results; this
module owns the one validator and the atomic replacement that publishes it
(``harness.storage.atomic_json_replace``).  It also owns the bench-binary path
rules, because the receipt records the same binaries a bench command names.
"""
import json
import os
import re
import shlex
import time

from benchmarking.records import same_revision
from cloud.config import ROOT
from harness import storage

# Where a launch writes its result directory, relative to the checkout root.
BENCH_RESULTS = ("target", "bench")

#: The remote paths of the --bench-bin binaries and of the uploaded revision.
BENCH_BINS = "target/bench-bins"   # under ~/tlx: the --bench-bin binaries, <NAME>/tlx
HEAD_BINARY = "target/release/tlx"  # under ~/tlx: the binary of the uploaded revision

# Bench subcommands that execute no tlx binary at all: `tlcbase` measures TLC
# alone (and its merge/report subcommands only read the files it wrote).
TLC_ONLY_COMMANDS = frozenset({"tlcbase", "tlcbase-merge", "tlcbase-report"})

# Bench subcommands, and the option that names the binary each one measures:
# omitting it falls back to building HEAD's target/release/tlx, so such a
# command still needs that build even when another binary option is present
# (`suite --base-bin ...` measures HEAD's binary against the base). A
# subcommand that is not here keeps the build. `liveness` is deliberately
# absent: its rustc probes link HEAD's own `target/release/deps/libtlx_*.rlib`,
# which only HEAD's build produces, whatever --before-bin/--after-bin name.
DEFAULT_HEAD_OPTION = {
    "suite": "--bin", "track": "--bin", "profile": "--bin", "coverage": "--bin",
    "disk": "--bin", "ab": "--bin", "perf": "--bin", "layout": "--bin",
    "ttfr": "--bin",
}

# Bench options whose value names a tlx binary, either as NAME=PATH (the
# repeatable --bin of ab/perf/layout/disk) or as a bare PATH
# (suite/profile/coverage and --after-bin). --stats-bin names one of those
# names, so it is not a path.
BINARY_OPTIONS = ("--bin", "--base-bin", "--before-bin", "--after-bin")


def parse_bench_bin(spec):
    """NAME=REV[:FEATURES] (FEATURES comma-separated cargo features of
    tlx-cli) -> (name, rev, features)."""
    name, sep, rest = spec.partition("=")
    rev, _, features = rest.partition(":")
    if not sep or not re.fullmatch(r"[A-Za-z0-9_.-]+", name) or not rev:
        raise ValueError(f"--bench-bin expects NAME=REV[:FEATURES], got {spec!r}")
    return name, rev, features


def bench_binary_paths(words):
    """The tlx binaries one `--bench` command names ([] when it names none)."""
    paths = []
    for i, w in enumerate(words):
        value = None
        for opt in BINARY_OPTIONS:
            if w == opt and i + 1 < len(words):
                value = words[i + 1]
            elif w.startswith(opt + "="):
                value = w[len(opt) + 1:]
            if value is not None:
                break
        if value is None:
            continue
        name, sep, rest = value.partition("=")
        # `--bin NAME=PATH` or a bare `--bin PATH`: NAME is the short label of a
        # binary, never a path, so the same split as parse_bench_bin's.
        paths.append(rest if sep and re.fullmatch(r"[A-Za-z0-9_.-]+", name) else value)
    return paths


def _is_head_binary(path):
    """Whether `path` names the uploaded revision's own binary: a relative
    `target/release/tlx`, its absolute form, or the `~/tlx` one."""
    norm = os.path.normpath(path)
    return norm == HEAD_BINARY or norm.endswith("/" + HEAD_BINARY)


def head_binary_needed(cmds):
    """Whether a bench pass executes the uploaded revision's own binary.

    A command that names the binary it measures and every other one it runs
    (`suite --bin target/bench-bins/<name>/tlx`, `ab --bin a=... --bin b=...`)
    never builds or runs `target/release/tlx`, and `tlcbase` runs TLC alone;
    building HEAD for those costs the instance a cold release build of the whole
    workspace for nothing. Everything else -- an unqualified `run`, `suite
    --base-bin ...` (whose --bin defaults to HEAD), a subcommand this does not
    recognize -- keeps the build: a command whose binary resolution is not
    provable here can never silently measure the wrong thing.
    """
    if not cmds:
        return True
    for c in cmds:
        try:
            words = shlex.split(c)
        except ValueError:
            return True
        if not words:
            return True
        sub = words[0]
        if sub in TLC_ONLY_COMMANDS:
            continue
        primary = DEFAULT_HEAD_OPTION.get(sub)
        if primary is None:
            return True
        if not any(w == primary or w.startswith(primary + "=") for w in words):
            return True          # omitting it measures HEAD's binary
        if any(_is_head_binary(p) for p in bench_binary_paths(words)):
            return True
    return False


# ------------------------------------------------------- bench result receipts
# HARNESS-06 and HARNESS-12: `scripts/bench.py track` decides what to record
# after a cloud bench launch from the invocation's own receipt
# (`target/bench/<run>/cloud.json`), never from the newest directory's mtime.
# The receipt binds the revision, the external binaries the launch built and the
# exit status of the run; one validator checks every binding field, so no reader
# can adopt a run through the single field it happens to like.
#
# A completed suite ends in one of `bench_suite`'s statuses (PASS, REGRESSION,
# INCONCLUSIVE); any other exit of `cloud_verify.py` is an infrastructure
# refusal, failure or the deadline's, and the receipt next to it is failure
# evidence, never a result to record.
VERDICT_EXITS = (0, 1, 2)


def bench_results_dir(root=ROOT):
    """`root/target/bench`: where `cloud_verify.py --bench` leaves each launch's
    result directory and its receipt."""
    from pathlib import Path
    return Path(root).joinpath(*BENCH_RESULTS)


def is_verdict_exit(code):
    """True when `code` is a status a completed benchmark suite produces: the
    infrastructure codes (INFRA_FAIL, a stop code, DEADLINE_RC) are not."""
    return code in VERDICT_EXITS


def same_rev(a, b):
    """Two spellings of one revision (the store's one rule, `records.same_revision`).

    Strict: a `-dirty` spelling names an unpushed working tree and never
    authorizes a clean launch or a clean binary pin. The base-commit form is
    reserved for the suite history, whose `commit` appends `-dirty` to the
    runner commit a launch's receipt pins.
    """
    return same_revision(str(a or ""), str(b or ""))


def read_receipt(directory):
    """The cloud receipt of one result directory, or None: `cloud.json`, the
    file a launch writes to bind its results to what it actually ran."""
    try:
        with open(os.path.join(directory, "cloud.json"), encoding="utf-8") as source:
            receipt = json.load(source)
    except (OSError, ValueError):
        return None
    return receipt if isinstance(receipt, dict) else None


def write_receipt(directory, receipt):
    """Write `receipt` as the directory's `cloud.json` atomically and return its path."""
    path = os.path.join(directory, "cloud.json")
    storage.atomic_json_replace(path, receipt, indent=1)
    return path


def cloud_receipt(a, sha, rc, *, phases, rust, crates, machine, bins, then_results, fetched_at, currency):
    """The receipt of one launch (its result directory's `cloud.json`): what ran
    and how it ended. It is written for every invocation that produced a result
    directory - a machine that never came up, a refused launch that still
    fetched partial results and a failed run included - so a later reader binds
    the results to this invocation instead of guessing by mtime (HARNESS-06).
    Only the fields a launched `machine` can state are added when one exists."""
    receipt = {"provider": a.provider, "arch": a.arch, "rev": sha, "verify_exit": rc, "verify_env": a.env,
               "rust_from": rust, "crates_from": crates, "fetched_at": fetch_stamp(fetched_at),
               "phases_s": {k: (round(v) if isinstance(v, float) else v) for k, v in phases.items()}}
    if machine is not None:
        o = machine.offer
        receipt.update({"instance": machine.id, "instance_type": o.itype, "vcpus": o.vcpus, "region": o.region,
                        "zone": o.zone, "market": o.market, "spot_price_per_hour": o.price, "currency": currency,
                        "wall_s": round(machine.wall()), "estimated_cost": round(machine.cost(), 4)})
    if a.then:
        receipt["then"] = then_results
    if a.oracle:
        receipt["oracle"] = a.oracle
    if a.bench:
        receipt["bench"] = a.bench
        receipt["bench_bins"] = [{"name": n, "rev": s, "features": f} for n, s, f in bins]
    return receipt


def fetch_stamp(when):
    """The receipt's fetch cutoff: the wall-clock time of the last successful
    result transfer, so a partial local copy says up to when it is complete."""
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(when)) if when else None


def receipt_problem(receipt, rev, bench_bins=(), exit_code=0, bench=None):
    """Why `receipt` does not authorize the benchmark run of `rev` with
    `bench_bins` that exited `exit_code`, or None when it does. Every identity
    and scope field is validated here (HARNESS-12):
      rev         the receipt's revision is this run's revision;
      verify_exit the receipt states this run's exit status, so a stale PASS
                  left next to a failed run cannot authorize anything;
      bench       the receipt is of a benchmark launch;
      bench_bins  the same external binaries (name and revision) were built.
    When `bench` is given, the receipt must also have requested exactly those
    remote bench command strings: a launch of the same revision with other
    arguments (e.g. another `--slice I/N` shard) is a different invocation and
    does not authorize recording this one. Two receipts of the *same* launch
    arguments remain ambiguous and are refused (HARNESS-06).
    `bench_bins` are the requested `(name, rev, features)` triples; a binary the
    receipt does not pin is a mismatch, not a wildcard (HARNESS-19)."""
    if not same_rev(receipt.get("rev"), rev):
        return f"receipt revision {receipt.get('rev') or '?'} is not {rev}"
    if receipt.get("verify_exit") != exit_code:
        return f"receipt exit {receipt.get('verify_exit')!r} is not {exit_code}"
    if not receipt.get("bench"):
        return "receipt is not of a benchmark launch"
    if bench is not None and list(receipt.get("bench") or []) != list(bench):
        return f"receipt bench {receipt.get('bench')!r} is not {list(bench)!r}"
    want = {name: bref for name, bref, _ in bench_bins}
    got = {b.get("name"): b.get("rev") for b in receipt.get("bench_bins") or [] if isinstance(b, dict)}
    if set(want) != set(got):
        return f"receipt built {sorted(map(str, got))}, not {sorted(want)}"
    for name, wanted in want.items():
        if not same_rev(got.get(name), wanted):
            return f"receipt binary {name}@{got.get(name) or '?'} is not {name}@{wanted}"
    return None


def receipt_names(directory):
    """The result-directory names under `directory` right now.

    A launch gets a fresh time-stamped directory of its own
    (`cloud/setup.local_dir`), so the names present before it starts are exactly
    the earlier invocations' receipts: one of those must never authorize this
    run (`HARNESS-06`). A resumed campaign re-issues the same command (a
    0-missing launch writes no history file, so its name is not taken), and
    without this the previous no-op's receipt would either double the match or
    stand in for a run that wrote none.
    """
    from pathlib import Path
    path = Path(directory)
    return frozenset(entry.name for entry in path.iterdir() if entry.is_dir()) if path.is_dir() else frozenset()


def select_bench_receipt(directory, rev, bench_bins=(), exit_code=0, bench=None, exclude=()):
    """The one result directory under `directory` whose receipt authorizes the
    benchmark run of `rev` with `bench_bins` that exited `exit_code`, as
    `(path, receipt, problem)`. `bench` optionally names the exact remote bench
    command strings of this invocation, so the shards of one revision select
    their own receipts instead of each other's. No match (the launch wrote no
    receipt, or its results did not come back) and more than one match (two
    concurrent runs of the same revision and arguments) both authorize nothing:
    the caller must refuse instead of guessing by mtime (HARNESS-06). `problem`
    is None exactly when a unique directory was found. `exclude` names the
    result directories that were already there before this invocation (see
    `receipt_names`): a stale PASS left by an earlier resumed campaign never
    authorizes a run that measured nothing (`HARNESS-06`)."""
    excluded = frozenset(exclude)
    matches = []
    for name in sorted(os.listdir(directory)) if os.path.isdir(directory) else []:
        if name in excluded:
            continue
        path = os.path.join(directory, name)
        if not os.path.isdir(path):
            continue
        receipt = read_receipt(path)
        if receipt is not None and receipt_problem(receipt, rev, bench_bins, exit_code, bench) is None:
            matches.append((path, receipt))
    if not matches:
        return None, None, f"no receipt under {directory} authorizes rev {rev} (exit {exit_code})"
    if len(matches) > 1:
        return None, None, "more than one receipt matches: " + ", ".join(sorted(os.path.basename(d) for d, _ in matches))
    return matches[0][0], matches[0][1], None
