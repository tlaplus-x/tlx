"""The fixed benchmark suite's manifest, selection and sharding.

`bench.py suite` measures the models of `bench/suite.json`; this module owns what
that run is: the manifest schema, the `-tlc` companion expansion, the LPT cost
sharding, `--missing` matching against the canonical store and the oracle
cross-check. It measures nothing (that is `benchmarking/suite_run.py`) and knows
nothing about a cloud launch (that is `benchmarking/suite_track.py`).

`benchmarking/bench_suite.py` is the CLI facade over the three, so the
`bench.py suite*` command surface stays one parser and one dispatch.
"""
import json
import os
import re
import sys

from benchmarking import bench_budget
from benchmarking import models as bench_models
from benchmarking.legacy import missing_input
from benchmarking.records import ROOT as RECORDS_ROOT, digest, same_revision

ROOT = str(RECORDS_ROOT)
SUITE = os.path.join(ROOT, "bench", "suite.json")
SIZES = ("small", "medium", "large", "huge")
DEFAULT_SIZES = "small,medium,large"
MODES = ("compile", "interp", "default", "tlc")
EXPECT_SOURCES = ("tlc-oracle", "tlc-bench", "tlx-pinned", "unpinned")
COUNT_FIELDS = ("distinct", "generated", "depth")
# Runs that produced no verdict at all: the runner's own timeout, the budget
# refusing to start one (`None` before a run, "skipped" when it is not started),
# and the parser's "unknown" (a killed or OOM'ed child). They have no counts of
# their own and are the incomplete-run gate's business - in the suite and in
# bench.py's repeated runs and scaling repeats, which read this contract.
UNFINISHED = (None, "timeout", "killed", "unknown", "skipped")
# The fields of one sample kept in a run record's `samples`/`warmups` lists: the
# mode contract (result and counts), what explains it (the violated name, the
# error text, TLC compatibility, the optimizations applied) and its cost. The
# history's top-level `samples` array keeps the full parsed sample of every run.
SAMPLE_FIELDS = ("result", "violated", "error", "distinct", "generated", "depth",
                 "compatibility", "optimizations", "wall_s", "cpu_s", "maxrss_mib", "native_coverage")


def load_manifest(path=SUITE):
    """The manifest of the benchmark suite (bench/suite.json), validated.

    A checkout without the store has no manifest: the refusal names the file it
    needs rather than raising `FileNotFoundError` from `open`, and it is the
    first thing every reader of a store file reaches, so the whole class of
    missing store inputs reports the same way.
    """
    try:
        with open(path) as source:
            man = json.load(source)
    except FileNotFoundError:
        raise SystemExit(missing_input(path, ROOT))
    problems = validate_manifest(man)
    if problems:
        raise ValueError("invalid benchmark manifest:\n  " + "\n  ".join(problems))
    return man


def validate_manifest(man):
    """The problems of a manifest (empty if it is well-formed)."""
    problems = []
    if man.get("version") != 1:
        problems.append("version must be 1")
    seen = set()
    for i, m in enumerate(man.get("models") or []):
        mid = m.get("id")
        where = f"models[{i}] {mid!r}"
        if not isinstance(mid, str) or not mid:
            problems.append(f"{where}: missing id")
            continue
        if mid in seen:
            problems.append(f"{where}: duplicate id")
        seen.add(mid)
        if m.get("size") not in SIZES:
            problems.append(f"{where}: size must be one of {', '.join(SIZES)}")
        if not isinstance(m.get("timeout_s"), int) or m["timeout_s"] <= 0:
            problems.append(f"{where}: timeout_s must be a positive integer")
        runs = m.get("runs")
        if not runs:
            problems.append(f"{where}: no runs")
        pairs = set()
        for r in runs or []:
            if r.get("mode") not in MODES:
                problems.append(f"{where}: run mode must be one of {', '.join(MODES)}")
            if not isinstance(r.get("workers"), int) or r["workers"] < 1:
                problems.append(f"{where}: run workers must be a positive integer")
            extra_args = r.get("args", [])
            if not isinstance(extra_args, list) or not all(isinstance(a, str) for a in extra_args):
                problems.append(f"{where}: args must be a list of strings")
                extra_args = []
            env = r.get("env", {})
            if not isinstance(env, dict) or not all(isinstance(k, str) and isinstance(v, str) for k, v in env.items()):
                problems.append(f"{where}: env must be an object of string values")
                env = {}
            identity = (r.get("mode"), r.get("workers"), tuple(extra_args), repr(r.get("cgroup_mib")), tuple(sorted(env.items())))
            if identity in pairs:
                problems.append(f"{where}: duplicate run {r.get('mode')} {r.get('workers')}w")
            pairs.add(identity)
            if r.get("cgroup_mib") is not None and (type(r["cgroup_mib"]) is not int or r["cgroup_mib"] < 1):
                problems.append(f"{where}: cgroup_mib must be positive")
        ex = m.get("expect")
        if not isinstance(ex, dict) or not ex.get("result") and ex.get("source") != "unpinned":
            problems.append(f"{where}: expect.result is required")
            continue
        if ex.get("source") not in EXPECT_SOURCES:
            problems.append(f"{where}: expect.source must be one of {', '.join(EXPECT_SOURCES)}")
        if ex.get("source") != "unpinned" and ex.get("result") == "success" and not isinstance(ex.get("distinct"), int):
            problems.append(f"{where}: a pinned successful search needs expect.distinct")
        for f in COUNT_FIELDS:
            if f in ex and ex[f] is not None and not isinstance(ex[f], int):
                problems.append(f"{where}: expect.{f} must be an integer")
    return problems


# The adaptive tier chooser (TLX_MIXED_ADAPT) decides per function and per run
# which of two paths a mixed function takes, so a measurement of a model whose
# verdict it moves is not reproducible between runs. Pinning it makes the
# judgement reproducible, and because the pin is part of the run's environment
# it is part of the key: the pinned configuration sits beside the adaptive one
# instead of replacing it. `pin_adapt` in the manifest names the families whose
# verdict is tier-determined; a run pins them only when it is asked to.
PIN_ADAPT = {"TLX_MIXED_ADAPT": "0"}

# A manifest run mode whose search may be reduced, and the TLC-compatible mode
# that measures the same configuration unreduced. A default-mode run applies
# automatic symmetry, so its timing is not the unreduced search's; running the
# companion on the same instance is what makes the two quotable as a ratio
# (docs/research/speedup-audit.md section 3, item 3).
COMPANION_MODES = {"default": "tlc"}
# The expectation sources a companion's counts may be checked against: they were
# pinned from TLC itself. A pin taken from a reduced run (`tlx-pinned`) says what
# the reduction reached, not what the unreduced twin explores.
TLC_DERIVED_EXPECT = ("tlc-oracle", "tlc-bench")


def companion_expect(expect):
    """The mode contract of a default-mode run's unreduced companion.

    The companion's counts are TLC's, so a manifest pin taken from TLC applies
    unchanged. A pin taken from a reduced run cannot: the companion exists to
    measure the unreduced counts, and checking them against the reduced pin
    would reject the very measurement it was scheduled to collect. Its verdict
    still applies.
    """
    expect = expect or {}
    if expect.get("source") in TLC_DERIVED_EXPECT:
        return dict(expect)
    return {"result": expect.get("result"), "source": "unpinned"}


# Fallback per-run cost estimates (seconds) used for LPT sharding and
# shortest-estimated-first scheduling when neither stored tlx records nor TLC
# timings exist for a model.
SIZE_FALLBACK_S = {"small": 2.0, "medium": 30.0, "large": 180.0, "huge": 600.0}
_CANONICAL_MODES = {"compile": "-compile", "interp": "-interp", "tlc": "-tlc", "default": "default"}


def _canonical_mode(mode):
    return _CANONICAL_MODES.get(mode, mode)


def _companion_identity(e):
    """Identity shared by a default-mode run and its unreduced `-tlc` twin."""
    args = tuple(a for a in (e.get("args") or []) if a != "-tlc")
    return (e["model"], e["workers"], args, e.get("cgroup_mib"),
            repr(sorted((e.get("env") or {}).items())))


def _is_companion_entry(e):
    return e["mode"] == "tlc" or (e["mode"] == "compile" and "-tlc" in (e.get("args") or []))


def with_companions(es):
    """`es` with each default-mode run followed by its same-instance `-tlc` twin.

    The twin repeats the run's model, worker count, timeout, extra arguments,
    environment and memory limit, so both sides are measured under one cache
    policy; it is measured immediately after its reduced run, and it is skipped
    when the selection already measures that exact configuration with `mode ==
    "tlc"` or `mode == "compile"` + `"-tlc"` in `args`, or when the default run
    already asks for `-tlc` through its arguments.
    """
    covered = {_companion_identity(e) for e in es if _is_companion_entry(e)}
    out = []
    for e in es:
        out.append(e)
        mode = COMPANION_MODES.get(e["mode"])
        if mode is None or "-tlc" in (e.get("args") or []):
            continue
        identity = _companion_identity(e)
        if identity in covered:
            continue
        covered.add(identity)
        out.append({**e, "mode": mode,
                    "key": e["key"].replace(f":{e['mode']}:", f":{mode}:", 1),
                    "expect": companion_expect(e["expect"])})
    return out


def cost_indices(records):
    """Build `(tlx_walls, tlc_walls)` from stored canonical records for scheduling."""
    from benchmarking.records import COMPLETE
    tlx_ranked, tlc_ranked = {}, {}
    for r in records or ():
        wall = (r.get("metrics") or {}).get("wall_s")
        if (r.get("counts") or {}).get("result") not in COMPLETE or not wall or wall <= 0:
            continue
        rank = (r.get("date") or "", r.get("id") or "")
        if r.get("tool") == "tlc":
            key = (r["model"], r["workers"])
            if key not in tlc_ranked or rank >= tlc_ranked[key][0]:
                tlc_ranked[key] = (rank, float(wall))
        elif r.get("tool") == "tlx":
            key = (r["model"], r["mode"], r["workers"])
            if key not in tlx_ranked or rank >= tlx_ranked[key][0]:
                tlx_ranked[key] = (rank, float(wall))
            c = r.get("configuration") or {}
            if r.get("mode") == "-compile" and c.get("compatibility") is True and "-tlc" in (c.get("args") or []):
                twin_k = (r["model"], "-tlc", r["workers"])
                if twin_k not in tlx_ranked:
                    tlx_ranked[twin_k] = (rank, float(wall))
    return ({k: v for k, (_, v) in tlx_ranked.items()},
            {k: v for k, (_, v) in tlc_ranked.items()})


def estimate_entry_cost(entry, *, tlx_walls=None, tlc_walls=None):
    """Estimated seconds for one suite entry: stored tlx, else TLC, else size fallback."""
    timeout = float(entry["timeout_s"])
    model, workers = entry["model"], entry["workers"]
    mode = _canonical_mode(entry["mode"])
    if tlx_walls and (w := tlx_walls.get((model, mode, workers))):
        return min(timeout, float(w))
    if tlc_walls and (w := tlc_walls.get((model, workers))):
        return min(timeout, float(w))
    w1 = (tlc_walls.get((model, 1)) if tlc_walls else None) or entry.get("tlc_1w_s")
    if w1 and w1 > 0:
        est = float(w1) if workers == 1 else max(1.0, float(w1) / 4.0)
        return min(timeout, est)
    return min(timeout, SIZE_FALLBACK_S.get(entry.get("size"), 60.0))


def _group_by_model(es):
    groups = {}
    for e in es:
        groups.setdefault(e["model"], []).append(e)
    return groups


def slice_entries(es, slice_spec, *, records=None):
    """Return the entries for the `I/N` LPT-balanced model slice.

    All selected runs of a model stay in the same slice so `--with-tlc-companion`
    same-instance pairing is preserved.
    """
    index, total = bench_budget.parse_slice(slice_spec)
    groups = _group_by_model(es)
    if not groups:
        return []
    tlx_walls, tlc_walls = cost_indices(records)
    costs = {mid: sum(estimate_entry_cost(e, tlx_walls=tlx_walls, tlc_walls=tlc_walls) for e in runs)
             for mid, runs in groups.items()}
    chosen = bench_budget.balance_slices(list(groups), total, costs.__getitem__)[index - 1]
    return [e for mid in chosen for e in groups[mid]]


def order_entries_shortest_first(es, *, records=None):
    """Order entries shortest-estimated-first by model, keeping each model's runs grouped."""
    groups = _group_by_model(es)
    if not groups:
        return []
    tlx_walls, tlc_walls = cost_indices(records)
    costs = {mid: sum(estimate_entry_cost(e, tlx_walls=tlx_walls, tlc_walls=tlc_walls) for e in runs)
             for mid, runs in groups.items()}
    ordered_models = sorted(groups, key=lambda mid: (costs[mid], mid))
    return [e for mid in ordered_models for e in groups[mid]]


def _expected_cache(isolate_cache, env=None):
    """Exact `provenance.cache` dict this suite run will produce for an entry."""
    if isolate_cache:
        return {"mode": "fresh-per-model", "initial_state": "empty", "warmup": True}
    mode = "inherited" if (env or {}).get("TLX_CACHE") or os.environ.get("TLX_CACHE") else "shared-batch"
    return {"mode": mode, "initial_state": "unknown", "warmup": True}


def _planned_twin_key(entry, *, revision, instance_type, instance_arch, digest_val, tlc_version, cache):
    """The `bench_records.twin_key` this suite invocation will produce for `entry`."""
    from benchmarking import bench_records
    probe = {
        "model": entry["model"],
        "revision": revision,
        "instance": {"type": instance_type, "arch": instance_arch},
        "workers": entry["workers"],
        "content_digest": digest_val,
        "tlc_version": tlc_version,
        "configuration": {
            "args": list(entry.get("args") or []),
            "env": entry.get("env") or None,
            "cgroup_mib": entry.get("cgroup_mib"),
            "hogs": 0,
            "variant": None,
        },
        "provenance": {"cache": cache},
    }
    return bench_records.twin_key(probe)


def _record_satisfies_entry(r, entry, *, revision, instance_type, digest_val, isolate_cache=False,
                            cold_cache=False, instance_arch=None, tlc_version=None):
    """Whether canonical store record `r` satisfies suite `entry`."""
    from benchmarking import bench_records
    if not revision or not instance_type or not digest_val:
        return False
    if (r.get("tool") != "tlx" or r.get("model") != entry["model"]
            or r.get("workers") != entry["workers"]
            or not same_revision(r.get("revision"), revision)
            or (r.get("instance") or {}).get("type") != instance_type
            or r.get("content_digest") != digest_val):
        return False
    if cold_cache:
        if instance_arch is not None and (r.get("instance") or {}).get("arch") != instance_arch:
            return False
        if tlc_version is not None and r.get("tlc_version") != tlc_version:
            return False
    c = r.get("configuration") or {}
    want_env = entry.get("env") or None
    got_env = c.get("env") or None
    if c.get("cgroup_mib") != entry.get("cgroup_mib") or got_env != want_env:
        return False
    check_row = r if not want_env else {**r, "configuration": {**c, "env": None}}
    if cold_cache:
        if not bench_records.eligible_cold(check_row):
            return False
    else:
        if not bench_records.eligible(check_row):
            return False
        cache = (r.get("provenance") or {}).get("cache") or {}
        if isolate_cache and cache.get("mode") != "fresh-per-model":
            return False
    want_mode = _canonical_mode(entry["mode"])
    want_args = list(entry.get("args") or [])
    got_args = list(c.get("args") or [])
    if want_mode == "-tlc":
        if r.get("mode") == "-tlc" and got_args == want_args:
            return True
        return (bench_records.is_unreduced_twin(r)
                and [a for a in got_args if a != "-tlc"] == [a for a in want_args if a != "-tlc"])
    if want_mode == "-compile" and "-tlc" in want_args:
        return (r.get("mode") == "-compile" and got_args == want_args
                and bench_records.is_unreduced_twin(r))
    return r.get("mode") == want_mode and got_args == want_args


def filter_missing_entries(es, records, *, revision, instance_type, digests,
                           with_tlc_companion=False, isolate_cache=False,
                           cold_cache=False,
                           instance_arch=None, tlc_version=None, expected_cache=None):
    """Return `(missing_entries, satisfied_count)` against canonical `records`.

    When `with_tlc_companion` is active, a `default` entry and its matching
    unreduced twin must either already be paired in `records` via
    `bench_records.unreduced_twin` (matching `fresh-per-model` when
    `isolate_cache` is set), or else any already-present half must match the
    exact `bench_records.twin_key` that this invocation will produce so the
    newly collected half pairs with it.
    """
    from benchmarking import bench_records
    twins = bench_records.unreduced_twins(records) if with_tlc_companion else {}
    default_identities = set()
    paired_identities = set()
    if with_tlc_companion:
        for e in es:
            if e["mode"] != "default" or "-tlc" in (e.get("args") or []):
                continue
            ident = _companion_identity(e)
            default_identities.add(ident)
            matches = [r for r in records if _record_satisfies_entry(
                r, e, revision=revision, instance_type=instance_type,
                digest_val=digests.get(e["model"]), isolate_cache=isolate_cache,
                cold_cache=cold_cache, instance_arch=instance_arch, tlc_version=tlc_version)]
            if any(bench_records.unreduced_twin(r, twins) is not None for r in matches):
                paired_identities.add(ident)
    missing, satisfied = [], 0
    for e in es:
        matches = [r for r in records if _record_satisfies_entry(
            r, e, revision=revision, instance_type=instance_type,
            digest_val=digests.get(e["model"]), isolate_cache=isolate_cache,
            cold_cache=cold_cache, instance_arch=instance_arch, tlc_version=tlc_version)]
        if not matches:
            missing.append(e)
            continue
        if with_tlc_companion:
            ident = _companion_identity(e)
            is_default = e["mode"] == "default" and "-tlc" not in (e.get("args") or [])
            is_twin = _is_companion_entry(e)
            if (is_default or is_twin) and ident in default_identities and ident not in paired_identities:
                cache = expected_cache if expected_cache is not None else _expected_cache(isolate_cache, e.get("env"))
                planned_key = _planned_twin_key(
                    e, revision=revision, instance_type=instance_type, instance_arch=instance_arch,
                    digest_val=digests.get(e["model"]), tlc_version=tlc_version, cache=cache)
                if planned_key is None or not any(
                        bench_records.twin_key(r) == planned_key
                        and (not is_twin or bench_records.is_unreduced_twin(r))
                        for r in matches):
                    missing.append(e)
                    continue
        satisfied += 1
    return missing, satisfied


def entries(man, sizes=DEFAULT_SIZES, models="", modes="", pin_adapt="", with_tlc_companion=False, workers=""):
    """The runs to measure: [{key, model, size, mode, workers, timeout_s, expect, tlc_1w_s}].
    `key` has the form of bench.py's history keys (tier:model:mode:Nw, tier = size)."""
    sizes = [s for s in sizes.split(",") if s] if sizes != "all" else list(SIZES)
    bad = [s for s in sizes if s not in SIZES]
    if bad:
        raise ValueError(f"unknown size(s) {bad}; known: {', '.join(SIZES)}, all")
    only = [x for x in models.split(",") if x]
    modes = {x for x in modes.split(",") if x}
    if bad := modes - set(MODES):
        raise ValueError(f"unknown mode(s): {', '.join(sorted(bad))}")
    worker_set = set()
    for raw_w in [x.strip() for x in str(workers or "").split(",") if x.strip()]:
        if not raw_w.isdigit() or int(raw_w) <= 0:
            raise ValueError(f"invalid worker count {raw_w!r}; expected positive integer")
        worker_set.add(int(raw_w))
    out = []
    for m in man["models"]:
        if m["size"] not in sizes or (only and not any(o == m["id"] or o in m["id"] for o in only)):
            continue
        for r in m["runs"]:
            if modes and r["mode"] not in modes:
                continue
            if worker_set and r["workers"] not in worker_set:
                continue
            env = r.get("env") or None
            if pin_adapt and r["mode"] in ("compile", "default") and (pin_adapt == "all" or m.get("pin_adapt")):
                env = {**(env or {}), **PIN_ADAPT}
            r = {**r, "env": env}
                # A run's own environment is part of its identity: a pinned adaptive
            # tier is a different measurement, not a silent replacement of the
            # adaptive one (docs/benchmarking.md 6.4).
            identity = [r.get("args"), r.get("cgroup_mib"), r.get("env")]
            suffix = ":" + digest(identity)[:8] if any(identity) else ""
            out.append({"key": f"{m['size']}:{m['id']}:{r['mode']}:{r['workers']}w" + suffix, "model": m["id"], "size": m["size"],
                        "mode": r["mode"], "workers": r["workers"], "timeout_s": m["timeout_s"], "expect": m["expect"],
                        "tlc_1w_s": m.get("tlc_1w_s"), "args": r.get("args", []),
                        "cgroup_mib": r.get("cgroup_mib"), "env": r.get("env") or None,
                        "category": r.get("category", m.get("category", []))})
    return with_companions(out) if with_tlc_companion else out


def check_counts(rec, expect):
    """The mismatches of run record `rec` against the expected counts: a
    different kind of result always; for a pinned successful search also
    distinct, generated and depth (exact for a complete search under BFS)."""
    if not expect or expect.get("source") == "unpinned" and not expect.get("result"):
        return []
    out = []
    if rec.get("result") != expect.get("result"):
        out.append(f"result {rec.get('result')!r}, expected {expect.get('result')!r}")
        return out
    if rec.get("result") == "success" or expect.get("result") == "liveness failure":
        for f in COUNT_FIELDS:
            want = expect.get(f)
            if want is not None and rec.get(f) != want:
                out.append(f"{f} {rec.get(f)}, expected {want}")
    return out


def sample_record(r):
    """The mode-contract fields of one sample (a `bench.tlx` result dict)."""
    return {k: r.get(k) for k in SAMPLE_FIELDS if k == "result" or r.get(k) is not None}


def mode_expect(entry, sample):
    """The entry's expectation as the mode contract of one sample: the default
    mode and a run without TLC compatibility (no `-tlc`, so a reduced search)
    may change the state counts, which are then not part of its contract."""
    expect = entry["expect"]
    if entry["mode"] == "default" or sample.get("compatibility") is False:
        return {k: v for k, v in expect.items() if k not in COUNT_FIELDS}
    return expect


def problems_of(entry, sample):
    """The mode-contract problems of one completed sample or warm-up: a run that
    never finished has no counts to compare and is left to the incomplete-run
    gate (the entry is skipped), not reported as a mismatch."""
    if sample.get("result") in UNFINISHED:
        return []
    return check_counts(sample, mode_expect(entry, sample))


def sample_deviations(entry, rs, warmups, last):
    """Every measured sample or warm-up whose mode-contract problems differ from
    the aggregate's (`last`'s), named by its position, so the mismatch of an
    earlier run survives the aggregate of a later success; the aggregate's own
    problems are reported unprefixed by `record_of`."""
    aggregate = tuple(problems_of(entry, last)) if last is not None else ()
    out = []
    for label, runs in (("sample", rs), ("warmup", warmups)):
        for i, r in enumerate(runs, 1):
            if r is last:
                continue
            problems = problems_of(entry, r)
            if problems and tuple(problems) != aggregate:
                out.append(f"{label} {i}: " + "; ".join(problems))
    return out


def load_oracles(directory=None):
    """The TLC oracle results of corpus/out/tlc*.json merged: id -> record with "tlc"."""
    directory = directory or os.path.join(ROOT, "corpus", "out")
    out = {}
    for f in sorted(os.listdir(directory)) if os.path.isdir(directory) else []:
        if re.fullmatch(r"tlc(-[\w.-]+)?\.json", f) and f != "tlcsuite.json":
            try:
                with open(os.path.join(directory, f)) as source:
                    d = json.load(source)
            except (OSError, ValueError):
                continue
            for k, v in (d.items() if isinstance(d, dict) else []):
                if isinstance(v, dict) and (v.get("tlc") or {}).get("result"):
                    out.setdefault(k, v)
    return out


def oracle_problems(man, oracle):
    """Where the manifest's `tlc-oracle` expectations differ from the TLC
    oracle (corpus/out/*.json merged: id -> {"tlc": {...}})."""
    out = []
    for m in man["models"]:
        ex = m["expect"]
        if ex.get("source") != "tlc-oracle":
            continue
        t = (oracle.get(m["id"]) or {}).get("tlc")
        if not t:
            out.append(f"{m['id']}: tlc-oracle expectation but no oracle result")
            continue
        if t.get("result") != ex["result"]:
            out.append(f"{m['id']}: oracle result {t.get('result')!r}, manifest {ex['result']!r}")
        elif ex["result"] == "success":
            for f in COUNT_FIELDS:
                if ex.get(f) != t.get(f):
                    out.append(f"{m['id']}: oracle {f} {t.get(f)}, manifest {ex.get(f)}")
    return out


def resolve_models(ids, *, stage):
    """Resolve a batch in oracle, scaling-config, then Examples order."""
    available = bench_models.oracle(ids, stage=stage)
    scaling = [mid for mid in ids if mid not in available and mid in bench_models.SCALE_CFGS]
    if scaling:
        available.update(bench_models.scale_models(scaling))
    missing = set(ids) - available.keys()
    if missing:
        from modelcheck import manifest
        # Explicit benchmark entries retain their historical inputs and expectations,
        # including invalid upstream configs excluded from ordinary corpus sweeps.
        for model in manifest.models(float("inf"), include_invalid=True):
            mid = model["id"]
            if mid in missing:
                available[mid] = {**model, **bench_models.declared_run_fields(mid), "tlc": {}}
    return available


def resolve_model(mid):
    available = resolve_models([mid], stage=True)
    if mid not in available:
        sys.exit(f"unknown benchmark model {mid}")
    return available[mid]


def model_digests(model_ids, *, resolve=None, stage=False, dry_run=False, root=ROOT):
    """Compute current `content_digest` per model id (falling back to pinned
    `report-policy.json` digests only for absent local checkouts in `--dry-run`)."""
    from benchmarking.baselines import content_digest
    if resolve is not None:
        resolved = {mid: resolve(mid) for mid in model_ids}
    else:
        resolved = resolve_models(list(model_ids), stage=stage)
    policy_inputs = {}
    if dry_run:
        policy_path = os.path.join(root, "bench", "report-policy.json")
        if os.path.isfile(policy_path):
            try:
                with open(policy_path) as source:
                    policy_inputs = json.load(source).get("baseline_inputs") or {}
            except (OSError, ValueError):
                policy_inputs = {}
    digests = {}
    for mid in model_ids:
        m = resolved.get(mid)
        tla, cfg = (m or {}).get("tla"), (m or {}).get("cfg")
        if tla and cfg and os.path.isfile(tla) and os.path.isfile(cfg):
            digests[mid] = content_digest(m)
        elif dry_run and mid in policy_inputs:
            digests[mid] = (policy_inputs[mid] or {}).get("content_digest")
        else:
            digests[mid] = None
    return digests


def target_arch(target_instance, actual_info, records):
    if target_instance == actual_info["type"]:
        return actual_info["arch"]
    arches = sorted({(r.get("instance") or {}).get("arch") for r in records or ()
                     if (r.get("instance") or {}).get("type") == target_instance
                     and (r.get("instance") or {}).get("arch")})
    return arches[0] if len(arches) == 1 else None
