#!/usr/bin/env python3
"""Corpus of TLC models: the tlaplus/Examples manifests (third_party/Examples) and
the external repositories of corpus/external.json (fetched by scripts/fetch-external.py).

usage:
  scripts/corpus.py list [--max-runtime SECS]          # list the models (exhaustive search, simulate, generate)
  scripts/corpus.py tlc  [--max-runtime SECS] [-j N] [--only-failed]
                                                       # run TLC on each, write/merge corpus/out/tlc.json
  scripts/corpus.py tlc --min-runtime 61 --max-runtime 700 --name tlc-large --tlc-workers 4
                                                       # the large tier (corpus/out/tlc-large.json)
  scripts/corpus.py tlc --tier huge --tlc-workers 16   # manifest runtime above 700 s (corpus/out/tlc-huge.json; for the cloud)
  scripts/corpus.py list --source external             # the external models (ids ext/<repo>/<model>), tiers small and medium
  scripts/corpus.py tlc --source external --tier small # their TLC oracle: corpus/out/tlc-ext.json
  scripts/corpus.py tlc --ids ewd998/EWD998ChanTrace # re-collect one model's row (after a staging fix)

  --source S       examples (default) or external
  --tier T[,T...]  examples: large (manifest runtime 61-700 s, oracle tlc-large) or huge (above
                   700 s, oracle tlc-huge); external: tiers of corpus/external.json
                   (small, medium, large, huge; default small,medium; oracle tlc-ext, or
                   tlc-ext-<tier> for the others). The default selection of both sources
                   never includes the large and huge models.
  --repos R,...    external: only these repositories
  --max-runtime S  only models whose manifest runtime is at most S seconds (default 10)
  --min-runtime S  ... and at least S seconds (default 0)
  -j N             TLC runs in parallel (default 3)
  --name NAME      oracle file corpus/out/NAME.json (default tlc, or see --tier)
  --tlc-heap SIZE  TLC's JVM -Xmx, e.g. 12g (default: the JVM's, a quarter of the memory per JVM)
  --tlc-workers N  TLC -workers (default 1; an external model's `oracle_workers` wins: models that
                   may end in a violation have 1, for deterministic counts)
  --timeout S      per-model timeout in seconds (default 600)
  --only-failed    rerun only the models whose TLC result was 'error'
Environment: TLX_JAVA (see scripts/tlc.py).
"""
import argparse, json, os, re, sys, threading
from concurrent.futures import ThreadPoolExecutor

from tlxlib import DEFAULT_JOBS, json_update, model_cwd
from oracle import provenance, issue
from modelcheck.manifest import (OUT, EXTERNAL_TIERS, HUGE_MIN_RUNTIME, HUGE_MAX_RUNTIME,
                                 external_models, models, by_id)


def select(a):
    """The models selected by the command line, and the name of their oracle file."""
    tiers = [t for t in a.tier.split(",") if t]
    if a.source == "external":
        tiers = tiers or ["small", "medium"]
        bad = [t for t in tiers if t not in EXTERNAL_TIERS]
        if bad:
            sys.exit(f"unknown external tier(s) {bad}; known: {', '.join(EXTERNAL_TIERS)}")
        name = a.name or ("tlc-ext" if set(tiers) <= {"small", "medium"} else "tlc-ext-" + "-".join(tiers))
        return external_models(tiers, [r for r in a.repos.split(",") if r]), name
    if tiers not in ([], ["large"], ["huge"]):
        sys.exit("--tier of the examples: large or huge (the default tier is chosen with --max-runtime)")
    if tiers == ["large"]:
        a.min_runtime, a.max_runtime = max(a.min_runtime, 61), 700
    elif tiers == ["huge"]:
        a.min_runtime, a.max_runtime = max(a.min_runtime, HUGE_MIN_RUNTIME), HUGE_MAX_RUNTIME
    return models(a.max_runtime, a.min_runtime), a.name or ("tlc" if not tiers else f"tlc-{tiers[0]}")


def main():
    import tlc
    from tlc import run_tlc

    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["list", "tlc"])
    ap.add_argument("--max-runtime", type=int, default=10)
    ap.add_argument("-j", "--jobs", dest="j", type=int, default=DEFAULT_JOBS)
    ap.add_argument("--min-runtime", type=int, default=0)
    ap.add_argument("--source", choices=["examples", "external"], default="examples")
    ap.add_argument("--tier", default="", help="see above")
    ap.add_argument("--repos", default="", help="external: only these repositories (comma-separated)")
    ap.add_argument("--name", default="", help="oracle file corpus/out/<name>.json (default: tlc, or see --tier)")
    ap.add_argument("--tlc-workers", type=int, default=1)
    ap.add_argument("--tlc-heap", default="", metavar="SIZE",
                    help="TLC's JVM -Xmx (and a quarter of it as -XX:MaxDirectMemorySize), e.g. 12g")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--only-failed", action="store_true", help="rerun only models whose TLC result was 'error'")
    ap.add_argument("--ids", default="", metavar="ID,...",
                    help="only these models (exact ids, e.g. ewd998/EWD998ChanTrace; still within the tier's "
                         "runtime bounds). Re-collects a row unconditionally, unlike --only-failed: a row that is "
                         "well-formed but stale (a result a staging fix changes) is not a failure")
    a = ap.parse_args()
    ms, name = select(a)
    try:
        ms = by_id(ms, a.ids)
    except SystemExit as error:
        print(str(error), file=sys.stderr)
        sys.exit(2)
    if not ms:
        print("corpus.py tlc: no model selected", file=sys.stderr)
        sys.exit(2)
    if a.tlc_heap:
        # (Several TLC JVMs at a time: the JVM's default heap is a quarter of
        # the physical memory each, and together they can exhaust it.)
        m = re.fullmatch(r"(\d+)([gGmM])", a.tlc_heap)
        if not m:
            sys.exit(f"--tlc-heap expects a size like 12g or 4096m, got {a.tlc_heap!r}")
        tlc.JVM_OPTS += [f"-Xmx{a.tlc_heap}", f"-XX:MaxDirectMemorySize={max(1, int(m.group(1)) // 4)}{m.group(2)}"]
    if a.cmd == "list":
        for m in ms:
            print(f'{m["id"]:60} {m["runtime"]:>9} {m["result"] or "-":16} {m["distinct"]}')
        print(len(ms), "models", file=sys.stderr)
        if not ms:
            sys.exit(2)
        return
    path = os.path.join(OUT, f"{name}.json")
    if os.path.exists(path):
        with open(path) as source:
            prev = json.load(source)
    else:
        prev = {}
    lock = threading.Lock()

    def one(m):
        workers = m.get("oracle_workers") or a.tlc_workers
        try:
            # (A model that may end in a violation runs with the workers the
            # manifest asks for: one, for TLC's counts and depth to be deterministic.)
            args = ["-config", m["cfg"], "-workers", str(workers), *m["flags"], *m.get("tlc_args", ())]
            r = run_tlc(m["tla"], args, timeout=a.timeout, features=m["features"],
                        scratch=m.get("scratch", False), cwd=model_cwd(m))
        except Exception as e:  # timeout etc.
            r = {"result": "collection error", "error": str(e)}
        try:
            evidence = provenance(m, workers, r)
        except OSError as error:
            evidence = {}
            r = {"result": "collection error", "error": str(error)}
        print(f'{m["id"]:60} {r.get("result"):16} {r.get("distinct")} ({r.get("wall_s")}s)', flush=True)
        # Saved after every model, so an interrupted run keeps its results.
        with lock:
            prev[m["id"]] = {**m, "tlc": r, "provenance": evidence}
            json_update(path, lambda data: data.update({m["id"]: prev[m["id"]]}))

    if a.only_failed:
        ms = [m for m in ms if issue({**prev.get(m["id"], {}), **m}) or not prev.get(m["id"], {}).get("provenance")]
        if not ms:
            print("corpus.py tlc: no model selected after --only-failed", file=sys.stderr)
            sys.exit(2)
    with ThreadPoolExecutor(a.j) as ex:
        list(ex.map(one, ms))
    bad = [m["id"] for m in ms if issue(prev[m["id"]])]
    print(f"coverage: selected={len(ms)}, complete={len(ms) - len(bad)}, incomplete={len(bad)}")
    if bad:
        sys.exit(1)


if __name__ == "__main__":
    main()
