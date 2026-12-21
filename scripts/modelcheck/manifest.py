"""Pure corpus manifest library: model lists, runtime lookups and run layouts.

This module has no CLI and no import-time side effects. It is the lowest owner
of the corpus manifest constants and pure query functions used by the
`corpus.py` command, the oracle helpers and the benchmark libraries
(ARCH-02, HARNESS-03).
"""
import glob
import json
import os
import sys

#: Repository root and the cwd value naming the corpus root (tlxlib re-exports
#: both for existing consumers).
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CORPUS_ROOT_CWD = "root"

# Real path: inside a worktree third_party is a symlink to the main checkout, and
# recorded spec paths must stay valid after the worktree is removed.
EX = os.path.realpath(os.path.join(ROOT, "third_party", "Examples"))
OUT = os.path.join(ROOT, "corpus", "out")
EXTERNAL_MANIFEST = os.path.join(ROOT, "corpus", "external.json")
EXTERNAL = os.path.join(os.path.realpath(os.path.join(ROOT, "third_party")), "external")
EXTERNAL_TIERS = ("small", "medium", "large", "huge")
# The huge tier of the Examples: models whose manifest runtime is above 700 s (the
# models with an unknown runtime are left out: secs() gives them 10**9).
HUGE_MIN_RUNTIME = 701
HUGE_MAX_RUNTIME = 10**8
# Behaviors generated for models in "generate" mode.
GENERATE_TRACES = 100
# Models whose spec names its inputs relative to the corpus root (the Examples
# root) instead of to its own directory; they run with `cwd: root`
# (`tlxlib.model_cwd`). EWD998ChanTrace's default trace input is
# `specifications/ewd998/EWD998ChanTrace.ndjson` - the path upstream's own CI
# uses from the Examples root - so from the spec's directory TLC and tlx both
# stop unable to read it (see docs/testing.md section 6.1).
ROOT_RELATIVE_MODELS = frozenset({"ewd998/EWD998ChanTrace"})
# The input files a root-relative model resolves from its run directory, named
# relative to it. They are part of the model's benchmark identity
# (`benchmarking.baselines.content_digest`): the working directory and the bytes
# of these files decide what a run actually checked, so changing the staging or
# the trace data has to change the identity - a measurement of one staging must
# not be reused for another.
MODEL_INPUTS = {"ewd998/EWD998ChanTrace": ("specifications/ewd998/EWD998ChanTrace.ndjson",)}
# Extra arguments of the *TLC oracle* collection (never of a tlx run): TLC's
# fingerprint polynomial (`-fp N`) is random by default and it decides the order
# of concurrent lines in `VectorClocks!CausalOrder`, so a trace validation's
# `generated` count varies with it (docs/compat.md D-25). tlx reproduces TLC's
# `-fp 0` order deterministically, so the oracle row of such a model is taken
# there (the timing baselines keep their own, unchanged collection).
TLC_ORACLE_ARGS = {"ewd998/EWD998ChanTrace": ["-fp", "0"]}
# Known-invalid upstream configurations, excluded from default listing and collection.
# Keep exact configuration ids: other EWD998 models remain eligible. Remove an
# entry only after the upstream initialization is corrected and revalidated.
INVALID_UPSTREAM_MODELS = {
    "ewd998/EWD998ChanID_export": "invalid upstream input: MCInit leaves passes unassigned; rejected by TLC and tlx",
    "ewd998/EWD998ChanID_shiviz": "invalid upstream input: MCInit leaves passes unassigned; rejected by TLC and tlx",
}


def _paths(root=None):
    """(external manifest path, external tree root, Examples root) for `root`."""
    if root is None:
        return EXTERNAL_MANIFEST, EXTERNAL, EX
    third_party = os.path.realpath(os.path.join(root, "third_party"))
    return (os.path.join(root, "corpus", "external.json"),
            os.path.join(third_party, "external"),
            os.path.realpath(os.path.join(third_party, "Examples")))


def secs(rt):
    if not rt or rt == "unknown":
        return 10**9
    h, m, s = (int(x) for x in rt.split(":"))
    return h * 3600 + m * 60 + s


def external_models(tiers=("small", "medium"), repos=(), *, root=None):
    """The models of corpus/external.json of the given tiers, in the form of
    `models` (ids `ext/<repo>/<name>`, paths below third_party/external)."""
    manifest_path, external_root, _ = _paths(root)
    with open(manifest_path) as source:
        manifest = json.load(source)
    res = []
    for m in manifest["models"]:
        if m["tier"] not in tiers or (repos and m["repo"] not in repos):
            continue
        base = os.path.join(external_root, m["repo"])
        model_id = f'ext/{m["repo"]}/{m["name"]}'
        res.append({
            "id": model_id,
            "tla": os.path.join(base, m["tla"]),
            "cfg": os.path.join(base, m["cfg"]),
            "root": base,
            "runtime": m.get("runtime", "unknown"),
            "result": m.get("result"),
            "distinct": None,
            "total": None,
            "features": m.get("features", []),
            "flags": m.get("flags", []),
            "tier": m["tier"],
            **({"cwd": CORPUS_ROOT_CWD} if model_id in ROOT_RELATIVE_MODELS else {}),
            **({"inputs": list(MODEL_INPUTS[model_id])} if model_id in MODEL_INPUTS else {}),
            **({"oracle_workers": m["oracle_workers"]} if m.get("oracle_workers") else {}),
            **({"asymmetric_symmetry": True} if m.get("asymmetric_symmetry") else {}),
            **({"scratch": True} if m.get("scratch") else {}),
        })
    return res


def by_id(models, only):
    """The models of `models` whose ids are in the comma-separated `only`, or all
    of them when `only` is empty. An id the selection does not contain is an
    error: a typo must not collect nothing (or the wrong models) silently."""
    ids = [i for i in only.split(",") if i] if isinstance(only, str) else list(only)
    if not ids:
        return models
    invalid = [f"{i}: {INVALID_UPSTREAM_MODELS[i]}" for i in ids if i in INVALID_UPSTREAM_MODELS]
    if invalid:
        raise SystemExit("--ids: " + "; ".join(invalid))
    unknown = [i for i in ids if i not in {m["id"] for m in models}]
    if unknown:
        raise SystemExit("--ids: not in this selection (see `list`; a model outside the tier's runtime "
                         "bounds needs --max-runtime/--min-runtime): " + ", ".join(unknown))
    return [m for m in models if m["id"] in ids]


def example_entries(root=None):
    """Yield `(examples_root, module, model)` for every entry of the Examples manifests."""
    _, _, examples_root = _paths(root)
    for mf in sorted(glob.glob(os.path.join(examples_root, "specifications", "*", "manifest.json"))):
        with open(mf) as stream:
            d = json.load(stream)
        for mod in d["modules"]:
            for m in mod.get("models", []):
                yield examples_root, mod, m


def models(max_runtime, min_runtime=0, *, include_invalid=False, root=None):
    """Select Examples models; benchmark manifest resolution may include invalid inputs."""
    res = []
    for base, mod, m in example_entries(root):
        mode = m.get("mode")
        runtime = m.get("runtime")
        # Run in a copy of the spec's directory (the spec writes files).
        scratch = False
        if mode == "exhaustive search":
            flags = []
        elif isinstance(mode, dict) and "simulate" in mode:
            # Random simulation: only the kind of result is comparable.
            flags = ["-simulate", f'num={mode["simulate"]["traceCount"]}']
        elif mode == "generate":
            # Unbounded in the manifest (runtime "unknown"): a fixed
            # number of behaviors. The generation models collect
            # statistics with CSVWrite.
            flags = ["-generate", f"num={GENERATE_TRACES}"]
            runtime, scratch = "00:00:05", True
        else:
            continue
        if not min_runtime <= secs(runtime) <= max_runtime:
            continue
        model_id = m["path"].removeprefix("specifications/").removesuffix(".cfg")
        if not include_invalid and model_id in INVALID_UPSTREAM_MODELS:
            print(f"excluded {model_id}: {INVALID_UPSTREAM_MODELS[model_id]}", file=sys.stderr)
            continue
        res.append({
            "id": model_id,
            "tla": os.path.join(base, mod["path"]),
            "cfg": os.path.join(base, m["path"]),
            "root": base,
            "runtime": runtime,
            "result": m.get("result"),
            "distinct": m.get("distinctStates"),
            "total": m.get("totalStates"),
            "features": mod.get("features", []) + m.get("features", []),
            "flags": flags,
            **({"cwd": CORPUS_ROOT_CWD} if model_id in ROOT_RELATIVE_MODELS else {}),
            **({"inputs": list(MODEL_INPUTS[model_id])} if model_id in MODEL_INPUTS else {}),
            **({"tlc_args": TLC_ORACLE_ARGS[model_id]} if model_id in TLC_ORACLE_ARGS else {}),
            **({"scratch": True} if scratch else {}),
        })
    return res
