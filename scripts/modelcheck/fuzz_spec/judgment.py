"""State-level TLC contract judgments and narrow known-defect classifiers."""
import os
from contract import compare as compare_contract
from modelcheck.fuzz_expr.hetero import ORACLE_SIZE_ERROR, UNION_PROBES, function_comparison_defect
from modelcheck.results import must
from modelcheck.structure import cfg_names, cfg_sections, has_view_or_symmetry
import tracecheck
from .constants import SAFETY


def paranoid_text(out):
    i = out.find("TLX_PARANOID")
    return out[max(0, i - 200):i + 600] if i >= 0 else ""


def _is_startup_or_init_error(d, name, want, tlc_out):
    """Whether a TLC BFS error occurred during startup/config or Init (before
    finishing initial-state computation), so simulation must also error."""
    text = tlc_out if tlc_out is not None else want.get("out")
    if text is not None and "Temporal formula is a tautology" in text:
        return False
    depth = want.get("depth")
    if depth in (None, 0):
        return True
    if depth != 1 or text is None:
        return False
    if "While working on the initial state" not in text and "Finished computing initial states" in text:
        return False
    if "Implied-temporal checking" in text:
        return False
    cfg_path = os.path.join(d, name + ".cfg") if d else ""
    if cfg_path and os.path.exists(cfg_path):
        if cfg_names(cfg_sections(tracecheck.read(cfg_path)), "VIEW"):
            return False
    return True


def judge_simulation(d, name, want, got, validated, interp=None, tlc_out=None):
    """Soundness contract for seeded incomplete random walks (`-simulate`/`-generate`)
    against an exhaustive BFS oracle `want`."""
    wres, gres = want.get("result"), got.get("result")
    if gres == "success":
        if wres == "error" and _is_startup_or_init_error(d, name, want, tlc_out):
            return ["result"], "simulation missed startup/initial-state error"
        return [], ""
    if gres == "error":
        if wres == "success":
            if (want.get("distinct") == 0
                    and "no state satisfying the initial state predicate" in got.get("out", "").lower()):
                return [], "simulation reports empty initial state set (BFS distinct=0)"
            return ["result"], "simulation reported error on BFS-success spec"
        return [], ""
    if gres in SAFETY or gres == "liveness failure":
        cfg = tracecheck.read(os.path.join(d, name + ".cfg"))
        sections = cfg_sections(cfg)
        if gres == "deadlock" and any(v.upper() == "FALSE" for v in cfg_names(sections, "CHECK_DEADLOCK")):
            return ["result"], "simulation reported deadlock with CHECK_DEADLOCK FALSE"
        if gres == "liveness failure":
            names = tracecheck.property_names(got.get("violated"))
            if not names and not has_view_or_symmetry(cfg):
                return ["violated"], "simulation liveness failure names no violated property"
            names = names or None
        else:
            if gres != "deadlock" and not got.get("violated"):
                return ["violated"], "simulation safety failure names no violated property"
            names = [got["violated"]] if got.get("violated") else None
        states, loop = got.get("lasso") or ([], None)
        if not states:
            return ["trace"], "simulation violation has no counterexample trace"
        if gres == "liveness failure":
            valid_loop = (loop == "stutter"
                          or (isinstance(loop, int) and not isinstance(loop, bool) and 1 <= loop <= len(states)))
            if not valid_loop:
                return ["trace"], f"simulation liveness violation has malformed lasso loop: {loop!r}"
        else:
            if loop is not None:
                return ["trace"], f"simulation safety violation has unexpected lasso loop: {loop!r}"
            if gres == "init property failure" and len(states) != 1:
                return ["trace"], f"simulation init property failure has {len(states)} states"
        if wres == "success":
            has_constraint = bool(cfg_names(sections, "CONSTRAINT", "CONSTRAINTS",
                                            "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS"))
            if gres != "deadlock" or not has_constraint:
                return ["result"], f"simulation reported {gres} on BFS-success spec"
        elif (got.get("trace") and gres == wres
              and got.get("violated") == want.get("violated")
              and got.get("trace") == want.get("trace")):
            return [], ""
        if interp is not None and wres != "success":
            return [], ""
        verdict, why = tracecheck.check(d, name, cfg, gres, states, loop, names,
                                        simulation=True, cache=validated)
        if verdict in ("valid", "unchecked"):
            return [], f"simulation trace {verdict}" + (f": {why}" if why else "")
        return ["trace"], f"simulation trace {verdict}: {why}"
    if wres == "success" or gres != wres:
        return ["result"], f"simulation reported {gres} (BFS: {wres})"
    return [], ""


def judge(d, name, want, got, workers, validated, interp=None, mode="interp", tlc_out=None):
    """The differences between `want` (TLC's result, or the interpreter's)
    and `got` by the contract's tiers: (differences, note). A counterexample
    that differs from TLC's must be valid for TLC, with any worker count."""
    if got.get("result") == "timeout":
        return ["timeout"], ""
    if "TLX_PARANOID" in got.get("out", ""):
        return ["paranoid"], paranoid_text(got["out"])
    if got.get("result") in (None, "unknown") or (got.get("exit") or 0) < 0:
        return ["crash"], got.get("out", "")[-800:]
    if mode == "simulate":
        return judge_simulation(d, name, want, got, validated, interp=interp, tlc_out=tlc_out)
    cfg = None
    allow_unnamed = False
    if workers == 1 and want.get("result") == "liveness failure":
        cfg = tracecheck.read(os.path.join(d, name + ".cfg"))
        allow_unnamed = has_view_or_symmetry(cfg)
    c = compare_contract(want, got, workers=workers, allow_unnamed_liveness=allow_unnamed,
                         optimized=(mode == "default"))
    diffs = list(c.differs)
    if mode == "default":
        # Default mode (without -tlc) may skip redundant generated transitions
        # (e.g. dead existential binders) even when no state reduction applies
        # (docs/compat.md section 0).
        diffs = [k for k in diffs if k != "generated"]
    if diffs:
        return diffs, ""
    result = want["result"]
    if result in SAFETY:
        if got["trace"] == want["trace"]:
            return [], ""
        names = [got["violated"]]
    elif result == "liveness failure":
        if (got["trace"], got["violated"]) == (want["trace"], want["violated"]):
            return [], ""
        names = tracecheck.property_names(got["violated"])
        if not names and want["violated"] is not None:
            return ["violated"], "tlx names no violated property"
        names = names or None
    else:
        return [], ""
    if interp is not None:
        # (Against the interpreter, only TLC can judge a differing trace.)
        return [], ""
    if cfg is None:
        cfg = tracecheck.read(os.path.join(d, name + ".cfg"))
    want_names = tracecheck.property_names(want["violated"]) if result == "liveness failure" else [want["violated"]]
    verdict, why = tracecheck.check_against(d, name, cfg, result, got["lasso"], names, want["lasso"], want_names,
                                            cache=validated)
    if verdict in ("valid", "unchecked"):
        return [], f"trace differs, {verdict}" + (f": {why}" if why else "")
    return ["trace"], f"trace differs: {verdict}: {why}"



SHOW = ("result", "violated", "distinct", "generated", "depth")



# Known open differences: (id, reason, predicate(TLC output, tlx output, mode,
# spec/cfg text, differences)). Keep each minimized regression and remove its
# classifier when fixed; documented TLC defects retain their compatibility ID.
KNOWN = [
    ("D-27",
     "TLC diagnostic initial-state replay reuses the FPSet and changes error-time counts or the first error; "
     "tlx retains the original liveness evaluation error (docs/compat.md D-27)",
     lambda tlc, tlx, mode, text, diffs: "While working on the initial state" in tlc
     and "Live ==" in text and "Computing initial states" in tlx and must(tlx, None).get("result") == "error"
     and set(diffs) <= {"result", "violated", "distinct", "generated", "depth", "trace length"}),
    ("D-29",
     "TLC accepts a literal constant VIEW because preprocessing skips it; tlx consistently rejects pure "
     "constant VIEW definitions (docs/compat.md D-29)",
     lambda tlc, tlx, mode, text, diffs: "cannot be a constant" in tlx and "view function" in tlx
     and must(tlc, None).get("result") == "success"
     and set(diffs) <= {"result", "distinct", "generated", "depth"}),
    ("D-28",
     "TLC defect (docs/compat.md D-28): TLC's counterexample of an action property lacks the violating successor (one "
     "state) when rebuilding the step fails in another branch; tlx prints both states",
     lambda tlc, tlx, mode, text, diffs: diffs == ["trace length"] and "Action property" in tlc
     and "Max({})" in text and len(tracecheck.trace_blocks(tlc)) == 1),
]



def known_issue(tlc_out, tlx_out, mode, text, diffs):
    """The KNOWN entry (id, reason) a mismatch matches (`text`: the module and the cfg)."""
    return next(((k, why) for k, why, pred in KNOWN if pred(tlc_out, tlx_out, mode, text, diffs)), None)



def heterogeneous_issue(want, got, mode, op, diffs, tlc_out, tlx_out, kinds=()):
    """Recognize D-31 without hiding errors or compiled/interpreter mismatches."""
    if (want.get("result") == "error" and got.get("result") == "success"
            and set(diffs) <= {"result", "distinct", "generated", "depth"}
            and function_comparison_defect(kinds, tlc_out)):
        return "heterogeneous-function-comparison-defect"
    return None


# The documented union orders of the infinite-domain `IsFiniteSet` probes (D-38).
UNION_VARIANTS = tuple(tag.split(":")[1] for tag in UNION_PROBES)


def expected_outcome(diffs, got, variant):
    """The D-38 probes must complete successfully in every tlx tier.

    A tier that reproduces TLC's normalization error has an empty diff against
    the oracle, so it would otherwise pass: enforce the tagged probe's expected
    successful graph here instead of relying on the TLC comparison.
    """
    if variant in UNION_VARIANTS and got.get("result") != "success":
        return sorted(set(diffs) | {"result"})
    return diffs


def infinite_issue(want, got, mode, variant, diffs, tlc_out):
    """Recognize D-38: TLC sizes an infinite-domain function inside a union.

    Only the exact oracle error, a successful tlx verdict and simple result
    differences qualify; a different tlx verdict (for example a violated probe
    invariant) or a compiled/interpreter mismatch still surfaces.
    """
    if variant not in UNION_VARIANTS:
        return None
    if want.get("result") != "error" or ORACLE_SIZE_ERROR not in (tlc_out or ""):
        return None
    if got.get("result") != "success":
        return None
    if not set(diffs) <= {"result", "distinct", "generated", "depth"}:
        return None
    return "tlc-union-size-defect"



def brief(r):
    return {k: r.get(k) for k in SHOW if r.get(k) is not None}
