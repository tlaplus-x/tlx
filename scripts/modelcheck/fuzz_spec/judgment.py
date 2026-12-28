"""State-level TLC contract judgments and narrow known-defect classifiers."""
import os
from contract import compare as compare_contract, is_startup_error, pre_init_mismatch
from tlc import STARTUP_ERROR_CLASSES
from modelcheck.fuzz_expr.hetero import ORACLE_SIZE_ERROR, UNION_PROBES, function_comparison_defect
from modelcheck.structure import cfg_names, cfg_sections, has_view_or_symmetry
from tlc import error_class, pre_init
import tracecheck
from tracecheck import must
from .model import SAFETY


PARANOID_MARKERS = ("TLX_PARANOID", "TLX_SYMMETRY_PARANOID")


def paranoid_text(out):
    out = out or ""
    hits = [out.find(m) for m in PARANOID_MARKERS if m in out]
    i = min(hits) if hits else -1
    return out[max(0, i - 200):i + 600] if i >= 0 else ""


def trace_structure_error(result, got):
    """Why `got`'s counterexample trace is structurally malformed, or None."""
    states, loop = got.get("lasso") or ([], None)
    names = ([got["violated"]] if got.get("violated") else
             (["?"] if result in ("safety failure", "property failure") else None))
    reason = tracecheck.structural_error(result, states, loop, names)
    if reason == "empty counterexample":
        return f"{result} has no counterexample trace"
    return reason


def _annotate(result, out):
    """Attach the shared error metadata when the output is available."""
    if result.get("result") != "error":
        return result
    class_missing = result.get("error_class") is None
    phase_missing = "pre_init" not in result
    if (not class_missing and not phase_missing) or out is None:
        return result
    enriched = dict(result)
    if class_missing:
        enriched["error_class"] = error_class(out, result.get("exit"))
    if phase_missing:
        explored = any(result.get(k) is not None for k in ("distinct", "generated", "depth"))
        if explored:
            enriched["pre_init"] = False
        elif enriched.get("error_class") in STARTUP_ERROR_CLASSES:
            enriched["pre_init"] = pre_init(out)
        else:
            # A bare synthetic error line without TLC/tlx run context is not
            # evidence of a pre-Init failure; real outputs carry the banner,
            # parsing lines or exploration markers.
            context = any(marker in out for marker in (
                "TLC", "tlx", "Parsing file", "Computing initial states",
                "Finished computing initial states", "states generated",
                "Simulation using seed", "Progress("))
            enriched["pre_init"] = pre_init(out) if context else False
    return enriched


def exit_inconsistent(result):
    """Whether a parsed outcome contradicts its own process exit status."""
    exit_code = result.get("exit")
    if exit_code is None or exit_code < 0:
        return False
    if result.get("result") == "success":
        return exit_code != 0
    return exit_code <= 0


def deadlock_disabled(d, name):
    if not d:
        return False
    path = os.path.join(d, name + ".cfg")
    if not os.path.exists(path):
        return False
    cfg = tracecheck.read(path)
    return any(v.upper() == "FALSE" for v in cfg_names(cfg_sections(cfg), "CHECK_DEADLOCK"))


GENERATE_ORACLE_ARGS = ("-generate", "num=24", "-depth", "16", "-seed", "1")


def _confirm_generate_error(d, name, got, tlc_generate):
    """Confirm a `tlx -generate` evaluation error against pinned TLC in
    `-generate` mode; fail closed on timeout, a different verdict or class."""
    if tlc_generate is None:
        return ["result"], "simulation -generate error has no TLC -generate oracle"
    out, rc, _ = tlc_generate(d, name, extra_args=GENERATE_ORACLE_ARGS)
    if out is None:
        return ["result"], "TLC -generate oracle timed out on simulation error"
    oracle = _annotate(must(out, rc), out)
    if oracle.get("result") != "error":
        return ["result"], f"TLC -generate did not confirm simulation error ({oracle.get('result')})"
    if (got.get("error_class") is not None and oracle.get("error_class") is not None
            and got.get("error_class") != oracle.get("error_class")):
        return ["error_class"], (f"simulation error class {got.get('error_class')} differs from "
                                 f"TLC -generate {oracle.get('error_class')}")
    return [], "confirmed by TLC -generate oracle"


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


def judge_simulation(d, name, want, got, validated, interp=None, tlc_out=None, tlc_generate=None):
    """Soundness contract for seeded incomplete random walks (`-simulate`/`-generate`)
    against an exhaustive BFS oracle `want`."""
    want = _annotate(want, tlc_out if tlc_out is not None else want.get("out"))
    got = _annotate(got, got.get("out"))
    if any(marker in got.get("out", "") for marker in PARANOID_MARKERS):
        return ["paranoid"], paranoid_text(got.get("out", ""))
    if got.get("exit") in (2, 101):
        return ["crash"], f"simulation exit {got.get('exit')}: {got.get('out', '')[-300:]}"
    if want.get("exit") in (2, 101):
        return ["crash"], f"oracle exit {want.get('exit')}"
    if exit_inconsistent(want):
        return ["exit"], f"oracle result {want.get('result')} with exit {want.get('exit')}"
    if exit_inconsistent(got):
        return ["exit"], f"simulation result {got.get('result')} with exit {got.get('exit')}"
    wres, gres = want.get("result"), got.get("result")
    if (wres == "error" and gres == "error" and want.get("error_class") is not None
            and got.get("error_class") is not None and want.get("error_class") != got.get("error_class")):
        return ["error_class"], f"simulation error class {got.get('error_class')} differs from {want.get('error_class')}"
    if pre_init_mismatch(want, got):
        return ["pre_init"], "simulation error phase differs from BFS oracle"
    if gres == "success":
        if wres == "error" and _is_startup_or_init_error(d, name, want, tlc_out):
            return ["result"], "simulation missed startup/initial-state error"
        return [], ""
    if gres == "error":
        sim_flag = got.get("sim_flag")
        if wres == "success":
            if (want.get("distinct") == 0
                    and "no state satisfying the initial state predicate" in got.get("out", "").lower()):
                return [], "simulation reports empty initial state set (BFS distinct=0)"
            if sim_flag == "-generate":
                return _confirm_generate_error(d, name, got, tlc_generate)
            return ["result"], "simulation reported error on BFS-success spec"
        if is_startup_error(got) and wres != "error":
            if sim_flag == "-generate" and wres not in ("error", "safety failure", "property failure",
                                                        "init property failure"):
                return _confirm_generate_error(d, name, got, tlc_generate)
            return ["result"], "simulation reported a startup error on a spec whose BFS oracle parsed and explored it"
        # BFS that stopped before exploring every reachable state (an
        # evaluation error, a safety/action-property violation, or an
        # initial-state property violation found in Init before Next runs) can
        # miss an evaluation error that an incomplete simulation reaches.
        # A completed graph (success, deadlock, liveness, postcondition) has
        # no such unexplored states: an evaluation error there is a difference.
        if wres not in ("error", "safety failure", "property failure", "init property failure"):
            if sim_flag == "-generate":
                return _confirm_generate_error(d, name, got, tlc_generate)
            return ["result"], f"simulation reported error on BFS-{wres} spec"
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
        if reason := tracecheck.structural_error(gres, states, loop, names):
            return ["trace"], reason
        # A BFS-success exception needs a positive TLC certificate: unchecked
        # capabilities and timeouts are trace differences, not acceptance.
        strict_certificate = False
        if wres == "success":
            has_constraint = bool(cfg_names(sections, "CONSTRAINT", "CONSTRAINTS",
                                            "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS"))
            quotiented = has_view_or_symmetry(cfg)
            allowed = ((gres == "deadlock" and has_constraint) or
                       (gres in ("safety failure", "property failure", "liveness failure")
                        and (has_constraint or quotiented)))
            if not allowed:
                return ["result"], f"simulation reported {gres} on BFS-success spec"
            strict_certificate = True
        elif (got.get("trace") and gres == wres
              and got.get("violated") == want.get("violated")
              and got.get("trace") == want.get("trace")):
            return [], ""
        if interp is not None and wres != "success":
            return [], ""
        verdict, why = tracecheck.check(d, name, cfg, gres, states, loop, names,
                                        simulation=True, cache=validated)
        if verdict == "valid" or (verdict == "unchecked" and not strict_certificate):
            return [], f"simulation trace {verdict}" + (f": {why}" if why else "")
        return ["trace"], f"simulation trace {verdict}: {why}"
    if wres == "success" or gres != wres:
        return ["result"], f"simulation reported {gres} (BFS: {wres})"
    return [], ""


def judge(d, name, want, got, workers, validated, interp=None, mode="interp", tlc_out=None, tlc_generate=None):
    """The differences between `want` (TLC's result, or the interpreter's)
    and `got` by the contract's tiers: (differences, note). A counterexample
    that differs from TLC's must be valid for TLC, with any worker count."""
    if got.get("result") == "timeout":
        return ["timeout"], ""
    if any(marker in got.get("out", "") for marker in PARANOID_MARKERS):
        return ["paranoid"], paranoid_text(got.get("out", ""))
    if (got.get("result") in (None, "unknown") or (got.get("exit") or 0) < 0
            or got.get("exit") in (2, 101)):
        return ["crash"], got.get("out", "")[-800:]
    want = _annotate(want, tlc_out if tlc_out is not None else want.get("out"))
    got = _annotate(got, got.get("out"))
    if mode == "simulate":
        return judge_simulation(d, name, want, got, validated, interp=interp, tlc_out=tlc_out,
                                tlc_generate=tlc_generate)
    result = got.get("result")
    if result == "liveness failure":
        reason = trace_structure_error(result, got)
        if reason:
            return ["trace"], reason
    cfg = None
    allow_unnamed = False
    if workers == 1 and want.get("result") == "liveness failure":
        cfg = tracecheck.read(os.path.join(d, name + ".cfg"))
        allow_unnamed = has_view_or_symmetry(cfg)
    check_deadlock = not (deadlock_disabled(d, name) if workers != 1 else False)
    c = compare_contract(want, got, workers=workers, allow_unnamed_liveness=allow_unnamed,
                         optimized=(mode == "default"), check_deadlock=check_deadlock)
    diffs = list(c.differs)
    reason = trace_structure_error(result, got) if result in (*SAFETY, "liveness failure") else None
    if diffs:
        if reason and "trace" not in diffs:
            diffs.append("trace")
        if (want.get("result") == got.get("result") and "exit" not in diffs
                and (exit_inconsistent(want) or exit_inconsistent(got))):
            diffs.append("exit")
        return diffs, ""
    if exit_inconsistent(want):
        return ["exit"], f"oracle result {want.get('result')} with exit {want.get('exit')}"
    if exit_inconsistent(got):
        return ["exit"], f"result {got.get('result')} with exit {got.get('exit')}"
    if reason:
        return ["trace"], reason
    if result in ("safety failure", "property failure", "init property failure") and not got.get("violated"):
        return ["violated"], f"{result} names no violated property"
    # Dispatch trace validation on tlx's reported outcome, including a D-3
    # `racing_error` violation accepted against TLC's evaluation error.
    result = got.get("result")
    racing = want.get("result") == "error" and result in (*SAFETY, "liveness failure")
    if result in SAFETY:
        if want.get("result") == result and got.get("trace") == want.get("trace"):
            return [], ""
        names = [got["violated"]] if got.get("violated") else None
    elif result == "liveness failure":
        if (want.get("result") == result
                and (got.get("trace"), got.get("violated")) == (want.get("trace"), want.get("violated"))):
            return [], ""
        names = tracecheck.property_names(got.get("violated"))
        if not names:
            if want.get("result") == result and want.get("violated") is not None:
                return ["violated"], "tlx names no violated property"
            if cfg is None:
                cfg = tracecheck.read(os.path.join(d, name + ".cfg")) if d and os.path.exists(os.path.join(d, name + ".cfg")) else ""
            if not cfg or not has_view_or_symmetry(cfg):
                return ["violated"], "tlx names no violated property"
        names = names or None
    else:
        return [], ""
    if interp is not None:
        # (Against the interpreter, only TLC can judge a differing trace.)
        return [], ""
    if cfg is None:
        cfg = tracecheck.read(os.path.join(d, name + ".cfg"))
    same_result = want.get("result") == result
    want_names = (tracecheck.property_names(want.get("violated"))
                  if same_result and result == "liveness failure"
                  else [want.get("violated")] if same_result and want.get("violated") else None)
    want_lasso = want.get("lasso") if same_result else None
    verdict, why = tracecheck.check_against(d, name, cfg, result, got.get("lasso"), names, want_lasso, want_names,
                                            cache=validated)
    if verdict == "valid" or (not racing and verdict == "unchecked"):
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
