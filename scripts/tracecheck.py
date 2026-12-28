#!/usr/bin/env python3
"""Counterexample validation by TLC (tier 3 of the contract, docs/compat.md
§0): when tlx reports a counterexample that differs from TLC's, the test
scripts (spectest.py, matrix.py) accept it only if TLC confirms that it is
a behavior of the spec that violates the reported property.

`check` writes a trace-check module next to (a copy of) the spec: it
EXTENDS the spec and adds a variable `tlx_pc`, the index of the current
state in the trace.
  - Safety counterexamples (invariant, deadlock, action property, initial
    property): Init is the spec's Init (from INIT, or the first conjuncts
    of the SPECIFICATION's definition) restricted to the first state; Next
    is the spec's Next (NEXT, or `[][Next]_v` of that definition)
    restricted, at index i < n, to the step to state i + 1; the last state
    stutters. A step that is not a step of the spec leaves state i without
    successor: TLC reports a deadlock. The invariant `tlx_Reached` (an
    action property for an action-property violation) is false exactly in
    the last state (step) if that violates the reported property (`~Inv`,
    `~ENABLED Next`, `~[A]_v` of `P == [][A]_v`): TLC must report that
    violation. A violated initial-state property: TLC must report that
    violation in the (single) state.
  - Liveness counterexamples (lassos): the module's only behavior is the
    lasso (its states, then back to the loop state, or stuttering), with
    weak fairness; TLC checks the property `Spec /\\ ~P1 /\\ ... /\\ ~Pn`
    (the reported properties) and must find no violation.
    Under VIEW the lasso only needs to be valid modulo the VIEW
    (docs/compat.md D-10): its closing step may also go to a state with the
    VIEW of some successor of the last state. Under SYMMETRY likewise modulo
    the symmetry: the closing step may go to a state that a permutation of
    the model values (one per symmetric set of the cfg, each in the
    SYMMETRY set) maps to some successor of the last state.
CONSTRAINT, ACTION_CONSTRAINT, SYMMETRY, VIEW are not in its cfg: a valid
counterexample is a behavior of the spec itself. Model values in the trace
become constants of the module (assigned to themselves in the cfg).

Limits: specs whose behavior depends on the order of strings created at
run time (tests/specs/US1, US3) behave differently once the trace's string
literals exist: there TLC's own counterexample fails the check too, and
callers treat the check as inconclusive (see `check_against`). VIEW and
SYMMETRY together are not handled (only the VIEW is taken into account).

Results are cached by a hash of the spec, its cfg and the generated module
(callers pass a dict and store it).

usage: scripts/tracecheck.py   (runs nothing; see scripts/tests/test_tracecheck.py)
"""
import tempdirs

import hashlib, itertools, math, os, re, shutil, subprocess, time

from modelcheck import structure
from tlc import JAVA, jvm_env, parse, tlc_cmd
from tlxlib import run_proc

CACHE_FORMAT = "3"


def read(path):
    with open(path) as f:
        return f.read()


def write(path, text):
    with open(path, "w") as f:
        f.write(text)

# ---------------------------------------------------------------- -tool output

def messages(out):
    """The -tool messages of an output: (code, class, text)."""
    return [(int(m.group(1)), int(m.group(2)), m.group(3))
            for m in re.finditer(r"@!@!@STARTMSG (\d+):(\d) @!@!@\n(.*?)@!@!@ENDMSG \1 @!@!@", out, re.S)]


# The messages of a counterexample: TLC_STATE_PRINT2, TLC_BACK_TO_STATE,
# TLC_STATE_PRINT3; and those showing a single state after their first line
# (TLC_INVARIANT_VIOLATED_INITIAL, TLC_PROPERTY_VIOLATED_INITIAL,
# TLC_INITIAL_STATE).
TRACE = (2217, 2122, 2218)
SINGLE = {2107: "initial state:\n", 2108: "initial state:\n", 2102: "While working on the initial state:\n"}


def trace_blocks(out):
    """The counterexample of a -tool output: its states, in order, each a
    header (`2: <Next line ...>`, `3: Back to state: ...`) and the state.
    Only the first counterexample: TLC may report a second error after the
    first (its liveness check of the state whose successor violated an
    invariant, docs/compat.md D-14), the verdict is the first's."""
    blocks = []
    for code, _, text in messages(out):
        text = text.strip("\n")
        if code in TRACE:
            head, _, state = text.partition("\n")
            if blocks and code == 2217 and head.startswith("1:"):
                break
            blocks.append((head, state))
        elif code in SINGLE and SINGLE[code] in text:
            blocks.append((SINGLE[code].strip(), text.split(SINGLE[code], 1)[1]))
    return blocks


def parse_state(text):
    """A printed state (`/\\ x = 1` lines, values possibly broken over
    several lines) as [(variable, value text)], values canonicalized."""
    return structure.state(text)


def lasso(blocks):
    """A counterexample's (states, loop): states a list of [(variable,
    value)], loop None (a finite trace), "stutter" or the 1-based index of
    the state the lasso goes back to."""
    states, loop = [], None
    for head, state in blocks:
        if (target := structure.loop_target(head)) is not None:
            loop = target
        else:
            states.append(parse_state(state))
    return states, loop


def property_names(violated):
    """The names of a liveness verdict (`P`, `P and Q`, `P, Q, and R`)."""
    if not violated:
        return []
    return [n for n in re.split(r",\s*(?:and\s+)?|\s+and\s+", violated) if n]


def layout_free(blocks):
    """A counterexample without the layout of its values (TLC breaks long
    values over several lines, tlx does not: the states are compared as
    values)."""
    def norm(text):
        text = re.sub(r"\s+", " ", text)
        return re.sub(r" ?(<<|>>|[\[\]{}()]) ?", r"\1", text)
    return [(h, norm(b)) for h, b in blocks]


def must(out, rc):
    """The compared fields of a -tool output (and the exit code, shown
    only), and its counterexample: `trace` (its states as values, with
    their headers) and `lasso` ((states, loop), for scripts/tracecheck.py)."""
    r = parse(out, 0, rc)
    blocks = trace_blocks(out)
    return {"result": r.get("result"), "violated": r.get("violated"), "exit": rc, "distinct": r.get("distinct"),
            "generated": r.get("generated"), "depth": r.get("depth"), "trace": layout_free(blocks),
            "lasso": lasso(blocks), "optimizations": r.get("optimizations"),
            "fresh_alloc_symmetry": r.get("fresh_alloc_symmetry"),
            "error_class": r.get("error_class"), "pre_init": r.get("pre_init")}


# ---------------------------------------------------------------- the cfg

# The cfg structure and the keyword set live in modelcheck.structure; the
# checking module reads no section beyond the shared keywords (autosym_mutants,
# which reads and re-emits whole cfgs, adds POSTCONDITIONS and _PERIODIC).
cfg_sections = structure.cfg_sections
cfg_names = structure.cfg_names


# ---------------------------------------------------------------- the spec

def split_conjuncts(text):
    """The top-level `/\\` conjuncts of a formula (outside brackets)."""
    return [" ".join(c.split()) for c in structure.split_top_level(text, "/\\") if c.strip()]


def init_next(spec_dir, name, sections):
    """The spec's (Init, Next) as TLA+ expressions, or None: from INIT /
    NEXT, or from the definition `S == Init /\\ [][Next]_v /\\ ...` of
    SPECIFICATION S in the spec's module."""
    init, nxt = cfg_names(sections, "INIT"), cfg_names(sections, "NEXT")
    if init and nxt:
        return init[0], nxt[0]
    spec = cfg_names(sections, "SPECIFICATION")
    if not spec:
        return None
    text = read(os.path.join(spec_dir, name + ".tla"))
    body = structure.definition(text, spec[0])
    if body is None:
        return None
    nm = re.search(r"\[\]\s*\[(.*?)\]_", body, re.S)
    if not nm:
        return None
    inits = [c for c in split_conjuncts(body) if not temporal(text, c)]
    return " /\\ ".join(f"({c})" for c in inits) or "TRUE", f"({' '.join(nm.group(1).split())})"


def spec_parts(spec_dir, name, sections, vars_):
    """The spec as (Init, Next, v, fairness): `Init /\\ [][Next]_v /\\
    fairness...`, from INIT / NEXT (v: `vars_`, no fairness) or from the
    conjuncts of the definition of SPECIFICATION S; None if it has no
    conjunct `[][Next]_v`."""
    init, nxt = cfg_names(sections, "INIT"), cfg_names(sections, "NEXT")
    if init and nxt:
        return init[0], nxt[0], vars_, []
    spec = cfg_names(sections, "SPECIFICATION")
    if not spec:
        return None
    text = read(os.path.join(spec_dir, name + ".tla"))
    body = structure.definition(text, spec[0])
    if body is None:
        return None
    inits, box, fair = [], None, []
    for c in split_conjuncts(body):
        m = re.fullmatch(r"\[\]\s*\[(.*)\]_(\w+|<<.*>>)", c)
        if m and box is None:
            box = (m.group(1), m.group(2))
        elif temporal(text, c):
            fair.append(c)
        else:
            inits.append(c)
    if box is None:
        return None
    return " /\\ ".join(f"({c})" for c in inits) or "TRUE", box[0], box[1], fair


def temporal(text, formula, depth=3):
    """Whether `formula` has temporal operators, also through the
    definitions it names (e.g. `Fairness`)."""
    if re.search(r"\[\]|<>|\bWF_|\bSF_|~>", formula):
        return True
    if depth == 0:
        return False
    for ident in set(re.findall(r"\b[A-Za-z_]\w*\b", formula)):
        body = structure.definition(text, ident)
        if body is not None and temporal(text, body, depth - 1):
            return True
    return False


STRING = re.compile(r'"(?:[^"\\]|\\.)*"')


def model_values(states, sections, variables):
    """The identifiers of the trace's values that need a declaration: model
    values that are not constants of the spec (those are assigned in the
    cfg: `None = None`)."""
    assigned = assigned_constants(sections)
    found = []
    for st in states:
        for _, v in st:
            v = STRING.sub('""', v)
            for m in re.finditer(r"\b([A-Za-z_]\w*)\b(?!\s*\|->)", v):
                ident = m.group(1)
                if (ident not in ("TRUE", "FALSE") and not ident[0].isdigit() and ident not in assigned
                        and ident not in variables and ident not in found):
                    found.append(ident)
    return found


def assigned_constants(sections):
    """The names the cfg assigns (`N = ...`, `N <- ...`)."""
    return set(re.findall(r"(\w+)\s*(?:=|<-)", " ".join(b for k, b in sections if k.startswith("CONSTANT"))))


def overridden_operators(sections):
    """The operator names the cfg overrides (`N <- Alt`)."""
    return {m.group(1) for k, b in sections if k.startswith("CONSTANT")
            for m in re.finditer(r"(\w+)\s*<-", b)}


def model_value_sets(sections):
    """The sets of model values the cfg assigns to constants (`P = {a, b}`):
    [[names]], in cfg order."""
    out = []
    for k, body in sections:
        if not k.startswith("CONSTANT"):
            continue
        for m in re.finditer(r"\w+\s*=\s*\{([^{}]*)\}", body):
            elems = [e.strip() for e in m.group(1).split(",") if e.strip()]
            if len(elems) > 1 and all(re.fullmatch(r"[A-Za-z_]\w*", e) and e not in ("TRUE", "FALSE") for e in elems):
                out.append(elems)
    return out


IDENT_OR_STRING = re.compile(r'"(?:[^"\\]|\\.)*"|\b[A-Za-z_]\w*\b(?!\s*\|->)')


def permute_value(text, perm):
    """A printed value with its model values renamed by `perm` (a dict;
    strings and record field names are left alone)."""
    return IDENT_OR_STRING.sub(lambda m: perm.get(m.group(0), m.group(0)), text)


# The most permutations tried for a lasso under SYMMETRY.
MAX_PERMUTATIONS = 5040


def permutations_of(sets):
    """All products of one permutation of each set: [(components, perm)],
    `components` the non-identity permutations (as [(set, image)]), `perm`
    the renaming; None if there are more than MAX_PERMUTATIONS."""
    total = 1
    for s in sets:
        total *= math.factorial(len(s))
    if total > MAX_PERMUTATIONS:
        return None
    out = []
    for images in itertools.product(*(itertools.permutations(s) for s in sets)):
        comps, perm = [], {}
        for s, img in zip(sets, images):
            if list(img) != s:
                comps.append((s, list(img)))
                perm.update(zip(s, img))
        out.append((comps, perm))
    return out


def modules_needed(states):
    """The standard modules the printed values need: Naturals (intervals),
    Integers (negative numbers), TLC (functions `a :> b @@ ...`)."""
    text = " ".join(STRING.sub('""', v) for st in states for _, v in st)
    mods = []
    if re.search(r"\d\s*\.\.\s*-?\d", text):
        mods.append("Naturals")
    if re.search(r"(?<![\w)\]}>])-\s*\d", text):
        mods.append("Integers")
    if ":>" in text or "@@" in text:
        mods.append("TLC")
    return mods


# ---------------------------------------------------------------- the check

KINDS = ("safety failure", "deadlock", "property failure", "init property failure", "liveness failure")


def structural_error(kind, states, loop=None, names=None, variables=None):
    """Why a counterexample is structurally malformed, or None.

    This is the shared structural gate for tracecheck, spectest and the fuzz
    judgments: it runs before capability skips (ALIAS, unsupported Init/Next)
    and before equality shortcuts."""
    if kind not in KINDS:
        return None
    if not states:
        return "empty counterexample"
    if variables is None:
        keys = [k for k, _ in states[0]]
        union = set(keys)
        for st in states[1:]:
            union.update(k for k, _ in st)
        for st in states:
            present = {k for k, _ in st}
            if present != union:
                missing = sorted(union - present)
                return f"a state lacks variables {missing}"
    else:
        for st in states:
            d = dict(st)
            if any(v not in d for v in variables):
                return f"a state lacks variables {[v for v in variables if v not in d]}"
    n = len(states)
    if kind == "liveness failure":
        if loop is None:
            return "liveness counterexample without a loop"
        if loop != "stutter" and not (isinstance(loop, int) and not isinstance(loop, bool) and 1 <= loop <= n):
            return f"loop target {loop!r} outside the trace"
    elif loop is not None:
        return "a safety counterexample with a loop"
    if kind in ("safety failure", "property failure") and (not names or names[0] is None):
        return f"{kind} names no violated property"
    if kind == "property failure" and n < 2:
        return f"an action-property violation with {n} states"
    if kind == "init property failure" and n != 1:
        return f"a violation of an initial-state property with {n} states"
    return None


def _assigner(variables):
    def assign(idx, primed):
        p = "'" if primed else ""
        return " /\\ ".join(f"{v}{p} = tlx_T[{idx}][{i + 1}]" for i, v in enumerate(variables))
    return assign


def _module_head(name, states, sections, variables, extra_mvs=()):
    rows = []
    for st in states:
        d = dict(st)
        rows.append("<< " + ", ".join(d[v] for v in variables) + " >>")
    states = [[(v, dict(st)[v]) for v in variables] for st in states]
    mvs = model_values(states, sections, variables)
    mvs += [m for m in extra_mvs if m not in mvs]
    extends = ", ".join([name] + modules_needed(states))
    allvars = "<<" + ", ".join(variables + ["tlx_pc"]) + ">>"
    vars_ = "<<" + ", ".join(variables) + ">>"
    head = ["---- MODULE tlxTC ----", f"EXTENDS {extends}"]
    if mvs:
        head.append("CONSTANTS " + ", ".join(mvs))
    head += ["VARIABLE tlx_pc", "tlx_T == << " + ",\n  ".join(rows) + " >>"]
    consts = "".join(f"{k} {b.strip()}\n" for k, b in sections if k.startswith("CONSTANT"))
    if mvs:
        consts += "CONSTANTS " + " ".join(f"{m} = {m}" for m in mvs) + "\n"
    return states, len(states), mvs, extends, allvars, vars_, head, consts


def _liveness_trace_module(spec_dir, name, cfg, kind, states, loop, names, variables, sections,
                           n, allvars, vars_, head, consts, simulation):
    assign = _assigner(variables)
    back = n if loop == "stutter" else loop
    nxt = ", ".join(str(i + 2) for i in range(n - 1)) + (", " if n > 1 else "") + str(back)
    spec = cfg_names(sections, "SPECIFICATION")
    if spec:
        orig = spec[0]
    else:
        init, nx = cfg_names(sections, "INIT"), cfg_names(sections, "NEXT")
        if not (init and nx):
            return None, "no SPECIFICATION and no INIT / NEXT", None
        orig = f"{init[0]} /\\ [][{nx[0]}]_{vars_}"
    props = names if names else cfg_names(sections, "PROPERTY", "PROPERTIES")
    if not props:
        return None, "no property to check", None
    bad = " /\\ ".join(f"~({p})" for p in props) if names else "~(" + " /\\ ".join(f"({p})" for p in props) + ")"
    extra = []
    view = [] if simulation else cfg_names(sections, "VIEW")
    if view:
        # The INSTANCE below instantiates the spec module afresh, which
        # loses `.cfg` `CONSTANT Op <- Alt` overrides; leave that case to
        # the capability skip rather than falsely rejecting/accepting.
        if any(re.search(r"\w+\s*<-", body) for k, body in sections if k.startswith("CONSTANT")):
            return None, "VIEW with CONSTANT <- overrides cannot be encoded", None
        # Valid modulo the VIEW (docs/compat.md D-10): the step closing
        # the lasso need not be a step of the spec, only go to a state
        # with the VIEW of a successor of the last state (the behavior
        # graph's nodes are VIEW classes; TLC's own lassos close so too).
        parts = spec_parts(spec_dir, name, sections, vars_)
        if parts is None:
            return None, "VIEW: cannot find the spec's Init, Next and fairness", None
        init, nx, sub, fair = parts
        subst = ", ".join(f"{v} <- tlx_T[{back}][{i + 1}]" for i, v in enumerate(variables))
        extra = [f"tlx_B == INSTANCE {name} WITH {subst}",
                 f"tlx_Close == tlx_pc = {n} /\\ tlx_pc' = {back} /\\ ENABLED (({nx}) /\\ ({view[0]})' = tlx_B!{view[0]})"]
        orig = " /\\ ".join([f"({init})", f"[][({nx}) \\/ tlx_Close]_{sub}"] + [f"({f})" for f in fair])
    elif not simulation and cfg_names(sections, "SYMMETRY"):
        # Valid modulo the symmetry, as under VIEW: the closing step may
        # go to a state that a permutation in the SYMMETRY set (or a
        # product of such permutations of different sets of model
        # values) maps to a successor of the last state.
        sym = cfg_names(sections, "SYMMETRY")[0]
        parts = spec_parts(spec_dir, name, sections, vars_)
        if parts is None:
            return None, "SYMMETRY: cannot find the spec's Init, Next and fairness", None
        init, nx, sub, fair = parts
        perms = permutations_of(model_value_sets(sections))
        if perms is None:
            return None, f"SYMMETRY: more than {MAX_PERMUTATIONS} permutations of the model values", None
        target = dict(states[back - 1])
        comps, images = [], []
        for cs, perm in perms:
            comps.append("{" + ", ".join(
                "(" + " @@ ".join(f"{a} :> {b}" for a, b in zip(s, img)) + ")" for s, img in cs) + "}")
            images.append("<< " + ", ".join(permute_value(target[v], perm) for v in variables) + " >>")
        if "TLC" not in head[1].split(", "):
            head[1] += ", TLC"
        extra = [f"tlx_Perm == << " + ",\n  ".join(comps) + " >>",
                 f"tlx_Img == << " + ",\n  ".join(images) + " >>",
                 f"tlx_Close == tlx_pc = {n} /\\ tlx_pc' = {back} /\\ \\E i \\in DOMAIN tlx_Img :"
                 f" (\\A p \\in tlx_Perm[i] : p \\in {sym}) /\\ ENABLED (({nx}) /\\ {vars_}' = tlx_Img[i])"]
        orig = " /\\ ".join([f"({init})", f"[][({nx}) \\/ tlx_Close]_{sub}"] + [f"({f})" for f in fair])
    # Simulation walks retain only states satisfying CONSTRAINT and successors
    # satisfying ACTION_CONSTRAINT. A stuttering closing lasso edge is not a
    # worker transition and is exempt; a non-stuttering return edge must
    # satisfy the same constraints as the walk. Quotient closure stays
    # exclusive to exhaustive checks.
    constraints = cfg_names(sections, "CONSTRAINT", "CONSTRAINTS") if simulation else []
    aconstraints = cfg_names(sections, "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS") if simulation else []
    closing_stutters = (loop == "stutter" or states[back - 1] == states[n - 1])
    closing = f"tlx_pc = {n} \\/ " if closing_stutters else ""
    next_constraints = "".join(
        [f" /\\ ({closing}({c})')" for c in constraints]
        + [f" /\\ ({closing}({c}))" for c in aconstraints])
    valid_constraints = "".join(f" /\\ []({c})" for c in constraints)
    tla = "\n".join(head + extra + [
        f"tlx_Nxt == <<{nxt}>>",
        f"tlx_Init == tlx_pc = 1 /\\ {assign(1, False)}",
        f"tlx_Next == tlx_pc' = tlx_Nxt[tlx_pc] /\\ {assign('tlx_pc' + chr(39), True)}{next_constraints}",
        f"tlx_Spec == tlx_Init /\\ [][tlx_Next]_{allvars} /\\ WF_{allvars}(tlx_Next)",
        f"tlx_Valid == ({orig}) /\\ {bad}{valid_constraints}",
        "===="]) + "\n"
    return tla, consts + "SPECIFICATION tlx_Spec\nPROPERTY tlx_Valid\n", {"result": "success"}


def _safety_trace_module(spec_dir, name, cfg, kind, states, loop, names, variables, sections,
                         n, allvars, vars_, head, consts, simulation, step_actions):
    inn = init_next(spec_dir, name, sections)
    if inn is None:
        return None, "cannot find the spec's Init and Next", None
    init, nx = inn
    if step_actions is not None and len(step_actions) != n - 1:
        return None, "step_actions must name one action per transition", None
    assign = _assigner(variables)
    steps = "{" + ", ".join(str(i + 1) for i in range(n - 1)) + "}"
    nxt = ", ".join(str(i + 2) for i in range(n - 1))
    # (Junction lists: the bullets of a list in the same column.)
    ors, ands = " " * len("tlx_Next == "), " " * len("tlx_Next == \\/ ")
    constraints = cfg_names(sections, "CONSTRAINT", "CONSTRAINTS")
    aconstraints = cfg_names(sections, "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS")
    enforce_constraints = kind in ("safety failure", "property failure", "init property failure")
    simulation_safety = simulation and kind in ("safety failure", "property failure")
    # In simulation TLC checks initial-state invariants before filtering Init
    # states by CONSTRAINT (Simulator.simulate), while longer walks start from
    # isInModel-filtered states. Intermediate transitions satisfy CONSTRAINT'
    # and ACTION_CONSTRAINT; the final violating transition is checked first
    # by SimulationWorker.addElement and is exempt.
    init_constraints = "" if simulation_safety and n == 1 else (
        "".join(f" /\\ ({c})" for c in constraints) if enforce_constraints else "")
    if kind == "deadlock" and simulation:
        # (In simulation TLC reports a deadlock when no successor
        # satisfies the constraints.)
        nx += "".join(f" /\\ ({c})'" for c in constraints)
        nx += "".join(f" /\\ {c}" for c in aconstraints)

    def constraint_lines(indent):
        if not enforce_constraints:
            return []
        if simulation_safety:
            if n < 2:
                return []
            return ([f"{indent}/\\ (tlx_pc = {n - 1} \\/ ({c})')" for c in constraints]
                    + [f"{indent}/\\ (tlx_pc = {n - 1} \\/ ({c}))" for c in aconstraints])
        return ([f"{indent}/\\ ({c})'" for c in constraints]
                + [f"{indent}/\\ ({c})" for c in aconstraints])

    body = [f"tlx_Nxt == <<{nxt}>>",
            f"tlx_Init == {init} /\\ tlx_pc = 1 /\\ {assign(1, False)}{init_constraints}"]
    if step_actions is None:
        body += [f"tlx_Next == \\/ /\\ tlx_pc \\in {steps}",
                 f"{ands}/\\ {nx}",
                 f"{ands}/\\ tlx_pc' = tlx_Nxt[tlx_pc]",
                 f"{ands}/\\ {assign('tlx_pc' + chr(39), True)}",
                 *constraint_lines(ands),
                 f"{ors}\\/ tlx_pc = {n} /\\ UNCHANGED {allvars}"]
    else:
        body.append("tlx_Next ==")
        for i, action in enumerate(step_actions, start=1):
            lines = constraint_lines(ands)
            if simulation_safety and i == n - 1:
                lines = []
            body += [f"\\/ /\\ tlx_pc = {i}",
                     f"{ands}/\\ ({action})",
                     f"{ands}/\\ tlx_pc' = tlx_Nxt[tlx_pc]",
                     f"{ands}/\\ {assign('tlx_pc' + chr(39), True)}", *lines]
        body.append(f"\\/ tlx_pc = {n} /\\ UNCHANGED {allvars}")
    out = consts + "INIT tlx_Init\nNEXT tlx_Next\n"
    # tlx_Reached: violated only in the last state (step) of the trace, and
    # only if it is a violation of the spec's property. (TLC's own trace of
    # the violation is not used: TLC rebuilds it by evaluating Next again,
    # and prints a truncated trace when that fails.)
    expected = {"result": "safety failure", "violated": "tlx_Reached"}
    if kind == "safety failure":
        body.append(f"tlx_Reached == ~(tlx_pc = {n} /\\ ~({names[0]}))")
        out += "INVARIANT tlx_Reached\n"
    elif kind == "deadlock":
        body.append(f"tlx_Reached == ~(tlx_pc = {n} /\\ ~ENABLED ({nx}))")
        out += "INVARIANT tlx_Reached\n"
    elif kind == "property failure":
        act = box_action(spec_dir, name, names[0])
        if act is None:
            return None, f"cannot find the action of {names[0]} (`{names[0]} == [][A]_v`)", None
        a, v = act
        body.append(f"tlx_Reached == [][~(tlx_pc = {n - 1} /\\ tlx_pc' = {n} /\\ ~(({a}) \\/ UNCHANGED {v}))]_{allvars}")
        out += "PROPERTY tlx_Reached\n"
        expected = {"result": "property failure", "violated": "tlx_Reached"}
    else:
        # (TLC names the violated property by its location in this case:
        # the cfg's properties are checked.)
        out += "PROPERTY " + " ".join(cfg_names(sections, "PROPERTY", "PROPERTIES")) + "\n"
        expected = {"result": "init property failure"}
    return "\n".join(head + body + ["===="]) + "\n", out, expected


def trace_module(spec_dir, name, cfg, kind, states, loop=None, names=None, variables=None, simulation=False,
                 step_actions=None):
    """The trace-check module and cfg, and what TLC must report on them:
    (tla, cfg, expected); (None, reason, None) for a capability limitation
    (`unchecked`), or (False, reason, None) for a structurally malformed
    counterexample (`invalid`). `step_actions`, when given for a safety or
    property failure, names the action expression to use at each transition."""
    sections = cfg_sections(cfg)
    if kind not in KINDS:
        return None, f"no counterexample to check for {kind}", None
    if reason := structural_error(kind, states, loop, names, variables):
        return False, reason, None
    if variables is None:
        if cfg_names(sections, "ALIAS"):
            return None, "ALIAS: the printed states are not the variables", None
        variables = [k for k, _ in states[0]]
    extra_mvs = []
    if (not simulation and kind == "liveness failure" and cfg_names(sections, "SYMMETRY")
            and not cfg_names(sections, "VIEW")):
        # (The permuted states of the closing step name the other model
        # values of their sets.)
        assigned = assigned_constants(sections)
        extra_mvs = [m for ms in model_value_sets(sections) for m in ms if m not in assigned]
    states, n, mvs, extends, allvars, vars_, head, consts = _module_head(
        name, states, sections, variables, extra_mvs=extra_mvs)
    if kind == "liveness failure":
        return _liveness_trace_module(spec_dir, name, cfg, kind, states, loop, names, variables,
                                      sections, n, allvars, vars_, head, consts, simulation)
    return _safety_trace_module(spec_dir, name, cfg, kind, states, loop, names, variables,
                                sections, n, allvars, vars_, head, consts, simulation, step_actions)


def box_action(spec_dir, name, prop):
    """(A, v) of the definition `prop == [][A]_v` in the spec's module,
    following 0-ary definition aliases with a cycle guard, or None."""
    text = read(os.path.join(spec_dir, name + ".tla"))
    seen = set()
    while prop not in seen:
        seen.add(prop)
        body = structure.definition(text, prop)
        if body is None:
            return None
        normalized = structure.strip_outer_parens(" ".join(body.split())).strip()
        alias = structure.IDENT.fullmatch(normalized)
        if alias:
            prop = alias.group(0)
            continue
        am = re.fullmatch(r"\[\]\s*\[(.*)\]_(\w+|<<.*>>)", normalized)
        return (am.group(1), am.group(2)) if am else None
    return None


def java_available():
    return os.path.exists(JAVA) or shutil.which(JAVA) is not None


def _run_tlc_module(spec_dir, name, cfg, tla, tcfg, expected, deadline, spec_text=None):
    """Run TLC on one trace-check module within the shared `deadline`:
    (verdict, out, rc)."""
    if deadline - time.monotonic() <= 0:
        return ("unchecked", "TLC validation timed out before launch"), None, None
    if spec_text is None:
        spec_text = read(os.path.join(spec_dir, name + ".tla"))
    with tempdirs.TemporaryDirectory(prefix="tlx-tracecheck-") as tmp:
        d = os.path.join(tmp, "specs")
        shutil.copytree(spec_dir, d, ignore=shutil.ignore_patterns("tlc", "*.out", "*_TTrace_*", "states"))
        write(os.path.join(d, "tlxTC.tla"), tla)
        write(os.path.join(d, "tlxTC.cfg"), tcfg)
        features = ["action composition"] if "\\cdot" in spec_text else []
        cmd = tlc_cmd("tlxTC.tla", ["-workers", "1", "-tool", "-config", "tlxTC.cfg"], features,
                      state_dir=os.path.join(tmp, "states"))
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return ("unchecked", "TLC validation timed out before launch"), None, None
        try:
            p = run_proc(cmd, remaining, cwd=d, env=jvm_env())
        except subprocess.TimeoutExpired:
            return ("unchecked", f"TLC timed out after {remaining:.1f} s"), None, None
    out = p.stdout + p.stderr
    return judge(out, p.returncode, expected), out, p.returncode


def _step_probe_module(name, cfg, prev_state, next_state, action, variables):
    """A two-state trace-check module fixed to `prev_state` -> `next_state`
    via `action`, to find an action disjunct that performs one trace step."""
    sections = cfg_sections(cfg)
    _, _, _, _, allvars, _, head, consts = _module_head(
        name, [prev_state, next_state], sections, variables)
    assign = _assigner(variables)
    tla = "\n".join(head + [
        f"tlx_Init == tlx_pc = 1 /\\ {assign(1, False)}",
        "tlx_Next ==",
        "    \\/ /\\ tlx_pc = 1",
        f"       /\\ ({action})",
        "       /\\ tlx_pc' = 2",
        f"       /\\ {assign(2, True)}",
        "    \\/ /\\ tlx_pc = 2",
        f"       /\\ UNCHANGED {allvars}",
        f"tlx_Reached == ~(tlx_pc = 2)",
        "===="]) + "\n"
    tcfg = consts + "INIT tlx_Init\nNEXT tlx_Next\nINVARIANT tlx_Reached\n"
    return tla, tcfg, {"result": "safety failure", "violated": "tlx_Reached"}


def _simulation_step_fallback(spec_dir, name, cfg, kind, states, names, variables, deadline, spec_text):
    """Certify a simulation safety/property trace through its action disjuncts
    when TLC's monolithic Next evaluation hit an untaken crashing disjunct."""
    sections = cfg_sections(cfg)
    inn = init_next(spec_dir, name, sections)
    if inn is None:
        return None
    _, nx = inn
    disjuncts = structure.action_disjuncts(nx, spec_text, opaque=overridden_operators(sections))
    if len(disjuncts) <= 1:
        return None
    variables = variables or [k for k, _ in states[0]]
    chosen = []
    for i in range(len(states) - 1):
        found = None
        for action in disjuncts:
            tla, tcfg, expected = _step_probe_module(name, cfg, states[i], states[i + 1], action, variables)
            verdict, _, _ = _run_tlc_module(spec_dir, name, cfg, tla, tcfg, expected, deadline, spec_text)
            if verdict[0] == "unchecked":
                return verdict
            if verdict[0] == "valid":
                found = action
                break
        if found is None:
            return "invalid", f"no action disjunct transitions step {i + 1} of the trace"
        chosen.append(found)
    tla, tcfg, expected = trace_module(spec_dir, name, cfg, kind, states, None, names, variables=variables,
                                       simulation=True, step_actions=chosen)
    if tla is None:
        return "unchecked", tcfg
    if tla is False:
        return "invalid", tcfg
    verdict, _, _ = _run_tlc_module(spec_dir, name, cfg, tla, tcfg, expected, deadline, spec_text)
    return verdict


def _check(spec_dir, name, cfg, kind, states, loop=None, names=None, *, variables=None, simulation=False, cache=None,
           timeout=300):
    """`check` returning (verdict, detail, structural_invalid)."""
    tla, tcfg, expected = trace_module(spec_dir, name, cfg, kind, states, loop, names, variables, simulation)
    if tla is None:
        return "unchecked", tcfg, False
    if tla is False:
        return "invalid", tcfg, True
    spec_text = read(os.path.join(spec_dir, name + ".tla"))
    key = hashlib.sha1("\0".join([CACHE_FORMAT, "simulation" if simulation else "exhaustive",
                                   spec_text, cfg, tla, tcfg]).encode()).hexdigest()[:20]
    if cache is not None and key in cache:
        verdict, detail = cache[key]
        return verdict, detail, False
    if not java_available():
        return "unchecked", "no java (set TLX_JAVA)", False
    deadline = time.monotonic() + timeout
    verdict, out, rc = _run_tlc_module(spec_dir, name, cfg, tla, tcfg, expected, deadline, spec_text)
    if (verdict[0] == "invalid" and simulation and kind in ("safety failure", "property failure")
            and out is not None and parse(out, 0, rc).get("result") == "error"):
        fallback = _simulation_step_fallback(spec_dir, name, cfg, kind, states, names,
                                             variables, deadline, spec_text)
        if fallback is not None:
            verdict = fallback
    if cache is not None and verdict[0] in ("valid", "invalid"):
        cache[key] = list(verdict)
    return verdict[0], verdict[1], False


def check(spec_dir, name, cfg, kind, states, loop=None, names=None, *, variables=None, simulation=False, cache=None,
          timeout=300):
    """Whether TLC confirms the counterexample (states, loop) of `kind`
    violating `names` (the invariant / property; for liveness the reported
    properties, None: some PROPERTY of the cfg) for the spec `name` in
    `spec_dir` with cfg text `cfg`. `variables`: the spec's variables, in
    the order of the module (default: the printed ones; needed with an
    ALIAS); `simulation`: the counterexample of a simulation (a deadlock
    is then one under the constraints). Returns (verdict, detail), verdict one of
      "valid"       TLC confirms;
      "invalid"     the trace is malformed or TLC rejects it (detail says why);
      "unchecked"   it cannot be checked (no java; the trace cannot be
                    expressed as a trace-check module: detail says why);
      "error"       the trace-check module is rejected by SANY / TLC
                    (a problem of this script, not of the trace).
    `cache` (a dict, or None) maps a hash of the inputs to [verdict, detail]."""
    verdict, detail, _ = _check(spec_dir, name, cfg, kind, states, loop, names, variables=variables,
                                simulation=simulation, cache=cache, timeout=timeout)
    return verdict, detail


def check_against(spec_dir, name, cfg, kind, got, names, want, want_names, **options):
    """`check` for tlx's counterexample `got` = (states, loop) violating
    `names`, with TLC's counterexample `want` (violating `want_names`) as the
    control: if TLC rejects tlx's counterexample, it checks its own, and
    if that fails too, the check is inconclusive ("unchecked": the
    trace-check module cannot express the spec's counterexamples, e.g. under
    VIEW / SYMMETRY). A structurally malformed trace is always `invalid`.
    Returns (verdict, detail) as `check`; `options` are those of `check`."""
    verdict, why = check(spec_dir, name, cfg, kind, got[0], got[1], names, **options)
    if verdict != "invalid" or want is None:
        return verdict, why
    module_options = {k: options[k] for k in ("variables", "simulation") if k in options}
    if trace_module(spec_dir, name, cfg, kind, got[0], got[1], names, **module_options)[0] is False:
        return verdict, why
    control, cwhy = check(spec_dir, name, cfg, kind, want[0], want[1], want_names, **options)
    if control == "valid":
        return verdict, why
    return "unchecked", f"TLC's own counterexample fails the check too ({control}: {cwhy[:200]})"


def judge(out, rc, expected):
    r = parse(out, 0, rc)
    if "Semantic errors" in out or "Parse Error" in out or "*** Errors:" in out or r.get("result") == "unknown":
        return "error", "TLC rejects the trace-check module: " + (r.get("error") or out[-600:]).strip()
    got = {"result": r.get("result")}
    if "violated" in expected:
        got["violated"] = r.get("violated")
    if got == expected:
        return "valid", ""
    what = r.get("error", "") if r.get("result") == "error" else ""
    return "invalid", f"TLC: {got} (expected {expected}) {what}".strip()
