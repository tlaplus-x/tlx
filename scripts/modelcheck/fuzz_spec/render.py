"""Deterministic TLA+, cfg and helper-module rendering for state specs."""
import json
import os
from modelcheck.fuzz_expr.node import EXTENDS, MVS
from modelcheck.fuzz_expr.render import FIELDS_LINE
from .model import CONSTANTS_LINE, fair_set_constant
from .shapes import ok_pred


def ok_name(v):
    return "Ok" + v.upper()



def render_updates(s, a, updates):
    out = []
    for v in a.order:
        kind, n = updates[v]
        if kind == "iput":
            out.append(f"I!Put({n.render()})")
        else:
            out.append(f"{v}' {'=' if kind == 'eq' else '\\in'} {n.render()}")
        if s.ok_guards:
            out.append(f"{ok_name(v)}({v}')")
    return out



def action_updates(s, a, apply_fn=True):
    """The update conjuncts of action `a`, in order (assignments, IF branches,
    the inner exists, and the inline/named function application). With
    `apply_fn=False` the raw update body is returned: the definition of a named
    action function must not apply itself."""
    body = render_updates(s, a, a.updates)
    if a.ite:
        alt = render_updates(s, a, a.ite[1])
        body = [f"IF {a.ite[0].render()} THEN ({' /\\ '.join(body) or 'TRUE'}) ELSE ({' /\\ '.join(alt) or 'TRUE'})"]
    if a.fn_app and apply_fn:
        # The updates run inside an action-level function applied at once (#471).
        kind, *rest = a.fn_app
        if kind == "inline":
            binders, domain, args = rest
            body = [f"([{binders} \\in {domain.render()} |-> {' /\\ '.join(body) or 'TRUE'}])[{', '.join(x.render() for x in args)}]"]
        else:
            name, _, _, args = rest
            body = [f"{name}[{', '.join(x.render() for x in args)}]"]
    if a.inner and body:
        q, _, qs = a.inner
        body = [f"\\E {q} \\in {qs.render()} : ({' /\\ '.join(f'({b})' for b in body)})"]
    return body


def fn_def(s, a):
    """The module-level action function of a named application (`DefKind::Fn`)."""
    _, name, binders, domain, _ = a.fn_app
    body = ' /\\ '.join(action_updates(s, a, apply_fn=False))
    return f"{name}[{binders} \\in {domain.render()}] == {body or 'TRUE'}"


def render_action(s, a):
    head = f"{a.name}({a.param[0]})" if a.param else a.name
    guards = [f"({g.render()})" for g in a.guards]
    if a.fn_app and a.fn_app[0] == "named":
        # The definition carries the updates (and its own inner exists); the
        # action only applies it.
        _, name, _, _, args = a.fn_app
        body = [f"({name}[{', '.join(x.render() for x in args)}])"]
    else:
        body = [b if b.startswith("(") else f"({b})" for b in action_updates(s, a)]
    conj = body + guards if a.updates_first else guards + body
    rest = [v for v, _ in s.vars if v not in a.order]
    if a.inst_same and s.instance and s.instance[0] in rest:
        rest.remove(s.instance[0])
        conj.append("I!Same")
    if rest:
        if a.unchanged_style == "UNCHANGED":
            conj.append(f"UNCHANGED <<{', '.join(rest)}>>")
        else:
            conj += [f"{v}' = {v}" for v in rest]
    if not conj:
        conj = ["TRUE"]
    return f"{head} ==\n" + "\n".join(f"    /\\ {c}" for c in conj) + "\n"



def action_call(a):
    if a.param:
        p, _, ps = a.param
        return f"\\E {p} \\in {ps.render()} : {a.name}({p})"
    return a.name



def render(s):
    """(module text, cfg text) of spec `s`."""
    vs = [v for v, _ in s.vars]
    unpinned = bool(getattr(s, "unpinned_scalarset", False))
    declared = ([] if unpinned else list(MVS)) + [c for c, _, _ in s.consts]
    declared += [f"{o}(_)" for o, ty, _, _ in s.overrides if ty == "op"]
    lines = [f"---- MODULE {s.name} ----", f"EXTENDS {EXTENDS}",
             "CONSTANTS " + ", ".join(declared),
             f"VARIABLES {', '.join(vs)}", f"vars == <<{', '.join(vs)}>>",
             "Pool == <<" + ", ".join(json.dumps(x) for x in s.pool) + ">>", FIELDS_LINE.rstrip("\n"), RECURSIVE_DEFS, *s.defs]
    for o, ty, a, b in s.overrides:
        if ty == "op":
            lines.append(f"{o}Impl({a}) == {b}")
        else:
            lines += [f"{o} == {a}", f"{o}Alt == {b}"]
    if s.instance:
        lines.append(f"I == INSTANCE {s.name}_lib WITH w <- {s.instance[0]}")
    setc = s.features.get("unpinned_scalarset") if unpinned else None
    for v, t in s.vars:
        lines.append(f"{ok_name(v)}(x) == {ok_pred(t, 'x', setc=setc)}")
    lines.append("TypeOK == " + " /\\ ".join(f"{ok_name(v)}({v})" for v in vs))
    # A function definition with a bound argument cannot reference an operator
    # defined later, so named action functions come after every module-level
    # definition they use (shape predicates, overrides, instance, probe defs).
    lines += [fn_def(s, a) for a in s.actions if a.fn_app and a.fn_app[0] == "named"]
    lines.append("Init ==\n" + "\n".join(
        [f"    /\\ {v} {'=' if s.init[v][0] == 'eq' else '\\in'} {s.init[v][1].render()}" for v in vs]
        + [f"    /\\ {n.render()}" for n in s.init_extra]))
    for a in s.actions:
        lines.append(render_action(s, a).rstrip("\n"))
    lines.append("Next ==\n" + "\n".join(f"    \\/ {action_call(a)}" for a in s.actions))
    fair = []
    for kind, i in s.fairness:
        if i is None:
            fair.append(f"{kind}_vars(Next)")
            continue
        a = s.actions[i]
        if a.param and fair_set_constant(a):
            p, _, ps = a.param
            fair.append(f"(\\A {p} \\in {ps.render()} : {kind}_vars({a.name}({p})))")
        else:
            fair.append(f"{kind}_vars({action_call(a)})")
    fair += list(s.raw_fairness)
    if fair:
        lines.append("Fair == " + " /\\ ".join(fair))
    lines.append("Spec == Init /\\ [][Next]_vars" + (" /\\ Fair" if fair else ""))
    for name, n in s.invariants:
        lines.append(f"{name} == {n.render()}")
    for name, kind, n in s.aprops:
        lines.append(f"{name} == [][{n.render()}]_vars" if kind == "action" else f"{name} == [](({n.render()}))")
    for name, body in s.raw_properties:
        lines.append(f"{name} == {body}")
    if s.live:
        kind, p, q = s.live
        pt, qt = p.render(), q.render()
        lines.append("Live == " + {"[]<>": f"[]<>({pt})", "<>[]": f"<>[]({pt})", "~>": f"(({pt}) ~> ({qt}))",
                                   "<>": f"<>({pt})", "[]=><>": f"[](({pt}) => <>({qt}))"}[kind])
    if s.constraint is not None:
        lines.append(f"Constr == {s.constraint.render()}")
    if s.aconstraint is not None:
        lines.append(f"AConstr == {s.aconstraint.render()}")
    if s.view is not None:
        lines.append(f"View == {s.view.render()}")
    if s.symmetry:
        lines.append(f"Sym == Permutations({{{', '.join(s.symmetry)}}})")
    lines.append("====")
    if unpinned:
        cfg = ["CONSTANTS " + " ".join(f"{c} = {v}" for c, _, v in s.consts),
               "SPECIFICATION Spec"]
    else:
        cfg = [CONSTANTS_LINE + "".join(f" {c} = {v}" for c, _, v in s.consts),
               "SPECIFICATION Spec"]
    cfg += [f"CONSTANT {o} <- {o}Impl" if ty == "op" else f"CONSTANT {o} <- {o}Alt"
            for o, ty, _, _ in s.overrides]
    invs = (["TypeOK"] if s.typeok else []) + [n for n, _ in s.invariants]
    if invs:
        cfg.append("INVARIANT " + " ".join(invs))
    props = [n for n, _, _ in s.aprops] + (["Live"] if s.live else []) + [n for n, _ in s.raw_properties]
    if props:
        cfg.append("PROPERTY " + " ".join(props))
    if s.constraint is not None:
        cfg.append("CONSTRAINT Constr")
    if s.aconstraint is not None:
        cfg.append("ACTION_CONSTRAINT AConstr")
    if s.view is not None:
        cfg.append("VIEW View")
    if s.symmetry:
        cfg.append("SYMMETRY Sym")
    if not s.deadlock:
        cfg.append("CHECK_DEADLOCK FALSE")
    return "\n".join(lines) + "\n", "\n".join(cfg) + "\n"



# Recursive operators emitted at module level (StateGen also writes LET RECURSIVE).
RECURSIVE_DEFS = """RECURSIVE RCard(_)
RCard(S) == IF S = {} THEN 0 ELSE 1 + RCard(S \\ {CHOOSE e \\in S : TRUE})
RECURSIVE RLen(_)
RLen(s) == IF s = <<>> THEN 0 ELSE 1 + RLen(Tail(s))"""



def render_lib(s):
    """The module instantiated by `s` (None: none)."""
    if not s.instance:
        return None
    return (f"---- MODULE {s.name}_lib ----\nEXTENDS Integers, FiniteSets, Sequences\nVARIABLE w\n"
            "W == w\nPut(e) == w' = e\nSame == UNCHANGED w\n====\n")



def features(s):
    """A short description of the spec's features (reports, triage)."""
    f = [f"vars={'/'.join(t[0] for _, t in s.vars)}", f"actions={len(s.actions)}"]
    if s.features.get("heterogeneous"):
        f.append("heterogeneous=" + s.features["heterogeneous"])
    for probe in ("infinite_fn_isfiniteset", "nested_poisoned_fold", "wide_collection_chain",
                  "temporal_partiality", "keep_lazy_defer", "totality_and_hoist",
                  "specialization_cliff", "value_parity"):
        if s.features.get(probe):
            f.append(probe + "=" + s.features[probe])
    if any(a.fn_app or a.fn_app_guard for a in s.actions):
        f.append("action_fn_app")
    if any(a.param for a in s.actions):
        f.append("param")
    if any(a.param and a.param[2].free for a in s.actions):
        f.append("runtime-param")
    if any(a.inner for a in s.actions):
        f.append("inner-exists")
    if any(a.ite for a in s.actions):
        f.append("ite")
    if s.invariants or s.typeok:
        f.append("inv")
    if s.aprops:
        f.append("aprop")
    if s.constraint is not None:
        f.append("constraint")
    if s.aconstraint is not None:
        f.append("aconstraint")
    if s.view is not None:
        f.append("view")
    if s.symmetry:
        f.append("symmetry")
    if s.live or s.fairness or s.raw_fairness or s.raw_properties:
        f.append("live" + ("+fair" if s.fairness or s.raw_fairness else ""))
    if not s.deadlock:
        f.append("nodeadlock")
    if s.consts:
        f.append("consts")
    if s.overrides:
        f.append("override")
    if s.instance:
        f.append("instance")
    for key in ("unpinned_scalarset", "symmetry_variant", "guarded_disjunction",
                "conjunctive_fairness", "higher_order_override",
                "seq_choose_recursion", "extremum_choose", "multi_bound",
                "subset_existentials", "wrap_formal_primed",
                "wrap_formal_unchanged"):
        if s.features.get(key):
            f.append(f"{key}={s.features[key]}" if key != "unpinned_scalarset"
                     else f"unpinned_scalarset={s.features[key]}")
    return " ".join(f)



def write_spec(d, s):
    tla, cfg = render(s)
    os.makedirs(d, exist_ok=True)
    files = [(s.name + ".tla", tla), (s.name + ".cfg", cfg)]
    if lib := render_lib(s):
        files.append((s.name + "_lib.tla", lib))
    for name, text in files:
        with open(os.path.join(d, name), "w") as f:
            f.write(text)



def spec_files(d, name):
    """The files of spec `name` in directory `d`."""
    return [f for f in (name + ".tla", name + ".cfg", name + "_lib.tla") if os.path.exists(os.path.join(d, f))]
