"""Deterministic adversarial probe specs (partiality, temporal short-circuits,
KeepLazy/operator deferral, loop-hoisting/totality, specialization cliffs).

Pure builders: this module imports only leaf ``fuzz_expr`` types, ``model`` and
``expressions``. The generation stream and CLI entrypoints stay above it
(HARNESS-03).
"""
from modelcheck.fuzz_expr.exprtypes import BOOL, INT
from modelcheck.fuzz_expr.hetero import (KEEP_LAZY_DEFS, KEEP_LAZY_EVERY,
                                         KEEP_LAZY_VARIANTS, MIXED, TOTALITY_EVERY,
                                         TOTALITY_VARIANTS, keep_lazy_defer,
                                         totality_hoist)
from modelcheck.fuzz_expr.node import Node, P
from .expressions import leaf, text_node
from .model import Action, Spec

# Spec-index residues for the new families (all collision-free with the
# existing HETERO_EVERY=4 / INFINITE / POISON / WIDE offsets).
TEMPORAL_EVERY = 12
TEMPORAL_OFFSETS = (1, 6)
SPECIALIZATION_EVERY = 12
SPECIALIZATION_OFFSET = 10
TEMPORAL_VARIANTS = ("fair_wf_bad_disabled", "fair_sf_bad_disabled", "fair_wf_true",
                     "fair_wf_false", "stutter_angle_bad", "short_false_implies_bad",
                     "short_box_false_implies_bad", "short_neg_enabled_conj",
                     "multi_tableau_div", "multi_tableau_head", "label_always",
                     "label_false", "forall_label_always", "forall_empty_dependent",
                     "race_level_safety_liveness", "race_unbounded_live_error",
                     "race_init_tableau_before_inv")
SPECIALIZATION_VARIANTS = ("split_exists_2500", "split_exists_5000",
                           "split_actions_dispatch", "nested_property_60",
                           "subset_stream_14", "nested_folds_20")


def probe_spec(g, name, probe, inputs, features, invariant=None):
    """A two-state spec evaluating `probe` in Next (shared by every probe family)."""
    vs = [(v, MIXED) for v in inputs] + [("pc", INT(1)), ("r", MIXED)]
    init = {v: ("eq", n) for v, n in inputs.items()}
    init.update(pc=("eq", text_node("0", INT(1))), r=("eq", text_node("0", INT(1))))
    guard = Node(P("(", 0, " = 0)"), [leaf("pc", INT(1))], BOOL)
    action = Action("A1", guards=[guard],
                    updates={"pc": ("eq", text_node("1", INT(1))), "r": ("eq", probe)},
                    order=["pc", "r"])
    return Spec(name, vs, init, [action], invariants=[("Inv1", invariant)] if invariant else [],
                deadlock=False, ok_guards=False, pool=sorted(g.pool), variant=name, features=features)


def _ax(name, guards=(), updates=None, order=None, param=None):
    return Action(name, param=param, guards=list(guards), updates=dict(updates or {}),
                  order=list(order if order is not None else (updates or {}).keys()))


def _text(text, ty):
    return text_node(text, ty)


def _eq_action(name, var, ty, update_text, guards=(), param=None):
    return _ax(name, guards=guards, updates={var: ("eq", _text(update_text, ty))},
               order=[var], param=param)


def _temporal_spec(gen, name, variant):
    pool = sorted(gen.g.pool)
    feats = {"temporal_partiality": variant}
    common_props = [("Prop", "<>(v = 3)")]
    if variant in ("fair_wf_bad_disabled", "fair_sf_bad_disabled"):
        kind = "WF" if variant == "fair_wf_bad_disabled" else "SF"
        a = _eq_action("A1", "v", INT(3), "v + 1", guards=[_text("v < 3", BOOL)])
        # The action is genuinely disabled (`v < 0` false), with the primed
        # assignment after the false guard. WF short-circuits the failing
        # subscript; SF's unguarded expansion evaluates the subscript on
        # reachable states, so keep its partial branch off the trace.
        bad = ("Bad == 1 \\div 0" if kind == "WF"
               else "Bad == IF v = 99 THEN (1 \\div 0) ELSE v")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_fairness=[f"{kind}_Bad(Disabled)"], raw_properties=common_props,
                    defs=[bad, "Disabled == v < 0 /\\ v' = 0"],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant in ("fair_wf_true", "fair_wf_false"):
        kind = "WF_TRUE" if variant == "fair_wf_true" else "WF_FALSE"
        a = _eq_action("A1", "v", INT(3), "v + 1", guards=[_text("v < 3", BOOL)])
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_fairness=[f"{kind}(A1)"], raw_properties=common_props,
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "stutter_angle_bad":
        a = _eq_action("A1", "v", INT(3), "v + 1", guards=[_text("v < 3", BOOL)])
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", "[][<<A1>>_Bad]_vars")],
                    defs=["Bad == 1 \\div 0"], deadlock=False, ok_guards=False,
                    pool=pool, variant=name, features=feats)
    if variant == "short_false_implies_bad":
        a = _eq_action("A1", "v", INT(3), "IF v < 2 THEN v + 1 ELSE 0")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", "FALSE ~> Bad")],
                    defs=["Bad == (1 \\div 0 = 0)"], deadlock=False, ok_guards=False,
                    pool=pool, variant=name, features=feats)
    if variant == "short_box_false_implies_bad":
        a = _eq_action("A1", "v", INT(3), "IF v < 2 THEN v + 1 ELSE 0")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", "([]FalsePred) ~> Bad")],
                    defs=["Bad == (1 \\div 0 = 0)", "FalsePred == v # v"],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "short_neg_enabled_conj":
        a = _eq_action("A1", "v", INT(3), "IF v < 2 THEN v + 1 ELSE 0")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", "[]((~(Enabled /\\ Bad) \\/ Enabled))")],
                    defs=["Bad == (1 \\div 0 = 0)", "Enabled == v < 2"],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant in ("multi_tableau_div", "multi_tableau_head"):
        bad = "Bad == (1 \\div 0 = 0)" if variant == "multi_tableau_div" else "Bad == (Head(<<>>) = 0)"
        clauses = ["[](v >= 0)", "[]<>(v = 0)", "[]<>(v = 1)", "[]<>(v = 2)", "<>(v = 2)"]
        antipodes = (97, 98, 99) if variant == "multi_tableau_head" else (98, 99)
        clauses += [f"((v = {k}) ~> Bad)" for k in antipodes]
        a = _eq_action("A1", "v", INT(3), "IF v < 2 THEN v + 1 ELSE 0")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", " /\\ ".join(clauses))],
                    defs=[bad], deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "label_always":
        a = _eq_action("A1", "v", INT(3), "IF v < 2 THEN v + 1 ELSE 0")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", "L :: [](v >= 0)")], deadlock=False,
                    ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "label_false":
        a = _eq_action("A1", "v", INT(3), "v")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", "L :: FALSE")], deadlock=False,
                    ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "forall_label_always":
        a = _eq_action("A1", "v", INT(3), "v")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", "\\A i \\in 1..3 : (L(i) :: [](v # i))")],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "forall_empty_dependent":
        a = _eq_action("A1", "v", INT(3), "v")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", "\\A S \\in {{1}, {}} : \\A x \\in S : [](v = x)")],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "race_level_safety_liveness":
        a1 = _eq_action("A1", "v", INT(3), "1", guards=[_text("v = 0", BOOL)])
        a2 = _eq_action("A2", "v", INT(3), "2", guards=[_text("v = 0", BOOL)])
        inv = Node(P("v # 2"), [], BOOL)
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a1, a2],
                    invariants=[("Inv1", inv)],
                    raw_properties=[("Prop", "<>(1 \\div (v - 1) = 0)")],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "race_unbounded_live_error":
        a = _eq_action("A1", "v", MIXED, "v + 1")
        return Spec(name, [("v", MIXED)], {"v": ("eq", _text("0", MIXED))}, [a],
                    raw_properties=[("Prop", "<>(10 \\div (v - 1) = 99)")],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "race_init_tableau_before_inv":
        a = _eq_action("A1", "v", MIXED, "v")
        init = {"v": ("in", _text("1..50", ("set", INT(50), 50)))}
        inv = Node(P("v = 1"), [], BOOL)
        return Spec(name, [("v", MIXED)], init, [a], invariants=[("Inv1", inv)],
                    raw_properties=[("Live", "<>((CHOOSE z \\in {v} : z = 2) > 0)")],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    raise ValueError(variant)


def temporal_partiality_spec(gen, name):
    q, r = divmod(gen.index, TEMPORAL_EVERY)
    occurrence = q * len(TEMPORAL_OFFSETS) + TEMPORAL_OFFSETS.index(r)
    variant = TEMPORAL_VARIANTS[occurrence % len(TEMPORAL_VARIANTS)]
    return _temporal_spec(gen, name, variant)


def keep_lazy_spec(gen, name):
    slot = gen.index // KEEP_LAZY_EVERY
    variant = KEEP_LAZY_VARIANTS[slot % len(KEEP_LAZY_VARIANTS)]
    # Exercise module-level Wrap definitions in specs and keep the memo/repeated
    # call variant as a LET operator so both forms are covered.
    module = variant != "memo_repeated"
    probe = keep_lazy_defer(gen.g, slot, module=module)
    s = probe_spec(gen.g, name, probe, {}, {"keep_lazy_defer": variant})
    if module:
        s.defs = list(KEEP_LAZY_DEFS)
    return s


def totality_hoist_spec(gen, name):
    slot = gen.index // TOTALITY_EVERY
    variant = TOTALITY_VARIANTS[slot % len(TOTALITY_VARIANTS)]
    if variant == "def_sid_shortcircuit":
        guard = lambda text: text_node(text, BOOL)  # noqa: E731
        actions = [
            _eq_action("A1", "v", INT(2), "2", guards=[guard("v = 1")]),
            _eq_action("A2", "v", INT(2), "0", guards=[guard("v = 2")]),
            _eq_action("A3", "v", INT(2), "0", guards=[guard("v = 0")]),
        ]
        inv = Node(P("(v = 0) \\/ (TenDivV > 1)"), [], BOOL)
        return Spec(name, [("v", INT(2))], {"v": ("eq", text_node("1", INT(2)))}, actions,
                    invariants=[("Inv1", inv)], defs=["TenDivV == 10 \\div v"],
                    deadlock=False, ok_guards=False, pool=sorted(gen.g.pool),
                    variant=name, features={"totality_and_hoist": variant})
    probe = totality_hoist(gen.g, slot)
    return probe_spec(gen.g, name, probe, {}, {"totality_and_hoist": variant})


def _split_exists_spec(gen, name, variant, bound):
    pc_ty, r_ty = INT(1), MIXED
    param = ("i", INT(bound), text_node(f"1..{bound}", ("set", INT(bound), bound)))
    guard = Node(P("(pc = 0 /\\ i = ", 0, ")"), [text_node(str(bound), INT(bound))], BOOL, ref="i")
    a1 = Action("A1", param=param, guards=[guard],
                updates={"pc": ("eq", text_node("1", pc_ty)), "r": ("eq", leaf("i", INT(bound)))},
                order=["pc", "r"])
    a2 = Action("A2", guards=[text_node("pc = 1", BOOL)], updates={}, order=[])
    return Spec(name, [("pc", pc_ty), ("r", r_ty)],
                {"pc": ("eq", text_node("0", pc_ty)), "r": ("eq", text_node("0", r_ty))},
                [a1, a2], deadlock=False, ok_guards=False, pool=sorted(gen.g.pool),
                variant=name, features={"specialization_cliff": variant})


def _dispatch_spec(gen, name):
    pc_ty, r_ty = INT(2), MIXED
    p1 = ("i", INT(2500), text_node("1..2500", ("set", INT(2500), 2500)))
    g1 = Node(P("(pc = 0 /\\ i = 2500)"), [], BOOL, ref="i")
    a1 = Action("A1", param=p1, guards=[g1],
                updates={"pc": ("eq", text_node("1", pc_ty)), "r": ("eq", leaf("i", INT(2500)))},
                order=["pc", "r"])
    p2 = ("j", INT(2500), text_node("1..2500", ("set", INT(2500), 2500)))
    g2 = Node(P("(pc = 1 /\\ j = 1)"), [], BOOL, ref="j")
    a2 = Action("A2", param=p2, guards=[g2],
                updates={"pc": ("eq", text_node("2", pc_ty)), "r": ("eq", text_node("1", INT(1)))},
                order=["pc", "r"])
    a3 = Action("A3", guards=[text_node("pc = 2", BOOL)], updates={}, order=[])
    return Spec(name, [("pc", pc_ty), ("r", r_ty)],
                {"pc": ("eq", text_node("0", pc_ty)), "r": ("eq", text_node("0", r_ty))},
                [a1, a2, a3], deadlock=False, ok_guards=False, pool=sorted(gen.g.pool),
                variant=name, features={"specialization_cliff": "split_actions_dispatch"})


def _nested_property_spec(gen, name):
    pc_ty = INT(1)
    a1 = _eq_action("A1", "pc", pc_ty, "1", guards=[text_node("pc = 0", BOOL)])
    a2 = _eq_action("A2", "pc", pc_ty, "1", guards=[text_node("pc = 1", BOOL)])
    prop = "\\A i \\in 1..60 : \\A j \\in 1..60 : [](pc <= i + j)"
    return Spec(name, [("pc", pc_ty)], {"pc": ("eq", text_node("0", pc_ty))}, [a1, a2],
                raw_properties=[("Prop", prop)], deadlock=False, ok_guards=False,
                pool=sorted(gen.g.pool), variant=name,
                features={"specialization_cliff": "nested_property_60"})


def _subset_stream_spec(gen, name):
    pc_ty, r_ty = INT(1), MIXED
    domain = text_node("SUBSET (1..14)", ("set", ("set", INT(14), 14), 2))
    p = ("S", ("set", INT(14), 14), domain)
    guard = Node(P("(pc = 0 /\\ 1 \\in S)"), [], BOOL, ref="S")
    a1 = Action("A1", param=p, guards=[guard],
                updates={"pc": ("eq", text_node("1", pc_ty)), "r": ("eq", text_node("1", r_ty))},
                order=["pc", "r"])
    a2 = Action("A2", guards=[text_node("pc = 1", BOOL)], updates={}, order=[])
    return Spec(name, [("pc", pc_ty), ("r", r_ty)],
                {"pc": ("eq", text_node("0", pc_ty)), "r": ("eq", text_node("0", r_ty))},
                [a1, a2], deadlock=False, ok_guards=False, pool=sorted(gen.g.pool),
                variant=name, features={"specialization_cliff": "subset_stream_14"})


def _nested_folds_spec(gen, name):
    ty = MIXED
    init_seq = "[i \\in 1..20 |-> 1]"
    a1 = _eq_action("A1", "sq", ty, "sq")
    inv_seq = ("FoldSeq(LAMBDA a, acc1: acc1 + FoldSeq(LAMBDA b, acc2: acc2 + "
               "FoldSeq(LAMBDA c, acc3: acc3 + c, 0, sq), 0, sq), 0, sq) = 8000")
    inv_fcn = ("FoldFunction(LAMBDA a, acc1: acc1 + FoldFunction(LAMBDA b, acc2: acc2 + "
               "FoldFunction(LAMBDA c, acc3: acc3 + c, 0, sq), 0, sq), 0, sq) = 8000")
    inv_mix = ("MapThenFoldSet(LAMBDA a, acc1: acc1 + a, 0, LAMBDA i: "
               "FoldFunction(LAMBDA b, acc2: acc2 + FoldSeq(LAMBDA c, acc3: acc3 + c, 0, sq), 0, sq), "
               "MinChoose, 1..Len(sq)) = 8000")
    invs = [("Inv1", Node(P(inv_seq), [], BOOL)),
            ("Inv2", Node(P(inv_fcn), [], BOOL)),
            ("Inv3", Node(P(inv_mix), [], BOOL))]
    return Spec(name, [("sq", ty)], {"sq": ("eq", text_node(init_seq, ("fcn", INT(20), INT(1), 20)))},
                [a1], invariants=invs, defs=["MinChoose(S) == CHOOSE e \\in S : TRUE"],
                deadlock=False, ok_guards=False, pool=sorted(gen.g.pool), variant=name,
                features={"specialization_cliff": "nested_folds_20"})


def specialization_cliff_spec(gen, name):
    slot = gen.index // SPECIALIZATION_EVERY
    variant = SPECIALIZATION_VARIANTS[slot % len(SPECIALIZATION_VARIANTS)]
    if variant == "split_exists_2500":
        return _split_exists_spec(gen, name, variant, 2500)
    if variant == "split_exists_5000":
        return _split_exists_spec(gen, name, variant, 5000)
    if variant == "split_actions_dispatch":
        return _dispatch_spec(gen, name)
    if variant == "nested_property_60":
        return _nested_property_spec(gen, name)
    if variant == "subset_stream_14":
        return _subset_stream_spec(gen, name)
    if variant == "nested_folds_20":
        return _nested_folds_spec(gen, name)
    raise ValueError(variant)
