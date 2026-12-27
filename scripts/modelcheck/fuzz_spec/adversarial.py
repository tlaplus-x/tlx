"""Deterministic adversarial probe specs (partiality, temporal short-circuits,
KeepLazy/operator deferral, loop-hoisting/totality, specialization cliffs).

Pure builders: this module imports only leaf ``fuzz_expr`` types, ``model`` and
``expressions``. The generation stream and CLI entrypoints stay above it
(HARNESS-03).
"""
from modelcheck.fuzz_expr.exprtypes import BOOL, INT
from modelcheck.fuzz_expr.hetero import (ADVERSARIAL_EVERY, ADVERSARIAL_OFFSET,
                                         KEEP_LAZY_DEFS, KEEP_LAZY_VARIANTS,
                                         MIXED, REC_RECEIVER_DEF, TOTALITY_VARIANTS,
                                         VALUE_PARITY_VARIANTS, keep_lazy_defer,
                                         probe_expected, totality_hoist, value_parity)
from modelcheck.fuzz_expr.node import Node, P
from .expressions import leaf, text_node
from .model import Action, Spec

# All non-heterogeneous probe families share the two dedicated index residues
# of `ADVERSARIAL_EVERY`/`ADVERSARIAL_OFFSET`; 7/12 of the spec stream stays
# ordinary random generation (CODE-14).
SPEC_PROBE_FAMILIES = ("infinite", "poison", "wide", "temporal", "keep_lazy",
                       "totality", "specialization", "value_parity")
TEMPORAL_VARIANTS = ("fair_wf_bad_disabled", "fair_sf_bad_disabled", "fair_wf_true",
                     "fair_wf_false", "stutter_angle_bad", "short_false_implies_bad",
                     "short_box_false_implies_bad", "short_neg_enabled_conj",
                     "multi_tableau_div", "multi_tableau_head", "label_always",
                     "label_false", "forall_label_always", "forall_empty_dependent",
                     "race_level_safety_liveness", "race_unbounded_live_error",
                     "race_init_tableau_before_inv", "empty_quant_leadsto",
                     "empty_let_leadsto", "empty_if_leadsto", "param_always_of",
                     "param_always_act", "param_leads_empty", "action_compound_empty",
                     "temporal_case_untaken", "fair_unassigned_subscript",
                     "view_depth1_error")
SPECIALIZATION_VARIANTS = ("split_exists_2500", "split_exists_5000",
                           "split_actions_dispatch", "nested_property_60",
                           "subset_stream_14", "nested_folds_20",
                           "empty_init_heavy_next_5000")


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


def result_invariant(expected):
    """The probe's invariant `(pc = 0) \\/ (r = expected)` for a value."""
    return Node(P("(", 0, " = 0) \\/ (", 1, " = ", 2, ")"),
                [leaf("pc", INT(1)), leaf("r", MIXED), expected], BOOL)


def _probe_invariant(probe):
    expected = probe_expected(probe)
    return result_invariant(expected) if expected is not None else None


def _temporal_spec_core(gen, name, variant):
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
    if variant in ("empty_quant_leadsto", "empty_let_leadsto", "empty_if_leadsto"):
        a = _eq_action("A1", "v", INT(3), "IF v < 2 THEN v + 1 ELSE 0")
        prop = {
            "empty_quant_leadsto": r"(\E q \in {} : v = q) ~> (Head(<<>>) = v)",
            "empty_let_leadsto": r"(LET E == {} IN \E q \in E : v = q) ~> (Head(<<>>) = v)",
            "empty_if_leadsto": r"(IF (\E q \in {} : v = q) THEN v = 1 ELSE FALSE) ~> (Head(<<>>) = v)",
        }[variant]
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", prop)], deadlock=False, ok_guards=False,
                    pool=pool, variant=name, features=feats)
    if variant == "param_always_of":
        a = _eq_action("A1", "v", INT(3), "IF v < 2 THEN v + 1 ELSE 0")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", "AlwaysOf(<>(v = 0))")],
                    defs=["AlwaysOf(P) == []P"], deadlock=False, ok_guards=False,
                    pool=pool, variant=name, features=feats)
    if variant == "param_always_act":
        a = _eq_action("A1", "v", INT(3), "v")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", "AlwaysAct(v' = v)")],
                    defs=["AlwaysAct(A) == []<>A"], deadlock=False, ok_guards=False,
                    pool=pool, variant=name, features=feats)
    if variant == "param_leads_empty":
        a = _eq_action("A1", "v", INT(3), "IF v < 2 THEN v + 1 ELSE 0")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", r"Leads(\E q \in {} : v = q, Head(<<>>) = v)")],
                    defs=["Leads(P, Q) == P ~> Q"], deadlock=False, ok_guards=False,
                    pool=pool, variant=name, features=feats)
    if variant == "action_compound_empty":
        a = _eq_action("A1", "v", INT(3), "v")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("0", INT(3)))}, [a],
                    raw_properties=[("Prop", r"AlwaysAct((1 \div v' = 1) \/ TRUE)")],
                    defs=["AlwaysAct(A) == []<>A"],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "temporal_case_untaken":
        a = _eq_action("A1", "v", INT(3), "v")
        return Spec(name, [("v", INT(3))], {"v": ("eq", _text("1", INT(3)))}, [a],
                    raw_properties=[("Prop", r"[]<>(CASE v = 0 -> <>(v = 1) [] OTHER -> TRUE)")],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "fair_unassigned_subscript":
        a = _eq_action("A1", "v1", INT(3), "v1 + 1", guards=[_text("v1 < 3", BOOL)])
        return Spec(name, [("v1", INT(3)), ("v2", INT(2))],
                    {"v1": ("eq", _text("0", INT(3))), "v2": ("eq", _text("0", INT(2)))}, [a],
                    raw_fairness=["WF_<<v1, v2>>(v1' = v1)"],
                    raw_properties=[("Prop", "<>(v1 = 3)")],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    if variant == "view_depth1_error":
        a = _eq_action("A1", "v1", INT(20), "v1 + 1", guards=[_text("v1 < 20", BOOL)])
        return Spec(name, [("v1", INT(20))], {"v1": ("eq", _text("0", INT(20)))}, [a],
                    view=leaf("v1", INT(20)),
                    raw_properties=[("Prop", r"<>((v1 = 1) /\ (1 \div 0 = 0))")],
                    deadlock=False, ok_guards=False, pool=pool, variant=name, features=feats)
    raise ValueError(variant)


def _with_temporal_sibling(spec, rng):
    """Attach a randomized constant sibling variable so every occurrence of a
    temporal variant differs (CODE-14) while keeping the graph one initial
    state and the original variables/actions intact."""
    if any(v == "w" for v, _ in spec.vars):
        return spec
    spec.vars.append(("w", INT(2)))
    spec.init["w"] = ("eq", text_node(str(rng.randint(0, 1)), INT(2)))
    return spec


def _temporal_spec(gen, name, variant):
    return _with_temporal_sibling(_temporal_spec_core(gen, name, variant), gen.rng)


def temporal_partiality_spec(gen, name, occurrence=None):
    if occurrence is None:
        occurrence = (gen.index - ADVERSARIAL_OFFSET) // (ADVERSARIAL_EVERY * len(SPEC_PROBE_FAMILIES))
    variant = TEMPORAL_VARIANTS[occurrence % len(TEMPORAL_VARIANTS)]
    return _temporal_spec(gen, name, variant)


def keep_lazy_spec(gen, name, occurrence=None):
    if occurrence is None:
        occurrence = (gen.index - ADVERSARIAL_OFFSET) // (ADVERSARIAL_EVERY * len(SPEC_PROBE_FAMILIES))
    slot = occurrence
    variant = KEEP_LAZY_VARIANTS[slot % len(KEEP_LAZY_VARIANTS)]
    # Alternate module-level Wrap definitions and inline LET wrapping; keep the
    # outlined recursive receiver on a module-level RECURSIVE R and the
    # memo/repeated call shape as a local LET operator.
    module = variant == "rec_receiver" or (variant != "memo_repeated" and slot % 2 == 0)
    probe, inputs = keep_lazy_defer(gen.g, slot, module=module, state=True)
    s = probe_spec(gen.g, name, probe, inputs, {"keep_lazy_defer": variant},
                   invariant=_probe_invariant(probe))
    if module:
        s.defs = list(KEEP_LAZY_DEFS)
        if variant == "rec_receiver":
            s.defs.append(REC_RECEIVER_DEF)
    return s


def totality_hoist_spec(gen, name, occurrence=None):
    if occurrence is None:
        occurrence = (gen.index - ADVERSARIAL_OFFSET) // (ADVERSARIAL_EVERY * len(SPEC_PROBE_FAMILIES))
    slot = occurrence
    variant = TOTALITY_VARIANTS[slot % len(TOTALITY_VARIANTS)]
    if variant == "def_sid_shortcircuit":
        guard = lambda text: text_node(text, BOOL)  # noqa: E731
        def act(aname, value, guard_text):
            return Action(aname, guards=[guard(guard_text)],
                          updates={"v": ("eq", text_node(value, INT(2))),
                                   "pc": ("eq", text_node("1", INT(1))),
                                   "r": ("eq", text_node("TRUE", BOOL))},
                          order=["v", "pc", "r"])
        actions = [
            act("A1", "2", "v = 1"),
            act("A2", "0", "v = 2"),
            act("A3", "0", "v = 0"),
        ]
        inv = Node(P("(v = 0) \\/ (TenDivV > 1)"), [], BOOL)
        expected = Node(P("TRUE"), [], BOOL, lit=True)
        return _with_temporal_sibling(Spec(
            name, [("v", INT(2)), ("pc", INT(1)), ("r", MIXED)],
            {"v": ("eq", text_node("1", INT(2))),
             "pc": ("eq", text_node("0", INT(1))),
             "r": ("eq", text_node("0", INT(1)))}, actions,
            invariants=[("Inv1", result_invariant(expected)),
                        ("Inv2", inv)],
            defs=["TenDivV == 10 \\div v"],
            deadlock=False, ok_guards=False, pool=sorted(gen.g.pool),
            variant=name, features={"totality_and_hoist": variant}), gen.rng)
    probe, inputs = totality_hoist(gen.g, slot, state=True)
    return probe_spec(gen.g, name, probe, inputs, {"totality_and_hoist": variant},
                      invariant=_probe_invariant(probe))


def value_parity_spec(gen, name, occurrence=None):
    if occurrence is None:
        occurrence = (gen.index - ADVERSARIAL_OFFSET) // (ADVERSARIAL_EVERY * len(SPEC_PROBE_FAMILIES))
    slot = occurrence
    variant = VALUE_PARITY_VARIANTS[slot % len(VALUE_PARITY_VARIANTS)]
    probe, inputs = value_parity(gen.g, slot, state=True)
    return probe_spec(gen.g, name, probe, inputs, {"value_parity": variant},
                      invariant=_probe_invariant(probe))


def _split_exists_spec(gen, name, variant, bound):
    pc_ty, r_ty = INT(1), MIXED
    param = ("i", INT(bound), text_node(f"1..{bound}", ("set", INT(bound), bound)))
    guard = Node(P("(pc = 0 /\\ ", 0, f" = {bound})"), [leaf("i", INT(bound))], BOOL)
    a1 = Action("A1", param=param, guards=[guard],
                updates={"pc": ("eq", text_node("1", pc_ty)), "r": ("eq", leaf("i", INT(bound)))},
                order=["pc", "r"])
    a2 = Action("A2", guards=[text_node("pc = 1", BOOL)], updates={}, order=[])
    return Spec(name, [("pc", pc_ty), ("r", r_ty)],
                {"pc": ("eq", text_node("0", pc_ty)),
                 "r": ("eq", text_node(str(gen.rng.randint(0, 2)), r_ty))},
                [a1, a2], deadlock=False, ok_guards=False, pool=sorted(gen.g.pool),
                variant=name, features={"specialization_cliff": variant})


def _dispatch_spec(gen, name):
    pc_ty, r_ty = INT(2), MIXED
    p1 = ("i", INT(2500), text_node("1..2500", ("set", INT(2500), 2500)))
    g1 = Node(P("(pc = 0 /\\ ", 0, " = 2500)"), [leaf("i", INT(2500))], BOOL)
    a1 = Action("A1", param=p1, guards=[g1],
                updates={"pc": ("eq", text_node("1", pc_ty)), "r": ("eq", leaf("i", INT(2500)))},
                order=["pc", "r"])
    p2 = ("j", INT(2500), text_node("1..2500", ("set", INT(2500), 2500)))
    g2 = Node(P("(pc = 1 /\\ ", 0, " = 1)"), [leaf("j", INT(2500))], BOOL)
    a2 = Action("A2", param=p2, guards=[g2],
                updates={"pc": ("eq", text_node("2", pc_ty)), "r": ("eq", text_node("1", INT(1)))},
                order=["pc", "r"])
    a3 = Action("A3", guards=[text_node("pc = 2", BOOL)], updates={}, order=[])
    return Spec(name, [("pc", pc_ty), ("r", r_ty)],
                {"pc": ("eq", text_node("0", pc_ty)),
                 "r": ("eq", text_node(str(gen.rng.randint(0, 2)), r_ty))},
                [a1, a2, a3], deadlock=False, ok_guards=False, pool=sorted(gen.g.pool),
                variant=name, features={"specialization_cliff": "split_actions_dispatch"})


def _nested_property_spec(gen, name):
    pc_ty = INT(1)
    a1 = _eq_action("A1", "pc", pc_ty, "1", guards=[text_node("pc = 0", BOOL)])
    a2 = _eq_action("A2", "pc", pc_ty, "1", guards=[text_node("pc = 1", BOOL)])
    prop = "\\A i \\in 1..60 : \\A j \\in 1..60 : [](pc <= i + j)"
    return Spec(name, [("pc", pc_ty)], {"pc": ("eq", text_node("0", pc_ty))}, [a1, a2],
                raw_properties=[("Prop", prop)], deadlock=False, ok_guards=False,
                defs=[f"ProbeSeed == {gen.rng.randrange(1000)}"],
                pool=sorted(gen.g.pool), variant=name,
                features={"specialization_cliff": "nested_property_60"})


def _subset_stream_spec(gen, name):
    pc_ty, r_ty = INT(1), MIXED
    domain = text_node("SUBSET (1..14)", ("set", ("set", INT(14), 14), 2))
    p = ("S", ("set", INT(14), 14), domain)
    guard = Node(P("(pc = 0 /\\ 1 \\in ", 0, ")"), [leaf("S", ("set", INT(14), 14))], BOOL)
    a1 = Action("A1", param=p, guards=[guard],
                updates={"pc": ("eq", text_node("1", pc_ty)), "r": ("eq", text_node("1", r_ty))},
                order=["pc", "r"])
    a2 = Action("A2", guards=[text_node("pc = 1", BOOL)], updates={}, order=[])
    return Spec(name, [("pc", pc_ty), ("r", r_ty)],
                {"pc": ("eq", text_node("0", pc_ty)),
                 "r": ("eq", text_node(str(gen.rng.randint(0, 2)), r_ty))},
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
                [a1], invariants=invs,
                defs=["MinChoose(S) == CHOOSE e \\in S : TRUE",
                      f"ProbeSeed == {gen.rng.randrange(1000)}"],
                deadlock=False, ok_guards=False, pool=sorted(gen.g.pool), variant=name,
                features={"specialization_cliff": "nested_folds_20"})


def _empty_init_heavy_spec(gen, name):
    bound = 5000
    param = ("i", INT(bound), text_node(f"1..{bound}", ("set", INT(bound), bound)))
    limit = gen.rng.choice([4, 5, 6])
    a = Action("A1", param=param,
               guards=[Node(P("(", 0, f" = {bound})"), [leaf("i", INT(bound))], BOOL)],
               updates={"v": ("eq", text_node(f"IF v < {limit} THEN v + 1 ELSE 0", INT(7)))},
               order=["v"])
    return Spec(name, [("v", INT(7))], {"v": ("in", text_node("{}", ("set", INT(1), 0)))}, [a],
                deadlock=False, ok_guards=False, pool=sorted(gen.g.pool), variant=name,
                features={"specialization_cliff": "empty_init_heavy_next_5000"})


def specialization_cliff_spec(gen, name, occurrence=None):
    if occurrence is None:
        occurrence = (gen.index - ADVERSARIAL_OFFSET) // (ADVERSARIAL_EVERY * len(SPEC_PROBE_FAMILIES))
    slot = occurrence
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
    if variant == "empty_init_heavy_next_5000":
        return _empty_init_heavy_spec(gen, name)
    raise ValueError(variant)
