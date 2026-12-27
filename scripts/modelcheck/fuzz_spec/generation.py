"""Seeded generation of finite whole-state specifications."""
import math
import random
import re
from modelcheck.fuzz_expr.node import MVS
from modelcheck.fuzz_expr.exprtypes import BOOL, INT, MV, SCALAR, STR
from modelcheck.fuzz_expr.hetero import (ADVERSARIAL_EVERY, ADVERSARIAL_OFFSET, HETERO_EVERY,
                                         MIXED, POISON_DEPTHS, heterogeneous, infinite_enum)
from modelcheck.fuzz_expr.node import Node, P
from modelcheck.fuzz_expr.shrink import descendants
from . import adversarial
from .expressions import StateGen, leaf, text_node
from .model import UNIVERSE_CAP, Action, Spec
from .shapes import state_type, size

# Dedicated probe families other than heterogeneous share two of twelve slots
# of the spec index stream (`ADVERSARIAL_EVERY`/`ADVERSARIAL_OFFSET`), leaving
# 7/12 = 58.3% of indices for ordinary random specs (CODE-14).
# Every third inline action function is applied outside its domain (or with a
# wrong-arity tuple): the ordinary `p_unsafe` is too rare to reach that shape
# in a bounded campaign, and both tiers must still agree on the failure.
FN_APP_EVERY = 3
FN_APP_PERIOD = 12

# The nested failing folds of #467, as module-level operators (the reported
# shape). `P0` fails; every later level folds over the previous one while the
# surrounding accumulator either flows through or is ignored.
POISON_DEFS = """RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \\in S : TRUE
         IN LET T == S \\ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
RECURSIVE ApaFoldSeqLeft(_, _, _)
ApaFoldSeqLeft(Op(_, _), v, s) ==
    IF s = <<>> THEN v
    ELSE ApaFoldSeqLeft(Op, Op(v, Head(s)), Tail(s))"""
POISON_SURFACES = ("primed", "init_enabled", "compose", "action_prime")


class SpecGen:
    def __init__(self, seed, index):
        self.seed, self.index = seed, index
        self.rng = random.Random(f"fuzz-spec-{seed}-{index}")
        self.fn_apps = 0

    def spec(self):
        s = self._spec()
        if not hasattr(s, "unpinned_scalarset"):
            s.unpinned_scalarset = False
        return s

    def _spec(self):
        r = self.rng
        symmetric = r.random() < .3
        self.g = g = StateGen(r, symmetric)
        name = f"F{self.seed}_{self.index}"
        if self.index % HETERO_EVERY == 0:
            return self.heterogeneous_spec(name)
        if self.index % ADVERSARIAL_EVERY == ADVERSARIAL_OFFSET:
            slot = (self.index - ADVERSARIAL_OFFSET) // ADVERSARIAL_EVERY
            family = adversarial.SPEC_PROBE_FAMILIES[slot % len(adversarial.SPEC_PROBE_FAMILIES)]
            occurrence = slot // len(adversarial.SPEC_PROBE_FAMILIES)
            if family == "infinite":
                return self.infinite_spec(name, occurrence)
            if family == "poison":
                return self.poisoned_fold_spec(name, occurrence)
            if family == "wide":
                return self.wide_shape_spec(name)
            if family == "temporal":
                return adversarial.temporal_partiality_spec(self, name, occurrence)
            if family == "keep_lazy":
                return adversarial.keep_lazy_spec(self, name, occurrence)
            if family == "totality":
                return adversarial.totality_hoist_spec(self, name, occurrence)
            if family == "specialization":
                return adversarial.specialization_cliff_spec(self, name, occurrence)
            return adversarial.value_parity_spec(self, name, occurrence)
        # Deterministic feature slices on the ordinary random slots:
        # 2, 6, 10 (25% of specs) use an unpinned SetC scalarset constant;
        # 9, 11 use the recent optimization surface template; 3 and 5 keep
        # the random spec and inject guarded-disjunction / conjunctive-fairness
        # uses. Every other slot stays the legacy random shape stream.
        if self.index % 12 in (2, 6, 10):
            return self.unpinned_scalarset_spec(name)
        if self.index % 12 == 9:
            return self.recent_template_spec(name)
        if self.index % 12 == 11:
            variant = (self.seed + self.index // 24) % 3
            if variant == 0:
                return self.unpinned_symmetry_variant(name, "coupled")
            if variant == 1:
                return self.unpinned_symmetry_variant(name, "freshalloc")
            return self.recent_template_spec(name)
        nv = r.choice([1, 2, 2, 3, 3, 4])
        for _ in range(30):
            types = [state_type(r) for _ in range(nv)]
            if math.prod(size(t) for t in types) <= UNIVERSE_CAP:
                break
            nv = max(1, nv - (r.random() < .3))
        else:
            types = [INT(2)] * nv
        vs = [(f"v{i + 1}", t) for i, t in enumerate(types)]
        s = Spec(name, vs, {}, [], variant=name)
        s.features["symmetric"] = symmetric
        self.state_env = [(v, t) for v, t in vs]
        self.const_env = []
        if r.random() < .3:
            # (No negative numbers: TLC's cfg parser rejects them in a set; tlx accepts them.)
            choices = [("K", INT(2), str(r.randint(0, 2))), ("SetC", ("set", MV, 2), "{m1, m2}"),
                       ("SetN", ("set", INT(1), 2), r.choice(["{0, 1}", "{1}", "{0}"]))]
            s.consts = r.sample(choices, r.randint(1, 2))
        if r.random() < .2:
            a, b = r.sample(range(-2, 3), 2)
            s.overrides = [("Lim", INT(2), str(a), str(b))]
        self.const_env = [(c, t) for c, t, _ in s.consts] + [(o, t) for o, t, _, _ in s.overrides]
        if r.random() < .25:
            s.instance = r.choice(vs)
            self.state_env.append(("I!W", s.instance[1]))
        for v, t in vs:
            s.init[v] = self.init_clause(v, t)
        for ai in range(r.choice([1, 2, 2, 3, 3, 4])):
            s.actions.append(self.action(s, f"A{ai + 1}"))
        # Invariants (TypeOK holds unless an update escapes its shape).
        s.typeok = r.random() < .4
        for i in range(r.choice([0, 0, 1, 1, 2])):
            s.invariants.append((f"Inv{i + 1}", self.invariant(s)))
        if r.random() < .15:
            s.aprops.append(("AProp1", "action", self.over_steps(BOOL, 2)))
        if r.random() < .08:
            s.aprops.append(("BoxProp1", "box", self.over_state(BOOL, 2)))
        if r.random() < .2:
            s.constraint = self.over_state(BOOL, 2) if r.random() < .4 else self.bound_pred(s)
        if r.random() < .15:
            s.aconstraint = self.over_steps(BOOL, 2)
        if r.random() < .15:
            s.view = self.view(s)
        if symmetric and r.random() < .8:
            s.symmetry = list(MVS) if r.random() < .75 else MVS[:2]
        if r.random() < .25:
            s.live = self.liveness()
            s.fairness = self.fairness(s)
        s.deadlock = r.random() < .6
        s.pool = sorted(g.pool)
        r.shuffle(s.pool)
        if self.index % 12 == 3:
            self._add_guarded_disjunction(s)
        elif self.index % 12 == 5:
            self._add_conjunctive_fairness(s)
        return s

    def heterogeneous_spec(self, name):
        probe, inputs = heterogeneous(self.g, self.index // HETERO_EVERY, state=True)
        # Each input is stored as a state variable; the probe is evaluated in
        # Next, after the initial fingerprint. pc bounds the graph to two states.
        return self.probe_spec(name, probe, inputs, {
            "heterogeneous": probe.tag.split(":")[1],
            "heterogeneous_kinds": sorted({n.ty[0] for e in inputs.values()
                                           for n in [e, *descendants(e)] if n.tag == "heterogeneous-element"})})

    # -- deterministic optimization / symmetry templates ---------------------
    def _formula(self, text, ty):
        return Node(P(text), [], ty, lit=False)

    def _vars_formula(self, text, ty, variables):
        """A formula whose whole-word state-variable references are structured.

        The rendered text is unchanged, while `free` and expression shrinking
        see the variables as ordinary leaves (so `drop_var` can substitute
        them instead of keeping a dangling identifier)."""
        names = sorted(variables, key=len, reverse=True)
        if not names:
            return self._formula(text, ty)
        pattern = re.compile(r"\b(?:" + "|".join(re.escape(n) for n in names) + r")\b")
        parts, kids, pos = [], [], 0
        for m in pattern.finditer(text):
            if m.start() > pos:
                parts.append(text[pos:m.start()])
            name = m.group(0)
            parts.append(len(kids))
            kids.append(leaf(name, variables[name]))
            pos = m.end()
        if pos < len(text):
            parts.append(text[pos:])
        return Node(parts if parts else [text], kids, ty, lit=False)

    def unpinned_scalarset_spec(self, name):
        """A small spec whose safety graph is symmetric over an unpinned SetC.

        The module declares only `CONSTANT SetC` (cfg `SetC = {m1, m2}` /
        `{m1, m2, m3}`, `{"k1", "k2"}`, or `{1, 2}`); no individual model-value
        constants appear in the module and OkV bounds every scalarset position
        by `SetC`, so `autosym` has an unpinned candidate group to certify.
        """
        kind = ("model", "str", "int")[(self.seed + self.index) % 3]
        slot = self.index // 12
        if kind == "model":
            scalar_ty = MV
            size = 2 + slot % 2
            cfg_val = "{m1, m2}" if size == 2 else "{m1, m2, m3}"
        elif kind == "str":
            scalar_ty, size, cfg_val = STR, 2, '{"k1", "k2"}'
        else:
            scalar_ty, size, cfg_val = INT(2), 2, "{1, 2}"
        set_ty = ("set", scalar_ty, size)
        fcn_ty = ("fcn", scalar_ty, BOOL, size)
        variant = (self.seed // 3 + slot) % 3
        if variant == 0:
            vs = [("f", fcn_ty), ("seen", set_ty)]
            vmap = dict(vs)
            init = {"f": ("eq", self._vars_formula("[p \\in SetC |-> FALSE]", fcn_ty, vmap)),
                    "seen": ("eq", self._vars_formula("{}", set_ty, vmap))}
            actions = [
                Action("A1",
                       guards=[self._vars_formula("\\E p \\in SetC : ~f[p]", BOOL, vmap)],
                       updates={"f": ("in", self._vars_formula(
                           "{g \\in [SetC -> BOOLEAN] : \\E p \\in SetC : ~f[p] /\\ "
                           "g = [f EXCEPT ![p] = TRUE]}", fcn_ty, vmap))},
                       order=["f"]),
                Action("A2",
                       guards=[self._vars_formula("\\E p \\in SetC : p \\notin seen", BOOL, vmap)],
                       updates={"seen": ("in", self._vars_formula(
                           "{t \\in SUBSET SetC : \\E p \\in SetC : p \\notin seen /\\ "
                           "t = seen \\cup {p}}", set_ty, vmap))},
                       order=["seen"]),
            ]
            invs = [("Inv1", self._vars_formula(f"Cardinality(seen) <= {size}", BOOL, vmap))]
        elif variant == 1:
            vs = [("f", fcn_ty), ("cur", scalar_ty)]
            vmap = dict(vs)
            init = {"f": ("eq", self._vars_formula("[p \\in SetC |-> FALSE]", fcn_ty, vmap)),
                    "cur": ("in", self._vars_formula("SetC", set_ty, vmap))}
            chooser = "CHOOSE p \\in SetC : p = cur"
            actions = [
                Action("A1",
                       guards=[self._vars_formula("f[cur] = FALSE", BOOL, vmap)],
                       updates={"f": ("eq", self._vars_formula(
                           f"[f EXCEPT ![{chooser}] = TRUE]", fcn_ty, vmap)),
                                "cur": ("eq", self._vars_formula(chooser, scalar_ty, vmap))},
                       order=["f", "cur"]),
                Action("A2",
                       guards=[self._vars_formula("f[cur] = TRUE", BOOL, vmap)],
                       updates={"cur": ("eq", self._vars_formula(chooser, scalar_ty, vmap))},
                       order=["cur"]),
            ]
            invs = [("Inv1", self._vars_formula(
                "Cardinality({p \\in SetC : f[p]}) <= 1", BOOL, vmap))]
        else:
            vs = [("used", set_ty), ("cur", scalar_ty)]
            vmap = dict(vs)
            init = {"used": ("eq", self._vars_formula("{}", set_ty, vmap)),
                    "cur": ("in", self._vars_formula("SetC", set_ty, vmap))}
            fresh = "CHOOSE p \\in SetC : p \\notin used"
            actions = [
                Action("A1",
                       guards=[self._vars_formula(f"Cardinality(used) < {size}", BOOL, vmap)],
                       updates={"cur": ("eq", self._vars_formula(fresh, scalar_ty, vmap)),
                                "used": ("eq", self._vars_formula(
                                    f"used \\cup {{{fresh}}}", set_ty, vmap))},
                       order=["cur", "used"]),
                Action("A2",
                       guards=[self._vars_formula(f"Cardinality(used) = {size}", BOOL, vmap)],
                       updates={"cur": ("eq", self._vars_formula(
                           "CHOOSE p \\in SetC : p = cur", scalar_ty, vmap))},
                       order=["cur"]),
            ]
            invs = [("Inv1", self._vars_formula(
                f"Cardinality(used) <= {size}", BOOL, vmap))]
        s = Spec(name, vs, init, actions, invariants=invs, typeok=True,
                 deadlock=False, ok_guards=True, pool=sorted(self.g.pool),
                 variant=name, features={"unpinned_scalarset": kind},
                 consts=[("SetC", set_ty, cfg_val)])
        s.unpinned_scalarset = True
        return s

    def unpinned_symmetry_variant(self, name, variant):
        """Bounded coupled-subgroup and fresh-allocator symmetry templates.

        These complement the SetC-only cases with the two constant kinds the
        autosym certifiers require: a coupled constant relation (`Rel`) over
        two unpinned model-value sets, and an injective memo table with a
        pinned empty-slot marker (`Empty`) and allocator `CHOOSE`.
        """
        if variant == "coupled":
            set_ty = ("set", INT(1), 2)
            owned_ty = ("fcn", INT(1), ("set", INT(1), 2), 2)
            vs = [("owned", owned_ty)]
            vmap = dict(vs)
            init = {"owned": ("eq", self._vars_formula(
                "[c \\in SetC |-> {}]", owned_ty, vmap))}
            actions = [Action(
                "A1", param=("c", INT(1), text_node("SetC", set_ty)),
                updates={"owned": ("eq", self._vars_formula(
                    "[owned EXCEPT ![c] = @ \\cup {Rel[c]}]", owned_ty, vmap))},
                order=["owned"])]
            invs = [("Inv1", self._vars_formula(
                "\\A c \\in SetC : owned[c] \\subseteq SetK", BOOL, vmap))]
            consts = [("SetC", set_ty, "{c1, c2}"),
                      ("SetK", set_ty, "{k1, k2}"),
                      ("c1", MV, "c1"), ("c2", MV, "c2"),
                      ("k1", MV, "k1"), ("k2", MV, "k2")]
            defs = ["Rel == c1 :> k1 @@ c2 :> k2"]
            feats = {"unpinned_scalarset": "coupled",
                     "symmetry_variant": "coupled"}
        else:
            last_ty = STR
            tbl_ty = ("fcn", INT(1), STR, 2)
            vs = [("last", last_ty), ("tbl", tbl_ty)]
            vmap = dict(vs)
            init = {
                "last": ("eq", self._vars_formula("Empty", last_ty, vmap)),
                "tbl": ("eq", self._vars_formula(
                    "[h \\in SetC |-> Empty]", tbl_ty, vmap)),
            }
            actions = [Action(
                "A1",
                updates={"last": ("eq", Node(P("HashOf(Token)"), [], last_ty)),
                         "tbl": ("eq", self._vars_formula(
                             "[tbl EXCEPT ![HashOf(Token)] = Token]", tbl_ty, vmap))},
                order=["last", "tbl"])]
            invs = [("Inv1", self._vars_formula(
                "(\\A h \\in SetC : (tbl[h] = Empty \\/ tbl[h] = Token)) /\\ "
                "(last = Empty \\/ last \\in SetC)", BOOL, vmap))]
            consts = [("SetC", ("set", MV, 3), "{h1, h2, h3}"),
                      ("Empty", MV, "Empty"), ("Token", MV, "Token")]
            defs = [
                "HashOf(v) == IF \\E h \\in SetC : tbl[h] = v "
                "THEN CHOOSE h \\in SetC : tbl[h] = v "
                "ELSE CHOOSE h \\in SetC : tbl[h] = Empty",
            ]
            feats = {"unpinned_scalarset": "freshalloc",
                     "symmetry_variant": "freshalloc"}
        s = Spec(name, vs, init, actions, invariants=invs, defs=defs,
                 typeok=False, deadlock=False, ok_guards=False,
                 pool=sorted(self.g.pool), variant=name,
                 consts=consts, features=feats)
        s.unpinned_scalarset = True
        return s

    def recent_template_spec(self, name):
        """A bounded spec exercising the recent lowering/optimization surface:
        higher-order Apply + a cfg operator override, set-to-sequence CHOOSE
        recursion, integer extremum CHOOSE, multi-bound map/function, tuple
        binders, filtered-base SUBSET witness/complement existentials, guarded
        disjunction actions, and conjunctive fairness."""
        n_ty, int_ty = INT(3), INT(3)
        s_ty, sq_ty = ("set", int_ty, 2), ("seq", int_ty, 2)
        vs = [("n", n_ty), ("st", s_ty), ("sq", sq_ty)]
        vmap = dict(vs)
        init = {
            "n": ("eq", text_node("0", n_ty)),
            "st": ("eq", text_node("{1, 2}", s_ty)),
            "sq": ("eq", text_node("Build({1, 2})", sq_ty)),
        }
        subset_domain = text_node("SUBSET (-3..3)", ("set", ("set", INT(3), 3), 16))
        a4 = Action("A4",
                    updates={"st": ("eq", self._vars_formula(
                                 "(IF st = {} THEN {1} ELSE {})", s_ty, vmap)),
                             "n": ("eq", Node(P("(IF b' = b THEN 1 ELSE 2)"), [], n_ty))},
                    order=["st", "n"])
        a4.fn_app = ("inline", "b", subset_domain, [leaf("st", s_ty)])
        a5 = Action("A5",
                    updates={"n": ("eq", Node(P(
                        "(IF UNCHANGED <<b>> THEN (IF b = {} THEN 1 ELSE 2) ELSE 0)"),
                        [], n_ty))},
                    order=["n"])
        a5.fn_app = ("inline", "b", subset_domain, [leaf("st", s_ty)])
        actions = [
            Action("A1", guards=[self._vars_formula("n < 3", BOOL, vmap)],
                   updates={"n": ("eq", Node(P("Apply(Op, ", 0, ")"),
                                            [leaf("n", n_ty)], n_ty))},
                   order=["n"]),
            Action("A2", guards=[self._vars_formula("st # {}", BOOL, vmap)],
                   updates={"st": ("eq", self._vars_formula("st \\ {Extremum(st)}", s_ty, vmap)),
                            "sq": ("eq", self._vars_formula("Build(st)", sq_ty, vmap))},
                   order=["st", "sq"]),
            Action("A3",
                   guards=[self._vars_formula("((n = 0 \\/ n # 0) /\\ (n <= 3))", BOOL, vmap)],
                   updates={"n": ("eq", leaf("n", n_ty))},
                   order=["n"]),
            a4, a5,
        ]
        invs = [
            ("Inv1", self._vars_formula("SubsetWitness(st) /\\ SubsetComplement(st)", BOOL, vmap)),
            ("Inv2", self._vars_formula(
                "DOMAIN MultiFn(st, {1, 2}) = (st \\X {1, 2})", BOOL, vmap)),
            ("Inv3", self._vars_formula(
                "Cardinality(MultiMap(st, {1, 2})) <= 8 /\\ "
                "Cardinality(MultiUnion(st, {1, 2})) <= 8 /\\ "
                "Cardinality(SUBSET {1, 2, 3}) = 8 /\\ TupleBind(3)", BOOL, vmap)),
        ]
        defs = [
            "Apply(F(_), x) == F(x)",
            "G(x) == x + 1",
            "RECURSIVE Build(_)\nBuild(T) == IF T = {} THEN <<>> ELSE "
            "LET x == CHOOSE y \\in T : TRUE IN <<G(x)>> \\o Build(T \\ {x})",
            "Extremum(S) == CHOOSE x \\in S : \\A y \\in S : x >= y",
            "SubsetWitness(S) == \\E x \\in SUBSET {e \\in S : e # 0} : "
            "TRUE /\\ x = {}",
            "SubsetComplement(T) == \\E x \\in SUBSET {e \\in {1, 2, 3} : e # 0} : "
            "(T \\subseteq {1, 2, 3}) /\\ T = {1, 2, 3} \\ x",
            "MultiMap(S, T) == {x + y : x \\in S, y \\in T}",
            "MultiUnion(S, T) == UNION {{x + y} : x \\in S, y \\in T}",
            "MultiFn(S, T) == [x \\in S, y \\in T |-> x + y]",
            "TupleBind(P) == \\E <<x, y>> \\in ((1..2) \\X (1..2)) : x + y = P",
        ]
        overrides = [("Op", "op", "x", "x + 1")]
        raw = ["WF_vars((A1 \\/ A2) /\\ (st = st))"]
        live = ("<>", self._vars_formula("n <= 3", BOOL, vmap), self._vars_formula("TRUE", BOOL, vmap))
        return Spec(name, vs, init, actions, invariants=invs, typeok=True,
                    live=live, raw_fairness=raw, defs=defs, overrides=overrides,
                    deadlock=False, ok_guards=True, pool=sorted(self.g.pool),
                    variant=name, features={
                        "higher_order_override": "Apply(Op, n)",
                        "seq_choose_recursion": "Build(st)",
                        "extremum_choose": "Extremum(st)",
                        "multi_bound": "MultiMap/MultiUnion/MultiFn/TupleBind",
                        "subset_existentials": "witness+complement",
                        "guarded_disjunction": "leading_conjunct",
                        "conjunctive_fairness": "wf_disjunction",
                        "wrap_formal_primed": "b' = b",
                        "wrap_formal_unchanged": "UNCHANGED <<b>>",
                    })

    def _state_pred_on(self, v, t):
        n = self.g.scoped([(v, t)], lambda: self.g.expr(BOOL, 1))
        if v in n.free:
            return n
        vv = leaf(v, t)
        return Node(P("(", 0, " = ", 0, ") /\\ (", 1, ")"), [vv, n], BOOL)

    def _add_guarded_disjunction(self, s):
        if not s.actions:
            return
        a = s.actions[0]
        v, t = s.vars[0]
        b1 = self._state_pred_on(v, t)
        b2 = self._state_pred_on(v, t)
        vv = leaf(v, t)
        tail = Node(P("((", 0, " = ", 0, ") \\/ ~(", 0, " = ", 0, "))"),
                    [vv], BOOL)
        g = Node(P("(((", 0, ") \\/ (", 1, ")) /\\ ", 2, ")"), [b1, b2, tail], BOOL)
        a.guards.insert(0, g)
        s.features["guarded_disjunction"] = "leading_conjunct"

    def _add_conjunctive_fairness(self, s):
        v, t = s.vars[-1]
        guard = self._state_pred_on(v, t)
        stutters = []
        for i in range(2):
            g = self._state_pred_on(v, t)
            stutters.append(Action(f"FairAux{i + 1}", guards=[g],
                                   updates={}, order=[]))
        # Prepend two state-guarded stutter actions so the fairness formula
        # always has the plain A1/A2 shape, then renumber all actions in order
        # (fairness indices shift with the old actions).
        s.actions = stutters + s.actions
        s.fairness = [(k, None if j is None else j + 2) for k, j in s.fairness]
        for i, a in enumerate(s.actions):
            a.name = f"A{i + 1}"
        s.raw_fairness.append(
            f"WF_vars((A1 \\/ A2) /\\ ({guard.render()}))")
        if s.live is None:
            s.live = self.liveness()
        s.features["conjunctive_fairness"] = "wf_disjunction"

    def probe_spec(self, name, probe, inputs, features, invariant=None):
        """A two-state spec that evaluates `probe` in Next.

        `inputs` maps a variable to the value it keeps: storing an operand
        separately lets the probe observe it in a state, and an empty map
        keeps the operand inline in Next (the shape of the reported `#473`
        case). `pc` bounds the graph without a shape predicate that could
        itself compare incomparable values.
        """
        return adversarial.probe_spec(self.g, name, probe, inputs, features, invariant=invariant)

    def infinite_spec(self, name, slot=None):
        if slot is None:
            slot = (self.index - ADVERSARIAL_OFFSET) // (ADVERSARIAL_EVERY * len(adversarial.SPEC_PROBE_FAMILIES))
        probe, inputs = infinite_enum(self.g, slot)
        # Every non-erroring infinite probe answers TRUE; a FALSE verdict (for
        # example a union that normalizes) must surface as a violated invariant
        # rather than pass unnoticed.
        invariant = Node(P("(", 0, " = 0) \\/ ", 1, " = TRUE"), [leaf("pc", INT(1)), leaf("r", MIXED)], BOOL)
        return self.probe_spec(name, probe, inputs, {"infinite_fn_isfiniteset": probe.tag.split(":")[1]},
                               invariant=invariant)

    def poisoned_fold_spec(self, name, slot=None):
        """Nested failing folds (#467) under the action contexts that bypassed
        call-by-need: a primed expression, an `ENABLED` shift, an `A \\cdot B`
        right-hand side, and a guard reading a primed variable and `UNCHANGED`.

        Every level folds over the previous one; the innermost step divides by
        zero, so both engines must report the same failure after one evaluation
        instead of re-evaluating the whole chain per fold step.
        """
        if slot is None:
            slot = (self.index - ADVERSARIAL_OFFSET) // (ADVERSARIAL_EVERY * len(adversarial.SPEC_PROBE_FAMILIES))
        depth = POISON_DEPTHS[slot % len(POISON_DEPTHS)]
        surface = POISON_SURFACES[slot % len(POISON_SURFACES)]
        # One fold operator per spec: a higher-order operator applied to a
        # state-level and to an action-level argument would mix levels.
        # The variable names avoid `x` and `y0`/`y1`: the shape predicates take
        # those as formal parameters, and a variable with the same name is a
        # duplicate symbol.
        defs = [POISON_DEFS]
        if surface == "action_prime":
            defs.append("Q0(a, b) == IF v1' = 1 /\\ UNCHANGED v2 THEN <<>>[1] ELSE a")
            for k in range(1, depth + 1):
                call = f"ApaFoldSet(Q{k - 1}, 0, 1..2)" if k % 2 == 0 else f"ApaFoldSeqLeft(Q{k - 1}, 0, <<1, 2>>)"
                defs.append(f"Q{k}(a, b) == IF v1' = 1 /\\ UNCHANGED v2 /\\ {call} = 0 THEN a ELSE a")
            defs.append(f"ActionPrimeFail == ApaFoldSet(Q{depth}, 0, 1..2)")
        else:
            defs.append("P0(a, b) == IF v1 >= 0 THEN 1 \\div 0 ELSE a")
            for k in range(1, depth + 1):
                call = f"ApaFoldSet(P{k - 1}, 0, 1..2)" if k % 2 == 0 else f"ApaFoldSeqLeft(P{k - 1}, 0, <<1, 2>>)"
                defs.append(f"P{k}(a, b) == IF {call} = 0 THEN a ELSE a")
            defs.append(f"NestedFail == ApaFoldSet(P{depth}, 0, 1..2)")
        init_extra = []
        if surface == "action_prime":
            # The predicate the failing branch tests must hold in the successor.
            updates = {"v1": ("eq", text_node("1", INT(1))), "v2": ("eq", text_node("0", INT(1)))}
            guard = "ActionPrimeFail = 0"
        elif surface == "init_enabled":
            # The reported `Init` `ENABLED` shape: the probe belongs to Init.
            updates = {"v1": ("eq", text_node("0", INT(1))), "v2": ("eq", text_node("0", INT(1)))}
            guard = None
            init_extra = [text_node("ENABLED (v1' = 1 /\\ NestedFail = 0)", BOOL)]
        elif surface == "primed":
            updates = {"v1": ("eq", text_node("0", INT(1))), "v2": ("eq", text_node("0", INT(1)))}
            guard = "(NestedFail)' = 0"
        else:
            updates = {"v1": ("eq", text_node("0", INT(1))), "v2": ("eq", text_node("0", INT(1)))}
            guard = "((v1' = 0 /\\ v2' = 0) \\cdot (NestedFail = 0 /\\ v1' = 0 /\\ v2' = 0))"
        # The updates come first: the primed reads in the guards need the
        # successor variables to be determined.
        a = Action("A1", guards=[text_node(guard, BOOL)] if guard else [], updates=updates,
                   order=["v1", "v2"], updates_first=True)
        init = {"v1": ("eq", text_node("0", INT(1))), "v2": ("eq", text_node("0", INT(1)))}
        return Spec(name, [("v1", INT(1)), ("v2", INT(1))], init, [a], deadlock=False, ok_guards=False,
                    variant=name, defs=defs, init_extra=init_extra,
                    features={"nested_poisoned_fold": f"{surface}:depth={depth}"})

    def wide_shape_spec(self, name):
        """A wide-value linear chain (#474): a bounded number of distinct
        states whose sequence, function and record fields grow to `width`
        elements in bounded chunks, then shrink through `SubSeq`, exercising
        the layout word caps and the sequence reference operations."""
        r, g = self.rng, self.g
        steps = r.randint(10, 40)
        grow_steps = max(2, steps - 4)
        # Bound the appended chunk at 30 elements, so the requested width has to
        # fit the growth phase; the sequence then really reaches it.
        width = r.randint(100, min(300, grow_steps * 30))
        chunk = -(-width // grow_steps)
        peak = 1 + grow_steps * chunk
        seq_ty = ("seq", ("seq", INT(steps), 2), peak)
        fcn_ty = ("fcn", INT(width), INT(width), width)
        rec_ty = ("rec", (("cnt", INT(steps)), ("log", ("seq", ("tup", (INT(steps),)), peak))))
        grow = f"step < {grow_steps}"
        block = f"[j \\in 1..{chunk} |-> <<step, j>>]"
        log_block = f"[j \\in 1..{chunk} |-> <<step>>]"
        init = {
            "step": ("eq", text_node("0", INT(steps))),
            "seq": ("eq", text_node("<< <<0>> >>", seq_ty)),
            "fcn": ("eq", text_node(f"[i \\in 1..{width} |-> i % 3]", fcn_ty)),
            "rec": ("eq", text_node("[cnt |-> 0, log |-> << <<0>> >>]", rec_ty)),
        }
        updates = {
            "step": ("eq", text_node("step + 1", INT(steps))),
            "seq": ("eq", text_node(
                f"IF {grow} THEN seq \\o {block} ELSE SubSeq(seq, 2, Len(seq))", seq_ty)),
            "fcn": ("eq", text_node(f"[fcn EXCEPT ![((step % {width}) + 1)] = step % 5]", fcn_ty)),
            "rec": ("eq", text_node(
                f"[cnt |-> rec.cnt + 1, log |-> IF {grow} THEN rec.log \\o {log_block} ELSE SubSeq(rec.log, 2, Len(rec.log))]",
                rec_ty)),
        }
        a = Action("A1", guards=[text_node(f"step < {steps}", BOOL)], updates=updates,
                   order=["step", "seq", "fcn", "rec"])
        # `step # grow_steps \/ Len(seq) >= width` fails unless the chain really
        # reached the requested width before the shrink phase.
        inv = text_node(f"Len(seq) = Len(rec.log) /\\ Len(seq) <= {peak} "
                        f"/\\ (step # {grow_steps} \\/ Len(seq) >= {width})", BOOL)
        return Spec(name, [("step", INT(steps)), ("seq", seq_ty), ("fcn", fcn_ty), ("rec", rec_ty)], init, [a],
                    invariants=[("Inv1", inv)], deadlock=False, ok_guards=False, pool=sorted(g.pool), variant=name,
                    features={"wide_collection_chain": f"steps={steps} width={width} peak={peak} chunk={chunk}"})

    def _varying_pred(self, v, t):
        """A state predicate on variable `v` that changes with its value."""
        x = leaf(v, t)
        k = t[0]
        if k == "bool":
            return x
        if k == "int":
            return Node(P("(", 0, " = 0)"), [x], BOOL)
        if k == "str":
            return Node(P("(", 0, ' = "a")'), [x], BOOL)
        if k == "mv":
            return Node(P("(", 0, " = m1)"), [x], BOOL)
        if k == "set":
            return Node(P("(Cardinality(", 0, ") = 0)"), [x], BOOL)
        if k == "seq":
            return Node(P("(Len(", 0, ") = 0)"), [x], BOOL)
        if k == "bag":
            return Node(P("(BagCardinality(", 0, ") = 0)"), [x], BOOL)
        if k == "fcn":
            return Node(P("(DOMAIN ", 0, " = {})"), [x], BOOL)
        return self._state_pred_on(v, t)

    def _distinct_literal(self, old, ty):
        for _ in range(8):
            lit = self.g.literal(ty)
            if lit.render() != old.render():
                return lit
        return None

    def wrap_action(self, a, s=None):
        """Apply the action's updates through an action-level function (#471).

        The wrapper's formal parameters are referenced observably: the
        condition selects between two distinct legal update values (never the
        same expression on both IF branches), with unshifted, primed `'`, and
        actual `UNCHANGED <<...>>` formal uses. Valid call sites pass varying
        state-dependent conditional arguments; every `FN_APP_EVERY`-th spec
        still calls outside the domain (or wrong tuple arity) so both tiers
        must agree on that failure.
        """
        g = self.g
        self.fn_apps += 1
        x, y = g.fresh("f"), g.fresh("f")
        kind = (self.index + self.fn_apps) % 4
        vars_ = list(s.vars) if s is not None else list(self.state_env)
        order = list(a.order)
        mode = (self.index + self.fn_apps) % 3
        first = vars_[0][0] if len(vars_) > 1 else None
        targets = [v for v in reversed(order) if v in a.updates]
        chosen = None
        for tgt in targets:
            pool = [(v, t) for i, (v, t) in enumerate(vars_)
                    if (first is None or i > 0) and v != tgt]
            if not pool:
                if len(vars_) == 1 and vars_[0][0] == tgt:
                    pool = [(tgt, dict(vars_)[tgt])]
                else:
                    continue
            if mode == 2:
                rest_pool = [p for p in pool if p[0] not in order]
                arg_var, arg_ty = (rest_pool or pool)[0]
            elif mode == 1:
                upd_pool = [p for p in pool if p[0] in order]
                arg_var, arg_ty = (upd_pool or pool)[0]
            else:
                arg_var, arg_ty = pool[0]
            uk, old = a.updates[tgt]
            other = self._distinct_literal(old, old.ty)
            if other is not None:
                chosen = (tgt, uk, old, other, arg_var, arg_ty)
                break
        if chosen is None:
            return
        tgt, uk, old, other, arg_var, arg_ty = chosen
        vleaf = leaf(arg_var, arg_ty)
        varying = self._varying_pred(arg_var, arg_ty)
        # Keep ENABLED in the valid argument condition while pairing it with a
        # genuinely state-varying predicate (not an always-enabled stutter).
        arg_pred = Node(P("ENABLED (", 0, "' = ", 0, ") /\\ (", 1, ")"),
                        [vleaf, varying], BOOL)

        def choose(a_, b_, ty):
            return Node(P("(IF ", 0, " THEN ", 1, " ELSE ", 2, ")"),
                        [arg_pred, a_, b_], ty)

        if kind == 0:
            ty = INT(2)
            binders, domain = x, text_node("1..2", ("set", ty, 2))
            good, bad = [choose(text_node("1", ty), text_node("2", ty), ty)], [text_node("3", ty)]
        elif kind == 1:
            binders, domain = x, text_node("{m1, m2}", ("set", MV, 2))
            good = [choose(text_node("m1", MV), text_node("m2", MV), MV)]
            bad = [text_node("m3", MV)]
        elif kind == 2:
            ty = INT(2)
            binders, domain = f"{x}, {y}", text_node("1..2", ("set", ty, 2))
            good = [choose(text_node("1", ty), text_node("2", ty), ty),
                    choose(text_node("1", ty), text_node("2", ty), ty)]
            bad = [text_node("1", ty), text_node("3", ty)]
        else:
            pair, longer = ("tup", (INT(2), INT(2))), ("tup", (INT(2), INT(2), INT(2)))
            binders, domain = f"<<{x}, {y}>>", text_node("{<<1, 2>>, <<2, 1>>}", ("set", pair, 2))
            good = [choose(text_node("<<1, 2>>", pair), text_node("<<2, 1>>", pair), pair)]
            bad = [text_node("<<1, 2, 3>>", longer)]
        args = bad if (self.index // FN_APP_PERIOD + self.fn_apps) % FN_APP_EVERY == 0 else good
        cond_mode = mode
        if cond_mode == 2 and arg_var in order:
            cond_mode = 0
        if arg_var == tgt:
            cond_mode = 0
        names = [x] if kind in (0, 1) else [x, y]
        def comparisons(prime=""):
            if kind == 1:
                return f"{names[0]}{prime} = m1"
            if len(names) == 1:
                return f"{names[0]}{prime} = 1"
            return (f"({names[0]}{prime} = 1) /\\ "
                    f"({names[1]}{prime} = 2)")
        cmp_text = comparisons()
        if cond_mode == 1:
            cond_text = comparisons("'")
        elif cond_mode == 2:
            cond_text = f"UNCHANGED <<{', '.join(names)}>> /\\ ({cmp_text})"
        else:
            cond_text = cmp_text
        cond = Node(P(cond_text), [], BOOL)
        new_rhs = Node(P("(IF ", 0, " THEN ", 1, " ELSE ", 2, ")"),
                       [cond, old, other], old.ty)
        a.updates[tgt] = (uk, new_rhs)
        if cond_mode == 1 and arg_var in order and tgt in order and arg_var != tgt:
            order.remove(arg_var)
            order.insert(order.index(tgt), arg_var)
            a.order = order
        # A module-level action function cannot see the calling action's
        # parameter or inner `\\E` variable, so those bodies stay inline.
        captured = a.param is not None or a.inner is not None
        if captured or self.rng.random() < .5:
            a.fn_app = ("inline", binders, domain, args)
        else:
            a.fn_app = ("named", f"ActFn{g.fresh('')}", binders, domain, args)

    def counted_fn_app_guard(self, a):
        """A disjunctive guard behind an inline function application: the
        `-tlc` branch-counting path (`Lower::count_fn_app`) (#471)."""
        g = self.g
        x = g.fresh("f")
        cond = g.scoped(self.env0(), lambda: g.expr(BOOL, 1))
        a.guards.append(Node(P(f"([{x} \\in {{1}} |-> ({x} = 1 \\/ ", 0, f" \\/ {x} = 2)])[1]"), [cond], BOOL, tag="action_fn_app"))
        a.fn_app_guard = True

    # -- pieces ------------------------------------------------------------
    def reads_state(self, f, tries=4):
        """f() until it reads a variable (a few tries): constant-level
        predicates are rare in real specs."""
        names = {v for v, _ in self.state_env} | {v + "'" for v, _ in self.state_env}
        n = f()
        for _ in range(tries):
            if n.free & names:
                return n
            n = f()
        if n.free & names or n.ty != BOOL or self.rng.random() < .1:
            return n
        v, t = self.rng.choice(self.state_env)
        return Node(P("(", 0, " /\\ ", 1, " = ", 1, ")"), [n, leaf(v, t)], BOOL)

    def env0(self):
        """What expressions over the state may read: constants, cfg
        overridden definitions, the variables (and the instance's view of
        one)."""
        return self.const_env + self.state_env

    def over_state(self, t, d, extra=()):
        return self.reads_state(lambda: self.g.scoped(self.env0() + list(extra), lambda: self.g.expr(t, d)))

    def over_steps(self, t, d):
        primed = [(v + "'", ty) for v, ty in self.state_env]
        return self.reads_state(lambda: self.g.scoped(self.env0() + primed, lambda: self.g.expr(t, d)))

    def init_clause(self, v, t):
        r, g = self.rng, self.g
        if t[0] == "fcn" and r.random() < .5:
            return ("eq", g.scoped(self.const_env, lambda: self.fcn_over_domain(t, None, 2)))
        if r.random() < .3:
            return ("in", g.scoped(self.const_env, lambda: self.choice_set(t)))
        return ("eq", g.scoped(self.const_env, lambda: g.expr(t, 2)))

    def choice_set(self, t):
        """A set of values of shape `t` for `x \\in S`: mostly nonempty by
        construction (S \\cup {e})."""
        g = self.g
        if self.rng.random() < .25:
            return g.expr(("set", t, 3), 2)
        # ((S \\ {e}) \\cup {e}: disjoint, so that TLC's enumeration has no duplicates, see
        # tests/fuzz/specs/FzCupDupGenerated.)
        S, e = g.expr(("set", t, 2), 2), g.expr(t, 1)
        return Node(P("((", 0, " \\ {", 1, "}) \\cup {", 1, "})"), [S, e], ("set", t, 3))

    def domain(self, dt, n, var=None):
        """A domain for a function: enumerated, an interval, the model
        values, or (with `var` a function variable) its run-time DOMAIN."""
        r, g = self.rng, self.g
        c = r.randrange(4)
        if var is not None and c == 0:
            return Node(P("DOMAIN ", 0), [leaf(*var)], ("set", dt, n))
        if dt[0] == "int" and c == 1:
            lo = r.choice([-1, 0])
            hi = min(dt[1], lo + n - 1)
            return text_node(f"{lo}..{hi}" if lo >= 0 else f"({lo})..{hi}", ("set", INT(max(abs(lo), hi)), hi - lo + 1))
        if dt[0] == "mv" and c == 1 and n >= 3:
            return text_node("{" + ", ".join(MVS) + "}", ("set", MV, 3))
        return g.expr(("set", dt, n), 1)

    def fcn_over_domain(self, t, var, d):
        g = self.g
        dom = self.domain(t[1], t[3], var)
        x = g.fresh()
        et = dom.ty[1] if dom.ty[0] == "set" else t[1]
        body = g.with_var(x, et, lambda: g.expr(t[2], d))
        return Node(P(f"[{x} \\in ", 0, " |-> ", 1, "]"), [dom, body], t, binds=(x,))

    def param(self, s, prefix):
        r, g = self.rng, self.g
        name = f"{prefix}{g.fresh('')}"
        sets = [v for v, t in s.vars if t[0] == "set" and SCALAR(t[1])]
        fcns = [v for v, t in s.vars if t[0] == "fcn"]
        c = r.randrange(6)
        if c == 0 and sets:
            v = r.choice(sets)
            t = s.var_type(v)
            return name, t[1], leaf(v, t)
        if c == 1 and fcns:
            v = r.choice(fcns)
            t = s.var_type(v)
            return name, t[1], Node(P("DOMAIN ", 0), [leaf(v, t)], ("set", t[1], t[3]))
        if c in (2, 3) or g.symmetric:
            return name, MV, text_node("{" + ", ".join(MVS) + "}", ("set", MV, 3))
        if c == 4:
            return name, INT(1), text_node(r.choice(["0..1", "(-1)..1", "{0, 1}"]), ("set", INT(1), 3))
        return name, STR, text_node('{"a", "b"}', ("set", STR, 2))

    def action(self, s, name):
        r, g = self.rng, self.g
        a = Action(name)
        env = self.env0()
        if r.random() < .45:
            a.param = self.param(s, "p")
            env.append(a.param[:2])
        for _ in range(r.choice([0, 0, 1, 1, 2])):
            a.guards.append(self.reads_state(lambda: g.scoped(env, lambda: g.expr(BOOL, 2))) if r.random() < .5
                            else self.bound_pred(s))
        names = [v for v, _ in s.vars]
        k = r.choice([1, 1, 1, 2, 2, len(names)]) if r.random() > .05 else 0
        a.order = r.sample(names, min(k, len(names)))
        if a.order and r.random() < .2:
            a.inner = self.param(s, "q")
            env.append(a.inner[:2])
        a.updates = self.updates(s, a.order, env)
        if a.order and r.random() < .22:
            self.wrap_action(a, s)
        elif r.random() < .12:
            self.counted_fn_app_guard(a)
        if a.order and r.random() < .15:
            cond = g.scoped(env, lambda: g.expr(BOOL, 2))
            a.ite = (cond, self.updates(s, a.order, env))
        a.unchanged_style = "UNCHANGED" if r.random() < .7 else "eq"
        a.inst_same = s.instance is not None and r.random() < .5
        return a

    def updates(self, s, order, env):
        r, g = self.rng, self.g
        out = {}
        env = list(env)
        for v in order:
            t = s.var_type(v)
            if s.instance and s.instance[0] == v and r.random() < .4:
                # The update through the INSTANCE: I!Put(e) is w' = e with w <- v.
                out[v] = ("iput", g.scoped(env, lambda: g.expr(t, 2)))
            elif r.random() < .25:
                out[v] = ("in", g.scoped(env, lambda: self.choice_set(t)))
            elif r.random() < .6:
                out[v] = ("eq", g.scoped(env, lambda: self.template(v, t)))
            else:
                out[v] = ("eq", g.scoped(env, lambda: g.expr(t, 2)))
            if r.random() < .3:
                # Later conjuncts may read this variable's new value.
                env.append((v + "'", t))
        return out

    def template(self, v, t):
        """An update of `v` in the idioms of real specs (the guard OkV
        keeps it inside its shape)."""
        r, g = self.rng, self.g
        x = leaf(v, t)
        k = t[0]
        e = lambda ty, d=1: g.expr(ty, d)  # noqa: E731
        if k == "int":
            b = t[1]
            c = r.randrange(3)
            if c == 0:
                return Node(P("((", 0, f" + 1) % {b + 1})"), [x], t)
            if c == 1:
                return Node(P("(IF ", 0, f" < {b} THEN ", 0, f" + 1 ELSE -{b})"), [x], t)
            return Node(P("(", 0, " - ", 1, ")"), [x, e(INT(1))], t)
        if k == "bool":
            return Node(P("~", 0), [x], t)
        if k == "set":
            c = r.randrange(4)
            if c == 0:
                return Node(P("(", 0, " \\cup {", 1, "})"), [x, e(t[1])], t)
            if c == 1:
                return Node(P("(", 0, " \\ {", 1, "})"), [x, e(t[1])], t)
            if c == 2:
                y = g.fresh()
                p = g.with_var(y, t[1], lambda: g.expr(BOOL, 1))
                return Node(P(f"{{{y} \\in ", 0, " : ", 1, "}"), [x, p], t, binds=(y,))
            return Node(P("(IF Cardinality(", 0, f") < {t[2]} THEN ", 0, " \\cup {", 1, "} ELSE {})"), [x, e(t[1])], t)
        if k == "seq":
            c = r.randrange(5)
            if c == 0:
                return Node(P("(IF Len(", 0, f") < {t[2]} THEN Append(", 0, ", ", 1, ") ELSE ", 0, ")"), [x, e(t[1])], t)
            if c == 1:
                return Node(P("(IF ", 0, " = <<>> THEN ", 0, " ELSE Tail(", 0, "))"), [x], t)
            if c == 2:
                return Node(P("(IF Len(", 0, f") < {t[2]} THEN <<", 1, ">> \\o ", 0, " ELSE <<>>)"), [x, e(t[1])], t)
            if c == 3:
                return Node(P("[", 0, " EXCEPT ![1] = ", 1, "]"), [x, e(t[1])], t)
            return Node(P("SubSeq(", 0, ", 2, Len(", 0, "))"), [x], t)
        if k == "fcn":
            c = r.randrange(6)
            if c == 0:
                key, val = e(t[1]), g.with_var("@", t[2], lambda: g.expr(t[2], 1))
                return Node(P("[", 0, " EXCEPT ![", 1, "] = ", 2, "]"), [x, key, val], t, binds=("@",))
            if c == 1:
                return Node(P("((", 1, " :> ", 2, ") @@ ", 0, ")"), [x, e(t[1]), e(t[2])], t)
            if c == 2:
                return Node(P("(", 0, " @@ (", 1, " :> ", 2, "))"), [x, e(t[1]), e(t[2])], t)
            if c == 3:
                y = g.fresh()
                key = e(t[1])
                val = g.with_var(y, t[1], lambda: g.expr(t[2], 1))
                return Node(P(f"[{y} \\in DOMAIN ", 0, " \\cup {", 1, f"}} |-> IF {y} \\in DOMAIN ", 0, " THEN ", 0, f"[{y}] ELSE ", 2, "]"),
                            [x, key, val], t, binds=(y,))
            if c == 4:
                return self.fcn_over_domain(t, (v, t), 1)
            y = g.fresh()
            key = e(t[1])
            return Node(P(f"[{y} \\in DOMAIN ", 0, " \\ {", 1, f"}} |-> ", 0, f"[{y}]]"), [x, key], t, binds=(y,))
        if k == "rec":
            f, ft = r.choice(t[1])
            if ft[0] == "set" and r.random() < .5:
                return Node(P("[", 0, f" EXCEPT !.{f} = @ \\cup {{", 1, "}]"), [x, e(ft[1])], t)
            return Node(P("[", 0, f" EXCEPT !.{f} = ", 1, "]"), [x, e(ft)], t)
        if k == "tup":
            i = r.randint(1, len(t[1]))
            return Node(P("[", 0, f" EXCEPT ![{i}] = ", 1, "]"), [x, e(t[1][i - 1])], t)
        if k == "bag":
            op = r.choice(["(+)", "(-)"])
            return Node(P("(", 0, f" {op} SetToBag({{", 1, "}))"), [x, e(t[1])], t)
        return g.expr(t, 2)

    def invariant(self, s):
        if self.rng.random() < .3:
            return self.over_state(BOOL, 2)
        return self.bound_pred(s)

    def bound_pred(self, s):
        """A predicate on one variable that typically holds for a while and
        fails at some depth."""
        r, g = self.rng, self.g
        v, t = r.choice(s.vars)
        x = leaf(v, t)
        k = t[0]
        lit = lambda ty: g.scoped([], lambda: g.literal(ty))  # noqa: E731
        if k == "int":
            return Node(P("(", 0, f" # {r.randint(-t[1], t[1])})"), [x], BOOL)
        if k in ("set", "bag", "fcn") and r.random() < .6:
            dom = "DOMAIN " if k != "set" else ""
            return Node(P(f"(Cardinality({dom}", 0, f") {r.choice(['<', '#'])} {r.randint(2, 3)})"), [x], BOOL)
        if k == "set":
            return Node(P("(", 1, " \\notin ", 0, ")"), [x, lit(t[1])], BOOL)
        if k == "fcn":
            y = g.fresh()
            return Node(P(f"(\\A {y} \\in DOMAIN ", 0, f" : ", 0, f"[{y}] # ", 1, ")"), [x, lit(t[2])], BOOL)
        if k == "seq":
            if r.random() < .5:
                return Node(P("(Len(", 0, f") < {t[2]})"), [x], BOOL)
            return Node(P("(\\A ", f"y \\in 1..Len(", 0, ") : ", 0, "[y] # ", 1, ")"), [x, lit(t[1])], BOOL)
        if k == "rec":
            f, ft = r.choice(t[1])
            if ft[0] == "set":
                return Node(P(f"(Cardinality(", 0, f".{f}) < {r.randint(1, 2)})"), [x], BOOL)
            return Node(P("(", 0, f".{f} # ", 1, ")"), [x, lit(ft)], BOOL)
        if k == "tup":
            i = r.randint(1, len(t[1]))
            return Node(P("(", 0, f"[{i}] # ", 1, ")"), [x, lit(t[1][i - 1])], BOOL)
        return Node(P("(", 0, " # ", 1, ")"), [x, lit(t)], BOOL)

    def view(self, s):
        r = self.rng
        if r.random() < .6 and len(s.vars) > 1:
            keep = sorted(r.sample(range(len(s.vars)), r.randint(1, len(s.vars) - 1)))
            kids = [leaf(*s.vars[i]) for i in keep]
            parts = ["<<"]
            for i in range(len(kids)):
                parts += ([", "] if i else []) + [i]
            return Node(parts + [">>"], kids, ("tup", tuple(k.ty for k in kids)))
        t = self.g.scoped(self.env0(), lambda: self.g.rand_type(1))
        n = self.over_state(t, 2)
        return n if n.free else leaf(*r.choice(s.vars))

    def liveness(self):
        r = self.rng
        p = self.over_state(BOOL, 2)
        q = self.over_state(BOOL, 2)
        return (r.choice(["[]<>", "<>[]", "~>", "<>", "[]=><>"]), p, q)

    def fairness(self, s):
        r = self.rng
        out = []
        if r.random() < .25:
            out.append((r.choice(["WF", "SF"]), None))
        for i in range(len(s.actions)):
            if r.random() < .6:
                out.append((r.choice(["WF", "WF", "SF"]), i))
        return out
