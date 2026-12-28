"""Tests of scripts/fuzz_spec.py's generator, shrinker and comparator, and of
the fuzz suites' wiring (no java needed; engine controls skip when tlx is absent)."""
import contextlib, io, json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from modelcheck.fuzz_spec import campaign, minimization, artifacts
import math, os, random, re, tempfile, tempdirs, time, tracecheck, unittest

import cloud_verify
import verify
from modelcheck.fuzz_expr import runner as fx_runner
from modelcheck.fuzz_expr.exprtypes import BOOL, INT, MV
try:
    from tests.test_fuzz_spec_boundaries import run_engine_controls
except ModuleNotFoundError:
    from test_fuzz_spec_boundaries import run_engine_controls
from modelcheck.fuzz_expr.serializer import classify, expected_expr
from modelcheck.fuzz_spec import runner as state_runner
from tlxlib import CaseResult, finish_cases
from unittest.mock import patch
from modelcheck.fuzz_expr import hetero as fx_hetero
from modelcheck.fuzz_spec import (adversarial as fs_adversarial, artifacts as fs_artifacts,
                                  campaign as fs_campaign, model as fs_model,
                                  generation as fs_generation, judgment as fs_judgment,
                                  minimization as fs_minimization, render as fs_render,
                                  runner as fs_runner, shapes as fs_shapes)

def fs_patch(name, value):
    return patch.object(state_runner, name, value)


DEFS = re.compile(r"(?m)^(\w+)(?:\([^)]*\))? ==")

DEDICATED = ("infinite_fn_isfiniteset", "nested_poisoned_fold", "wide_collection_chain")
ADVERSARIAL = ("temporal_partiality", "keep_lazy_defer", "totality_and_hoist",
               "specialization_cliff", "value_parity")
PROBES = (*DEDICATED, *ADVERSARIAL)


def dedicated(s):
    return any(s.features.get(k) for k in PROBES)


def generated(n=150, seed=17):
    for i in range(n):
        s = fs_generation.SpecGen(seed, i).spec()
        yield s, *fs_render.render(s)


def probe_spec(seed, feature, variant, n=1400):
    for i in range(n):
        s = fs_generation.SpecGen(seed, i).spec()
        if s.features.get(feature) == variant:
            return s
    raise AssertionError((seed, feature, variant))


class ExpectedExpression(unittest.TestCase):
    def test_minimum_integer_has_a_valid_tlc_literal_expression(self):
        self.assertEqual(expected_expr('<<-2147483648, "-2147483648">>'),
                         '<<(-2147483647 - 1), "-2147483648">>')

    def test_records_do_not_introduce_identifier_tokens(self):
        self.assertEqual(expected_expr('<<[ab |-> 2], ("" :> 2)>>'),
                         '<<("ab" :> 2), ("" :> 2)>>')
        self.assertEqual(expected_expr('[outer |-> {[inner |-> <<1>>]}]'),
                         '("outer" :> {("inner" :> <<1>>)})')


class ExpressionContract(unittest.TestCase):
    def test_incomplete_output_is_not_an_evaluation_error(self):
        for output, code in (("tlx: internal error: panic", 101), ("", 0), ("Error: partial", -9)):
            with self.subTest(code=code), TemporaryDirectory() as work:
                runner = fx_runner.Runner(SimpleNamespace(keep=False), work)
                with patch.object(runner, "run", return_value=(output, code)):
                    got = runner.eval_const("interp", ["1 \\div 0"], "")[0]
                self.assertEqual(classify(("err", "division by zero", 10), got), "infrastructure")

    def test_error_message_and_exit_code_are_informational(self):
        self.assertEqual(classify(("err", "integer domain", 10),
                                  ("err", "outside domain", 12)), "message")
        self.assertIsNone(classify(("err", "same error", 10), ("err", "same error", 12)))
        for want, got in ((('err', 'error', 10), ('ok', '1')),
                          (('ok', '1'), ('err', 'error', 10))):
            self.assertEqual(classify(want, got), "error-vs-value")
        self.assertEqual(classify(('ok', '1'), ('ok', '2')), "value")

    def state_result(self, compiled, interpreted, expected=None, codes=(10, 12)):
        runner = fx_runner.Runner(None, "/nonexistent")
        with patch.object(runner, "state_run", side_effect=[(compiled, codes[0], {}), (interpreted, codes[1], {})]):
            return runner.eval_state("compile", [(None, "inv", expected, 1)], "")[0]

    def test_lifted_set_fingerprint_can_fail_after_constant_success(self):
        self.assertIsNone(self.state_result("Error: incomparable fingerprint", "Error: incomparable fingerprint", "TRUE"))
        self.assertIsNotNone(self.state_result("Error: incomparable fingerprint", "Model checking completed. No error has been found.", "TRUE"))
        self.assertIn("paranoid", self.state_result("Error: TLX_PARANOID mismatch", "Error: incomparable fingerprint", "TRUE"))

    def test_lifted_set_error_does_not_hide_crashes_or_timeouts(self):
        for codes in ((101, 12), (-9, 12), (10, 101), (10, -9)):
            with self.subTest(codes=codes):
                self.assertIsNotNone(self.state_result("Error: partial", "Error: partial", "TRUE", codes))
        self.assertIsNotNone(self.state_result("Error: partial\n@@TIMEOUT@@", "Error: partial", "TRUE"))

    def test_state_errors_follow_the_shared_contract(self):
        self.assertIsNone(self.state_result(
            "Error: Attempted to apply function with integer domain to the non-integer argument m3",
            "Error: Attempted to apply function outside its domain"))
        self.assertIsNotNone(self.state_result("Error: integer domain", "Model checking completed. No error has been found."))

    def test_state_paranoid_and_missing_errors_still_fail(self):
        self.assertIn("paranoid", self.state_result("Error: TLX_PARANOID mismatch", "Error: outside domain"))
        self.assertIn("no error", self.state_result("incomplete output", "Error: outside domain"))


class Generator(unittest.TestCase):
    def test_deterministic(self):
        a = fs_render.render(fs_generation.SpecGen(11, 4).spec())
        self.assertEqual(a, fs_render.render(fs_generation.SpecGen(11, 4).spec()))
        self.assertNotEqual(a, fs_render.render(fs_generation.SpecGen(11, 5).spec()))
        self.assertNotEqual(a, fs_render.render(fs_generation.SpecGen(12, 4).spec()))

    def test_well_formed(self):
        kinds = set()
        for s, tla, cfg in generated():
            defs = set(DEFS.findall(tla))
            names = [v for v, _ in s.vars]
            if not s.features.get("wide_collection_chain"):
                self.assertLessEqual(math.prod(fs_shapes.size(t) for _, t in s.vars), fs_model.UNIVERSE_CAP)
            kinds |= {t[0] for _, t in s.vars}
            for line in cfg.splitlines():
                key, *rest = line.split()
                if key in ("INVARIANT", "PROPERTY", "CONSTRAINT", "ACTION_CONSTRAINT", "VIEW", "SYMMETRY", "SPECIFICATION"):
                    for name in rest:
                        self.assertIn(name, defs, f"{s.name}: {line}")
            init = tla[tla.index("Init =="):tla.index("\n", tla.index("Init ==") + len("Init ==\n") + 1)]
            self.assertTrue(all(f"/\\ {v} " in tla.split("Init ==")[1].split("\nA1")[0] for v in names), s.name)
            for a in s.actions:
                text = fs_render.render_action(s, a)
                if a.fn_app and a.fn_app[0] == "named":
                    text += fs_render.fn_def(s, a)
                for v in names:
                    through_instance = s.instance and s.instance[0] == v and ("I!Same" in text or "I!Put(" in text)
                    self.assertTrue(f"{v}'" in text or re.search(rf"UNCHANGED <<[^>]*\b{v}\b", text) or through_instance,
                                    f"{s.name} {a.name} {v}")
            bound = set(re.findall(r"\\[AE] (\w+)(?:, (\w+))? \\in", tla)) | set(re.findall(r"LET (\w+)", tla))
            flat = {n for pair in bound for n in (pair if isinstance(pair, tuple) else (pair,)) if n}
            self.assertFalse(flat & (set(names) | {"Init", "Next", "Spec", "vars", "TypeOK", "Pool", "Fields", "View", "Sym"}),
                             s.name)
            if not s.features.get("infinite_fn_isfiniteset"):
                self.assertNotIn("ToString", tla)
            self.assertEqual("Fair ==" in tla, bool((s.live and s.fairness) or s.raw_fairness))
            if s.symmetry:
                self.assertTrue(s.features["symmetric"])
            self.assertIn(init.split()[0], ("Init",))
        self.assertTrue({"int", "set", "seq", "fcn", "rec", "bag", "mv", "str", "bool", "tup"} <= kinds, kinds)

    def test_features_occur(self):
        text = " ".join(fs_render.features(s) for s, _, _ in generated(300, seed=3))
        for f in ("param", "runtime-param", "inner-exists", "ite", "inv", "aprop", "constraint", "aconstraint", "view",
                  "symmetry", "live+fair", "nodeadlock", "consts", "override", "instance", "action_fn_app",
                  *DEDICATED, *ADVERSARIAL):
            self.assertIn(f, text)

    def test_ok_pred(self):
        self.assertEqual(fs_shapes.ok_pred(INT(2), "x"), "x \\in -2..2")
        self.assertEqual(fs_shapes.ok_pred(("set", MV, 2), "x"), "(Cardinality(x) <= 2 /\\ \\A y0 \\in x : y0 \\in {m1, m2, m3})")
        self.assertEqual(fs_shapes.ok_pred(("rec", (("a", BOOL), ("b", INT(1)))), "x"), "(x.a \\in BOOLEAN /\\ x.b \\in -1..1)")
        self.assertIn("x[y0] \\in 1..2", fs_shapes.ok_pred(("bag", MV, 2), "x"))

    def test_size(self):
        self.assertEqual(fs_shapes.size(INT(2)), 5)
        self.assertEqual(fs_shapes.size(("set", MV, 3)), 8)
        self.assertEqual(fs_shapes.size(("seq", BOOL, 2)), 7)
        self.assertEqual(fs_shapes.size(("fcn", MV, BOOL, 3)), 27)
        self.assertEqual(fs_shapes.size(("tup", (BOOL, MV))), 6)


class FuzztlaFamilies(unittest.TestCase):
    """The four FuzzTLA dark regions are generated deterministically (#208).

    Heterogeneous cases take every fourth index; every other dedicated probe
    family shares two of twelve residues, keeping 7/12 of the spec stream random
    (CODE-14, HARNESS-11).
    """

    SEED = 23
    INFINITE = {
        "is_finite_set_int_fn", "is_finite_set_nat_fn", "is_finite_set_atoms",
        "is_finite_set_union_rhs", "is_finite_set_union_lhs", "is_finite_set_wide_intervals",
        "is_finite_set_cross_empty", "member_union_lhs", "cardinality_int_fn", "tostring_int_fn",
    }

    def sweep(self, n=1300):
        return [fs_generation.SpecGen(self.SEED, i).spec() for i in range(n)]

    def test_family_slots_are_exact_and_deterministic(self):
        specs = self.sweep(150)
        random_count = 0
        for i, s in enumerate(specs):
            hetero = "heterogeneous" in s.features
            is_probe = dedicated(s)
            self.assertEqual(hetero, i % fs_generation.HETERO_EVERY == 0, i)
            self.assertEqual(is_probe, i % fs_generation.ADVERSARIAL_EVERY == fs_generation.ADVERSARIAL_OFFSET, i)
            self.assertLessEqual(sum(bool(s.features.get(k)) for k in PROBES), 1, (i, s.features))
            if not hetero and not is_probe:
                random_count += 1
            if i % 12 in (2, 3, 6, 11):
                self.assertFalse(hetero or is_probe, i)
            self.assertEqual("action_fn_app" in fs_render.features(s),
                             any(a.fn_app or a.fn_app_guard for a in s.actions), i)
        self.assertGreaterEqual(random_count / len(specs), 0.5)
        again = [fs_generation.SpecGen(self.SEED, i).spec() for i in range(len(specs))]
        self.assertEqual([(fs_render.render(s), fs_render.features(s)) for s in specs],
                         [(fs_render.render(t), fs_render.features(t)) for t in again])

    def test_all_four_families_are_emitted(self):
        specs = self.sweep(600)
        tags = {k for s in specs for k in (*PROBES, "action_fn_app") if s.features.get(k) or k in fs_render.features(s)}
        self.assertEqual(tags, set((*PROBES, "action_fn_app")))
        infinite = [s for s in specs if "infinite_fn_isfiniteset" in s.features]
        self.assertEqual({s.features["infinite_fn_isfiniteset"] for s in infinite}, self.INFINITE)

    def test_family_modules_render_as_balanced_tla(self):
        for s in self.sweep(600):
            if not dedicated(s):
                continue
            tla, cfg = fs_render.render(s)
            self.assertTrue(tla.startswith(f"---- MODULE {s.name} ----"), s.name)
            self.assertTrue(tla.rstrip().endswith("===="), s.name)
            for left, right in (("(", ")"), ("[", "]"), ("{", "}"), ("<<", ">>")):
                self.assertEqual(tla.count(left), tla.count(right), (s.name, left))
            self.assertIn("SPECIFICATION Spec", cfg)

    def test_infinite_probes_keep_the_infinite_domain_literal_inline(self):
        probes = [s for s in self.sweep(600) if s.features.get("infinite_fn_isfiniteset")]
        self.assertGreaterEqual(len(probes), 10)
        for s in probes:
            tla, _ = fs_render.render(s)
            variant = s.features["infinite_fn_isfiniteset"]
            self.assertIn("r' = ", tla, s.name)
            self.assertTrue(any(w in tla for w in ("IsFiniteSet(", "Cardinality(", "ToString(", "m1 \\in ")), (variant, s.name))
            if variant.startswith("is_finite_set_"):
                self.assertIn("IsFiniteSet(", tla, s.name)
            self.assertNotIn("vS", tla, s.name)

    def test_poisoned_folds_nest_under_every_action_context(self):
        folds = [s for s in self.sweep(600) if s.features.get("nested_poisoned_fold")]
        self.assertGreaterEqual(len(folds), 10)
        surfaces = set()
        for s in folds:
            tla, _ = fs_render.render(s)
            surface, depth = s.features["nested_poisoned_fold"].split(":depth=")
            surfaces.add(surface)
            self.assertGreaterEqual(int(depth), 6)
            levels = "Q" if surface == "action_prime" else "P"
            self.assertEqual(len(re.findall(rf"(?m)^{levels}\d+\(", tla)), int(depth) + 1, (s.name, depth))
            self.assertIn("ActionPrimeFail ==" if levels == "Q" else "NestedFail ==", tla, s.name)
            self.assertIn("<<>>[1]" if levels == "Q" else "\\div 0", tla, s.name)
            action = tla[tla.index("A1 =="):tla.index("Next ==")]
            if surface == "primed":
                self.assertLess(action.index("v1' = 0"), action.index("(NestedFail)'"), s.name)
            elif surface == "init_enabled":
                init = tla[tla.index("Init =="):tla.index("A1 ==")]
                self.assertIn("ENABLED (v1' = 1", init, s.name)
                self.assertNotIn("ENABLED", action, s.name)
            elif surface == "compose":
                self.assertLess(action.index("v1' = 0"), action.index("\\cdot"), s.name)
            else:
                self.assertIn("v1' = 1", action, s.name)
                self.assertLess(action.index("v1' = 1"), action.index("ActionPrimeFail = 0"), s.name)
        self.assertEqual(surfaces, {"primed", "init_enabled", "compose", "action_prime"})

    def test_wide_chains_grow_and_shrink_wide_values(self):
        wide = [s for s in self.sweep(600) if s.features.get("wide_collection_chain")]
        self.assertGreaterEqual(len(wide), 10)
        for s in wide:
            tla, cfg = fs_render.render(s)
            parts = dict(part.split("=") for part in s.features["wide_collection_chain"].split())
            steps, width, peak, chunk = (int(parts[k]) for k in ("steps", "width", "peak", "chunk"))
            self.assertTrue(10 <= steps <= 40, s.name)
            self.assertTrue(100 <= width <= 300, s.name)
            self.assertGreaterEqual(peak, width, s.name)
            self.assertGreaterEqual(peak, 1 + (steps - 4) * chunk, s.name)
            self.assertIn(f"1..{chunk} |-> <<step, j>>", tla, s.name)
            self.assertIn("SubSeq(", tla, s.name)
            self.assertIn(f"1..{width}", tla, s.name)
            self.assertIn(f"Len(seq) >= {width}", tla, s.name)
            self.assertIn("INVARIANT Inv1", cfg, s.name)
            self.assertLessEqual(steps + 1, 50)

    def test_inline_action_functions_cover_safe_and_unsafe_shapes(self):
        wraps = [a.fn_app for s in self.sweep(1600) for a in s.actions if a.fn_app]
        self.assertTrue(wraps)
        self.assertEqual({w[0] for w in wraps}, {"inline", "named"})
        self.assertEqual({len(w[-1]) for w in wraps}, {1, 2})
        self.assertTrue(any(w[1].startswith("<<") for w in wraps if w[0] == "inline"))
        self.assertTrue(any(w[2].startswith("<<") for w in wraps if w[0] == "named"))
        # Whole argument lists, not individual arguments, distinguish valid and
        # invalid calls; every spec's first wrapped action must reach both phases
        # across the ordinary generator slots.
        invalid = {("3",), ("m3",), ("1", "3"), ("<<1, 2, 3>>",)}
        first_calls = []
        for s in self.sweep(1600):
            if s.features.get("higher_order_override"):
                continue
            for a in s.actions:
                if a.fn_app:
                    first_calls.append(tuple(arg.render() for arg in a.fn_app[-1]))
                    break
        valid_calls = set(first_calls) - invalid
        self.assertTrue(valid_calls, sorted(set(first_calls)))
        self.assertTrue(set(first_calls) & invalid, sorted(set(first_calls)))
        # Valid call-site arguments are state-dependent expressions rather than
        # closed literals; the out-of-domain phase stays a closed literal.
        self.assertTrue(all("IF " in arg for call in valid_calls for arg in call), sorted(valid_calls)[:5])
        named = [s for s in self.sweep(1600) if any(a.fn_app and a.fn_app[0] == "named" for a in s.actions)]
        self.assertTrue(named)
        for s in named:
            tla, _ = fs_render.render(s)
            defs = re.findall(r"(?m)^(ActFn\d+)\[([^]]*)\] == (.+)$", tla)
            self.assertTrue(defs, s.name)
            for name, binders, body in defs:
                self.assertIn("\\in", binders, s.name)
                self.assertNotIn(f"{name}[", body, s.name)
                self.assertIn(f"{name}[", tla[tla.index("A1"):], s.name)
        counted = [g for s in self.sweep(1600) for a in s.actions for g in a.guards if g.tag == "action_fn_app"]
        self.assertTrue(counted)
        self.assertTrue(all("= 1 \\/ " in g.render() and "])" in g.render() for g in counted))


class AdversarialFamilies(unittest.TestCase):
    """All non-heterogeneous deterministic probe families share two residues.

    A bounded 1300-case seeded sweep (217 probe slots, about 27 per family)
    reaches every sub-variant; rendering, feature tags, slot reproducibility
    and minimization candidates stay pinned (HARNESS-11, CODE-14).
    """

    def sweep(self, seed=17, n=1300):
        return [fs_generation.SpecGen(seed, i).spec() for i in range(n)]

    def family(self, specs, key):
        return [s for s in specs if s.features.get(key)]

    def test_slots_and_every_variant_are_emitted(self):
        specs = self.sweep()
        families = {
            "temporal_partiality": set(fs_adversarial.TEMPORAL_VARIANTS),
            "keep_lazy_defer": set(fx_hetero.KEEP_LAZY_VARIANTS),
            "totality_and_hoist": set(fx_hetero.TOTALITY_VARIANTS),
            "specialization_cliff": set(fs_adversarial.SPECIALIZATION_VARIANTS),
            "value_parity": set(fx_hetero.VALUE_PARITY_VARIANTS),
        }
        for key, variants in families.items():
            found = self.family(specs, key)
            self.assertGreaterEqual(len(found), len(variants), key)
            self.assertEqual({s.features[key] for s in found}, variants, key)
        for i, s in enumerate(specs):
            self.assertLessEqual(
                sum(bool(s.features.get(k)) for k in PROBES), 1, (i, s.features))
        again = [fs_generation.SpecGen(17, i).spec() for i in range(1300)]
        self.assertEqual([(fs_render.render(s), fs_render.features(s)) for s in specs],
                         [(fs_render.render(t), fs_render.features(t)) for t in again])

    def test_rendered_specs_are_valid_balanced_tla_with_feature_tags(self):
        for s in self.sweep(n=250):
            if not dedicated(s):
                continue
            tla, cfg = fs_render.render(s)
            self.assertTrue(tla.startswith(f"---- MODULE {s.name} ----"), s.name)
            self.assertTrue(tla.rstrip().endswith("===="), s.name)
            for left, right in (("(", ")"), ("[", "]"), ("{", "}"), ("<<", ">>")):
                self.assertEqual(tla.count(left), tla.count(right), (s.name, left))
            defs = set(DEFS.findall(tla))
            for name, variant in s.features.items():
                if name in PROBES:
                    self.assertIn(f"{name}={variant}", fs_render.features(s), s.name)
            for key in ("INVARIANT", "PROPERTY"):
                for line in cfg.splitlines():
                    if line.startswith(key + " "):
                        for name in line.split()[1:]:
                            self.assertIn(name, defs, (s.name, line))
            if s.raw_fairness:
                self.assertIn("Fair ==", tla, s.name)
                self.assertIn(" /\\ Fair", tla, s.name)
            if s.raw_properties:
                for name, body in s.raw_properties:
                    self.assertIn(f"{name} == {body}", tla, s.name)

    def test_family_shapes_cover_the_adversarial_templates(self):
        specs = self.sweep()
        temporal = "\n".join(fs_render.render(s)[0] for s in self.family(specs, "temporal_partiality"))
        for token in ("WF_Bad(Disabled)", "SF_Bad(Disabled)", "WF_TRUE(A1)", "WF_FALSE(A1)",
                      "[][<<A1>>_Bad]_vars", "FALSE ~> Bad", "([]FalsePred) ~> Bad",
                      "[]((~(Enabled /\\ Bad) \\/ Enabled))", "Disabled == v < 0 /\\ v' = 0",
                      "Bad == 1 \\div 0", "Bad == IF v = 99 THEN (1 \\div 0) ELSE v",
                      "L :: [](v >= 0)", "L :: FALSE",
                      "(L(i) :: [](v # i))", "\\A S \\in {{1}, {}} : \\A x \\in S : [](v = x)",
                      "v \\in 1..50", "Inv1 == v = 1", "Live == <>((CHOOSE z \\in {v} : z = 2) > 0)",
                      "[](v >= 0)", "[]<>(v = 0)", "[]<>(v = 1)", "[]<>(v = 2)", "<>(v = 2)",
                      "<>(1 \\div (v - 1) = 0)", "<>(10 \\div (v - 1) = 99)",
                      "(\\E q \\in {} : v = q) ~> (Head(<<>>) = v)",
                      "LET E == {} IN \\E q \\in E : v = q",
                      "IF (\\E q \\in {} : v = q) THEN v = 1 ELSE FALSE",
                      "AlwaysOf(<>(v = 0))", "AlwaysAct(v' = v)",
                      "Leads(\\E q \\in {} : v = q, Head(<<>>) = v)",
                      "AlwaysAct((1 \\div v' = 1) \\/ TRUE)",
                      "[]<>(CASE v = 0 -> <>(v = 1) [] OTHER -> TRUE)",
                      "WF_<<v1, v2>>(v1' = v1)", "View == v1",
                      "<>((v1 = 1) /\\ (1 \\div 0 = 0))"):
            self.assertIn(token, temporal, token)

        keep_lazy = "\n".join(fs_render.render(s)[0] for s in self.family(specs, "keep_lazy_defer"))
        for token in ("Wrap(a, b) ==", "LET Wrap(a, b) ==", "1 \\div 0", "<<>>[1]",
                      '1 = "a"', "Cardinality([Int -> {1, 2}])",
                      "[k \\in {1, 2} |-> CASE k = 1 -> 10]",
                      "F[1] + F[1] + G[1] + G[1]", ")[1]",
                      "Strict(f) == (f = f)", "RECURSIVE R(_)", '(R(v0))["b"]'):
            self.assertIn(token, keep_lazy, token)

        totality = "\n".join(fs_render.render(s)[0] for s in self.family(specs, "totality_and_hoist"))
        for token in ("\\A x \\in ", " y \\in [Int -> {1}]", "({1} \\X [Int -> {1}])",
                      "[Nat -> {0, 1}]", "[a : {1}, b : [Int -> {1}]]",
                      "\\E x \\in 1..0, y \\in [Nat -> {0, 1}]",
                      "{y \\in ", "IF y = ", "(10 \\div (y - ", "{y \\in Nat :",
                      "\\E x \\in {0} : (10 \\div x)", "CHOOSE x \\in {1, 2} : (x = 3)",
                      "TenDivV == 10 \\div v", "Inv2 == (v = 0) \\/ (TenDivV > 1)"):
            self.assertIn(token, totality, token)

        specialization = "\n".join(fs_render.render(s)[0] for s in self.family(specs, "specialization_cliff"))
        for token in ("\\E i \\in 1..2500 : A1(i)", "\\E i \\in 1..5000 : A1(i)",
                      "\\E j \\in 1..2500 : A2(j)", "\\A i \\in 1..60 : \\A j \\in 1..60 : [](pc <= i + j)",
                      "SUBSET (1..14)", "FoldSeq(", "FoldFunction(", "MapThenFoldSet(", "1..20",
                      "IF v < "):
            self.assertIn(token, specialization, token)

        parity = "\n".join(fs_render.render(s)[0] for s in self.family(specs, "value_parity"))
        for token in ("R(<<TRUE>>, {{<<F>>}})[1]", "IF t = t THEN <<TRUE>> ELSE <<FALSE>>",
                      "\\subseteq", "SUBSET {k \\in SUBSET v", ']).b)[1] = 42',
                      "ELSE 1 \\div 0]).b)[1] = 42", "ELSE <<0>>]).b)[1] = 42",
                      '[a |-> {', ', "s"}, b |-> 42]).b', "<<>> \\in Seq(", "[a |-> 1] \\in [z : v",
                      "LET v == v0 IN LET L == 10 \\div v",
                      "LET Bad == <<1 \\div v0>> IN [<<>> EXCEPT ![1] = Bad[1]] = <<>>"):
            self.assertIn(token, parity, token)
        fields = [s for s in self.family(specs, "value_parity")
                  if s.features["value_parity"] in ("lazy_fcn_field", "lazy_fcn_field_total")]
        self.assertEqual({s.features["value_parity"] for s in fields},
                         {"lazy_fcn_field", "lazy_fcn_field_total"})
        for s in fields:
            tla, _ = fs_render.render(s)
            self.assertIn("]).b)[1] = 42", tla, s.name)
            if s.features["value_parity"].endswith("_total"):
                self.assertIn("ELSE <<0>>", tla, s.name)
            else:
                self.assertIn("ELSE 1 \\div 0", tla, s.name)

    def test_minimization_candidates_render_for_every_variant(self):
        seen = set()
        fixed = ("infinite_fn_isfiniteset", "nested_poisoned_fold", "temporal_partiality",
                 "keep_lazy_defer", "totality_and_hoist", "specialization_cliff",
                 "value_parity")
        wide_seen = 0
        for i in range(1300):
            s = fs_generation.SpecGen(17, i).spec()
            if s.features.get("wide_collection_chain"):
                wide_seen += 1
            for key in fixed:
                variant = s.features.get(key)
                if not variant or (key, variant) in seen:
                    continue
                seen.add((key, variant))
                cands = (fs_minimization.structural_candidates(s)
                         + fs_minimization.expression_candidates(s, random.Random(0), per_slot=1))
                self.assertTrue(cands, (key, variant))
                for c in cands:
                    fs_render.render(c)
                # Multi-variable probes must never drop a variable that is still
                # referenced by raw definitions/fairness/properties or text nodes.
                if len(s.vars) > 1:
                    for v, _ in s.vars:
                        t = fs_minimization.drop_var(s, v)
                        tla, _ = fs_render.render(t)
                        if v not in dict(t.vars):
                            self.assertIsNone(re.search(rf"(?<![A-Za-z0-9_]){re.escape(v)}(?![A-Za-z0-9_])", tla),
                                              (key, variant, v))
        self.assertGreaterEqual(wide_seen, 10)
        self.assertEqual(len(seen), (len(fx_hetero.INFINITE_VARIANTS)
                                     + len(fs_generation.POISON_SURFACES) * len(fx_hetero.POISON_DEPTHS)
                                     + len(fs_adversarial.TEMPORAL_VARIANTS)
                                     + len(fx_hetero.KEEP_LAZY_VARIANTS)
                                     + len(fx_hetero.TOTALITY_VARIANTS)
                                     + len(fs_adversarial.SPECIALIZATION_VARIANTS)
                                     + len(fx_hetero.VALUE_PARITY_VARIANTS)))

    def test_totality_and_keep_lazy_probes_bind_real_state_variables(self):
        specs = self.sweep(n=600)
        totality = self.family(specs, "totality_and_hoist")
        self.assertGreaterEqual(len(totality), len(fx_hetero.TOTALITY_VARIANTS))
        for s in totality:
            if s.features["totality_and_hoist"] == "def_sid_shortcircuit":
                self.assertIn("v", dict(s.vars))
            else:
                # pc, r plus at least one probe input variable.
                self.assertGreater(len(s.vars), 2, s.name)
                self.assertTrue(any(v not in ("pc", "r") for v, _ in s.vars), s.name)
        keep = [s for s in self.family(specs, "keep_lazy_defer")
                if s.features["keep_lazy_defer"] not in ("div_receiver", "div_strict")]
        self.assertTrue(any(len(s.vars) > 2 for s in keep))
        # Both module-level and inline LET forms are emitted and randomized.
        texts = [fs_render.render(s)[0] for s in self.family(specs, "keep_lazy_defer")]
        self.assertTrue(any("Wrap(a, b) == [i \\in {1, 2} |-> IF i = 1 THEN a ELSE b]\n" in t
                            and "LET Wrap(a, b)" not in t for t in texts))
        self.assertTrue(any("LET Wrap(a, b)" in t for t in texts))

    def test_minimization_slots_drop_guards_and_structural_items(self):
        specs = self.sweep(n=600)
        temporal = self.family(specs, "temporal_partiality")
        s = next(x for x in temporal if len(x.vars) >= 2)
        # Dropping a variable referenced by raw properties/fairness keeps it.
        raw = list(s.defs) + list(s.raw_fairness) + [body for _, body in s.raw_properties]
        v0 = next(v for v, _ in s.vars if any(re.search(rf"(?<![A-Za-z0-9_]){re.escape(v)}(?![A-Za-z0-9_])", t) for t in raw))
        kept = fs_minimization.drop_var(s, v0)
        self.assertIn(v0, dict(kept.vars))
        # Dropping an unreferenced sibling removes it cleanly.
        other = next(v for v, _ in s.vars if v != v0)
        dropped = fs_minimization.drop_var(s, other)
        tla, _ = fs_render.render(dropped)
        if other not in dict(dropped.vars):
            self.assertIsNone(re.search(rf"(?<![A-Za-z0-9_]){re.escape(other)}(?![A-Za-z0-9_])", tla))
        # init_extra participates in expression slots and structural drops.
        poison = next(x for x in specs if x.features.get("nested_poisoned_fold", "").startswith("init_enabled"))
        self.assertTrue(poison.init_extra)
        self.assertIn((("init_extra", 0), poison.init_extra[0]), fs_minimization.slots(poison))
        c = poison.clone()
        fs_minimization.set_slot(c, ("init_extra", 0), fs_generation.text_node("0", INT(1)))
        self.assertEqual(len(c.init_extra), 1)
        drops = fs_minimization.structural_candidates(poison)
        self.assertTrue(any(len(x.init_extra) == len(poison.init_extra) - 1 for x in drops))
        probe = next(x for x in specs if x.raw_properties and x.raw_fairness)
        drops = fs_minimization.structural_candidates(probe)
        self.assertTrue(any(len(x.raw_properties) == len(probe.raw_properties) - 1 for x in drops))
        self.assertTrue(any(len(x.raw_fairness) == len(probe.raw_fairness) - 1 for x in drops))

    def test_feature_tags_drive_shrink_dedup_and_live_reporting(self):
        a = probe_spec(17, "temporal_partiality", "label_always")
        b = probe_spec(17, "temporal_partiality", "label_false")
        findings = [{"spec": s, "mode": "interp", "diffs": ["result"], "note": "", "tlc": {}, "tlx": {},
                     "features": fs_render.features(s)} for s in (a, b)]
        chosen = []
        def shrink_one(*args):
            chosen.append(args[2]["spec"].features.get("temporal_partiality"))
            return "synthetic"
        report = {"findings": []}
        with patch.object(fs_minimization, "shrink_one", side_effect=shrink_one), \
             contextlib.redirect_stdout(io.StringIO()):
            fs_minimization.shrink_findings(SimpleNamespace(shrink=2, jobs=1, shrink_minutes=1), None, findings, "unused", report)
        self.assertEqual(sorted(chosen), ["label_always", "label_false"])
        self.assertTrue(all("live" in fs_render.features(s) for s in self.family(self.sweep(n=250), "temporal_partiality")))
        self.assertTrue(any("live+fair" in fs_render.features(s) for s in self.family(self.sweep(n=250), "temporal_partiality")))

    def test_unparam_candidates_have_no_undeclared_identifiers(self):
        for index in (37, 85, 325):
            s = fs_generation.SpecGen(17, index).spec()
            params = [a.param[0] for a in s.actions if a.param]
            self.assertTrue(params, index)
            saw_unparam = False
            for c in fs_minimization.structural_candidates(s):
                if len(c.actions) != len(s.actions):
                    continue
                for old, new in zip(s.actions, c.actions):
                    if old.param and new.param is None:
                        saw_unparam = True
                        tla, _ = fs_render.render(c)
                        self.assertIsNone(
                            re.search(rf"(?<![A-Za-z0-9_]){re.escape(old.param[0])}(?![A-Za-z0-9_])", tla),
                            (index, old.param[0]))
            self.assertTrue(saw_unparam, index)

    def test_field_and_keep_lazy_spec_engine_controls(self):
        cases_spec = (
            ("keep_lazy_defer", "card_receiver", None),
            ("keep_lazy_defer", "card_strict", "Attempted to compute the number of elements in the overridden value Int."),
            ("value_parity", "lazy_fcn_field", "The second argument of \\div is 0."),
            ("value_parity", "lazy_fcn_field_total", None),
        )
        cases = []
        with tempfile.TemporaryDirectory() as work:
            for family, variant, expected in cases_spec:
                s = probe_spec(17, family, variant)
                d = os.path.join(work, s.name + "_" + variant)
                fs_render.write_spec(d, s)
                cases.append((f"{family}:{variant}", d, s.name, expected))
            run_engine_controls(self, cases)

    def test_judgment_catches_deliberate_mismatches_and_passes_repaired_controls(self):
        cases = [
            (2, {"result": "error", "violated": None, "distinct": 2, "generated": 2, "depth": 2, "exit": 255},
             {"result": "error", "violated": None, "distinct": 1, "generated": 1, "depth": 2, "exit": 255}),
            (14, {"result": "error", "violated": None, "distinct": 1, "generated": 1, "depth": 1, "exit": 10},
             {"result": "success", "violated": None, "distinct": 2, "generated": 2, "depth": 1, "exit": 0}),
            (3, {"result": "error", "violated": None, "distinct": 1, "generated": 1, "depth": 1, "exit": 10},
             {"result": "success", "violated": None, "distinct": 2, "generated": 2, "depth": 2, "exit": 0}),
            (10, {"result": "success", "violated": None, "distinct": 2, "generated": 3, "depth": 2, "exit": 0},
             {"result": "error", "violated": None, "distinct": 1, "generated": 1, "depth": 1, "exit": 10}),
        ]
        for index, want_no_out, bad_no_out in cases:
            with self.subTest(index=index), tempfile.TemporaryDirectory() as work:
                spec = fs_generation.SpecGen(17, index).spec()
                spec.symmetry = None
                def full(d):
                    return {**d, "out": "", "trace": [], "lasso": ([], None)}
                runner = fs_runner.Runner(None, "tlx", work)
                for got_body, expected in ((want_no_out, "pass"), (bad_no_out, "fail")):
                    got = full(got_body)
                    with patch.object(state_runner, "run_tlx", return_value=got), \
                         patch.object(state_runner, "run_tlc", return_value=("TLC", 0, 1.0)), \
                         patch.object(state_runner, "must", return_value=full(want_no_out)):
                        res = runner.check(spec, work, ["interp"])
                    self.assertEqual(res["status"], expected, (index, got_body, res))

    def test_init_race_probe_keeps_the_documented_tlc_replay_difference_known(self):
        spec = probe_spec(17, "temporal_partiality", "race_init_tableau_before_inv")
        text = "\n".join(fs_render.render(spec))
        self.assertIn("Live ==", text)
        tlc_out = "While working on the initial state:\nv = 1\n"
        tlx_out = "Computing initial states...\nError: no element satisfied P.\n"
        issue = fs_judgment.known_issue(tlc_out, tlx_out, "interp", text,
                                        ["result", "violated", "distinct", "generated"])
        self.assertEqual(issue[0], "D-27")


class UnionProbeOutcome(unittest.TestCase):
    """A tagged D-38 probe must complete successfully in every tlx tier.

    A compiled tier that regresses to eager enumeration produces TLC's error and
    therefore has an empty diff against the oracle; the runner must still fail.
    """

    TLC_ERROR = ("Error: Attempted to compute the number of elements in the overridden value Int.\n"
                 "0 states generated, 0 distinct states found, 0 states left on queue.\n")
    WANT = {"result": "error", "distinct": 0, "generated": 0, "depth": 0, "exit": 75, "wall": 0.1}

    def success(self):
        return {"result": "success", "distinct": 2, "generated": 2, "depth": 2, "exit": 0, "out": "", "wall": 0.1}

    def check(self, got):
        s = probe_spec(17, "infinite_fn_isfiniteset", "is_finite_set_union_rhs")
        self.assertEqual(s.features["infinite_fn_isfiniteset"], "is_finite_set_union_rhs")

        def run(_binary, _d, _name, mode, _timeout, *_args, **_kwargs):
            return dict(got[mode])

        with tempfile.TemporaryDirectory() as work, \
                patch.object(state_runner, "run_tlc", return_value=(self.TLC_ERROR, 75, 1.0)), \
                patch.object(state_runner, "must", return_value=dict(self.WANT)), \
                patch.object(state_runner, "run_tlx", side_effect=run):
            return fs_runner.Runner(None, "tlx", work).check(s, work, ["interp", "compile"])

    def test_a_tier_matching_the_oracle_error_still_fails(self):
        res = self.check({"interp": self.success(), "compile": {**self.WANT, "out": self.TLC_ERROR}})
        self.assertEqual(res["status"], "fail")
        self.assertIn("result", res["modes"]["compile"]["diffs"])
        self.assertNotIn("known", res["modes"]["compile"])
        self.assertEqual(res["modes"]["interp"]["known"][0], "tlc-union-size-defect")

    def test_both_tiers_completing_the_expected_graph_stay_expected(self):
        res = self.check({"interp": self.success(), "compile": self.success()})
        self.assertEqual(res["status"], "xfail")
        self.assertEqual({m: r["known"][0] for m, r in res["modes"].items()},
                         {"interp": "tlc-union-size-defect", "compile": "tlc-union-size-defect"})

    def test_only_the_union_variants_require_the_successful_outcome(self):
        self.assertEqual(fs_judgment.expected_outcome([], {"result": "error"}, "is_finite_set_union_lhs"), ["result"])
        self.assertEqual(fs_judgment.expected_outcome([], {"result": "error"}, "is_finite_set_int_fn"), [])
        self.assertEqual(fs_judgment.expected_outcome(["result"], {"result": "success"}, "is_finite_set_union_rhs"), ["result"])


class Shrinking(unittest.TestCase):
    def test_drop_instance(self):
        for s, tla, _ in generated(60, seed=6):
            if s.instance:
                t = fs_minimization.drop_instance(s)
                tla, cfg = fs_render.render(t)
                self.assertNotIn("I!", tla)
                self.assertIsNone(fs_render.render_lib(t))

    def test_drop_var(self):
        for s, _, _ in generated(60, seed=5):
            if len(s.vars) < 2 or dedicated(s):
                continue
            v = s.vars[0][0]
            tla, cfg = fs_render.render(fs_minimization.drop_var(s, v))
            self.assertIsNone(re.search(rf"\b{v}\b", tla), s.name)

    def test_candidates_render(self):
        for s, tla, cfg in generated(40, seed=9):
            for c in fs_minimization.structural_candidates(s) + fs_minimization.expression_candidates(s, random.Random(0), per_slot=2):
                fs_render.render(c)

    def shrink(self, s, pred):
        class Fake(fs_minimization.Shrinker):
            def reproduces(self, c):
                self.tries += 1
                return pred(c)
        f = {"mode": "interp", "diffs": ["distinct"]}
        return Fake(None, f, s, "/nonexistent", time.time() + 60).run()

    def test_shrinks_to_the_cause(self):
        for s, tla, _ in generated(80, seed=21):
            if s.view is None or len(s.actions) < 2:
                continue
            small = self.shrink(s, lambda c: c.view is not None)
            self.assertIsNotNone(small.view)
            self.assertEqual((len(small.vars), len(small.actions), small.invariants, small.aprops, small.live, small.symmetry),
                             (1, 1, [], [], None, None), s.name)
            self.assertLess(fs_minimization.spec_size(small), fs_minimization.spec_size(s))
            return
        self.fail("no spec with a VIEW and two actions")

    def test_shrinks_expressions(self):
        for s, tla, _ in generated(200, seed=22):
            if dedicated(s):
                continue
            if "EXCEPT" not in tla or fs_minimization.spec_size(s) < 2000:
                continue
            small = self.shrink(s, lambda c: "EXCEPT" in fs_render.render(c)[0])
            self.assertIn("EXCEPT", fs_render.render(small)[0])
            self.assertLess(fs_minimization.spec_size(small), fs_minimization.spec_size(s) // 2)
            return
        self.fail("no spec with EXCEPT")

    def test_signature(self):
        self.assertEqual(fs_minimization.signature("compile", ["distinct", "generated"]), ("compile", "distinct"))
        self.assertEqual(fs_minimization.signature("w4", ["result", "violated"]), ("w4", "result"))
        self.assertEqual(fs_minimization.signature("paranoid", ["generated", "paranoid"]), ("paranoid", "paranoid"))


class Comparison(unittest.TestCase):
    WANT = {"result": "safety failure", "violated": "Inv1", "distinct": 5, "generated": 9, "depth": 3, "exit": 12,
            "trace": [("1: <Initial predicate>", "/\\ x = 0")], "lasso": ([[("x", "0")]], None)}

    def got(self, **kw):
        return {**self.WANT, "out": "", **kw}

    def test_tiers(self):
        self.assertEqual(fs_judgment.judge("", "S", self.WANT, self.got(), 1, {}), ([], ""))
        self.assertEqual(fs_judgment.judge("", "S", self.WANT, self.got(distinct=6), 1, {})[0], ["distinct"])
        self.assertEqual(fs_judgment.judge("", "S", self.WANT, self.got(distinct=6, depth=2), 4, {})[0], [])
        self.assertEqual(fs_judgment.judge("", "S", self.WANT, self.got(violated="Inv2"), 4, {})[0], ["violated"])
        self.assertEqual(fs_judgment.judge("", "S", self.WANT, self.got(result="deadlock", violated=None), 1, {})[0][0], "result")

    def test_failures(self):
        self.assertEqual(fs_judgment.judge("", "S", self.WANT, {"result": "timeout"}, 1, {})[0], ["timeout"])
        self.assertEqual(fs_judgment.judge("", "S", self.WANT, self.got(result="unknown", exit=-11), 1, {})[0], ["crash"])
        out = "tlx: internal error: TLX_PARANOID: compiled code differs from the interpreter"
        self.assertEqual(fs_judgment.judge("", "S", self.WANT, self.got(result="error", out=out), 1, {})[0], ["paranoid"])

    def test_trace_against_interpreter(self):
        other = self.got(trace=[("1: <Initial predicate>", "/\\ x = 1")])
        self.assertEqual(fs_judgment.judge("", "S", self.WANT, other, 1, {}, interp=True), ([], ""))

    def test_unnamed_liveness_requires_view_or_symmetry(self):
        want = {"result": "liveness failure", "violated": None, "distinct": 3, "generated": 5, "depth": 2, "exit": 12,
                "trace": [("1: <Initial predicate>", "/\\ x = 0")], "lasso": ([[("x", "0")]], 1)}
        got = {**want, "out": ""}
        with TemporaryDirectory() as root:
            def write_cfg(name, body):
                with open(os.path.join(root, name + ".cfg"), "w") as f:
                    f.write(body)

            write_cfg("Plain", "SPECIFICATION Spec\nPROPERTY Prop\n")
            write_cfg("Commented", "SPECIFICATION Spec\n\\* VIEW View\n(* SYMMETRY Sym *)\nPROPERTY Prop\n")
            write_cfg("WithView", "SPECIFICATION Spec\nVIEW View\nPROPERTY Prop\n")
            write_cfg("WithSym", "SPECIFICATION Spec\nSYMMETRY Sym\nPROPERTY Prop\n")

            for name in ("Plain", "Commented"):
                self.assertEqual(fs_judgment.judge(root, name, want, got, 1, {})[0], ["violated"], name)
            named = {**got, "violated": "Prop"}
            with patch.object(tracecheck, "check_against", return_value=("valid", "")) as check:
                self.assertEqual(fs_judgment.judge(root, "Plain", want, named, 1, {}), ([], "trace differs, valid"))
            check.assert_called_once()
            self.assertEqual(check.call_args.args[5], ["Prop"])
            # Control: VIEW / SYMMETRY allows unnamed liveness at workers=1 (D-10), but not at workers=4.
            for name in ("WithView", "WithSym"):
                self.assertEqual(fs_judgment.judge(root, name, want, got, 1, {}), ([], ""), name)
                self.assertEqual(fs_judgment.judge(root, name, want, got, 4, {})[0], ["violated"], name)

    def test_known(self):
        self.assertIsNone(fs_judgment.known_issue("Invariant FALSE is violated", "", "interp", "BoxProp1 == []((FALSE))", ["violated"]))
        self.assertIsNone(fs_judgment.known_issue("Attempted to check equality of integer 0 with non-integer", "", "compile", "", ["result"]))
        self.assertIsNone(fs_judgment.known_issue("Error: The invariant of Inv is equal to FALSE", "", "interp", "", ["result"]))
        self.assertIsNone(fs_judgment.known_issue("The view function View cannot be a constant.", "", "w4", "", ["result"]))
        self.assertIsNone(fs_judgment.known_issue("Error: Invariant Inv1 is violated.", "Error: Action property P is violated.", "w4", "",
                                        ["result", "violated"]))
        self.assertIsNone(fs_judgment.known_issue("Error: Invariant Inv1 is violated.", "Error: Action property P is violated.",
                                         "interp", "", ["result", "violated"]))
        self.assertIsNone(fs_judgment.known_issue("", "", "compile", "VIEW View", ["generated"]))

    def test_several_workers_rejects_different_levels(self):
        runner = fs_runner.Runner(None, "tlx", "/nonexistent")
        got = {"result": "deadlock", "violated": None, "depth": 2,
               "lasso": ([[("x", "0")]], None)}
        want = {"result": "safety failure", "violated": "Inv", "depth": 5}
        with patch.object(tracecheck, "check") as validate, \
             fs_patch("run_tlc", lambda *a, **k: self.fail("must not accept a matching TLC multi-worker name")):
            self.assertEqual(runner.several_workers("d", "S", want, got, 4, ["result"], "")[0], ["result"])
            validate.assert_not_called()

    def test_multi_worker_same_level_requires_a_valid_counterexample(self):
        runner = fs_runner.Runner(None, "tlx", "/nonexistent")
        want = self.WANT
        got = self.got(result="property failure", violated="AP", depth=2,
                       lasso=([[("x", "0")], [("x", "1")]], None))
        with fs_patch("run_tlc", lambda *a, **k: (None, None, 0)):
            with patch.object(tracecheck, "read", return_value="SPECIFICATION Spec"), \
                 patch.object(tracecheck, "check", return_value=("invalid", "not a behavior")):
                self.assertEqual(runner.several_workers("d", "S", want, got, 4, ["result", "violated"], "")[0],
                                 ["result", "violated"])
            with patch.object(tracecheck, "read", return_value="SPECIFICATION Spec"), \
                 patch.object(tracecheck, "check", return_value=("valid", "")):
                self.assertEqual(runner.several_workers("d", "S", want, got, 4, ["result", "violated"], "")[0], [])

    def test_fixed_expression_failures_are_not_suppressed(self):
        for problem in ("iteration source used as a value", "number this big. 2147483648", "value differs"):
            self.assertIsNone(fs_campaign.known_expr({"layer": "compile-vs-interp", "expr": "x", "problem": problem}))

    def test_documented_action_trace_defect_is_narrow(self):
        with open(os.path.join(fs_artifacts.SPECS, "tlc", "FzTlcActionTraceShort.out")) as f:
            output = f.read()
        with open(os.path.join(fs_artifacts.SPECS, "FzTlcActionTraceShort.tla")) as f:
            spec = f.read()
        issue = fs_judgment.known_issue(output, "", "interp", spec, ["trace length"])
        self.assertEqual(issue[0], "D-28")
        self.assertIsNone(fs_judgment.known_issue(output, "", "interp", spec, ["generated"]))
        self.assertIsNone(fs_judgment.known_issue(output, "", "interp", spec.replace("Max({})", "0"), ["trace length"]))
        self.assertIsNone(fs_judgment.known_issue(output + "@!@!@STARTMSG 2217:4 @!@!@\n2: <Next>\n/\\ v1 = <<1>>\n@!@!@ENDMSG 2217 @!@!@\n",
                                        "", "interp", spec, ["trace length"]))

    def test_documented_literal_view_defect_excludes_other_errors(self):
        with open(os.path.join(fs_artifacts.SPECS, "tlc", "FzLiteralConstView.out")) as f:
            output = f.read()
        error = "Error: The view function View cannot be a constant."
        self.assertEqual(fs_judgment.known_issue(output, error, "interp", "", ["result"])[0], "D-29")
        self.assertIsNone(fs_judgment.known_issue(output, "Error: division by zero", "interp", "", ["result"]))
        self.assertIsNone(fs_judgment.known_issue(output, error, "interp", "", ["paranoid"]))

    def test_documented_record_injectivity_defect(self):
        error = "The argument of IsInjective should be a function, but instead it is: "
        self.assertEqual(classify(["err", error + "[b |-> 1]", 10], ["ok", "TRUE"]), "tlc-defect-record-injective")
        self.assertEqual(classify(["err", error + "1", 10], ["ok", "TRUE"]), "error-vs-value")

    def test_mode_variants(self):
        for name in ("F1_2", "F3_59", "F8_15"):
            for mode in fs_model.MODES:
                flags, env, workers = fs_runner.mode_variant(name, mode)
                self.assertEqual(fs_runner.mode_variant(name, mode), (flags, env, workers))
                self.assertEqual(workers, 4 if mode == "w4" else workers)
            self.assertEqual(fs_runner.mode_variant(name, "interp"), ([], {"TLX_PARANOID": "1"}, 1))
            self.assertEqual(fs_runner.mode_variant(name, "paranoid")[1]["TLX_PARANOID"], "1")
            self.assertEqual(fs_runner.mode_variant(name, "compile"), (["-compile"], {"TLX_PRERUN_REUSE": "0"}, 1))
            dflags, denv, dworkers = fs_runner.mode_variant(name, "default")
            self.assertIn(dflags, (["-interp"], ["-compile"]))
            self.assertEqual(denv, {"TLX_PARANOID": "1", "TLX_SYMMETRY_PARANOID": "1"})
            self.assertEqual(dworkers, 1)
            sflags, senv, sworkers = fs_runner.mode_variant(name, "simulate")
            self.assertEqual(senv, {"TLX_PARANOID": "1"})
            self.assertEqual(sworkers, 1)
            self.assertEqual(sflags[-5:], ["num=6", "-depth", "16", "-seed", "1"])
            self.assertIn(sflags[-6], ("-simulate", "-generate"))

        paranoid_envs = [fs_runner.mode_variant(f"F1_{i}", "paranoid")[1] for i in range(64)]
        self.assertIn({"TLX_PARANOID": "1", "TLX_LIVE_CHECK_FIRST": "2"}, paranoid_envs)
        self.assertIn({"TLX_PARANOID": "1", "TLX_JIT": "1"}, paranoid_envs)
        self.assertIn({"TLX_PARANOID": "1", "TLX_PRERUN": "1"}, paranoid_envs)
        self.assertIn({"TLX_PARANOID": "1"}, paranoid_envs)

        default_flags = {tuple(fs_runner.mode_variant(f"F1_{i}", "default")[0]) for i in range(64)}
        self.assertEqual(default_flags, {("-interp",), ("-compile",)})

        sim_flags = {tuple(fs_runner.mode_variant(f"F1_{i}", "simulate")[0]) for i in range(64)}
        self.assertEqual(sim_flags, {
            ("-simulate", "num=6", "-depth", "16", "-seed", "1"),
            ("-compile", "-simulate", "num=6", "-depth", "16", "-seed", "1"),
            ("-generate", "num=6", "-depth", "16", "-seed", "1"),
            ("-compile", "-generate", "num=6", "-depth", "16", "-seed", "1"),
        })

    def test_default_mode_judgment(self):
        want_ok = {"result": "success", "distinct": 10, "generated": 20, "depth": 4, "exit": 0}
        got_sym = {**want_ok, "distinct": 3, "generated": 6, "out": "",
                   "optimizations": ["symmetry Permutations(S) (proven; safety checks only)"]}
        self.assertEqual(fs_judgment.judge("", "S", want_ok, got_sym, 1, {}, mode="default"), ([], ""))
        got_unreduced = {**want_ok, "generated": 12, "out": "", "optimizations": []}
        self.assertEqual(fs_judgment.judge("", "S", want_ok, got_unreduced, 1, {}, mode="default"), ([], ""))
        self.assertEqual(fs_judgment.judge("", "S", want_ok, {**got_unreduced, "distinct": 9}, 1, {}, mode="default")[0],
                         ["distinct"])
        got_bogus = {**got_sym, "result": "safety failure", "violated": "Inv1",
                     "trace": [("1: <Initial predicate>", "/\\ x = 0")], "lasso": ([[("x", "0")]], None)}
        self.assertEqual(fs_judgment.judge("", "S", want_ok, got_bogus, 1, {}, mode="default")[0], ["result", "violated"])
        with TemporaryDirectory() as root:
            with open(os.path.join(root, "S.cfg"), "w") as f:
                f.write("SPECIFICATION Spec\nINVARIANT Inv1\n")
            other = self.got(distinct=2, generated=4,
                             trace=[("1: <Initial predicate>", "/\\ x = 1")],
                             optimizations=["symmetry Permutations(S) (proven; safety checks only)"])
            with patch.object(tracecheck, "check_against", return_value=("invalid", "bad step")):
                self.assertEqual(fs_judgment.judge(root, "S", self.WANT, other, 1, {}, mode="default")[0], ["trace"])
            with patch.object(tracecheck, "check_against", return_value=("valid", "")):
                self.assertEqual(fs_judgment.judge(root, "S", self.WANT, other, 1, {}, mode="default"), ([], "trace differs, valid"))



    def test_simulate_generate_error_oracle(self):
        want_ok = {"result": "success", "distinct": 10, "generated": 20, "depth": 4, "exit": 0}
        error_out = ("Error: TLC threw an unexpected exception.\n"
                     ": Probabilistic evaluation of next-state relation not implemented for CASE yet.\n")
        got = {"result": "error", "exit": 75, "out": error_out, "error_class": "runtime",
               "pre_init": False, "sim_flag": "-generate"}
        calls = []

        def oracle(d, name, extra_args=()):
            calls.append((d, name, tuple(extra_args)))
            return error_out, 255, 0.1

        for label, out in (("direct CASE", error_out),
                           ("function-lambda CASE", error_out + "in [f \\in S |-> CASE]\n")):
            diffs, note = fs_judgment.judge("dir", "S", want_ok, {**got, "out": out}, 1, {},
                                            mode="simulate", tlc_generate=oracle)
            self.assertEqual(diffs, [], label)
            self.assertIn("confirmed by TLC -generate oracle", note)
        self.assertEqual(calls[0], ("dir", "S", ("-generate", "num=24", "-depth", "16", "-seed", "1")))
        # Fail closed without an oracle or when the oracle succeeds or disagrees.
        self.assertEqual(fs_judgment.judge("dir", "S", want_ok, got, 1, {}, mode="simulate")[0], ["result"])
        ok_oracle = lambda d, name, extra_args=(): ("Model checking completed. No error has been found.\n", 0, 0.1)
        self.assertEqual(fs_judgment.judge("dir", "S", want_ok, got, 1, {}, mode="simulate",
                                           tlc_generate=ok_oracle)[0], ["result"])
        other_class = lambda d, name, extra_args=(): ("Error: Temporal formula is a tautology.\n", 77, 0.1)
        self.assertEqual(fs_judgment.judge("dir", "S", want_ok, got, 1, {}, mode="simulate",
                                           tlc_generate=other_class)[0], ["error_class"])
        want_live = {**want_ok, "result": "liveness failure", "violated": "Live", "exit": 12}
        self.assertEqual(fs_judgment.judge("dir", "S", want_live, got, 1, {}, mode="simulate",
                                           tlc_generate=oracle), ([], "confirmed by TLC -generate oracle"))

    def test_simulate_constraint_and_quotient_fallthrough(self):
        want_ok = {"result": "success", "distinct": 10, "generated": 20, "depth": 4, "exit": 0}
        got = self.got(result="safety failure", violated="Inv1", exit=12, out="")
        got_live = {"result": "liveness failure", "violated": "Live", "exit": 12, "out": "",
                    "lasso": ([[("x", "0")]], 1), "trace": [("1: <Initial predicate>", "/\\ x = 0")]}
        got_dead = {"result": "deadlock", "violated": None, "exit": 11, "out": "",
                    "lasso": ([[("x", "0")]], None), "trace": [("1: <Initial predicate>", "/\\ x = 0")]}
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as root:
            for name, extra in (("Plain", ""), ("Constrained", "CONSTRAINT C\n"),
                                ("AConstrained", "ACTION_CONSTRAINT AC\n"), ("Viewed", "VIEW V\n"),
                                ("Symmetric", "SYMMETRY Sym\n"), ("Live", "PROPERTY Live\n")):
                with open(os.path.join(root, name + ".cfg"), "w") as f:
                    f.write("SPECIFICATION Spec\nINVARIANT Inv1\n" + extra)

            with patch.object(tracecheck, "check", return_value=("valid", "")) as check:
                self.assertEqual(fs_judgment.judge(root, "Plain", want_ok, got, 1, {}, mode="simulate")[0],
                                 ["result"])
                check.assert_not_called()
                for name in ("Constrained", "AConstrained", "Viewed", "Symmetric"):
                    with self.subTest(name=name):
                        self.assertEqual(fs_judgment.judge(root, name, want_ok, got, 1, {},
                                                           mode="simulate")[0], [])
                self.assertTrue(check.call_args.kwargs["simulation"])
                self.assertEqual(fs_judgment.judge(root, "Plain", want_ok, got_dead, 1, {},
                                                   mode="simulate")[0], ["result"])
                self.assertEqual(fs_judgment.judge(root, "Viewed", want_ok, got_dead, 1, {},
                                                   mode="simulate")[0], ["result"])
                self.assertEqual(fs_judgment.judge(root, "Constrained", want_ok, got_dead, 1, {},
                                                   mode="simulate")[0], [])
                self.assertEqual(fs_judgment.judge(root, "Live", want_ok, got_live, 1, {},
                                                   mode="simulate")[0], ["result"])
                self.assertEqual(fs_judgment.judge(root, "Constrained", want_ok, got_live, 1, {},
                                                   mode="simulate")[0], [])
                self.assertEqual(fs_judgment.judge(root, "Viewed", want_ok, got_live, 1, {},
                                                   mode="simulate")[0], [])
                init_prop = {"result": "init property failure", "violated": "P", "exit": 12, "out": "",
                             "lasso": ([[("x", "0")]], None), "trace": [("1: <Initial predicate>", "/\\ x = 0")]}
                self.assertEqual(fs_judgment.judge(root, "Constrained", want_ok, init_prop, 1, {},
                                                   mode="simulate")[0], ["result"])
            with patch.object(tracecheck, "check", return_value=("invalid", "not a transition")):
                diffs, note = fs_judgment.judge(root, "Viewed", want_ok, got, 1, {}, mode="simulate")
                self.assertEqual(diffs, ["trace"])
                self.assertIn("invalid", note)
            for inconclusive in (("unchecked", "TLC timed out after 300 s"),
                                 ("unchecked", "cannot find the action of AP")):
                with patch.object(tracecheck, "check", return_value=inconclusive):
                    diffs, note = fs_judgment.judge(root, "Constrained", want_ok, got, 1, {},
                                                    mode="simulate")
                    self.assertEqual(diffs, ["trace"])
                    self.assertIn("unchecked", note)

    def test_simulate_mode_judgment(self):
        want_ok = {"result": "success", "distinct": 10, "generated": 20, "depth": 4, "exit": 0}
        want_deep_viol = {**self.WANT, "depth": 8}
        want_startup_err = {"result": "error", "depth": None, "exit": 10}
        want_init_err = {"result": "error", "depth": 1, "exit": 10}
        want_next_err = {"result": "error", "depth": 1, "exit": 10}
        got_ok = {"result": "success", "exit": 0, "out": ""}

        self.assertEqual(fs_judgment.judge("", "S", want_ok, got_ok, 1, {}, mode="simulate"), ([], ""))
        self.assertEqual(fs_judgment.judge("", "S", want_deep_viol, got_ok, 1, {}, mode="simulate"), ([], ""))
        self.assertEqual(
            fs_judgment.judge("", "S", want_next_err, got_ok, 1, {}, mode="simulate",
                     tlc_out="Finished computing initial states: 1 distinct state generated.\nError: div by 0"),
            ([], ""),
        )
        self.assertEqual(
            fs_judgment.judge("", "S", want_startup_err, got_ok, 1, {}, mode="simulate",
                     tlc_out="Error: Temporal formula is a tautology."),
            ([], ""),
        )
        self.assertEqual(
            fs_judgment.judge("", "S", want_init_err, got_ok, 1, {}, mode="simulate",
                     tlc_out="Implied-temporal checking--satisfiability problem has 1 branches.\n"
                             "While working on the initial state:\nError: div by 0"),
            ([], ""),
        )

        self.assertEqual(fs_judgment.judge("", "S", want_startup_err, got_ok, 1, {}, mode="simulate")[0], ["result"])
        self.assertEqual(
            fs_judgment.judge("", "S", want_init_err, got_ok, 1, {}, mode="simulate",
                     tlc_out="While working on the initial state:\nError: div by 0")[0],
            ["result"],
        )
        self.assertEqual(
            fs_judgment.judge("", "S", want_ok, {"result": "error", "exit": 10, "out": "Error: div"}, 1, {}, mode="simulate")[0],
            ["result"],
        )
        empty_init_err = {"result": "error", "exit": 255,
                          "out": "Error: There is no state satisfying the initial state predicate and the state-constraint(s)."}
        self.assertEqual(
            fs_judgment.judge("", "S", {**want_ok, "distinct": 0}, empty_init_err, 1, {}, mode="simulate")[0],
            [],
        )
        self.assertEqual(
            fs_judgment.judge("", "S", want_ok, empty_init_err, 1, {}, mode="simulate")[0],
            ["result"],
        )

        with TemporaryDirectory() as root:
            def write_cfg(name, body):
                with open(os.path.join(root, name + ".cfg"), "w") as f:
                    f.write(body)

            write_cfg("Plain", "SPECIFICATION Spec\nINVARIANT Inv1\n")
            write_cfg("Constrained", "SPECIFICATION Spec\nCONSTRAINT C\n")
            write_cfg("NoDeadlockConstrained", "SPECIFICATION Spec\nCONSTRAINT C\nCHECK_DEADLOCK FALSE\n")
            write_cfg("WithView", "SPECIFICATION Spec\nVIEW V\n")
            write_cfg("LivePlain", "SPECIFICATION Spec\nPROPERTY Prop\n")

            self.assertEqual(
                fs_judgment.judge(root, "WithView", want_init_err, got_ok, 1, {}, mode="simulate",
                         tlc_out="While working on the initial state:\nError: div by 0"),
                ([], ""),
            )

            got_viol = self.got()
            self.assertEqual(fs_judgment.judge(root, "Plain", want_ok, got_viol, 1, {}, mode="simulate")[0], ["result"])

            got_dead = {"result": "deadlock", "violated": None, "exit": 11, "out": "",
                        "trace": [("1: <Initial predicate>", "/\\ x = 0")], "lasso": ([[("x", "0")]], None)}
            self.assertEqual(fs_judgment.judge(root, "Plain", want_ok, got_dead, 1, {}, mode="simulate")[0], ["result"])

            self.assertEqual(
                fs_judgment.judge(root, "NoDeadlockConstrained", want_ok, got_dead, 1, {}, mode="simulate")[0],
                ["result"],
            )

            with patch.object(tracecheck, "check", return_value=("valid", "")) as check:
                self.assertEqual(fs_judgment.judge(root, "Constrained", want_ok, got_dead, 1, {}, mode="simulate")[0], [])
            self.assertTrue(check.call_args.kwargs["simulation"])
            with patch.object(tracecheck, "check", return_value=("invalid", "has enabled step")):
                self.assertEqual(fs_judgment.judge(root, "Constrained", want_ok, got_dead, 1, {}, mode="simulate")[0], ["trace"])

            got_other = self.got(violated="Inv2", trace=[("1: <Initial predicate>", "/\\ x = 1")])
            with patch.object(tracecheck, "check", return_value=("invalid", "not violated")):
                self.assertEqual(fs_judgment.judge(root, "Plain", want_deep_viol, got_other, 1, {}, mode="simulate")[0], ["trace"])
            with patch.object(tracecheck, "check", return_value=("valid", "")):
                self.assertEqual(fs_judgment.judge(root, "Plain", want_deep_viol, got_other, 1, {}, mode="simulate")[0], [])

            got_unnamed_live = {"result": "liveness failure", "violated": None, "exit": 12, "out": "",
                                "trace": [("1: <Initial predicate>", "/\\ x = 0")], "lasso": ([[("x", "0")]], 1)}
            self.assertEqual(
                fs_judgment.judge(root, "LivePlain", {"result": "liveness failure", "violated": "Prop"},
                         got_unnamed_live, 1, {}, mode="simulate")[0],
                ["violated"],
            )

            want_live = {"result": "liveness failure", "violated": "Prop",
                         "trace": [("1: <Initial predicate>", "/\\ x = 0")], "lasso": ([[("x", "0")]], 1)}
            malformed_live_no_loop = {"result": "liveness failure", "violated": "Prop", "exit": 12, "out": "",
                                      "trace": [("1: <Initial predicate>", "/\\ x = 0")], "lasso": ([[("x", "0")]], None)}
            malformed_live_oob = {**malformed_live_no_loop, "lasso": ([[("x", "0")]], 2)}
            malformed_safety_loop = self.got(lasso=([[("x", "0")]], 1))
            malformed_init_prop = {"result": "init property failure", "violated": "P", "exit": 12, "out": "",
                                   "trace": [("1: <Initial predicate>", "/\\ x = 0"), ("2: <A>", "/\\ x = 1")],
                                   "lasso": ([[("x", "0")], [("x", "1")]], None)}
            malformed_empty_trace = {**self.WANT, "out": "", "trace": [], "lasso": ([], None)}
            for bad in (malformed_live_no_loop, malformed_live_oob):
                self.assertEqual(fs_judgment.judge(root, "LivePlain", want_live, bad, 1, {}, mode="simulate")[0], ["trace"])
            for bad in (malformed_safety_loop, malformed_init_prop, malformed_empty_trace):
                self.assertEqual(fs_judgment.judge(root, "Plain", want_deep_viol, bad, 1, {}, mode="simulate")[0], ["trace"])

    def test_run_tlx_records_sim_flag(self):
        seen = set()
        with patch.object(state_runner, "parity_args", side_effect=lambda binary, flags: flags), \
                patch.object(state_runner, "tlx_env", return_value={}), \
                patch.object(state_runner, "tlx_once", return_value={"result": "success", "out": ""}):
            for i in range(64):
                flags, _, _ = state_runner.mode_variant(f"F1_{i}", "simulate")
                got = state_runner.run_tlx("binary", "/nonexistent", "S", "simulate", 60, key=f"F1_{i}")
                self.assertIn(got["sim_flag"], ("-simulate", "-generate"))
                self.assertIn(got["sim_flag"], flags)
                seen.add(got["sim_flag"])
        self.assertEqual(seen, {"-simulate", "-generate"})


class Regressions(unittest.TestCase):
    def test_complete(self):
        for name in fs_artifacts.regression_names():
            for path in (f"{name}.cfg", f"{name}.json", os.path.join("tlc", f"{name}.out")):
                self.assertTrue(os.path.exists(os.path.join(fs_artifacts.SPECS, path)), path)


class Wiring(unittest.TestCase):
    def test_verify_suites(self):
        suites = {s[0]: s for s in verify.SUITES}
        self.assertIn("f", suites["fuzz"][1])
        self.assertNotIn("q", suites["fuzz"][1])
        self.assertEqual(suites["fuzz-campaign"][1], "")
        self.assertIn("rev", suites["fuzz"][3])

    def test_cloud_installs_java_for_fuzzing(self):
        def runs(*argv):
            return cloud_verify.verify_runs_tlc(cloud_verify.parse_args(list(argv)))
        self.assertTrue(runs("--full"))
        self.assertFalse(runs("--quick"))
        self.assertFalse(runs("--full", "--suites", "build,corpus-compile"))
        self.assertTrue(runs("--suites", "build,fuzz-campaign", "--fuzz-minutes", "40"))
        self.assertTrue(runs("--quick", "--then=--suites fuzz"))
        self.assertTrue(runs("--quick", "--then=--full"))
        a = cloud_verify.parse_args(["--suites", "build,fuzz-campaign", "--fuzz-minutes", "40"])
        self.assertEqual(cloud_verify.verify_args(a, "abc", 15)[-2:], ["--fuzz-minutes", "40.0"])


class CampaignBoundaries(unittest.TestCase):
    """Synthetic campaigns only: no checker, Java, build or cloud calls."""

    def args(self, **kw):
        return SimpleNamespace(**{**dict(minutes=0, start=3, count=1, jobs=1, keep=False,
                                        verbose=False, shrink_known=False, shrink=3,
                                        shrink_minutes=2, save=False), **kw})

    def report(self):
        return {"seed": 17, "modes": ["interp"], "specs": [], "findings": [], "stats": {}}

    def test_generation_judgments_and_partial_artifacts(self):
        variants = [("pass", {}, "pass", 0),
                    ("xfail", {"interp": {"diffs": ["result"], "known": ["D-29", "documented"],
                                           "note": "", "tlx": {}}}, "xfail", 0),
                    ("fail", {"compile": {"diffs": ["distinct"], "note": "raw mismatch", "tlx": {}}}, "fail", 1),
                    ("skip", {}, "skip", 0), ("error", {}, "error", 0),
                    ("exception", {}, "error", 0)]
        for status, modes, expected, nfindings in variants:
            with self.subTest(status=status), tempfile.TemporaryDirectory() as work:
                runner = fs_runner.Runner(None, "unused", work)
                def check(spec, directory, selected):
                    self.assertEqual(selected, ["interp"])
                    Path(directory).mkdir()
                    (Path(directory) / "partial.out").write_bytes(b"partial output\n")
                    (Path(directory) / "recover-transient").mkdir()
                    if status == "exception":
                        raise RuntimeError("synthetic interrupted spec")
                    return {"name": spec.name, "features": "synthetic", "status": status,
                            "why": "evidence", "modes": modes, "tlc": {}, "result": "success"}
                report = self.report()
                scratch = Path(work) / "scratch"
                scratch.mkdir()
                with patch.object(runner, "check", side_effect=check), contextlib.redirect_stdout(io.StringIO()):
                    cases, findings = campaign.generate(self.args(), 17, ["interp"], work, runner,
                                                        report, time.time(), str(scratch))
                self.assertEqual([(c.id, c.status) for c in cases], [("gen/F17_3", expected)])
                self.assertEqual(len(findings), nfindings)
                if findings:
                    self.assertEqual((findings[0]["diffs"], findings[0]["note"], findings[0]["interp_ok"]),
                                     (["distinct"], "raw mismatch", True))
                self.assertEqual(len(report["specs"]), 1)
                saved = Path(work) / "specs" / "F17_3"
                self.assertEqual(saved.exists(), status in ("fail", "error", "exception"))
                if saved.exists():
                    self.assertEqual((saved / "partial.out").read_bytes(), b"partial output\n")
                    self.assertFalse((saved / "recover-transient").exists())
                self.assertEqual(list(scratch.iterdir()), [])

    def test_expired_campaign_admits_no_spec(self):
        with tempfile.TemporaryDirectory() as work:
            runner = fs_runner.Runner(None, "unused", work)
            with patch.object(campaign, "SpecGen") as generator, patch.object(runner, "check") as child, \
                 contextlib.redirect_stdout(io.StringIO()):
                cases, findings = campaign.generate(self.args(minutes=1, count=100000000), 17, [], work,
                                                    runner, self.report(), time.time() - 61, work)
                result = finish_cases(cases, [], None)
            generator.assert_not_called()
            child.assert_not_called()
            self.assertEqual((cases, findings), ([], []))
            self.assertNotEqual(result["exit_code"], 0)

    def test_shrink_selection_order_and_signature_quota(self):
        spec = fs_generation.SpecGen(17, 3).spec()
        other = spec.clone()
        other.name = "F17_7"
        third = spec.clone()
        third.name = "F17_11"
        findings = [{"spec": s, "mode": mode, "diffs": ["distinct"], "note": "raw",
                     "tlc": {}, "tlx": {}, "features": "synthetic"}
                    for s, mode in [(spec, "compile"), (other, "interp"), (spec, "paranoid"),
                                    (third, "interp"), (third, "recover")]]
        chosen = []
        def shrink(a, runner, finding, entry, out):
            chosen.append((finding["spec"].name, finding["mode"]))
            return "synthetic"
        report = self.report()
        with patch.object(minimization, "shrink_one", side_effect=shrink), contextlib.redirect_stdout(io.StringIO()):
            minimization.shrink_findings(self.args(jobs=1, shrink=2), None, findings, "unused", report)
        self.assertEqual(chosen, [(other.name, "interp"), (spec.name, "paranoid")])
        self.assertEqual([f["mode"] for f in report["findings"]], ["interp", "interp", "paranoid", "compile", "recover"])

    def test_minimized_timeout_keeps_spec_without_publishing_regression(self):
        import tempfile
        spec = fs_generation.SpecGen(17, 3).spec()
        finding = {"spec": spec, "mode": "interp", "diffs": ["distinct"]}
        with tempfile.TemporaryDirectory() as work:
            with patch.object(minimization.Shrinker, "run", return_value=spec), \
                 patch.object(minimization, "run_tlc", return_value=(None, -1, 60)), \
                 patch.object(minimization, "run_tlx") as child, \
                 patch.object(minimization, "save_regression") as save:
                entry = {}
                text = minimization.shrink_one(self.args(save=True), None, finding, entry, work)
            directory = Path(work) / "findings" / "F17_3_interp"
            self.assertIn("TLC timed out", text)
            self.assertTrue((directory / "F17_3_interp.tla").is_file())
            self.assertFalse((directory / "finding.json").exists())
            self.assertNotIn("shrunk", entry)
            self.assertEqual(list(Path(work).glob("shrink-*")), [])
            child.assert_not_called()
            save.assert_not_called()

    def test_saved_artifact_and_report_bytes(self):
        with tempfile.TemporaryDirectory() as work:
            src, dest = Path(work) / "src", Path(work) / "saved"
            spec = fs_generation.SpecGen(17, 3).spec()
            fs_render.write_spec(str(src), spec)
            raw = f"{src} 2026-10-08 12:34:56 [pid: 123]\n"
            (src / "tlc.out").write_text(raw)
            finding = {"variant": "fixed-key", "diffs": ["result", "distinct"]}
            artifacts.save_regression(str(src), spec.name, finding, str(dest))
            for name in fs_render.spec_files(str(src), spec.name):
                self.assertEqual((src / name).read_bytes(), (dest / name).read_bytes())
            self.assertEqual((dest / "tlc" / (spec.name + ".out")).read_bytes(), b"<dir> <date> [pid: <pid>]\n")
            self.assertEqual((dest / (spec.name + ".json")).read_bytes(),
                             (json.dumps(finding, indent=1, sort_keys=True) + "\n").encode())
            report = self.report()
            report["specs"] = [{"name": spec.name, "status": "error", "why": "interrupted", "tlc": None}]
            cases = [CaseResult("gen/" + spec.name, "error", {"message": "interrupted"})]
            artifacts.write_report(work, report, cases)
            self.assertEqual((Path(work) / "report.json").read_bytes(),
                             json.dumps(report, indent=1, sort_keys=True, default=str).encode())
            self.assertIn(b"1 errors", (Path(work) / "report.md").read_bytes())
            self.assertIn(b"0 pass, 1 failing, 0 known", (Path(work) / "report.md").read_bytes())


class FailClosedJudgmentAndReplay(unittest.TestCase):
    """Fail-closed trace/startup judgments and shared Runner verdicts (HARNESS-01/11)."""

    def test_structural_trace_defects_fail_non_racing_judge(self):
        want = {"result": "safety failure", "violated": "Inv", "distinct": 5, "generated": 5,
                "depth": 2, "exit": 12}
        empty = {**want, "out": "", "trace": [], "lasso": ([], None)}
        self.assertEqual(fs_judgment.judge("", "S", want, empty, 1, {})[0], ["trace"])
        success = {"result": "success", "distinct": 5, "generated": 5, "depth": 2, "exit": 0}
        self.assertIn("trace", fs_judgment.judge("", "S", success, empty, 1, {})[0])
        live_want = {"result": "liveness failure", "violated": "Prop", "distinct": 5, "generated": 5,
                     "depth": 2, "exit": 12}
        loopless = {**live_want, "out": "", "trace": [("1: <Init>", "/\\ x = 0")],
                    "lasso": ([[("x", "0")]], None)}
        self.assertEqual(fs_judgment.judge("", "S", live_want, loopless, 1, {})[0], ["trace"])
        prop_want = {"result": "property failure", "violated": "AP", "distinct": 5, "generated": 5,
                     "depth": 2, "exit": 12}
        one_state = {**prop_want, "out": "", "trace": [("1: <Init>", "/\\ x = 0")],
                     "lasso": ([[("x", "0")]], None)}
        self.assertEqual(fs_judgment.judge("", "S", prop_want, one_state, 1, {})[0], ["trace"])
        with tempfile.TemporaryDirectory() as root:
            with open(os.path.join(root, "S.cfg"), "w") as f:
                f.write("INIT Init\nNEXT Next\nINVARIANT Inv\n")
            missing = {**want, "out": "",
                       "trace": [("1: <Init>", "/\\ x = 0"), ("2: <Next>", "/\\ y = 1")],
                       "lasso": ([[("x", "0")], [("y", "1")]], None)}
            self.assertEqual(fs_judgment.judge(root, "S", want, missing, 1, {})[0], ["trace"])

    def test_judge_simulation_structural_startup_and_pre_init_guards(self):
        with tempfile.TemporaryDirectory() as root:
            with open(os.path.join(root, "S.cfg"), "w") as f:
                f.write("SPECIFICATION Spec\nPROPERTY AP\n")
            want = {"result": "property failure", "violated": "AP", "distinct": 5, "generated": 5,
                    "depth": 2, "exit": 12}
            one_state = {**want, "out": "", "trace": [("1: <Init>", "/\\ x = 0")],
                         "lasso": ([[("x", "0")]], None)}
            self.assertEqual(fs_judgment.judge(root, "S", want, one_state, 1, {}, mode="simulate")[0], ["trace"])
        bfs = {"result": "safety failure", "violated": "Inv", "distinct": 3, "generated": 5,
               "depth": 2, "exit": 12}
        startup = {"result": "error", "error_class": "config", "exit": 151,
                   "out": "Error: The view function View cannot be a constant.\n"}
        self.assertEqual(fs_judgment.judge("", "S", bfs, startup, 1, {}, mode="simulate")[0], ["result"])
        explored = {"result": "error", "error_class": "runtime", "pre_init": False,
                    "distinct": 1, "generated": 1, "depth": 1, "exit": 75}
        pre = {"result": "error", "error_class": "runtime", "pre_init": True, "exit": 75}
        self.assertEqual(fs_judgment.judge("", "S", explored, pre, 1, {}, mode="simulate")[0], ["pre_init"])

    def test_default_mode_judge_uses_must_fresh_alloc_flag(self):
        fresh_out = (
            "Optimizations: symmetry Permutations(S) (certificate generated; safety checks only).\n"
            "Lean output: /tmp/Optimization.lean (not verified; parametric fresh-slot allocator "
            "orbit-symmetry rule-IR certificate; lowering, totality, group closure and runtime remain trusted).\n"
            "Model checking completed. No error has been found.\n"
            "10 states generated, 3 distinct states found, 0 states left on queue (symmetry-reduced).\n"
            "The depth of the complete state graph search is 2.\n")
        want = {"result": "success", "distinct": 10, "generated": 20, "depth": 3, "exit": 0}
        got = tracecheck.must(fresh_out, 0)
        self.assertTrue(got["fresh_alloc_symmetry"])
        self.assertEqual(fs_judgment.judge("", "S", want, got, 1, {}, mode="default"), ([], ""))
        equiv_out = fresh_out.replace(
            "parametric fresh-slot allocator orbit-symmetry rule-IR certificate",
            "parametric equivariant-symmetry rule-IR certificate")
        equiv = tracecheck.must(equiv_out, 0)
        self.assertFalse(equiv["fresh_alloc_symmetry"])
        self.assertIn("depth", fs_judgment.judge("", "S", want, equiv, 1, {}, mode="default")[0])

    def test_paranoid_markers_and_panic_exit_are_rejected(self):
        want = {"result": "success", "distinct": 2, "generated": 2, "depth": 1, "exit": 0}
        sym = {"result": "error", "exit": 101, "out": "TLX_SYMMETRY_PARANOID: mismatch\n"}
        self.assertEqual(fs_judgment.judge("", "S", want, sym, 1, {})[0], ["paranoid"])
        panic = {"result": "error", "exit": 101, "out": "Error: internal panic\n"}
        self.assertEqual(fs_judgment.judge("", "S", want, panic, 1, {})[0], ["crash"])

    def test_several_workers_names_none_fails_cleanly(self):
        with tempfile.TemporaryDirectory() as root:
            with open(os.path.join(root, "S.cfg"), "w") as f:
                f.write("SPECIFICATION Spec\nINVARIANT Inv\n")
            runner = fs_runner.Runner(None, "tlx", root)
            want = {"result": "safety failure", "violated": "Inv", "distinct": 5, "generated": 5,
                    "depth": 2, "exit": 12}
            got = {**want, "violated": None, "lasso": ([[("x", "0")]], None)}
            diffs, note = runner.several_workers(root, "S", want, got, 4, ["result"], "")
            self.assertIn("result", diffs)
            self.assertNotIn("TypeError", note)

    def test_mode_verdict_tier_exit_only_for_one_worker(self):
        runner = fs_runner.Runner(None, "tlx", "/nonexistent")
        want = {"result": "safety failure", "violated": "Inv", "distinct": 5, "generated": 5,
                "depth": 2, "exit": 12, "trace": [("1: <Init>", "/\\ x = 0")],
                "lasso": ([[("x", "0")]], None)}
        got = {**want, "exit": 11}
        self.assertEqual(runner.mode_verdict("", "S", want, got, mode="recover", workers=4, first=want)[0], [])
        err = {"result": "error", "error_class": "runtime", "pre_init": False, "distinct": 1,
               "generated": 1, "depth": 1, "exit": 75}
        compiled = {**err, "exit": 76}
        self.assertIn("exit", runner.mode_verdict("", "S", err, compiled, mode="compile", workers=1,
                                                  first=err)[0])

    def test_shrinker_and_replay_reproduce_compile_exit_mismatch(self):
        spec = fs_generation.SpecGen(17, 3).spec()
        interp = {"result": "error", "error_class": "runtime", "pre_init": False, "distinct": 1,
                  "generated": 1, "depth": 1, "exit": 75, "out": "Error: boom\n",
                  "trace": [], "lasso": ([], None)}
        compiled = {**interp, "exit": 76}
        finding = {"mode": "compile", "diffs": ["exit"], "interp_ok": True}
        with tempfile.TemporaryDirectory() as work, \
                patch.object(fs_minimization, "run_tlx", side_effect=[interp, compiled]):
            shrinker = fs_minimization.Shrinker(fs_runner.Runner(None, "tlx", work), finding, spec,
                                                work, time.time() + 60)
            self.assertTrue(shrinker.reproduces(spec))

        from modelcheck.fuzz_spec import replay as fs_replay
        with tempfile.TemporaryDirectory() as work:
            saved = os.path.join(work, "saved")
            fs_render.write_spec(saved, spec)
            os.makedirs(os.path.join(saved, "tlc"), exist_ok=True)
            with open(os.path.join(saved, "tlc", spec.name + ".out"), "w") as f:
                f.write("Error: division by zero.\n"
                        "1 states generated, 1 distinct states found, 0 states left on queue.\n")
            runner = fs_runner.Runner(None, "tlx", work)
            with patch.object(fs_artifacts, "SPECS", saved), \
                    patch.object(fs_artifacts, "VALIDATED", os.path.join(saved, "tlc", "validated.json")), \
                    patch.object(fs_replay, "run_tlx", side_effect=[interp, compiled]):
                cases = fs_replay.replay(runner, [spec.name], ["compile"], work)
            self.assertEqual(cases[0].status, "fail")
            self.assertIn("exit", cases[0].details["differs"])


@unittest.skipUnless(tracecheck.java_available(), "no java")
class SimulationTraceIntegration(unittest.TestCase):
    """Judge + tracecheck end to end against pinned TLC for simulation semantics."""

    @staticmethod
    def write(d, tla, cfg):
        with open(os.path.join(d, "S.tla"), "w") as f:
            f.write(tla)
        with open(os.path.join(d, "S.cfg"), "w") as f:
            f.write(cfg)

    def test_constraints_accept_final_violation_and_reject_intermediate(self):
        tla = """---- MODULE S ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == x' = x + 1 /\\ y' \\in {0, 1}
Spec == Init /\\ [][Next]_<<x, y>>
Inv == x < 2
AP == [][x' = x]_<<x, y>>
C == y = 0
AC == y' = 0
====
"""
        good = [[("x", "0"), ("y", "0")], [("x", "1"), ("y", "0")], [("x", "2"), ("y", "1")]]
        bad = [[("x", "0"), ("y", "0")], [("x", "1"), ("y", "1")], [("x", "2"), ("y", "0")]]
        want_ok = {"result": "success", "distinct": 10, "generated": 20, "depth": 4, "exit": 0}
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as root:
            cases = (
                ("safety failure", "Inv", "CONSTRAINT C\n"),
                ("property failure", "AP", "PROPERTY AP\nACTION_CONSTRAINT AC\n"),
            )
            for kind, name, extra in cases:
                self.write(root, tla, "SPECIFICATION Spec\nINVARIANT Inv\n" + extra)
                for states, verdict in ((good, []), (bad, ["trace"])):
                    self.write(root, tla, "SPECIFICATION Spec\nINVARIANT Inv\n" + extra)
                    got = {"result": kind, "violated": name, "exit": 12, "out": "",
                           "lasso": (states, None), "trace": [("1:", "/\\ x = %s" % states[0][0][1])]}
                    diffs, note = fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate")
                    self.assertEqual(diffs, verdict, (kind, states, note))

    def test_view_and_symmetry_accept_concrete_trace_and_reject_unreachable(self):
        tla = """---- MODULE S ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == x' = x + 1 /\\ y' = y
Spec == Init /\\ [][Next]_<<x, y>>
Inv == x = 0
View == x
Sym == {}
====
"""
        good = [[("x", "0"), ("y", "0")], [("x", "1"), ("y", "0")]]
        bad = [[("x", "0"), ("y", "0")], [("x", "2"), ("y", "0")]]
        want_ok = {"result": "success", "distinct": 10, "generated": 20, "depth": 4, "exit": 0}
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as root:
            for spec in ("VIEW View\n", "SYMMETRY Sym\n"):
                cfg = "SPECIFICATION Spec\nINVARIANT Inv\n" + spec
                self.write(root, tla, cfg)
                for states, verdict in ((good, []), (bad, ["trace"])):
                    got = {"result": "safety failure", "violated": "Inv", "exit": 12, "out": "",
                           "lasso": (states, None), "trace": [("1:", "/\\ x = %s" % states[0][0][1])]}
                    diffs, note = fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate")
                    self.assertEqual(diffs, verdict, (spec, states, note))
            # A BFS-success spec without VIEW/SYMMETRY/CONSTRAINT still rejects up front.
            self.write(root, tla, "SPECIFICATION Spec\nINVARIANT Inv\n")
            got = {"result": "safety failure", "violated": "Inv", "exit": 12, "out": "",
                   "lasso": (good, None), "trace": [("1:", "/\\ x = 0")]}
            self.assertEqual(fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate")[0],
                             ["result"])

    def test_generate_oracle_against_pinned_tlc(self):
        variants = {
            "direct CASE": "Next == CASE x = 0 -> x' = 1 [] OTHER -> x' = 0",
            "function-lambda CASE": ("Next == ([f \\in {1} |-> (f = 1 \\/ "
                                     "(CASE x = 0 -> TRUE [] OTHER -> FALSE))])[1] /\\ x' = 1 - x"),
        }
        want_ok = {"result": "success", "distinct": 10, "generated": 20, "depth": 4, "exit": 0}
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as root:
            for label, decl in variants.items():
                tla = ("---- MODULE S ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\n"
                       + decl + "\nSpec == Init /\\ [][Next]_x\n====\n")
                self.write(root, tla, "SPECIFICATION Spec\n")
                out, rc, _ = state_runner.run_tlc(
                    root, "S", timeout=60, extra_args=("-generate", "num=24", "-depth", "16", "-seed", "1"))
                self.assertIsNotNone(out)
                got = tracecheck.must(out, rc)
                got["out"], got["sim_flag"] = out, "-generate"
                self.assertEqual(got["result"], "error", label)
                self.assertIn("Probabilistic evaluation", out, label)
                diffs, note = fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate",
                                                tlc_generate=state_runner.run_tlc)
                self.assertEqual(diffs, [], label)
                self.assertIn("confirmed by TLC -generate oracle", note)
            tla = ("---- MODULE S ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\n"
                   "Next == x' = 1 - x\nSpec == Init /\\ [][Next]_x\n====\n")
            self.write(root, tla, "SPECIFICATION Spec\n")
            got = {"result": "error", "exit": 75, "out": "Error: Probabilistic evaluation of CASE yet.\n",
                   "error_class": "runtime", "pre_init": False, "sim_flag": "-generate"}
            diffs, _ = fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate",
                                         tlc_generate=state_runner.run_tlc)
            self.assertEqual(diffs, ["result"])

    def test_scoped_action_guard_and_judge_negative_control(self):
        tla = """---- MODULE S ----
EXTENDS Integers
VARIABLES x
ActFn[i \\in 1..2] == i
Init == x = 0
Crash == ActFn[3] = 3 /\\ x' = x
Branch == IF x = 0 THEN x' = 1 ELSE x' = 0 \\/ x' = 2
Next == Crash \\/ Branch
Spec == Init /\\ [][Next]_x
Inv == x = 0
C == x >= 0
====
"""
        cfg = "SPECIFICATION Spec\nINVARIANT Inv\nCONSTRAINT C\n"
        want_ok = {"result": "success", "distinct": 2, "generated": 2, "depth": 1, "exit": 0}
        nested = tla.replace(
            "Next == Crash \\/ Branch",
            "Next ==\n"
            "    \\/ Crash\n"
            "    \\/ /\\ x = 1\n"
            "       /\\ x' = 1 \\/ x' = 2\n"
            "    \\/ x' = 1")
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as root:
            for label, module in (("inline", tla), ("nested-bullet", nested)):
                self.write(root, module, cfg)
                for states, verdict in (([[("x", "0")], [("x", "1")]], []),
                                        ([[("x", "0")], [("x", "2")]], ["trace"])):
                    got = {"result": "safety failure", "violated": "Inv", "exit": 12, "out": "",
                           "lasso": (states, None), "trace": [("1:", "/\\ x = 0")]}
                    diffs, note = fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate")
                    self.assertEqual(diffs, verdict, (label, note))

    def test_simulation_liveness_enforces_constraints_and_action_constraints(self):
        tla = """---- MODULE S ----
EXTENDS Integers
VARIABLES x
Init == x \\in {0, 1}
Next == x' = 1 - x
Spec == Init /\\ [][Next]_x
Live == []<>(x = 0)
C == x = 0
AC == x' = x
====
"""
        want_ok = {"result": "success", "distinct": 2, "generated": 2, "depth": 1, "exit": 0}
        cases = (
            ([[("x", "1")]], "CONSTRAINT C\n"),                 # initial state fails C
            ([[("x", "0")], [("x", "1")]], "CONSTRAINT C\n"),    # walk step fails C'
            ([[("x", "0")], [("x", "1")]], "ACTION_CONSTRAINT AC\n"),  # walk step fails AC
        )
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as root:
            for states, extra in cases:
                self.write(root, tla, "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n" + extra)
                got = {"result": "liveness failure", "violated": "Live", "exit": 13, "out": "",
                       "lasso": (states, "stutter"), "trace": [("1:", "/\\ x = %s" % states[0][0][1])]}
                diffs, note = fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate")
                self.assertEqual(diffs, ["trace"], (states, extra, note))

    def test_simulation_liveness_return_edge_checks_action_constraint(self):
        base = """---- MODULE S ----
EXTENDS Integers
VARIABLES x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\\ [][Next]_x
AC == %s
Live == (<>[](x = 1)) \\/ (<>[](x = 0))
====
"""
        cfg = ("SPECIFICATION Spec\nPROPERTY Live\nACTION_CONSTRAINT AC\n"
               "CHECK_DEADLOCK FALSE\n")
        states = [[("x", "0")], [("x", "1")]]
        want_ok = {"result": "success", "distinct": 2, "generated": 2, "depth": 2, "exit": 0}
        got = {"result": "liveness failure", "violated": "Live", "exit": 13, "out": "",
               "lasso": (states, 1), "trace": [("1:", "/\\ x = 0")]}
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as root:
            # The non-stuttering closing edge 1 -> 0 violates AC == x' = 1.
            self.write(root, base % "x' = 1", cfg)
            diffs, note = fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate")
            self.assertEqual(diffs, ["trace"], note)
            # An allowed cycle with the same lasso and a satisfied AC validates.
            self.write(root, base % "x' # x", cfg)
            diffs, note = fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate")
            self.assertEqual(diffs, [], note)

    def test_configured_operator_overrides_remain_opaque_for_judge(self):
        base = """---- MODULE S ----
EXTENDS Integers
VARIABLES x
ActFn[i \\in 1..2] == i
Init == x = 0
Crash == ActFn[3] = 3 /\\ x' = x
Good == x' = 1
Old == x' = 2
%s
Spec == Init /\\ [][Next]_x
Inv == x = 0
C == x >= 0
====
"""
        cfg = "CONSTANT Old <- Good\nSPECIFICATION Spec\nINVARIANT Inv\nCONSTRAINT C\n"
        want_ok = {"result": "success", "distinct": 1, "generated": 2, "depth": 2, "exit": 0}
        variants = (("direct", "Next == Crash \\/ Old"),
                    ("wrapped", "Wrap == Old\nNext == Crash \\/ Wrap"))
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as root:
            for label, decl in variants:
                self.write(root, base % decl, cfg)
                for states, verdict in (([[("x", "0")], [("x", "1")]], []),
                                        ([[("x", "0")], [("x", "2")]], ["trace"])):
                    got = {"result": "safety failure", "violated": "Inv", "exit": 12, "out": "",
                           "lasso": (states, None), "trace": [("1:", "/\\ x = 0")]}
                    diffs, note = fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate")
                    self.assertEqual(diffs, verdict, (label, states, note))

    def test_same_line_first_bullet_layout_for_judge(self):
        tla = """---- MODULE S ----
EXTENDS Integers
VARIABLES x
ActFn[i \\in 1..2] == i
Init == x = 0
Crash == ActFn[3] = 3 /\\ x' = x
Good == x' = 1
Next == \\/ Crash
        \\/ Good
Spec == Init /\\ [][Next]_x
Inv == x = 0
C == x >= 0
====
"""
        cfg = "SPECIFICATION Spec\nINVARIANT Inv\nCONSTRAINT C\n"
        want_ok = {"result": "success", "distinct": 1, "generated": 2, "depth": 2, "exit": 0}
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as root:
            self.write(root, tla, cfg)
            for states, verdict in (([[("x", "0")], [("x", "1")]], []),
                                    ([[("x", "0")], [("x", "2")]], ["trace"])):
                got = {"result": "safety failure", "violated": "Inv", "exit": 12, "out": "",
                       "lasso": (states, None), "trace": [("1:", "/\\ x = 0")]}
                diffs, note = fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate")
                self.assertEqual(diffs, verdict, (states, note))

    def test_property_alias_wrapper_is_resolved_and_unchecked_is_rejected(self):
        base = """---- MODULE S ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1
Spec == Init /\\ [][Next]_x
Prop == %s
AP == Prop
C == x = 0
====
"""
        cfg = "SPECIFICATION Spec\nPROPERTY AP\nCONSTRAINT C\n"
        want_ok = {"result": "success", "distinct": 1, "generated": 1, "depth": 1, "exit": 0}
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as root:
            # The wrapper resolves, and the spoofed transition violates Next.
            self.write(root, base % "[][x' = 1]_x", cfg)
            got = {"result": "property failure", "violated": "AP", "exit": 13, "out": "",
                   "lasso": ([[("x", "0")], [("x", "2")]], None), "trace": [("1:", "/\\ x = 0")]}
            diffs, note = fs_judgment.judge(root, "S", want_ok, got, 1, {}, mode="simulate")
            self.assertEqual(diffs, ["trace"], note)
            # A genuine action-property violation through the same alias validates.
            self.write(root, base % "[][x' = 2]_x", cfg)
            valid = {**got, "lasso": ([[("x", "0")], [("x", "1")]], None)}
            diffs, note = fs_judgment.judge(root, "S", want_ok, valid, 1, {}, mode="simulate")
            self.assertEqual(diffs, [], note)


if __name__ == "__main__":
    unittest.main()
