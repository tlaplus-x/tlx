"""Boundary tests for the expression fuzzing library (no java or tlx needed).

``scripts/fuzz_expr.py`` is a thin shim that re-exports the
``scripts/modelcheck/fuzz_expr`` package, where the library lives one module per
responsibility: ``exprtypes``/``node`` (the expression language), ``generation``,
``hetero``, ``shrink``, ``render``/``serializer`` (text), ``runner`` (TLC and
tlx) and ``campaign`` (the loop and the CLI). These tests pin the boundary the
move created: the surface the callers rely on, the public signatures, the
deterministic generation stream and its JSON round-trip, the ordering of shrink
candidates, the ``--show`` CLI and the replay path that rebuilds a recorded
finding from its JSON.
"""
import contextlib
import inspect
import io
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from modelcheck.fuzz_expr import generation as fx_generation, hetero as fx_hetero, shrink as fx_shrink
from modelcheck.fuzz_expr import campaign as fx_campaign
from modelcheck.fuzz_expr.campaign import main as campaign_main
from modelcheck.fuzz_expr.generation import Gen
from modelcheck.fuzz_expr.hetero import heterogeneous
from modelcheck.fuzz_expr.node import EXTENDS, Node, node_from_json
from modelcheck.fuzz_expr.runner import Runner
from modelcheck.fuzz_expr.serializer import classify
from modelcheck.fuzz_expr.shrink import shrink_candidates
try:
    from tests.test_fuzz_spec_boundaries import run_engine_controls
except ModuleNotFoundError:
    from test_fuzz_spec_boundaries import run_engine_controls


ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SEEDS = (1, 17, 2026)


def stream(seed, count=120):
    g = Gen(random.Random(seed))
    return [g.top() for _ in range(count)]


class ModuleSurface(unittest.TestCase):
    def test_public_signatures_are_unchanged(self):
        def params(func):
            return list(inspect.signature(func).parameters)

        self.assertEqual(params(Gen.__init__), ["self", "rng", "p_unsafe", "p_confuse"])
        self.assertEqual(inspect.signature(Gen.__init__).parameters["p_unsafe"].default, 0.06)
        self.assertEqual(inspect.signature(Gen.__init__).parameters["p_confuse"].default, 0.012)
        self.assertEqual(params(Node.__init__),
                         ["self", "parts", "kids", "ty", "binds", "lit", "svals", "ref", "tag"])
        self.assertEqual(params(Runner.__init__), ["self", "args", "work", "binary"])
        self.assertEqual(params(classify), ["tlc", "tlx"])
        self.assertEqual(params(heterogeneous), ["g", "index", "state"])
        self.assertEqual(params(shrink_candidates), ["root", "rng"])

    def test_entrypoint_exposes_the_campaign_main(self):
        self.assertTrue(callable(campaign_main))


class Generation(unittest.TestCase):
    def test_same_seed_gives_the_same_expression_stream(self):
        for seed in SEEDS:
            first, second = stream(seed), stream(seed)
            self.assertEqual([n.render() for n in first], [n.render() for n in second])
            self.assertEqual([n.to_json() for n in first], [n.to_json() for n in second])
        self.assertNotEqual([n.render() for n in stream(1)], [n.render() for n in stream(2)])

    def test_json_round_trip_preserves_render_type_free_and_size(self):
        for seed in SEEDS:
            for n in stream(seed):
                back = node_from_json(n.to_json())
                self.assertEqual(back.render(), n.render())
                self.assertEqual(back.ty, n.ty)
                self.assertEqual(back.free, n.free)
                self.assertEqual(back.size(), n.size())

    def test_rendered_nodes_reparse_as_expression_atoms(self):
        for seed in SEEDS:
            for n in stream(seed):
                text = n.render()
                self.assertTrue(text)
                self.assertEqual(text.count("("), text.count(")"))
                self.assertEqual(text.count("["), text.count("]"))
                self.assertEqual(text.count("{"), text.count("}"))


class Shrinking(unittest.TestCase):
    def test_candidates_are_smaller_unique_and_ordered_smallest_first(self):
        for seed in SEEDS:
            g = Gen(random.Random(seed))
            for i in range(30):
                n = g.top()
                cands = shrink_candidates(n, random.Random(seed * 1000 + i))
                sizes = [c.size() for c in cands]
                self.assertEqual(sizes, sorted(sizes))
                self.assertTrue(all(s < n.size() for s in sizes), (n.size(), sizes))
                self.assertEqual(len({c.render() for c in cands}), len(cands))

    def test_shrinking_is_deterministic_for_a_seed(self):
        for seed in SEEDS:
            n = Gen(random.Random(seed)).top()
            self.assertEqual([c.render() for c in shrink_candidates(n, random.Random(7))],
                             [c.render() for c in shrink_candidates(n, random.Random(7))])


class AdversarialProbes(unittest.TestCase):
    """The dedicated KeepLazy, totality/hoisting and value-parity probes.

    All non-heterogeneous families share the two adversarial residues beside
    the heterogeneous quota, leaving 7/12 of the expression stream random. A
    bounded seeded sweep reaches every family and variant; each rendered node
    keeps the evaluator's JSON/shrinker contracts (HARNESS-11, CODE-14).
    """

    FAMILIES = ("infinite_fn_isfiniteset", "nested_poisoned_fold", "keep_lazy_defer",
                "totality_and_hoist", "value_parity")

    def stream(self, seed, n=360):
        g = Gen(random.Random(seed))
        return [g.top() for _ in range(n)]

    def probe_tag(self, n):
        return n.tag.split(":", 1)[0]

    def test_slots_and_every_variant_are_emitted(self):
        for seed in SEEDS:
            cases = self.stream(seed)
            probe_indices = {i for i, n in enumerate(cases) if self.probe_tag(n) in self.FAMILIES}
            self.assertEqual(probe_indices,
                             set(range(fx_hetero.ADVERSARIAL_OFFSET, len(cases),
                                       fx_hetero.ADVERSARIAL_EVERY)), seed)
            mixed_indices = {i for i, n in enumerate(cases) if n.tag.startswith("heterogeneous:")}
            self.assertEqual(mixed_indices, set(range(0, len(cases), fx_hetero.HETERO_EVERY)), seed)
            self.assertFalse(probe_indices & mixed_indices)
            random_share = (len(cases) - len(probe_indices) - len(mixed_indices)) / len(cases)
            self.assertGreaterEqual(random_share, 0.55, seed)
            by_family = {f: {n.tag.split(":", 1)[1] for n in cases if self.probe_tag(n) == f}
                         for f in self.FAMILIES}
            self.assertEqual(by_family["infinite_fn_isfiniteset"], set(fx_hetero.INFINITE_VARIANTS))
            self.assertEqual(by_family["nested_poisoned_fold"], set(fx_hetero.POISON_FORMS))
            self.assertEqual(by_family["keep_lazy_defer"], set(fx_hetero.KEEP_LAZY_VARIANTS))
            self.assertEqual(by_family["totality_and_hoist"], set(fx_hetero.TOTALITY_VARIANTS))
            self.assertEqual(by_family["value_parity"], set(fx_hetero.VALUE_PARITY_VARIANTS))
            self.assertEqual([(n.render(), n.tag, n.ty, n.free) for n in cases],
                             [(n.render(), n.tag, n.ty, n.free) for n in self.stream(seed)])

    def test_rendered_nodes_cover_templates_and_stay_balanced(self):
        cases = self.stream(17)
        keep = "\n".join(n.render() for n in cases if n.tag.startswith("keep_lazy_defer:"))
        for token in ("LET Wrap(a, b) ==", "1 \\div 0", "<<>>[1]", '1 = "a"',
                      "Cardinality([Int -> {1, 2}])",
                      "[k \\in {1, 2} |-> CASE k = 1 -> 10]",
                      "Strict(f) == (f = f)", "F[1] + F[1] + G[1] + G[1]", ")[1]",
                      "RECURSIVE R(_)", '(R(7))[\"b\"]'):
            self.assertIn(token, keep, token)
        total = "\n".join(n.render() for n in cases if n.tag.startswith("totality_and_hoist:"))
        for token in ("\\A x \\in ", " y \\in [Int -> {1}]", "({1} \\X [Int -> {1}])",
                      "[a : {1}, b : [Int -> {1}]]", "\\E x \\in 1..0, y \\in [Nat -> {0, 1}]",
                      "{y \\in ", "IF y = ", "(10 \\div (y - ", "\\E x \\in {0} : (10 \\div x)",
                      "CHOOSE x \\in {1, 2} : (x = 3)",
                      "(LET v == 0 Helper == 10 \\div v IN (v = 0) \\/ (Helper > 1))",
                      "{y \\in Nat :"):
            self.assertIn(token, total, token)
        parity = "\n".join(n.render() for n in cases if n.tag.startswith("value_parity:"))
        for token in ("R(<<TRUE>>, {{<<F>>}})[1]", "IF t = t THEN <<TRUE>> ELSE <<FALSE>>",
                      "\\subseteq", "SUBSET {k \\in SUBSET {", "([k \\in ",
                      ']).b)[1] = 42', "ELSE 1 \\div 0]).b)[1] = 42",
                      "ELSE <<0>>]).b)[1] = 42", '[a |-> {', ', "s"}, b |-> 42]).b',
                      "<<>> \\in Seq(42)", "[a |-> 1] \\in [z : 42]",
                      "LET v == 0 IN LET L == 10 \\div v",
                      "LET Bad == <<1 \\div 0>>", "[<<>> EXCEPT ![1] = Bad[1]]"):
            self.assertIn(token, parity, token)
        for n in cases:
            if self.probe_tag(n) not in self.FAMILIES:
                continue
            text = n.render()
            self.assertEqual(text.count("("), text.count(")"), n.tag)
            self.assertEqual(text.count("["), text.count("]"), n.tag)
            self.assertEqual(text.count("{"), text.count("}"), n.tag)
            self.assertEqual(text.count("<<"), text.count(">>"), n.tag)

    def test_json_roundtrip_and_shrinking_cover_every_new_variant(self):
        seen = set()
        for n in self.stream(17):
            if self.probe_tag(n) not in self.FAMILIES:
                continue
            seen.add(n.tag)
            back = node_from_json(n.to_json())
            self.assertEqual((back.render(), back.ty, back.tag, back.free),
                             (n.render(), n.ty, n.tag, n.free))
            first = [c.render() for c in shrink_candidates(n, random.Random(0))]
            second = [c.render() for c in shrink_candidates(n, random.Random(0))]
            self.assertTrue(first, n.tag)
            self.assertEqual(first, second, n.tag)
            self.assertTrue(all(c.size() < n.size() for c in shrink_candidates(n, random.Random(0))), n.tag)
        expected = {
            "infinite_fn_isfiniteset": set(fx_hetero.INFINITE_VARIANTS),
            "nested_poisoned_fold": set(fx_hetero.POISON_FORMS),
            "keep_lazy_defer": set(fx_hetero.KEEP_LAZY_VARIANTS),
            "totality_and_hoist": set(fx_hetero.TOTALITY_VARIANTS),
            "value_parity": set(fx_hetero.VALUE_PARITY_VARIANTS),
        }
        self.assertEqual(seen, {f"{fam}:{v}" for fam, vs in expected.items() for v in vs})

    def test_card_and_strict_keep_lazy_controls_are_not_vacuous(self):
        nodes = {n.tag.split(":", 1)[1]: n for n in self.stream(17) if n.tag.startswith("keep_lazy_defer:")}
        receiver, strict = nodes["card_receiver"], nodes["card_strict"]
        self.assertIn("Cardinality([Int -> {1, 2}])", receiver.render())
        self.assertIn("Cardinality([Int -> {1, 2}])", strict.render())
        self.assertTrue(receiver.render().endswith(")[1]))"), receiver.render())
        self.assertNotIn(")[1]", strict.render())
        self.assertNotIn(")[1]", nodes["div_strict"].render())
        self.assertIn("CASE k = 1 -> 10", nodes["lazy_fn_both"].render())
        self.assertIn("Strict(Wrap(", nodes["lazy_fn_both"].render())

    def test_engine_receiver_and_strict_controls_are_non_vacuous(self):
        g = Gen(random.Random(17))
        nodes = {n.tag: n for n in (g.top() for _ in range(360))}
        cases_spec = (
            ("keep_lazy_defer:card_receiver", None),
            ("keep_lazy_defer:div_receiver", None),
            ("keep_lazy_defer:oob_receiver", None),
            ("keep_lazy_defer:cmp_receiver", None),
            ("keep_lazy_defer:rec_receiver", None),
            ("value_parity:lazy_fcn_field_total", None),
            ("keep_lazy_defer:card_strict", "Attempted to compute the number of elements in the overridden value Int."),
            ("keep_lazy_defer:div_strict", "The second argument of \\div is 0."),
            ("keep_lazy_defer:oob_strict", "Attempted to access index 1 of tuple"),
            ("keep_lazy_defer:cmp_strict", "Attempted to check equality of integer 1 with non-integer"),
            ("keep_lazy_defer:lazy_fn_both", "Attempted to evaluate a CASE with no conditions true."),
            ("value_parity:lazy_fcn_field", "The second argument of \\div is 0."),
        )
        cases = []
        with tempfile.TemporaryDirectory() as work:
            for tag, expected in cases_spec:
                node = nodes[tag]
                name = "E_" + re.sub(r"\W+", "_", tag)
                tla = (f"---- MODULE {name} ----\nEXTENDS {EXTENDS}\nVARIABLE r\n"
                       f"Init == r = 0\nNext == r' = ({node.render()})\n"
                       f"Spec == Init /\\ [][Next]_r\n====\n")
                cfg = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n"
                d = os.path.join(work, name)
                os.makedirs(d)
                with open(os.path.join(d, name + ".tla"), "w") as f:
                    f.write(tla)
                with open(os.path.join(d, name + ".cfg"), "w") as f:
                    f.write(cfg)
                cases.append((tag, d, name, expected))
            run_engine_controls(self, cases)

    def test_totality_hoist_children_are_liftable_state_variables(self):
        probes = [n for n in self.stream(17) if n.tag.startswith("totality_and_hoist:")]
        self.assertEqual({n.tag.split(":", 1)[1] for n in probes}, set(fx_hetero.TOTALITY_VARIANTS))
        # Every totality probe owns at least one safe closed leaf marked
        # liftable, and the state-level lifter really binds it to a variable.
        from modelcheck.fuzz_expr.render import lift
        for n in probes:
            def walk(node):
                if not node.kids:
                    yield node
                for k in node.kids:
                    yield from walk(k)
            leaves = list(walk(n))
            self.assertTrue(any(k.lit for k in leaves), n.tag)
            sub, vs = lift(n, random.Random(17), "tv", 1.0)
            self.assertTrue(vs, n.tag)

    def test_deliberate_keep_lazy_mismatch_is_not_classified_away(self):
        nodes = [n for n in self.stream(17) if n.tag.startswith("keep_lazy_defer:")]
        lazy = next(n for n in nodes if n.tag == "keep_lazy_defer:lazy_fn_both")
        finding = {"layer": "interp-vs-tlc", "kind": "error-vs-value", "node": lazy.to_json(),
                   "tlc": ["err", "The second argument of \\div is 0."], "tlx": ["ok", "8"]}
        self.assertIsNone(fx_hetero.known_expression(finding))
        self.assertEqual(classify(("err", "The second argument of \\div is 0.", 10), ("ok", "8")),
                         "error-vs-value")
        repair = ("err", "The second argument of \\div is 0.", 12)
        self.assertIsNone(classify(("err", "The second argument of \\div is 0.", 10), repair))
        self.assertEqual(fx_shrink.shrink_candidates(lazy, random.Random(0))[0].tag, "")


class TinyReplay(unittest.TestCase):
    """A finding as ``campaign`` writes it, replayed end to end without an engine."""

    def finding(self, seed):
        g = Gen(random.Random(seed))
        node = g.top()
        record = {"layer": "interp-vs-tlc", "kind": "value", "fuzz_seed": seed,
                  "expr": node.render(), "node": node.to_json(), "pool": sorted(g.pool),
                  "detail": "fixture"}
        self.assertTrue(node.free <= set(g.pool) | {"m1", "m2", "m3"})
        return record

    def test_replay_rebuilds_and_prints_the_recorded_expressions(self):
        records = [self.finding(1), self.finding(2)]
        with tempfile.TemporaryDirectory() as work:
            path = os.path.join(work, "findings.jsonl")
            with open(path, "w") as stream:
                for record in records:
                    stream.write(json.dumps(record) + "\n")
            proc = subprocess.run(
                [sys.executable, os.path.join("scripts", "fuzz_expr.py"),
                 "--replay", path, "--show"],
                cwd=ROOT, capture_output=True, text=True, timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stdout.splitlines(), [r["expr"] for r in records])
        self.assertEqual(proc.stdout.splitlines(),
                         [node_from_json(r["node"]).render() for r in records])


class ShowCli(unittest.TestCase):
    def test_show_prints_the_generated_expressions(self):
        runs = []
        for _ in range(2):
            proc = subprocess.run(
                [sys.executable, os.path.join("scripts", "fuzz_expr.py"),
                 "--show", "--seed", "17", "--count", "25"],
                cwd=ROOT, capture_output=True, text=True, timeout=120)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            runs.append(proc.stdout.splitlines())
        self.assertEqual(len(runs[0]), 25)
        self.assertEqual(runs[0], runs[1])


class FailClosedExpressionRunner(unittest.TestCase):
    """Startup/panic/fallback and zero-selection guards (HARNESS-05/11)."""

    def state_result(self, compiled, interpreted, codes):
        runner = Runner(None, "/nonexistent")
        with patch.object(runner, "state_run", side_effect=[(compiled, codes[0], {}), (interpreted, codes[1], {})]):
            return runner.eval_state("compile", [(None, "inv", None, 1)], "")[0]

    def test_eval_state_rejects_startup_panic_and_compile_fallback(self):
        for codes in ((150, 150), (151, 151), (101, 101), (2, 2)):
            with self.subTest(codes=codes):
                self.assertIsNotNone(self.state_result("Error: boom", "Error: boom", codes))
        fallback = "compile: IR verification failed; interpreting the model\nError: boom\n"
        self.assertIsNotNone(self.state_result(fallback, "Error: boom", (75, 75)))

    def test_eval_const_rejects_startup_panic_and_compile_fallback(self):
        with tempfile.TemporaryDirectory() as work:
            runner = Runner(SimpleNamespace(keep=False), work)
            for out, code in (("Error: boom\n", 101), ("Error: boom\n", 150),
                              ("Error: boom\n", 151), ("Error: boom\n", 2),
                              ("compile: IR verification failed; interpreting the model\n", 0)):
                with self.subTest(code=code, out=out[:20]), patch.object(runner, "run", return_value=(out, code)):
                    got = runner.eval_const("interp", ["1"], "")[0]
                    self.assertEqual(got[0], "infrastructure")

    def test_classify_none_and_infrastructure_are_not_agreement(self):
        self.assertEqual(classify(None, ("ok", "1")), "infrastructure")
        self.assertEqual(classify(("ok", "1"), None), "infrastructure")
        self.assertEqual(classify(("infrastructure", "boom"), ("ok", "1")), "infrastructure")

    def test_batch_only_hard_failure_is_preserved(self):
        success = "Model checking completed. No error has been found.\n"
        cases = (
            ("Error: panic\n", 101, "crash"),
            ("compile: IR verification failed; interpreting the model\n", 0, "compile fallback"),
            ("Error: TLX_PARANOID mismatch\n", 10, "paranoid"),
        )
        for out, code, needle in cases:
            with self.subTest(needle=needle):
                runner = Runner(None, "/nonexistent")
                with patch.object(runner, "state_run", side_effect=[(out, code, {}), (success, 0, {}), (success, 0, {})]):
                    res = runner.eval_state("compile", [(None, "inv", "TRUE", 1), (None, "inv", "TRUE", 1)], "")
                self.assertEqual(set(res), {0, 1})
                for value in res.values():
                    self.assertIsNotNone(value)
                    self.assertIn(needle, value)

    def test_run_fuzz_records_interpreter_infrastructure_without_tlc(self):
        for result in ({0: ("infrastructure", "crash (exit 101): Error: panic", 101)}, {}):
            with self.subTest(result=result), tempfile.TemporaryDirectory() as work:
                a = SimpleNamespace(out=work, replay=False, seed=1, batch=150, jobs=1, sbatch=25,
                                    shrink=0, keep=False, verbose=False, save=False)
                g = Gen(random.Random(1))
                nodes = [g.top()]
                with patch.object(fx_campaign.Runner, "eval_const", return_value=result), \
                        contextlib.redirect_stdout(io.StringIO()), self.assertRaises(SystemExit) as exited:
                    fx_campaign.run_fuzz(a, ["interp", "compile"], g, nodes, [], "unused")
                self.assertEqual(exited.exception.code, 1)
                with open(os.path.join(work, "findings.jsonl")) as stream:
                    records = [json.loads(line) for line in stream if line.strip()]
                self.assertTrue(records)
                self.assertEqual(records[0]["kind"], "infrastructure")

    def test_cli_rejects_zero_count_and_empty_replay(self):
        proc = subprocess.run([sys.executable, os.path.join("scripts", "fuzz_expr.py"), "--count", "0"],
                              cwd=ROOT, capture_output=True, text=True, timeout=120)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)
        with tempfile.TemporaryDirectory() as work:
            path = os.path.join(work, "empty.jsonl")
            with open(path, "w") as stream:
                stream.write("\n")
            proc = subprocess.run([sys.executable, os.path.join("scripts", "fuzz_expr.py"), "--replay", path],
                                  cwd=ROOT, capture_output=True, text=True, timeout=120)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertNotIn("IndexError", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)


if __name__ == "__main__":
    unittest.main()
