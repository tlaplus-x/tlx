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
import inspect
import json
import os
import random
import subprocess
import sys
import tempfile
import unittest

from modelcheck.fuzz_expr import generation as fx_generation, hetero as fx_hetero, shrink as fx_shrink
from modelcheck.fuzz_expr.campaign import main as campaign_main
from modelcheck.fuzz_expr.generation import Gen
from modelcheck.fuzz_expr.hetero import heterogeneous
from modelcheck.fuzz_expr.node import Node, node_from_json
from modelcheck.fuzz_expr.runner import Runner
from modelcheck.fuzz_expr.serializer import classify
from modelcheck.fuzz_expr.shrink import shrink_candidates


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
    """The KeepLazy deferral and totality/hoisting probe families.

    Both families own deterministic index slots beside the existing semantic
    probes; a 200-case seeded sweep reaches every variant and each rendered
    node keeps the evaluator's JSON/shrinker contracts (HARNESS-11, CODE-14).
    """

    def stream(self, seed, n=240):
        g = Gen(random.Random(seed))
        return [g.top() for _ in range(n)]

    def test_slots_and_every_variant_are_emitted(self):
        for seed in SEEDS:
            cases = self.stream(seed)
            keep = [n for n in cases if n.tag.startswith("keep_lazy_defer:")]
            total = [n for n in cases if n.tag.startswith("totality_and_hoist:")]
            self.assertEqual({i for i, n in enumerate(cases) if n.tag.startswith("keep_lazy_defer:")},
                             set(range(fx_hetero.KEEP_LAZY_OFFSET, 240, fx_hetero.KEEP_LAZY_EVERY)), seed)
            self.assertEqual({i for i, n in enumerate(cases) if n.tag.startswith("totality_and_hoist:")},
                             set(range(fx_hetero.TOTALITY_OFFSET, 240, fx_hetero.TOTALITY_EVERY)), seed)
            self.assertEqual({n.tag.split(":", 1)[1] for n in keep}, set(fx_hetero.KEEP_LAZY_VARIANTS), seed)
            self.assertEqual({n.tag.split(":", 1)[1] for n in total}, set(fx_hetero.TOTALITY_VARIANTS), seed)
            self.assertEqual([(n.render(), n.tag, n.ty, n.free) for n in cases],
                             [(n.render(), n.tag, n.ty, n.free) for n in self.stream(seed)])

    def test_rendered_nodes_cover_templates_and_stay_balanced(self):
        cases = self.stream(17, 120)
        keep = "\n".join(n.render() for n in cases if n.tag.startswith("keep_lazy_defer:"))
        for token in ("LET Wrap(a, b) ==", "1 \\div 0", "<<>>[1]", '1 = "a"',
                      "Cardinality([Int -> {1}])", "[i \\in Int |-> i + 1]",
                      "Strict(f) == DOMAIN f", "F[1] + F[1] + G[1] + G[1]", ")[1]"):
            self.assertIn(token, keep, token)
        total = "\n".join(n.render() for n in cases if n.tag.startswith("totality_and_hoist:"))
        for token in ("\\A x \\in {}, y \\in [Int -> {1}]", "\\A x \\in [Int -> {1}], y \\in {}",
                      "\\A x \\in {}, y \\in ({1} \\X [Int -> {1}])",
                      "\\A x \\in {}, y \\in [a : {1}, b : [Int -> {1}]]",
                      "\\E x \\in 1..0, y \\in [Nat -> {0, 1}]",
                      "2 \\in {y \\in {1, 2} :", "IF y = 2 THEN TRUE ELSE 1 + 1",
                      "2 \\in {y \\in Nat : (y = 2) \\/ (10 \\div (y - 1) = 0)}",
                      "\\E x \\in {0} : (10 \\div x)", "CHOOSE x \\in {1, 2} : (x = 3)",
                      "(LET v == 0 Helper == 10 \\div v IN (v = 0) \\/ (Helper > 1))"):
            self.assertIn(token, total, token)
        for n in cases:
            if not (n.tag.startswith("keep_lazy_defer:") or n.tag.startswith("totality_and_hoist:")):
                continue
            text = n.render()
            self.assertEqual(text.count("("), text.count(")"), n.tag)
            self.assertEqual(text.count("["), text.count("]"), n.tag)
            self.assertEqual(text.count("{"), text.count("}"), n.tag)
            self.assertEqual(text.count("<<"), text.count(">>"), n.tag)

    def test_json_roundtrip_and_shrinking_cover_every_new_variant(self):
        seen = set()
        for n in self.stream(17, 240):
            if not (n.tag.startswith("keep_lazy_defer:") or n.tag.startswith("totality_and_hoist:")):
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
        self.assertEqual(seen, {f"keep_lazy_defer:{v}" for v in fx_hetero.KEEP_LAZY_VARIANTS}
                         | {f"totality_and_hoist:{v}" for v in fx_hetero.TOTALITY_VARIANTS})

    def test_deliberate_keep_lazy_mismatch_is_not_classified_away(self):
        nodes = [n for n in self.stream(17, 120) if n.tag.startswith("keep_lazy_defer:")]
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


if __name__ == "__main__":
    unittest.main()
