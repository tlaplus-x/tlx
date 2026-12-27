"""State fuzz extraction receipts and bounded synthetic execution fixtures."""
import hashlib
import contextlib
import io
import json
import os
from pathlib import Path
import sys
import subprocess
import random
import re
import shutil
import tempfile
import time
import unittest
import ast
from types import SimpleNamespace
from unittest.mock import patch

import fuzz_spec as fs
import tracecheck
from modelcheck.fuzz_expr import hetero as fx_hetero
from modelcheck.fuzz_spec import (artifacts, model as fs_model,
                                  generation as fs_generation, judgment as fs_judgment,
                                  minimization as fs_minimization, render as fs_render,
                                  replay as fs_replay, runner as fs_runner,
                                  runner as state_runner)
from tracecheck import must
from tlxlib import ROOT, finish_cases
import spectest


ENGINE_MODES = (("interp", ["-interp"], {}),
                ("compile", ["-compile"], {"TLX_PRERUN_REUSE": "0"}))


def _engine_binary():
    for rel in ("target/test-release/tlx", "target/release/tlx"):
        path = os.path.join(str(ROOT), rel)
        if os.path.isfile(path) and os.access(path, os.X_OK):
            return path
    return shutil.which("tlx")


def run_engine_controls(test, cases):
    """Shared engine-control policy for generated fixture modules.

    ``cases`` are ``(label, directory, module_name, expected)`` where
    ``expected is None`` requires a clean exit 0 and a string requires a
    runtime evaluation failure at exit 75 whose diagnostic contains that
    substring. Both modes and all subprocess policy live here.
    """
    binary = _engine_binary()
    if binary is None:
        test.skipTest("tlx binary unavailable")
    for label, directory, module, expected in cases:
        for mode, args, extra in ENGINE_MODES:
            env = os.environ.copy()
            env.update({"NO_COLOR": "1", **extra})
            try:
                p = subprocess.run(
                    [binary, "check", module + ".tla", "-config", module + ".cfg",
                     "-workers", "1", *args], cwd=directory, env=env,
                    capture_output=True, text=True, timeout=60)
            except subprocess.TimeoutExpired:
                test.fail(f"{label} [{mode}]: timed out")
            out = p.stdout + p.stderr
            with test.subTest(case=label, mode=mode):
                test.assertNotIn("Error: Parsing or semantic analysis failed", out)
                if expected is None:
                    test.assertEqual(p.returncode, 0, out)
                    test.assertNotIn("Error:", out)
                else:
                    test.assertEqual(p.returncode, 75, out)
                    test.assertIn("Finished computing initial states:", out)
                    test.assertIn("Error: TLC threw an unexpected exception.", out)
                    test.assertIn(expected, out)


SUCCESS = ("Model checking completed. No error has been found.\n"
           "3 states generated, 2 distinct states found, 0 states left on queue.\n"
           "The depth of the complete state graph search is 2.\n")

CHILD = '''import json, os, pathlib, sys, time
root = pathlib.Path(__file__).parent
settings = json.loads((root / "child.json").read_text())
help_call = sys.argv[1:] == ["-h"]
recovering = "-recover" in sys.argv
code = 0 if help_call else settings.get("exit", 0)
if not help_call and os.environ.get("TLX_CHECKPOINT_ABORT") == "1" and settings.get("recover"):
    code = 134
row = {"argv": sys.argv, "cwd": os.getcwd(), "exit": code,
       "env": {k: os.environ.get(k) for k in ("TLX_PARANOID", "TLX_SYMMETRY_PARANOID", "TLX_LIVE_CHECK_FIRST",
               "TLX_JIT", "TLX_PRERUN", "TLX_PRERUN_REUSE", "TLX_IR_VERIFY_HARD",
               "TLX_CHECKPOINT_STATES", "TLX_CHECKPOINT_ABORT")}}
with (root / "calls.jsonl").open("a") as stream:
    stream.write(json.dumps(row) + "\\n")
if help_call:
    print("  -interp\\n  -compile\\n  -tlc")
else:
    time.sleep(settings.get("sleep", 0))
    print(settings.get("out", ""), end="")
sys.exit(code)
'''


def digest(parts):
    return hashlib.sha256(json.dumps(parts, separators=(",", ":")).encode()).hexdigest()


class SeededReceipts(unittest.TestCase):
    def test_seed_render_bytes(self):
        expected = {
            1: "7ca607358a0f13f49fb78b94cc1c8c88544decf0c4720d5360307f9e74e9ee8e",
            17: "0b117990d83025caade19d4c4f4e312bd99e2e98e3ba63fff472a5c4ea0581df",
            2026: "886916d8fe259a51a499dad084ed14e0fa58aa824e1f594cc7fbec5b844a1e3a",
        }
        for seed, want in expected.items():
            with self.subTest(seed=seed):
                specs = [fs_generation.SpecGen(seed, i).spec() for i in range(48)]
                self.assertEqual(digest([(fs_render.render(s), fs_render.render_lib(s), fs_render.features(s)) for s in specs]), want)

    def test_minimization_candidate_bytes_and_order(self):
        expected = (
            (6, 3, 68, "e21ead4285272fdd4f8b38fd44b9a44f92ddd9ae6fe8bfb83908aaaba8c38f92"),
            (9, 6, 20, "48061343a3a9f4700643136ac202850153f3396c551319955d2cea6485b81168"),
            (21, 10, 22, "539cc476b859fd29fa792fac61a428deb0a3b1679f7fa771cfb007b8cfa67aa1"),
        )
        for seed, index, count, want in expected:
            with self.subTest(seed=seed, index=index):
                s = fs_generation.SpecGen(seed, index).spec()
                candidates = fs_minimization.structural_candidates(s) + fs_minimization.expression_candidates(s, random.Random(0), per_slot=2)
                self.assertEqual(len(candidates), count)
                self.assertEqual(digest([fs_render.render(c) for c in candidates]), want)

    def test_minimum_bytes(self):
        class Accept(fs_minimization.Shrinker):
            def reproduces(self, candidate):
                self.tries += 1
                return True

        shrinker = Accept(None, {"mode": "interp", "diffs": ["distinct"]}, fs_generation.SpecGen(21, 10).spec(),
                          "/nonexistent", time.time() + 60)
        small = shrinker.run()
        self.assertEqual((shrinker.tries, fs_minimization.spec_size(small)), (8, 609))
        self.assertEqual(digest(fs_render.render(small)), "269b04b173bb0f19bad3a66d903d0dce41a010596a9b3338d0d8214d9ad1606e")


class Stage2GeneratorCoverage(unittest.TestCase):
    """Value invariants on adversarial probes and the new generator slices."""

    def probe_specs(self, n=1400, seed=17):
        found = {}
        for i in range(n):
            s = fs_generation.SpecGen(seed, i).spec()
            for family in ("keep_lazy_defer", "totality_and_hoist", "value_parity"):
                variant = s.features.get(family)
                if variant:
                    found.setdefault(f"{family}:{variant}", s)
                    break
        return found

    def test_non_erroring_adversarial_probes_attach_value_invariants(self):
        found = self.probe_specs()
        expected = {}
        for family, variants in (
                ("keep_lazy_defer", fx_hetero.KEEP_LAZY_VARIANTS),
                ("totality_and_hoist", fx_hetero.TOTALITY_VARIANTS),
                ("value_parity", fx_hetero.VALUE_PARITY_VARIANTS)):
            for variant in variants:
                tag = f"{family}:{variant}"
                value = fx_hetero.probe_expected(SimpleNamespace(tag=tag, ty=("bool",)))
                if value is not None:
                    expected[tag] = value
        self.assertEqual(set(expected), set(fx_hetero._PROBE_EXPECTED))
        for tag in expected:
            self.assertIn(tag, found)
        for tag, spec in found.items():
            tla, _ = fs_render.render(spec)
            if tag in expected:
                self.assertTrue(spec.invariants, tag)
                name, inv = spec.invariants[0]
                self.assertEqual(name, "Inv1", tag)
                text = inv.render()
                self.assertIn("r = ", text, tag)
                self.assertIn(expected[tag].render(), text, tag)
                self.assertIn(f"Inv1 == {text}", tla, tag)
            else:
                self.assertFalse(any(name == "Inv1" for name, _ in spec.invariants), tag)

    def test_keep_lazy_lifted_specs_thread_v0_into_the_tested_call(self):
        keep = {tag: s for tag, s in self.probe_specs().items()
                if tag.startswith("keep_lazy_defer:")}
        for tag, spec in keep.items():
            tla, _ = fs_render.render(spec)
            self.assertIn("v0", dict(spec.vars), tag)
            update = next(line for line in tla.splitlines() if "r' =" in line)
            self.assertIn("v0", update, tag)
        rec = fs_render.render(keep["keep_lazy_defer:rec_receiver"])[0]
        self.assertIn("v0 = 7", rec)
        self.assertIn('(R(v0))["b"]', rec)
        div = fs_render.render(keep["keep_lazy_defer:div_receiver"])[0]
        self.assertIn("v0 = [k \\in {1, 2} |-> k]", div)
        self.assertIn("Wrap(v0, 1 \\div 0)", div)

    def test_unpinned_scalarset_slice_is_pin_free_and_deterministic(self):
        self.assertFalse(fs_generation.SpecGen(0, 0).spec().unpinned_scalarset)
        for seed in range(0, 201):
            kinds = set()
            for index in (2, 6, 10):
                spec = fs_generation.SpecGen(seed, index).spec()
                self.assertTrue(spec.unpinned_scalarset)
                self.assertIn("unpinned_scalarset", fs_render.features(spec))
                kind = spec.features["unpinned_scalarset"]
                kinds.add(kind)
                tla, cfg = fs_render.render(spec)
                self.assertEqual(cfg.splitlines()[0], {
                    "model": "CONSTANTS SetC = {m1, m2}" if spec.consts[0][2] == "{m1, m2}"
                    else "CONSTANTS SetC = {m1, m2, m3}",
                    "str": 'CONSTANTS SetC = {"k1", "k2"}',
                    "int": "CONSTANTS SetC = {1, 2}",
                }[kind], (seed, index))
                self.assertNotRegex(cfg, r"\bm[123]\s*=", (seed, index))
                self.assertNotRegex(cfg, r"(?m)^CONSTANTS?\s+m[123]\b", (seed, index))
                self.assertNotRegex(tla, r"\bm[123]\b", (seed, index))
                self.assertIn("CONSTANTS SetC", tla)
                self.assertIn("SetC", tla)
                self.assertIn("\\in SetC", tla)
                again = fs_generation.SpecGen(seed, index).spec()
                self.assertEqual(fs_render.render(again), fs_render.render(spec))
            self.assertEqual(kinds, {"model", "str", "int"}, seed)

    def walk_node(self, node):
        yield node
        for kid in node.kids:
            yield from self.walk_node(kid)

    def test_wrap_action_formals_and_state_dependent_call_sites(self):
        valid_calls, invalid_calls = 0, 0
        primed_formals = unchanged_formals = distinct_updates = 0
        for seed in range(0, 201):
            for index in range(0, 12):
                spec = fs_generation.SpecGen(seed, index).spec()
                states = {v for v, _ in spec.vars}
                for action in spec.actions:
                    if not action.fn_app:
                        continue
                    fn = action.fn_app
                    binders = fn[1] if fn[0] == "inline" else fn[2]
                    names = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", binders)
                    if fn[0] == "named":
                        body = fs_render.fn_def(spec, action).split("==", 1)[1]
                    else:
                        body = fs_render.render_action(spec, action).split("|->", 1)[1]
                    for name in names:
                        self.assertRegex(body, rf"\b{re.escape(name)}\b", (spec.name, action.name))
                    if re.search(rf"\b{re.escape(names[0])}'", body):
                        primed_formals += 1
                    for none in re.findall(r"UNCHANGED <<([^>]*)>>", body):
                        if any(re.search(rf"\b{re.escape(name)}\b", none) for name in names):
                            unchanged_formals += 1
                            break
                    for _, node in action.updates.values():
                        for child in self.walk_node(node):
                            if child.parts and child.parts[0] == "(IF " and len(child.kids) == 3:
                                cond = child.kids[0].render()
                                if any(re.search(rf"\b{re.escape(name)}\b", cond) for name in names):
                                    self.assertNotEqual(child.kids[1].render(), child.kids[2].render(),
                                                        (spec.name, action.name, cond))
                                    distinct_updates += 1
                    args = fn[-1]
                    if all(not arg.free for arg in args):
                        invalid_calls += 1
                        self.assertIn(tuple(arg.render() for arg in args), {
                            ("3",), ("m3",), ("1", "3"), ("<<1, 2, 3>>",)})
                    else:
                        valid_calls += 1
                        for arg in args:
                            self.assertTrue(arg.free & states, (spec.name, action.name, arg.render()))
                        if not spec.features.get("higher_order_override"):
                            self.assertIn("ENABLED (", " ".join(arg.render() for arg in args))
        self.assertGreater(valid_calls, 0)
        self.assertGreater(invalid_calls, 0)
        self.assertGreater(primed_formals, 0)
        self.assertGreater(unchanged_formals, 0)
        self.assertGreater(distinct_updates, 0)

    def test_wrap_formals_select_observable_distinct_outcomes(self):
        spec = fs_generation.SpecGen(0, 9).spec()
        tla, _ = fs_render.render(spec)
        self.assertIn("[b \\in SUBSET (-3..3) |-> st' = (IF st = {} THEN {1} ELSE {})", tla)
        self.assertIn("n' = (IF b' = b THEN 1 ELSE 2)", tla)
        self.assertIn("n' = (IF UNCHANGED <<b>> THEN (IF b = {} THEN 1 ELSE 2) ELSE 0)", tla)
        self.assertIn("])[st]", tla)
        # The formal's shifted read selects 1 vs 2, and the UNCHANGED formal
        # selects 1/2 vs 0, with the varying argument st.
        self.assertIn("st = {1, 2}", tla)
        self.assertIn("IF st = {} THEN {1} ELSE {}", tla)

    def test_unpinned_symmetry_variants_emit_coupled_and_fresh_allocator_specs(self):
        found = {}
        for seed in range(0, 6):
            for index in (11, 35, 59):
                spec = fs_generation.SpecGen(seed, index).spec()
                variant = spec.features.get("symmetry_variant")
                if variant:
                    found.setdefault(variant, (spec, *fs_render.render(spec)))
        self.assertEqual(set(found), {"coupled", "freshalloc"})
        coupled, ctla, ccfg = found["coupled"]
        self.assertIn("Rel == c1 :> k1 @@ c2 :> k2", ctla)
        self.assertIn("CONSTANTS SetC = {c1, c2}", ccfg)
        self.assertIn("SetK = {k1, k2}", ccfg)
        self.assertIn("owned' = [owned EXCEPT ![c] = @ \\cup {Rel[c]}]", ctla)
        self.assertNotRegex(ctla, r"\bm[123]\b")
        self.assertNotRegex(ccfg, r"\bm[123]\s*=")
        fresh, ftla, fcfg = found["freshalloc"]
        self.assertIn("HashOf(v) == IF \\E h \\in SetC : tbl[h] = v", ftla)
        self.assertIn("ELSE CHOOSE h \\in SetC : tbl[h] = Empty", ftla)
        self.assertIn("Init ==", ftla)
        self.assertIn("tbl = [h \\in SetC |-> Empty]", ftla)
        self.assertIn("CONSTANTS SetC = {h1, h2, h3} Empty = Empty Token = Token", fcfg)
        self.assertNotRegex(ftla, r"\bm[123]\b")
        self.assertNotRegex(fcfg, r"\bm[123]\s*=")
        for spec in (coupled, fresh):
            again = fs_generation.SpecGen(int(spec.name.split("_")[0][1:]),
                                         int(spec.name.split("_")[1])).spec()
            self.assertEqual(fs_render.render(again), fs_render.render(spec))

    def test_representative_certificates_match_autosym_fixture_kinds(self):
        binary = _engine_binary()
        if binary is None:
            self.skipTest("tlx binary unavailable")
        coupled = next(fs_generation.SpecGen(seed, index).spec()
                       for seed in range(0, 12) for index in (11, 35, 59)
                       if fs_generation.SpecGen(seed, index).spec().features.get("symmetry_variant") == "coupled")
        fresh = next(fs_generation.SpecGen(seed, index).spec()
                     for seed in range(0, 12) for index in (11, 35, 59)
                     if fs_generation.SpecGen(seed, index).spec().features.get("symmetry_variant") == "freshalloc")
        expectations = (
            (coupled, "Aut(SetC, SetK; order 2)", "GeneratedSubgroupSymmetry"),
            (fresh, "Permutations(SetC)", "GeneratedFreshAllocSymmetry"),
        )
        for spec, group, namespace in expectations:
            with self.subTest(variant=spec.features["symmetry_variant"]), tempfile.TemporaryDirectory() as work:
                fs_render.write_spec(work, spec)
                proofdir = os.path.join(work, "proofs")
                env = {**os.environ, "NO_COLOR": "1"}
                p = subprocess.run(
                    [binary, "check", spec.name + ".tla", "-interp", "-stats",
                     "-proofdir", proofdir],
                    cwd=work, env=env, capture_output=True, text=True, timeout=60)
                out = p.stdout + p.stderr
                self.assertEqual(p.returncode, 0, out)
                self.assertIn(f"Optimizations: symmetry {group}", out)
                self.assertIn("certificate generated", out)
                self.assertIn("(symmetry-reduced)", out)
                lean = []
                for root, _, files in os.walk(proofdir):
                    lean += [os.path.join(root, f) for f in files if f.endswith(".lean")]
                self.assertTrue(lean, out)
                source = Path(lean[0]).read_text()
                self.assertIn(f"namespace TlxOptimization.{namespace}", source)

    def test_recent_spec_templates_cover_optimization_surfaces(self):
        for seed in range(0, 201):
            for index in (3, 5, 9):
                spec = fs_generation.SpecGen(seed, index).spec()
                tla, cfg = fs_render.render(spec)
                if index == 3:
                    self.assertTrue(spec.features.get("guarded_disjunction"))
                    guard = spec.actions[0].guards[0].render()
                    self.assertTrue(guard.startswith("(((") and ") \\/ (" in guard
                                    and ")) /\\ " in guard, guard)
                elif index == 5:
                    self.assertTrue(spec.features.get("conjunctive_fairness"))
                    self.assertIn("WF_vars((A1 \\/ A2) /\\ ", tla)
                    self.assertIn("Fair ==", tla)
                else:
                    self.assertTrue(spec.features.get("higher_order_override"))
                    self.assertIn("Apply(F(_), x) == F(x)", tla)
                    self.assertIn("Apply(Op, n)", tla)
                    self.assertIn("CONSTANTS m1, m2, m3, Op(_)", tla)
                    self.assertIn("CONSTANT Op <- OpImpl", cfg)
                    self.assertIn("OpImpl(x) == x + 1", tla)
                    self.assertIn("RECURSIVE Build(_)", tla)
                    self.assertIn("LET x == CHOOSE y \\in T : TRUE IN <<G(x)>> \\o Build(T \\ {x})", tla)
                    self.assertIn("Extremum(S) == CHOOSE x \\in S : \\A y \\in S : x >= y", tla)
                    self.assertIn("SubsetWitness(S) == \\E x \\in SUBSET {e \\in S : e # 0}", tla)
                    self.assertIn("SubsetComplement(T) == \\E x \\in SUBSET {e \\in {1, 2, 3} : e # 0}", tla)
                    self.assertIn("MultiMap(S, T) == {x + y : x \\in S, y \\in T}", tla)
                    self.assertIn("MultiUnion(S, T) == UNION {{x + y} : x \\in S, y \\in T}", tla)
                    self.assertIn("MultiFn(S, T) == [x \\in S, y \\in T |-> x + y]", tla)
                    self.assertIn("TupleBind(P) == \\E <<x, y>> \\in ((1..2) \\X (1..2))", tla)
                    self.assertIn("WF_vars((A1 \\/ A2) /\\ (st = st))", tla)
                    self.assertIn("Live == <>(n <= 3)", tla)
                    self.assertIn("IF b' = b THEN 1 ELSE 2", tla)
                    self.assertIn("IF UNCHANGED <<b>> THEN (IF b = {} THEN 1 ELSE 2) ELSE 0", tla)
                    again = fs_generation.SpecGen(seed, index).spec()
                    self.assertEqual(fs_render.render(again), (tla, cfg))


class ExecutionFixtures(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.work = Path(self.tmp.name).resolve()
        self.binary = str(self.work / "fake-engine")
        Path(self.binary).write_text(f"#!{sys.executable}\n" + CHILD)
        Path(self.binary).chmod(0o755)
        self.settings(out=SUCCESS)

    def settings(self, **kwargs):
        (self.work / "child.json").write_text(json.dumps(kwargs))

    def calls(self):
        return [json.loads(line) for line in (self.work / "calls.jsonl").read_text().splitlines()]

    def test_all_modes_full_command_and_environment(self):
        for mode in fs_model.MODES:
            with self.subTest(mode=mode):
                got = state_runner.run_tlx(self.binary, str(self.work), "S", mode, 60, distinct=9)  # success path: catches a hang, not a slow machine
                self.assertEqual(got["result"], "success")
                flags, env, workers = fs_runner.mode_variant("S", mode)
                if mode != "default":
                    flags = ["-tlc", *([] if "-compile" in flags else ["-interp"]), *flags]
                want = [self.binary, "check", "S.tla", "-config", "S.cfg", "-tool", "-workers", str(workers), *flags]
                row = self.calls()[-1]
                if mode == "recover":
                    self.assertEqual(row["argv"][:-2], want)
                    self.assertEqual(row["argv"][-2], "-metadir")
                    self.assertFalse(Path(row["argv"][-1]).parent.exists())
                    self.assertEqual(row["env"]["TLX_CHECKPOINT_STATES"], "3")
                    self.assertEqual(row["env"]["TLX_CHECKPOINT_ABORT"], "1")
                elif mode == "default":
                    self.assertEqual(row["argv"][:-2], want)
                    self.assertNotIn("-tlc", row["argv"])
                    self.assertEqual(row["argv"][-2], "-proofdir")
                    self.assertEqual(Path(row["argv"][-1]).parent, self.work)
                    self.assertFalse(Path(row["argv"][-1]).exists())
                else:
                    self.assertEqual(row["argv"], want)
                self.assertEqual((row["cwd"], row["exit"]), (str(self.work), 0))
                for key, value in env.items():
                    self.assertEqual(row["env"][key], value)

    def test_silent_partial_crashed_and_paranoid_children_fail(self):
        want = must(SUCCESS, 0)
        for output, code, kind in (("", 0, "crash"), ("partial", 0, "crash"),
                                   ("tlx: internal panic", 101, "crash"),
                                   ("Error: TLX_PARANOID mismatch", 101, "paranoid")):
            with self.subTest(kind=kind, output=output):
                self.settings(out=output, exit=code)
                got = state_runner.run_tlx(self.binary, str(self.work), "S", "compile", 60)  # success path: catches a hang
                self.assertEqual(fs_judgment.judge(str(self.work), "S", want, got, 1, {})[0], [kind])
                self.assertEqual(self.calls()[-1]["exit"], code)

    def test_real_subprocess_deadline_is_visible(self):
        self.settings(out=SUCCESS, sleep=10)
        got = state_runner.run_tlx(self.binary, str(self.work), "S", "interp", 0.1)
        self.assertEqual(got["result"], "timeout")
        self.assertEqual(fs_judgment.judge("", "S", must(SUCCESS, 0), got, 1, {})[0], ["timeout"])
        self.assertLess(got["wall"], 30)

    def test_recover_aborts_then_resumes_with_remaining_budget(self):
        self.settings(out=SUCCESS, recover=True)
        real_once = state_runner.tlx_once
        budgets = []

        def once(cmd, cwd, env, timeout):
            budgets.append(timeout)
            return real_once(cmd, cwd, env, timeout)

        with patch.object(state_runner, "tlx_once", side_effect=once):
            got = state_runner.run_tlx(self.binary, str(self.work), "S", "recover", 60, distinct=9)  # success path: catches a hang
        self.assertEqual((got["result"], got["recovered"]), ("success", True))
        first, resumed = self.calls()[-2:]
        self.assertEqual(first["exit"], fs_model.ABORT_EXIT)
        self.assertEqual(first["argv"][-2], "-metadir")
        self.assertEqual(resumed["argv"], [*first["argv"][:-2], "-recover", first["argv"][-1]])
        self.assertEqual(resumed["env"]["TLX_CHECKPOINT_ABORT"], None)
        self.assertEqual(resumed["exit"], 0)
        self.assertEqual(budgets[0], 60)
        self.assertLess(budgets[1], budgets[0])
        self.assertGreaterEqual(budgets[1], 1)
        self.assertFalse(Path(first["argv"][-1]).parent.exists())

    def test_tlc_command_deadline_and_state_directory_cleanup(self):
        features_seen = []

        def cmd(name, args, *, features, jvm_extra, state_dir):
            self.assertEqual(name, "S.tla")
            self.assertEqual(args, ["-config", "S.cfg", "-workers", "1", "-tool", "-fp", "0"])
            self.assertEqual(jvm_extra, ["-Xmx1g"])
            features_seen.append(features)
            return [self.binary, name, *args, "-metadir", state_dir]

        (self.work / "S.tla").write_text("---- MODULE S ----\nA == (x' = 0) \\cdot (x' = 1)\n====\n")
        with patch.object(state_runner, "tlc_cmd", side_effect=cmd):
            state_runner.run_tlc(str(self.work), "S", timeout=60)
            self.assertEqual(features_seen[-1], ("action composition",))
            (self.work / "S.tla").write_text("---- MODULE S ----\nA == x' = 0\n====\n")
            out, code, wall = state_runner.run_tlc(str(self.work), "S", timeout=60)  # success path: generous budget, the gate runs this under heavy load
            self.assertEqual(features_seen[-1], ())
            self.assertEqual((out, code), (SUCCESS, 0))
            row = self.calls()[-1]
            self.assertEqual(row["argv"][:-1], [self.binary, "S.tla", "-config", "S.cfg", "-workers", "1", "-tool", "-fp", "0", "-metadir"])
            self.assertEqual((row["cwd"], row["exit"]), (str(self.work), 0))
            self.assertFalse(Path(row["argv"][-1]).exists())
            self.settings(out=SUCCESS, sleep=10)
            out, code, wall = state_runner.run_tlc(str(self.work), "S", timeout=0.1)
            self.assertEqual((out, code), (None, -1))
            self.assertFalse(Path(self.calls()[-1]["argv"][-1]).exists())

    def test_saved_replay_preserves_artifact_bytes(self):
        saved = self.work / "saved"
        (saved / "tlc").mkdir(parents=True)
        spec = fs_generation.SpecGen(17, 3).spec()
        fs_render.write_spec(str(saved), spec)
        (saved / "tlc" / f"{spec.name}.out").write_text(SUCCESS)
        (saved / f"{spec.name}.json").write_text(json.dumps({"variant": "fixed-mode-key"}))
        runner = fs_runner.Runner(None, self.binary, str(self.work))
        validated = str(saved / "tlc" / "validated.json")
        with patch.object(artifacts, "SPECS", str(saved)), patch.object(artifacts, "VALIDATED", validated), contextlib.redirect_stdout(io.StringIO()):
            cases = fs_replay.replay(runner, [spec.name], ["interp"], str(self.work))
            empty = fs_replay.replay(runner, [spec.name], [], str(self.work))
        self.assertEqual([(c.id, c.status) for c in cases], [(f"replay/{spec.name}/interp", "pass")])
        self.assertEqual(empty, [])
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertNotEqual(finish_cases(empty, [], None)["exit_code"], 0)
        for name in fs_render.spec_files(str(saved), spec.name):
            self.assertEqual((saved / name).read_bytes(), (self.work / "replay" / spec.name / name).read_bytes())

    def test_cli_replay_complete_silent_partial_and_empty(self):
        saved = self.work / "saved"
        (saved / "tlc").mkdir(parents=True)
        spec = fs_generation.SpecGen(17, 3).spec()
        fs_render.write_spec(str(saved), spec)
        (saved / "tlc" / f"{spec.name}.out").write_text(SUCCESS)
        adapter = '''import contextlib, sys
sys.path.insert(0, sys.argv[1])
import fuzz_spec as fs
from modelcheck.fuzz_spec import artifacts
artifacts.SPECS, artifacts.VALIDATED = sys.argv[2], sys.argv[2] + "/tlc/validated.json"
binary = sys.argv[3]
@contextlib.contextmanager
def build(**kwargs):
    assert kwargs == {"profile": "test-release", "prefix": "tlx-fuzz-spec-", "build": False}, kwargs
    yield binary
fs.build_tlx = build
sys.argv = ["fuzz_spec.py", *sys.argv[4:]]
fs.main()
'''
        for index, output, modes, code in ((0, SUCCESS, "interp", 0), (1, "", "interp", 1),
                                            (2, "partial", "interp", 1), (3, SUCCESS, "", 2)):
            with self.subTest(output=output, modes=modes):
                self.settings(out=output)
                results = self.work / f"results-{index}.json"
                cmd = [sys.executable, "-c", adapter, str(Path(fs.__file__).parent), str(saved), self.binary,
                       "--replay-only", spec.name, "--modes", modes, "--no-build", "--profile", "test-release",
                       "--out", str(self.work / f"out-{index}"), "--results-json", str(results)]
                child = subprocess.run(cmd, cwd=str(self.work), capture_output=True, text=True, timeout=120)  # success path under gate load (72 s module wall seen at load 16)
                self.assertEqual(child.returncode, code, (cmd, child.stdout, child.stderr))
                result = json.loads(results.read_text())
                self.assertEqual(result["exit_code"], code)
                self.assertEqual(len(result["cases"]), 0 if not modes else 1)
                if modes:
                    self.assertEqual(result["cases"][0]["status"], "pass" if code == 0 else "fail")


class AdmissionAndJudgments(unittest.TestCase):
    def test_library_imports_do_not_return_to_fuzz_or_spec_entrypoints(self):
        forbidden = {"fuzz_expr", "fuzz_spec", "spectest", "test_fuzz_spec", "test_fuzz_heterogeneous"}
        paths = [Path(tracecheck.__file__), *Path(state_runner.__file__).parent.glob("*.py")]
        for path in paths:
            with self.subTest(path=path.name):
                tree = ast.parse(path.read_text())
                for node in ast.walk(tree):
                    if isinstance(node, ast.Import):
                        self.assertFalse(forbidden & {a.name.split(".")[0] for a in node.names})
                    elif isinstance(node, ast.ImportFrom):
                        self.assertNotIn((node.module or "").split(".")[0], forbidden)
        self.assertIs(spectest.must, tracecheck.must)
        self.assertIs(spectest.layout_free, tracecheck.layout_free)

    def test_filter_timeouts_preserve_skip_evidence(self):
        with tempfile.TemporaryDirectory() as d:
            runner = fs_runner.Runner(None, "unused", d)
            spec = fs_generation.SpecGen(17, 3).spec()
            spec.symmetry = None
            with patch.object(state_runner, "run_tlx", return_value={"result": "timeout"}) as interp, \
                 patch.object(state_runner, "run_tlc") as oracle:
                got = runner.check(spec, d, ["compile"])
            self.assertEqual((got["status"], got["why"]), ("skip", "too big (interpreter)"))
            interp.assert_called_once_with("unused", d, spec.name, "interp", fs_model.FILTER_TIMEOUT)
            oracle.assert_not_called()
            with patch.object(state_runner, "run_tlx", return_value={"result": "success", "wall": 1}), \
                 patch.object(state_runner, "run_tlc", return_value=(None, -1, 60)):
                got = runner.check(spec, d, ["compile"])
            self.assertEqual((got["status"], got["why"]), ("skip", "too big (TLC timeout)"))

    def test_known_and_unknown_judgments_keep_raw_differences(self):
        with tempfile.TemporaryDirectory() as d:
            spec = fs_generation.SpecGen(17, 3).spec()
            spec.symmetry = None
            spec.view = None
            runner = fs_runner.Runner(None, "unused", d)
            known = {"result": "error", "wall": 1, "out": "Error: The view function View cannot be a constant."}
            unknown = {**known, "out": "Error: division by zero"}
            for got, status in ((known, "xfail"), (unknown, "fail")):
                with self.subTest(status=status), patch.object(state_runner, "run_tlx", return_value=got):
                    result = runner.check(spec, d, ["interp"], tlc_out=SUCCESS)
                self.assertEqual(result["status"], status)
                self.assertIn("result", result["modes"]["interp"]["diffs"])
                self.assertEqual(result["modes"]["interp"].get("known", [None])[0], "D-29" if status == "xfail" else None)

    def test_expired_minimization_never_launches_a_child(self):
        shrinker = fs_minimization.Shrinker(None, {"mode": "interp", "diffs": ["distinct"]}, fs_generation.SpecGen(1, 3).spec(),
                               "/nonexistent", time.time() - 1)
        with patch.object(fs_minimization, "run_tlx") as child:
            self.assertFalse(shrinker.reproduces(shrinker.spec))
            self.assertIs(shrinker.run(), shrinker.spec)
            child.assert_not_called()
        self.assertEqual((shrinker.tries, shrinker.n), (0, 0))


if __name__ == "__main__":
    unittest.main()
