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
import shutil
import tempfile
import time
import unittest
import ast
from unittest.mock import patch

import fuzz_spec as fs
import tracecheck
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
            1: "6af4f30f8f95f9fd83debdb513fe2cc94ba7de3fe7ee16339cc5dd903273fb43",
            17: "f9897e695803b276f5bdad25ba580d560fc3800cb3ca3ffc214a530512b39cad",
            2026: "a1968089d16fe47082070717213499319c1d359c3d5912f9c967dc842669365d",
        }
        for seed, want in expected.items():
            with self.subTest(seed=seed):
                specs = [fs_generation.SpecGen(seed, i).spec() for i in range(48)]
                self.assertEqual(digest([(fs_render.render(s), fs_render.render_lib(s), fs_render.features(s)) for s in specs]), want)

    def test_minimization_candidate_bytes_and_order(self):
        expected = (
            (6, 3, 67, "764cbda2715777f52f483ad0cb0fe02b3142793dec15eba31541509ccdc2ad01"),
            (9, 6, 35, "4f6ff5ce51b2fa7e61307bbfffaa4bf1f4575648d44501a48e641beb9be01127"),
            (21, 10, 43, "9e86592aad2845d761af5247531e483799e5617ed43560dbba8217c2899d1fd2"),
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
        self.assertEqual((shrinker.tries, fs_minimization.spec_size(small)), (8, 675))
        self.assertEqual(digest(fs_render.render(small)), "752b753b9d2d17c6f9670295ae1e5f766e23995edf4733f06b6ddfb1843dde95")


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
