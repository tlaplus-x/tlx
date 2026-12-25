"""Consumer regressions for the shared script infrastructure; no cloud calls."""

from benchmarking import models as bench_models, machine as bench_machine
import contextlib, io, json, os, re, subprocess, sys, tarfile, tempfile, unittest
from types import SimpleNamespace
from unittest.mock import patch

import bench, contract, corpus, coverage, difftest, spectest, tlc, tlcsuite, tlxlib, tracecheck, verify, verify_compare
from benchmarking import report as bench_report
from benchmarking import runner
from modelcheck import external_fetch, manifest
from modelcheck.fuzz_expr import runner as fuzz_runner
from modelcheck.fuzz_spec import generation as fs_generation
from modelcheck.fuzz_spec import judgment as fs_judgment
from modelcheck.fuzz_spec import runner as fs_runner


def table_cells(line):
    return [c.strip() for c in line.strip().strip("|").split("|")]


class Drivers(unittest.TestCase):

    def test_driver_and_verify_judgment(self):
        with tempfile.TemporaryDirectory() as root:
            ctx = SimpleNamespace(wt=root, profile="release", env={}, cache=None, logdir=root,
                                  jobs=3, tier="quick", verbose=False, filter="", quick_corpus=["A"])
            for driver in ("spectest.py", "difftest.py", "tlcsuite.py"):
                os.makedirs(os.path.join(root, "scripts"), exist_ok=True)
                with open(os.path.join(root, "scripts", driver), "w") as f:
                    f.write("add_profile_args(ap)\n")
            for status in ("pass", "fail", "xpass", "error", "timeout", "xfail"):
                for kind in ("spec", "corpus", "tlcsuite"):
                    with self.subTest(status=status, kind=kind):
                        case = tlxlib.CaseResult("A", status, {"message": "injected"})
                        def run(cmd, *_):
                            report = tlxlib.finish_cases([case], ["A"], cmd[cmd.index("--results-json") + 1])
                            return report["exit_code"], "PASS A misleading text\n1/1 passed\n"
                        with patch.object(verify, "run_logged", side_effect=run):
                            result = verify.run_suite("test-suite", kind, [], {}, ctx)
                        report = tlxlib.finish_cases([case], ["A"])
                        self.assertEqual(bool(result.error), bool(report["exit_code"]))
            def failed_process(cmd, *_):
                tlxlib.finish_cases([tlxlib.CaseResult("A", "pass", {})], ["A"], cmd[cmd.index("--results-json") + 1])
                return 7, "1/1 passed\n"
            with patch.object(verify, "run_logged", side_effect=failed_process):
                self.assertIn("exit 7", verify.run_suite("test-suite", "spec", [], {}, ctx).error)
            _, checked = tlxlib.read_case_report(os.path.join(root, "test-suite.log.cases.json"), 7)
            self.assertEqual(checked["exit_code"], 1)
            for selected, cases in (([], []), (["A"], []), (["A"], [tlxlib.CaseResult("A", "skip", {})])):
                self.assertEqual(tlxlib.finish_cases(cases, selected)["exit_code"], 2)

    def test_spectest_standalone_matches_verify(self):
        with tempfile.TemporaryDirectory() as root:
            Path = lambda name: os.path.join(root, name)
            with open(Path("A.tla"), "w") as f:
                f.write("module")
            with open(Path("A.cfg"), "w") as f:
                f.write("config")
            a = SimpleNamespace(refresh=False, extra="", names=["A"], suite=None, timeout=7, results_json=Path("report.json"))
            verdict = {"result": "success", "violated": None, "exit": 0, "distinct": 1, "generated": 1,
                       "depth": 1, "trace": [], "lasso": None}
            for mode in ("pass", "xpass", "fail", "error", "nonzero", "workers", "timeout", "zero"):
                with self.subTest(mode=mode):
                    a.extra = "-compile -workers 8" if mode == "workers" else ""
                    entries = [{"suite": "spectest*-w8", "id": "A", "reason": "worker race"}] if mode == "workers" else []
                    with open(Path("A.flags"), "w") as f:
                        f.write("# xfail known" if mode in ("xpass", "error", "timeout") else "")
                    with patch.object(spectest, "SPECS", root), patch.object(spectest, "VALIDATED", Path("validated.json")), \
                         patch.object(spectest, "tlc_output", return_value=("oracle", 0, False)), \
                         patch.object(spectest, "must", return_value=verdict), \
                         patch.object(spectest, "load_expected_cases", return_value=entries), \
                         patch.object(spectest, "compare", return_value=(["result"] if mode == "fail" else [], "", "")), \
                         patch.object(spectest, "compare_workers", return_value=(["result"], "", "")), \
                         patch.object(spectest, "run_proc", side_effect=(OSError("cannot execute") if mode == "error" else
                                      subprocess.TimeoutExpired(["fake"], a.timeout) if mode == "timeout" else None),
                                      return_value=tlxlib.ProcResult("", "", 7 if mode == "nonzero" else 0, 0)) as run, \
                         contextlib.redirect_stdout(io.StringIO()), self.assertRaises(SystemExit) as exited:
                        spectest.run_specs(a, [] if mode == "zero" else ["A"], "fake")
                    result = verify.Result("spectest")
                    verify.consume_case_report(result, a.results_json, exited.exception.code)
                    self.assertEqual(exited.exception.code, 2 if mode == "zero" else 0 if mode in ("pass", "workers") else 1)
                    self.assertEqual(bool(result.error), bool(exited.exception.code))
                    if mode != "zero":
                        self.assertEqual(run.call_args.kwargs.get("timeout"), a.timeout)
                    if mode == "timeout":
                        self.assertEqual(result.case_report["cases"][0]["status"], "timeout")

    def test_difftest_standalone_matches_verify(self):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "corpus", "out"))
            a = SimpleNamespace(filter="", ids="", oracle="", tag="", workers=1, failed=False, extra="",
                                timeout=1, recover=0, v=False, j=1, suite="corpus-compile",
                                results_json=os.path.join(root, "report.json"))
            model = {"id": "A", "tlc": {"result": "success", "distinct": 1, "generated": 1, "depth": 1}}
            for mode in ("pass", "xpass", "fail", "error", "nonzero", "zero"):
                with self.subTest(mode=mode):
                    entries = [{"suite": "corpus-*", "id": "A", "reason": "known"}] if mode in ("xpass", "error") else []
                    with patch.object(difftest, "ROOT", root), \
                         patch.object(difftest, "select_models", return_value={} if mode == "zero" else {"A": model}), \
                         patch.object(difftest, "load_expected_cases", return_value=entries), \
                         patch.object(difftest, "run_tlx", side_effect=OSError("cannot execute") if mode == "error" else None,
                                      return_value={**model["tlc"], "distinct": 2 if mode == "fail" else 1,
                                                    "exit": 7 if mode == "nonzero" else 0}), \
                         contextlib.redirect_stdout(io.StringIO()):
                        report = difftest.run_models(a, "fake")
                    result = verify.Result("corpus-compile")
                    verify.consume_case_report(result, a.results_json, report["exit_code"])
                    self.assertEqual(report["exit_code"], 2 if mode == "zero" else 0 if mode == "pass" else 1)
                    self.assertEqual(bool(result.error), bool(report["exit_code"]))

    def test_difftest_depth_contract(self):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "corpus", "out"))
            a = SimpleNamespace(filter="", ids="", oracle="", tag="", workers=1, failed=False, extra="",
                                timeout=1, recover=0, v=False, j=1, suite="corpus-interp", results_json=None)
            for kind in ("success", "deadlock", "safety failure", "property failure"):
                oracle = {"result": kind, "violated": "Inv", "distinct": 192, "generated": 192, "depth": 3}
                for workers in (1, 8):
                    for depth in (3, 19):
                        for flags in ([], ["-deadlock"], ["-simulate", "num=1"], ["-generate", "num=1"]):
                            with self.subTest(kind=kind, workers=workers, depth=depth, flags=flags):
                                a.workers = workers
                                model = {"id": "Depth", "tlc": oracle, "flags": flags}
                                with patch.object(difftest, "ROOT", root), \
                                     patch.object(difftest, "select_models", return_value={"Depth": model}), \
                                     patch.object(difftest, "load_expected_cases", return_value=[]), \
                                     patch.object(difftest, "run_tlx", return_value={**oracle, "depth": depth}), \
                                     contextlib.redirect_stdout(io.StringIO()):
                                    report = difftest.run_models(a, "fake")
                                simulation = "-simulate" in flags or "-generate" in flags
                                mismatch = depth != 3 and not simulation and (workers == 1 or kind == "success")
                                self.assertEqual(report["exit_code"], int(mismatch))

    def test_spectest_timeout_argument(self):
        for flags, budget, want in (([], "120", 120), ([], "7", 7), (["--timeout", ".05"], "7", .05)):
            with patch.dict(os.environ, TLX_SPEC_TIMEOUT=budget), \
                 patch.object(sys, "argv", ["spectest.py", *flags, "A"]), \
                 patch.object(spectest, "resolve_names", return_value=["A"]), \
                 patch.object(spectest, "build_tlx", return_value=contextlib.nullcontext("fake")), \
                 patch.object(spectest, "run_specs") as run:
                spectest.main()
            self.assertEqual(run.call_args.args[0].timeout, want)

    def test_spectest_oracle_timeout(self):
        with tempfile.TemporaryDirectory() as root:
            with open(os.path.join(root, "A.tla"), "w") as source:
                source.write("module")
            with patch.object(spectest, "SPECS", root), patch.object(spectest, "TLC_OUT", root), \
                 patch.object(spectest, "run_tlc_raw", side_effect=subprocess.TimeoutExpired(["java"], 1)) as run:
                with self.assertRaises(subprocess.TimeoutExpired):
                    spectest.tlc_output("A", [], True, timeout=1)
                self.assertLessEqual(run.call_args.kwargs["timeout"], 1)
                self.assertGreater(run.call_args.kwargs["timeout"], 0)
            self.assertFalse(os.path.exists(os.path.join(root, "A.out")))

    def test_tlcsuite_retains_missing_oracle_and_retries(self):
        with tempfile.TemporaryDirectory() as root:
            tm = os.path.join(root, "test-model")
            os.makedirs(tm)
            with open(os.path.join(tm, "M.tla"), "w") as f:
                f.write("module")
            case = {"cls": "A", "spec": "M", "path": "", "args": [], "base": "ModelCheckerTestCase",
                    "exit": "SUCCESS", "stats": [], "ignored": False, "nonlit": False, "deadlock": False}
            oracle = os.path.join(root, "oracle.json")
            report_path = os.path.join(root, "report.json")
            success = {"result": "success", "exit": 0, "distinct": 1, "generated": 1, "depth": 1}
            def collect(_, budget):
                return {"result": "timeout"} if budget == 10 else success
            with patch.object(tlcsuite, "suite_dir", return_value=(root, "commit")), \
                 patch.object(tlcsuite, "extract_cases", return_value=[case]), \
                 patch.object(tlcsuite, "WORKDIR", os.path.join(root, "work")), \
                 patch.object(tlcsuite, "ORACLE", oracle), patch.object(tlcsuite, "RESULTS", os.path.join(root, "results.json")), \
                 patch.object(tlcsuite, "tlc_identity", return_value={"jar": "digest"}), \
                 patch.object(tlcsuite, "load_expected", return_value=[]), \
                 patch.object(tlcsuite, "build_tlx", return_value=contextlib.nullcontext("fake")), \
                 patch.object(tlcsuite, "run_tlx", return_value=success), \
                 patch.object(tlcsuite, "run_oracle", side_effect=collect) as run, contextlib.redirect_stdout(io.StringIO()):
                for budget, want, calls in ((10, 1, 1), (10, 1, 1), (20, 0, 2)):
                    with patch.object(sys, "argv", ["tlcsuite.py", "--ids", "A", "--oracle-timeout", str(budget),
                                                   "--results-json", report_path]), self.assertRaises(SystemExit) as exited:
                        tlcsuite.main()
                    self.assertEqual(exited.exception.code, want)
                    self.assertEqual(run.call_count, calls)
                    with open(report_path) as source:
                        report = json.load(source)
                    self.assertEqual(report["selected"], ["A"])
                    self.assertEqual(report["coverage"]["missing"], want)
                    self.assertEqual(report["coverage"]["verified"], 1 - want)
                    self.assertEqual(report["coverage"]["to_test"], 1)
                with open(os.path.join(tm, "M.tla"), "a") as source:
                    source.write("changed")
                with patch.object(sys, "argv", ["tlcsuite.py", "--ids", "A", "--oracle-timeout", "10",
                                               "--results-json", report_path]), self.assertRaises(SystemExit) as exited:
                    tlcsuite.main()
                self.assertEqual(exited.exception.code, 1)
                self.assertEqual(run.call_count, 3)
                with open(report_path) as source:
                    report = json.load(source)
                self.assertEqual(report["selected"], ["A"])
                self.assertEqual(report["coverage"]["stale"], 1)
                self.assertEqual(report["coverage"]["missing"], 1)
                self.assertEqual(report["coverage"]["verified"], 0)
                result = verify.Result("tlcsuite")
                verify.consume_case_report(result, report_path, exited.exception.code)
                self.assertIsNotNone(result.error)

    def test_expected_failure_policy(self):
        entries = [{"suite": "corpus-*", "id": "A", "reason": "known"}]
        for status, want in (("pass", "xpass"), ("fail", "xfail"), ("error", "error")):
            got = tlxlib.judge_case(tlxlib.CaseResult("A", status, {}), entries, "corpus-compile")
            self.assertEqual(got.status, want)

    def test_worker_exceptions_accept_only_their_verdict(self):
        with open(os.path.join(tlxlib.ROOT, "tests", "expected_failures.json")) as source:
            entries = json.load(source)["expected_failures"]
        suite = "spectest-compile-w8"
        for name, kind, passing in (("FzWorkersAPropFirst", "property failure", "pass"),):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as root:
                path = os.path.join(root, "report.json")
                accepted = tlxlib.judge_case(tlxlib.CaseResult(name, "fail", {"kind": kind}), entries, suite)
                self.assertEqual(accepted.status, "xfail")
                report = tlxlib.finish_cases([accepted], [name], path, suite=suite)
                self.assertEqual(report["exit_code"], 0)
                self.assertEqual(report["suite"], suite)
                false_success = tlxlib.judge_case(tlxlib.CaseResult(name, "fail", {"kind": "success"}), entries, suite)
                self.assertEqual(false_success.status, "fail")
                self.assertEqual(tlxlib.finish_cases([false_success], [name], suite=suite)["exit_code"], 1)
                passed = tlxlib.judge_case(tlxlib.CaseResult(name, "pass", {"kind": "success"}), entries, suite)
                self.assertEqual(passed.status, passing)
        non_flaky = [{"suite": "spectest*-w8", "id": "SynthLive", "result": "liveness failure", "reason": "test"}]
        self.assertEqual(tlxlib.judge_case(tlxlib.CaseResult("SynthLive", "fail", {"kind": "liveness failure"}), non_flaky, suite).status, "xfail")
        self.assertEqual(tlxlib.judge_case(tlxlib.CaseResult("SynthLive", "fail", {"kind": "success"}), non_flaky, suite).status, "fail")
        self.assertEqual(tlxlib.judge_case(tlxlib.CaseResult("SynthLive", "pass", {"kind": "success"}), non_flaky, suite).status, "xpass")

    def test_tlcsuite_standalone_matches_verify(self):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "test-model"))
            with open(os.path.join(root, "test-model", "M.tla"), "w") as source:
                source.write("module")
            case = {"cls": "A", "spec": "M", "path": "", "args": [], "base": "ModelCheckerTestCase",
                    "exit": "SUCCESS", "stats": [], "ignored": False, "nonlit": False, "deadlock": False}
            success = {"result": "success", "exit": 0, "distinct": 1, "generated": 1, "depth": 1}
            report_path = os.path.join(root, "report.json")
            expected_path = os.path.join(root, "expected.json")
            for mode in ("pass", "xpass", "fail", "error", "nonzero", "timeout", "zero"):
                with self.subTest(mode=mode):
                    entries = [{"id": "A", "result": "error", "reason": "known"}] if mode == "xpass" else []
                    if mode == "timeout":
                        entries = [{"id": "A", "result": "timeout", "flaky": True, "reason": "known slow case"}]
                    with patch.object(tlcsuite, "suite_dir", return_value=(root, "commit")), \
                         patch.object(tlcsuite, "extract_cases", return_value=[] if mode == "zero" else [case]), \
                         patch.object(tlcsuite, "WORKDIR", os.path.join(root, "work")), \
                         patch.object(tlcsuite, "ORACLE", os.path.join(root, "oracle.json")), \
                         patch.object(tlcsuite, "RESULTS", os.path.join(root, "results.json")), \
                         patch.object(tlcsuite, "EXPECTED", expected_path), \
                         patch.object(tlcsuite, "tlc_identity", return_value={"jar": "digest"}), \
                         patch.object(tlcsuite, "load_expected", return_value=entries), \
                         patch.object(tlcsuite, "build_tlx", return_value=contextlib.nullcontext("fake")), \
                         patch.object(tlcsuite, "run_oracle", return_value=success), \
                         patch.object(tlcsuite, "run_tlx", side_effect=OSError("cannot execute") if mode == "error" else None,
                                      return_value={**success, "distinct": 2 if mode == "fail" else 1,
                                                    "exit": 7 if mode == "nonzero" else 0,
                                                    "result": "timeout" if mode == "timeout" else "success"}), \
                         patch.object(sys, "argv", ["tlcsuite.py", "--ids", "A", "--results-json", report_path,
                                                   *(["--update-expected"] if mode == "error" else [])]), \
                         contextlib.redirect_stdout(io.StringIO()), self.assertRaises(SystemExit) as exited:
                        tlcsuite.main()
                    result = verify.Result("tlcsuite")
                    verify.consume_case_report(result, report_path, exited.exception.code)
                    self.assertEqual(exited.exception.code, 2 if mode == "zero" else 0 if mode in ("pass", "timeout") else 1)
                    self.assertEqual(bool(result.error), bool(exited.exception.code))
                    if mode == "timeout":
                        self.assertEqual(result.case_report["counts"]["xfail"], 1)
                        self.assertEqual(result.case_report["coverage"]["verified"], 0)
                    if mode == "error":
                        with open(expected_path) as source:
                            self.assertEqual(json.load(source)["expected_failures"], [])

    def test_oracle_timeout_retry_and_identity(self):
        with tempfile.TemporaryDirectory() as root:
            spec = os.path.join(root, "M.tla")
            with open(spec, "w") as f:
                f.write("module")
            case = {"dir": root, "tla": "M.tla", "spec": "M", "path": "", "run_args": [], "base": "test", "exit": "SUCCESS", "stats": []}
            identity = {"jar": "digest", "java": "version"}
            meta = tlcsuite.oracle_metadata(case, "commit", identity)
            entry = tlcsuite.oracle_entry(meta, {"result": "timeout"}, 10, case)
            self.assertFalse(tlcsuite.oracle_ready(entry, meta))
            self.assertFalse(tlcsuite.oracle_retry(entry, meta, 10))
            self.assertTrue(tlcsuite.oracle_retry(entry, meta, 20))
            completed = tlcsuite.oracle_entry(meta, {"result": "success"}, 10, case)
            self.assertTrue(tlcsuite.oracle_ready(completed, meta))
            with open(spec, "a") as f:
                f.write("changed")
            changed = tlcsuite.oracle_metadata(case, "commit", identity)
            self.assertFalse(tlcsuite.oracle_ready(completed, changed))
            self.assertTrue(tlcsuite.oracle_retry(completed, changed, 10))
            for altered in ({**meta, "args": ["-deadlock"]}, {**meta, "tlc_identity": {"jar": "new"}},
                            {**meta, "dependency_digest": "new"}):
                self.assertFalse(tlcsuite.oracle_ready(completed, altered))
                self.assertTrue(tlcsuite.oracle_retry(completed, altered, 10))
            failed = tlcsuite.oracle_entry(meta, {"result": "collection error"}, 10, case)
            self.assertIsNone(failed["tlc"])
            self.assertTrue(tlcsuite.oracle_retry(failed, meta, 10))

    def test_oracle_launcher_failure_is_not_semantic_evidence(self):
        case = {"dir": "/scratch", "tla": "M.tla", "run_args": [], "exit": "SUCCESS", "stats": []}
        for prefix in ("", "Picked up JAVA_TOOL_OPTIONS: -Xmx512m\n", "NOTE: Picked up JDK_JAVA_OPTIONS: -Xmx512m\n"):
            with self.subTest(prefix=prefix), patch.object(tlcsuite, "run_tlc_raw", return_value=(
                    prefix + "Error: Could not find or load main class tlc2.TLC\n", 1, .1)):
                result = tlcsuite.run_oracle(case, 10)
            entry = tlcsuite.oracle_entry({}, result, 10, case)
            self.assertFalse(tlcsuite.oracle_ready(entry, {}))
            self.assertIsNone(entry["tlc"])
            self.assertTrue(tlcsuite.oracle_retry(entry, {}, 10))

    def test_spectest_includes(self):
        self.assertEqual(spectest.INCLUDES[1::2], [os.path.join(tlxlib.ROOT, "third_party", d) for d in ("community", "apalache")])

    def test_spectest_workers(self):
        self.assertEqual([spectest.extra_workers(e.split()) for e in ("", "-compile", "-workers 8", "-compile -workers 3", "-workers auto", "-workers")], [1, 1, 8, 3, 0, 1])
        res = lambda result, violated=None, d=5, g=9, depth=3: {"result": result, "violated": violated, "distinct": d, "generated": g, "depth": depth}
        cw = lambda want, got, sim=False: spectest.compare_workers("S1", want, got, sim)[0]
        self.assertEqual(cw(res("safety failure", "Inv"), res("safety failure", "Inv", d=7, g=12)), [])
        self.assertEqual(cw(res("deadlock"), res("deadlock", g=11, depth=19)), [])
        self.assertEqual(cw(res("safety failure", "Inv"), res("safety failure", "Other")), ["violated"])
        self.assertEqual(cw(res("success"), res("deadlock")), ["result"])
        self.assertEqual(cw(res("success"), res("success")), [])
        self.assertEqual(cw(res("success"), res("success", d=6)), ["distinct"])
        self.assertEqual(cw(res("success"), res("success", depth=4)), ["depth"])
        self.assertEqual(cw(res("error"), res("safety failure", "Inv")), [])
        self.assertEqual(cw(res("error"), res("success")), ["result"])
        self.assertEqual(cw(res("success"), res("success", g=99), sim=True), [])
        self.assertEqual(cw(res("success"), res("safety failure", "Inv"), sim=True), ["result", "violated"])
        self.assertTrue(spectest.schedule_dependent("M3"))
        self.assertFalse(spectest.schedule_dependent("S6"))
        self.assertEqual(spectest.compare_workers("M3", res("success"), res("postcondition failure", "Post"), False)[0], [])

    def test_spectest_unnamed_liveness_requires_view_or_symmetry(self):
        # HARNESS-11: fail-repair-pass guard for unnamed liveness verdicts.
        base = {"result": "liveness failure", "violated": None, "distinct": 3, "generated": 5, "depth": 2,
                "trace": [("1: <Init>", "/\\ x = 0")], "lasso": ([[("x", "0")]], 1)}
        with tempfile.TemporaryDirectory() as root:
            def write_cfg(name, body):
                with open(os.path.join(root, name + ".cfg"), "w") as f:
                    f.write(body)

            write_cfg("Plain", "SPECIFICATION Spec\nPROPERTY Prop\n")
            write_cfg("Commented", "SPECIFICATION Spec\n\\* VIEW V\n(* SYMMETRY S *)\nPROPERTY Prop\n")
            write_cfg("WithView", "SPECIFICATION Spec\nVIEW V\nPROPERTY Prop\n")
            write_cfg("WithSym", "SPECIFICATION Spec\nSYMMETRY S\nPROPERTY Prop\n")

            with patch.object(spectest, "SPECS", root):
                for name in ("Plain", "Commented"):
                    diff, _, _ = spectest.compare(name, base, dict(base), False, False, {})
                    self.assertEqual(diff, ["violated"], name)
                named = {**base, "violated": "Prop"}
                with patch.object(spectest.tracecheck, "check_against", return_value=("valid", "")) as check:
                    diff, note, _ = spectest.compare("Plain", base, named, True, False, {})
                self.assertEqual(diff, [])
                self.assertEqual(note, "violated properties differ, valid")
                check.assert_called_once()
                self.assertEqual(check.call_args.args[5], ["Prop"])
                self.assertTrue(check.call_args.kwargs["simulation"])
                # Control: VIEW / SYMMETRY allows unnamed liveness (D-10) and validates differing traces.
                for name in ("WithView", "WithSym"):
                    diff, _, _ = spectest.compare(name, base, dict(base), False, False, {})
                    self.assertEqual(diff, [], name)
                    diff_trace = {**base, "trace": [("1: <Init>", "/\\ x = 1")], "lasso": ([[("x", "1")]], 1)}
                    with patch.object(spectest.tracecheck, "check_against", return_value=("valid", "")) as check:
                        diff, note, _ = spectest.compare(name, base, diff_trace, False, False, {})
                    self.assertEqual(diff, [], name)
                    self.assertEqual(note, "trace differs, valid", name)
                    check.assert_called_once()
                    self.assertIsNone(check.call_args.args[5])

    def test_spectest_simulation_counterexample_validation(self):
        # HARNESS-11: differing simulation counterexamples invoke tracecheck(..., simulation=True)
        # without requiring BFS trace-length equality, and reject invalid traces.
        want = {"result": "safety failure", "violated": "Inv", "distinct": 2, "generated": 4, "depth": 2,
                "trace": [("1: <Init>", "/\\ x = 0"), ("2: <Next>", "/\\ x = 1")],
                "lasso": ([[("x", "0")], [("x", "1")]], None)}
        longer_got = {**want, "distinct": 9, "generated": 20, "depth": 3,
                      "trace": [("1: <Init>", "/\\ x = 0"), ("2: <Next>", "/\\ x = 2"), ("3: <Next>", "/\\ x = 1")],
                      "lasso": ([[("x", "0")], [("x", "2")], [("x", "1")]], None)}
        with tempfile.TemporaryDirectory() as root:
            with open(os.path.join(root, "Sim.cfg"), "w") as f:
                f.write("SPECIFICATION Spec\nINVARIANT Inv\n")
            with patch.object(spectest, "SPECS", root):
                with patch.object(spectest.tracecheck, "check_against", return_value=("invalid", "bad step")) as check:
                    diff, _, detail = spectest.compare("Sim", want, longer_got, True, False, {})
                self.assertEqual(diff, ["trace"])
                self.assertIn("invalid: bad step", detail)
                check.assert_called_once()
                self.assertTrue(check.call_args.kwargs["simulation"])
                with patch.object(spectest.tracecheck, "check_against", return_value=("valid", "")) as check:
                    diff, note, _ = spectest.compare("Sim", want, longer_got, True, False, {})
                self.assertEqual(diff, [])
                self.assertEqual(note, "trace differs, valid")
                check.assert_called_once()
                self.assertTrue(check.call_args.kwargs["simulation"])
                bfs_longer = {**want, "trace": longer_got["trace"], "lasso": longer_got["lasso"]}
                with patch.object(spectest.tracecheck, "check_against") as check:
                    diff, _, _ = spectest.compare("Sim", want, bfs_longer, False, False, {})
                self.assertEqual(diff, ["trace length"])
                check.assert_not_called()

    def test_spectest_simulation_trace_validity_accounting(self):
        # HARNESS-05 / HARNESS-21: simulation runs with traces record "trace validity" truthfully.
        verdict = {"result": "safety failure", "violated": "Inv", "exit": 12, "distinct": 2, "generated": 4,
                   "depth": 2, "trace": [("1: <Init>", "/\\ x = 0")], "lasso": ([[("x", "0")]], None)}
        with tempfile.TemporaryDirectory() as root:
            Path = lambda name: os.path.join(root, name)
            with open(Path("Sim.tla"), "w") as f:
                f.write("module")
            with open(Path("Sim.cfg"), "w") as f:
                f.write("SPECIFICATION Spec\nINVARIANT Inv\n")
            with open(Path("Sim.flags"), "w") as f:
                f.write("-simulate num=5\n")
            for note, expect_checked in (("trace differs, valid", True), ("trace differs, unvalidated: no java", False)):
                with self.subTest(note=note):
                    report_path = Path("report.json")
                    a = SimpleNamespace(refresh=False, extra="", names=["Sim"], suite=None, timeout=7, results_json=report_path)
                    with patch.object(spectest, "SPECS", root), patch.object(spectest, "VALIDATED", Path("validated.json")), \
                         patch.object(spectest, "tlc_output", return_value=("oracle", 12, False)), \
                         patch.object(spectest, "must", return_value=verdict), \
                         patch.object(spectest, "load_expected_cases", return_value=[]), \
                         patch.object(spectest, "compare", return_value=([], note, "")), \
                         patch.object(spectest, "run_proc", return_value=tlxlib.ProcResult("", "", 12, 0)), \
                         contextlib.redirect_stdout(io.StringIO()), self.assertRaises(SystemExit) as exited:
                        spectest.run_specs(a, ["Sim"], "fake")
                    self.assertEqual(exited.exception.code, 0)
                    with open(report_path) as f:
                        details = json.load(f)["cases"][0]["details"]
                    if expect_checked:
                        self.assertIn("trace validity", details["checked"])
                        self.assertNotIn("trace validity", details["skipped"])
                    else:
                        self.assertNotIn("trace validity", details["checked"])
                        self.assertEqual(details["skipped"]["trace validity"], note)

    def test_fuzzer_reports(self):
        runner = fuzz_runner.Runner(None, "/unused")
        runner.note_coverage("compile", "IR: 2/3 actions lowered, 1 fully typed; IR nodes 20 (4 boxed, 5 interpreter)\nnative code: 1/3 actions, 2/4 invariants")
        self.assertEqual(runner.stats["compile"], {"native_actions": 1, "actions": 6, "native_invs": 2, "invs": 4,
                                                  "ir_nodes": 20, "ir_boxed": 4, "ir_interp": 5, "lowered": 2})
        self.assertEqual(coverage.ACTION_REPORT.search("2/3 actions lowered, 1 fully typed; IR nodes 20 (4 boxed, 5 interpreter)").groups(),
                         ("2", "3", "1", "20", "4", "5"))
        self.assertEqual(coverage.PRED_REPORT.search("IR action properties: 2 lowered; IR nodes 9 (1 boxed, 2 interpreter)").groups(),
                         ("action properties", "2", "9", "1", "2"))
        self.assertIsNone(coverage.ACTION_REPORT.search("IR invariants: 2 lowered; IR nodes 9 (1 boxed, 2 interpreter)"))

    def test_expected_failures(self):
        entries = [{"suite": "spec*", "id": "A*", "result": "error", "reason": "known"},
                   {"suite": "spec*", "id": "B*", "flaky": True, "reason": "random"}]
        result = verify.Result("spectest")
        result.failed = {"A1": ("error", "line"), "A2": ("timeout", "line2"), "B1": ("success", "line3")}
        result.passed = ["A3", "B2"]
        verify.classify(result, entries)
        self.assertEqual(result.expected, [("A1", "known"), ("B1", "random")])
        self.assertEqual(result.unexpected, [("A2", "line2")])
        self.assertEqual(result.fixed, [("A3", "known")])
        self.assertTrue(verify_compare.is_flaky(entries[1:], "spectest", "B1", ["success"]))
        self.assertFalse(verify_compare.is_flaky(entries[1:], "corpus", "B1", ["success"]))

    def test_log_contract(self):
        with tempfile.NamedTemporaryFile(mode="w+") as log:
            log.write("PASS A1 tlc={} tlx={'result': 'success', 'distinct': 5}\n"
                      "FAIL Model tlc=error tlx=timeout/None/None/None (0s vs 1s)\n"
                      "PASS Sim tlc=success tlx=success/None/12/None (0s vs 1s)\n"
                      "test example::test ... ok\n")
            log.flush()
            self.assertEqual(verify_compare.outcomes(log.name), {"A1": "{'result': 'success', 'distinct': 5}",
                                                               "Model": "timeout/None/None/None", "Sim": "success/None/*/None",
                                                               "example::test": "ok"})

    def test_bench_builds_release(self):
        with patch.object(runner, "build_tlx") as build:
            runner.build_release("p-")
            build.assert_called_once_with(profile="release", prefix="p-")
        def old(copy=True, *, release=True, prefix="tlx-run-", build=True):
            return prefix
        with patch.object(runner, "build_tlx", side_effect=old):
            self.assertEqual(runner.build_release("p-"), "p-")

    def bench_compare(self, left, right, metric="wall"):
        with tempfile.TemporaryDirectory() as root:
            paths = [os.path.join(root, name + ".json") for name in ("a", "b")]
            for path, runs in zip(paths, (left, right)):
                with open(path, "w") as out:
                    json.dump({"runs": runs}, out)
            output = io.StringIO()
            args = SimpleNamespace(a=paths[0], b=paths[1], metric=metric, threshold=.05, min_delta=.05, max_noise=.05)
            with patch("sys.stdout", output), self.assertRaises(SystemExit) as exit:
                bench.cmd_compare(args)
            return exit.exception.code, output.getvalue()

    @staticmethod
    def bench_run(walls, **extra):
        return {"tier": "medium", "walls": walls, "cpu": walls, "distinct": 10, "result": "success", **extra}

    def test_bench_compare_pass(self):
        code, output = self.bench_compare({"M": self.bench_run([1, 1, 1])}, {"M": self.bench_run([1.01, 1.02, 1.01])})
        self.assertEqual(code, 0)
        self.assertIn("PASS", output)
        self.assertIn("noise", output)

    def test_bench_compare_regression(self):
        code, output = self.bench_compare({"M": self.bench_run([1, 1, 1])}, {"M": self.bench_run([2, 2, 2])})
        self.assertEqual(code, 1)
        self.assertIn("REGRESSION", output)

    def test_bench_compare_noise_inconclusive(self):
        for walls in ([2, 10, 10], [1, 1, 10]):
            with self.subTest(walls=walls):
                code, output = self.bench_compare({"M": self.bench_run([1, 1, 1])}, {"M": self.bench_run(walls)})
                self.assertEqual(code, 2)
                self.assertIn("INCONCLUSIVE", output)
                self.assertIn("noise", output)
                self.assertIn("re-run", output)

    def test_bench_compare_missing_samples(self):
        good = {"M": self.bench_run([1, 1, 1])}
        cases = [{}, {"M": self.bench_run([])}, {"M": self.bench_run([1])}, {"M": self.bench_run([1, 1])},
                 {"M": self.bench_run([1, 1, 1, 1])}, {"M": self.bench_run([1, 0, 1])},
                 {"M": self.bench_run([1, None, 1])}, {"M": self.bench_run([1, float("nan"), 1])},
                 {"M": self.bench_run([1, 1, 1], result="timeout")},
                 {"M": self.bench_run([1, 1, 1], result="error")},
                 {"M": self.bench_run([1, 1, 1], cpu=[1, None, 1])}]
        for incomplete in cases:
            for left, right in ((good, incomplete), (incomplete, good)):
                with self.subTest(left=left, right=right):
                    code, output = self.bench_compare(left, right, metric="cpu")
                    self.assertEqual(code, 2)
                    self.assertIn("INCONCLUSIVE", output)
        code, output = self.bench_compare({}, {})
        self.assertEqual(code, 2)
        self.assertIn("INCONCLUSIVE", output)

    def test_bench_compare_counts_override_noise(self):
        code, output = self.bench_compare({"M": self.bench_run([1, 1, 1])},
                                          {"M": self.bench_run([2, 10, 10], distinct=11)})
        self.assertEqual(code, 1)
        self.assertIn("DISTINCT", output)

    def test_bench_compare_regression_precedes_inconclusive(self):
        code, output = self.bench_compare({"M": self.bench_run([1, 1, 1]), "N": self.bench_run([1, 1, 1])},
                                          {"M": self.bench_run([2, 2, 2]), "N": self.bench_run([2, 10, 10])})
        self.assertEqual(code, 1)
        self.assertIn("1 regression(s), 0 improvement(s), 1 inconclusive timing(s)", output)

    def test_bench_compare_cpu_and_absolute_threshold(self):
        left = {"M": self.bench_run([1, 1, 1])}
        right = {"M": self.bench_run([2, 10, 10], cpu=[1, 1, 1])}
        code, output = self.bench_compare(left, right, metric="cpu")
        self.assertEqual(code, 0)
        self.assertIn("PASS", output)
        code, output = self.bench_compare({"M": self.bench_run([.01] * 3)}, {"M": self.bench_run([.02] * 3)})
        self.assertEqual(code, 0)
        code, output = self.bench_compare({"M": self.bench_run([2] * 3)}, left)
        self.assertEqual(code, 0)
        self.assertIn("1 improvement(s)", output)

    def test_bench_fixed_stress_selection(self):
        with tempfile.TemporaryDirectory() as root:
            cfg = os.path.join(root, "bench", "stress", "ClockSettles.cfg")
            os.makedirs(os.path.dirname(cfg))
            with open(cfg, "w") as source:
                source.write("SPECIFICATION Spec\nPROPERTY ClockSettles\n")
            with patch.object(bench_models, "ROOT", root), \
                    patch.object(bench_models, "load_oracle", return_value={}):
                selected = bench_models.select(["stress"], 1)["stress"]
                self.assertEqual(selected, ["bench/ClockSettles", "MultiPaxos-SMR/MultiPaxos_MC"])
                models = bench_models.oracle(selected)
            clock = models["bench/ClockSettles"]
            self.assertEqual(clock["cfg"], cfg)
            with open(clock["cfg"]) as source:
                self.assertIn("PROPERTY ClockSettles", source.read())
            self.assertIn("tlaplus-tests/test-model/examples/", clock["tla"])
            self.assertTrue(models["MultiPaxos-SMR/MultiPaxos_MC"]["cfg"].endswith("MultiPaxos_MC.cfg"))

    def test_verify_profile_args(self):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "scripts"))
            ctx = SimpleNamespace(wt=root, profile="release")
            for script in ("spectest.py", "difftest.py"):
                with open(os.path.join(root, "scripts", script), "w") as source:
                    source.write("add_profile_args(ap)\n")
                self.assertEqual(verify.profile_args(ctx, script), ["--profile", "release"])
                with open(os.path.join(root, "scripts", script), "w") as source:
                    source.write("ap.add_argument('--release')\n")
            self.assertEqual(verify.profile_args(ctx, "spectest.py"), [])
            self.assertEqual(verify.profile_args(ctx, "difftest.py"), ["--release"])

    def test_verify_external_suites(self):
        suites = {s[0]: s for s in verify.SUITES}
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "scripts"))
            with open(os.path.join(root, "scripts", "difftest.py"), "w") as source:
                source.write("add_profile_args(ap)\n")
            ctx = SimpleNamespace(wt=root, profile="release", env={}, cache=None, logdir=root, jobs=16, tier="quick",
                                  verbose=False, filter="", quick_corpus=["A/B"])

            def run(name, filter=""):
                ctx.filter = filter
                calls = []
                with patch.object(verify, "run_logged", side_effect=lambda cmd, *_: calls.append(cmd) or (0, "0/0 passed (this run)\n")):
                    _, _, kind, args, env = suites[name]
                    verify.run_suite(name, kind, args, env, ctx)
                return calls

            [cmd] = run("corpus-ext")
            self.assertNotIn("--ids", cmd)
            self.assertEqual(cmd[cmd.index("--filter") + 1], "ext/")
            [cmd] = run("corpus-ext-large", "ext/ccf/")
            self.assertEqual([cmd[i + 1] for i, a in enumerate(cmd) if a == "--filter"], ["ext/ccf/"])
            self.assertEqual(cmd[cmd.index("--oracle") + 1], "tlc-ext-large")
            self.assertEqual(cmd[cmd.index("-j") + 1], "1")
            self.assertEqual(cmd[cmd.index("--tiers") + 1], "medium,large")
            self.assertEqual(run("corpus-ext", "DieHard"), [])
            [cmd] = run("corpus-compile", "DieHard")
            self.assertEqual(cmd[cmd.index("--filter") + 1], "DieHard")

    def test_verify_cargo_preflight(self):
        with tempfile.TemporaryDirectory() as root:
            with open(os.path.join(root, "Cargo.toml"), "w") as manifest:
                manifest.write("[profile.test-release]\n")
            ctx = SimpleNamespace(env={}, cache=None, logdir=root, wt=root, jobs=3, verbose=False)
            with patch.object(verify, "run_logged", side_effect=[(0, "python ok"), (0, "test unit ... ok\n")]) as run:
                result = verify.run_suite("cargo-test", "cargo-test", [], {}, ctx)
            self.assertIsNone(result.error)
            self.assertEqual(run.call_args_list[0].args[0], [sys.executable, "-m", "unittest", "discover", "-s", "scripts", "-p", "test_*.py"])
            self.assertEqual(run.call_args_list[1].args[0][:4], ["cargo", "test", "--profile", "test-release"])
            with patch.object(verify, "run_logged", return_value=(1, "failed")) as run:
                self.assertIn("Python driver tests failed", verify.run_suite("cargo-test", "cargo-test", [], {}, ctx).error)
                self.assertEqual(run.call_count, 1)

    def test_verify_clippy_gate(self):
        with tempfile.TemporaryDirectory() as root:
            ctx = SimpleNamespace(env={}, cache=None, logdir=root, wt=root, jobs=3, verbose=False)
            self.assertFalse(verify.has_workspace_lints(root))
            with open(os.path.join(root, "Cargo.toml"), "w") as manifest:
                manifest.write("[workspace]\n")
            self.assertFalse(verify.has_workspace_lints(root))
            with patch.object(verify, "run_logged", return_value=(0, "")) as run:
                verify.run_suite("build", "build", [], {}, ctx)
            self.assertEqual([c.args[0][:2] for c in run.call_args_list], [["cargo", "build"]])
            with open(os.path.join(root, "Cargo.toml"), "w") as manifest:
                manifest.write("[workspace]\n\n[workspace.lints.clippy]\n")
            self.assertTrue(verify.has_workspace_lints(root))
            outs = [(0, ""), (0, "warning: manual implementation of `.is_multiple_of()`\nwarning: `tlx-cli` (bin \"tlx\") generated 1 warning\n")]
            with patch.object(verify, "run_logged", side_effect=outs) as run:
                result = verify.run_suite("build", "build", [], {}, ctx)
            self.assertEqual(run.call_args_list[1].args[0][:6], ["cargo", "clippy", "--workspace", "--release", "--all-targets", "-j"])
            self.assertEqual(result.warnings, ["warning: manual implementation of `.is_multiple_of()`"])

    def test_bench_usage(self):
        result = tlxlib.ProcResult("Model checking completed. No error has been found.\n", "", 0, 1.25,
                                   rusage=SimpleNamespace(ru_utime=.5, ru_stime=.25, ru_maxrss=1 << 20))
        with patch.object(runner, "run_proc", return_value=result) as run:
            measured = runner.tlx({"tla": "Spec.tla", "cfg": "Spec.cfg"}, [], 10, exe="private-tlx")
        self.assertEqual(measured["result"], "success")
        self.assertEqual(measured["cpu_s"], .75)
        self.assertEqual(run.call_args.args[0][0], os.path.abspath("private-tlx"))
        self.assertTrue(run.call_args.kwargs["rusage"])

    def test_bench_external_models(self):
        sel = bench_models.external_selection("small,medium")
        self.assertEqual(sorted(sel), ["ext-medium", "ext-small"])
        self.assertTrue(all(k.startswith("ext/") for ks in sel.values() for k in ks))
        medium = sel["ext-medium"][0]
        self.assertEqual(bench_models.external_selection("small,medium", medium), {"ext-medium": [medium]})
        with patch.object(bench_models, "load_oracle", return_value={}):
            d = bench_models.oracle([medium])
        self.assertEqual((d[medium]["tlc"], d[medium]["tier"]), ({}, "medium"))
        self.assertTrue(d[medium]["cfg"].endswith(".cfg"))
        with patch.object(bench_models, "load_oracle", return_value={}):
            self.assertEqual(bench_models.oracle(), {})
        from cloud import config as cloud_config
        self.assertIn("--include=/external/***", cloud_config.THIRD_PARTY_FILTER)
        self.assertLess(cloud_config.THIRD_PARTY_FILTER.index("--include=/external/***"), cloud_config.THIRD_PARTY_FILTER.index("--exclude=*"))

    def test_bench_report_markdown(self):
        run = lambda tier, model, mode, w, t, result="success", d=10: {
            "tier": tier, "model": model, "mode": mode, "workers": w, "min": t, "walls": [t], "cpu": [t], "result": result, "distinct": d}
        rs = [run("ext-small", "A", "tlc", 1, 8.0), run("ext-small", "A", "tlc", 16, 2.0), run("ext-small", "A", "interp", 1, 4.0),
              run("ext-small", "A", "compile", 1, 4.0), run("ext-small", "A", "compile", 16, 0.5),
              run("ext-medium", "B", "tlc", 1, 100.0, "deadlock", 7), run("ext-medium", "B", "compile", 1, 10.0, "deadlock", 9),
              run("ext-medium", "B", "compile", 16, 1.0, "safety failure", 9),
              run("ext-medium", "C", "tlc", 1, 50.0, "timeout"), run("ext-medium", "C", "compile", 1, 5.0),
              run("ext-large", "D", "tlc", 1, 50.0, "timeout"), run("ext-large", "D", "tlc", 16, 20.0), run("ext-large", "D", "compile", 16, 2.0)]
        h = {"runs": {f"{r['tier']}:{r['model']}:{r['mode']}:{r['workers']}w": r for r in rs}}
        self.assertTrue(bench_report.counts_check(rs[3], rs[0]))
        self.assertFalse(bench_report.counts_check({**rs[3], "distinct": 11}, rs[0]))
        self.assertTrue(bench_report.counts_check(rs[6], rs[5]))
        self.assertFalse(bench_report.counts_check(rs[7], rs[5]))
        self.assertIsNone(bench_report.counts_check(rs[9], rs[8]))
        out = bench_report.report_markdown(h)
        rows = {table_cells(l)[0]: table_cells(l) for l in out if l.startswith("| ") and not l.startswith("| model")}
        self.assertEqual(rows["A"][1:], ["ext-small", "success", "10", "8.00", "2.00", "4.00", "4.00", "0.50", "2.0×", "2.0×", "4.0×", "✓"])
        self.assertEqual(rows["B"][-1], "✗")
        self.assertEqual(rows["C"][4:8] + rows["C"][-1:], [">50", "-", "-", "5.00", "?"])
        self.assertEqual(rows["C"][10], ">10.0×")
        self.assertEqual(rows["D"][2:6] + rows["D"][-2:], ["success", "10", ">50", "20.00", "10.0×", "✓"])
        self.assertEqual(rows["tier ext-medium"][1:4], ["2", "-", "10.0×"])
        self.assertEqual(rows["all"][1:5], ["4", "2.0×", f"{(2.0 * 10.0) ** .5:.1f}×", f"{(4.0 * 10.0) ** .5:.1f}×"])
        self.assertEqual(rows["TLC 1w >= 60 s"][1], "1")
        self.assertIn("A (2.0×)", out[-3])
        self.assertNotIn("B (", out[-3])
        self.assertIn("16w is less than 3×", out[-1])
        self.assertNotIn("A (", out[-1])
        rs += [run("ext-small", "E", "tlc", 1, 8.0), run("ext-small", "E", "tlc", 16, 2.0, d=11), run("ext-small", "E", "compile", 16, 0.5)]
        out = bench_report.report_markdown({"runs": {f"{r['tier']}:{r['model']}:{r['mode']}:{r['workers']}w": r for r in rs}})
        rows = {table_cells(l)[0]: table_cells(l) for l in out if l.startswith("| ") and not l.startswith("| model")}
        self.assertEqual(rows["E"][-1], "✓")
        self.assertIn("E (success 11 vs success 10)", out[-1])

    def test_bench_scale_helpers(self):
        self.assertEqual(bench_machine.scale_workers("16,1,max, 64", 192), [1, 16, 64, 192])
        topo = bench_machine.parse_lscpu("CPU(s):  192\nThread(s) per core:  2\nCore(s) per socket:  96\nSocket(s):  1\n"
                                 "NUMA node(s):  2\nNUMA node0 CPU(s):  0-47,96-143\nNUMA node1 CPU(s):  48-95,144-191\n")
        self.assertEqual((topo["cpus"], topo["threads_per_core"], topo["cores_per_socket"], topo["sockets"], topo["numa_nodes"]),
                         ("192", "2", "96", "1", "2"))
        self.assertEqual(topo["numa_cpus"], {"node0": "0-47,96-143", "node1": "48-95,144-191"})
        self.assertEqual(sorted(bench_models.scale_models(["bench/MCLamportMutex_clock14"])), ["bench/MCLamportMutex_clock14"])
        for k in bench_models.SCALE_CFGS:
            self.assertTrue(k.startswith("bench/") and k.split("/", 1)[1], k)

    def test_bench_scale_report(self):
        run = lambda t, d=50, result="success": {"min": t, "result": result, "distinct": d}
        tlc = lambda t, d=50: {"wall_s": t, "result": "success", "distinct": d}
        h = {"models": {
            "A": {"warmup": run(1.0), "tlx": {"1": run(64.0), "4": run(20.0)}, "tlc": {"1": tlc(640.0), "4": tlc(320.0)}},
            "B": {"warmup": run(1.0), "tlx": {"1": run(10.0), "4": run(5.0, d=51)}, "tlc": {"4": tlc(50.0)}},
            "C": {"tlx": {"1": run(1.0)}, "tlc": {}},
            "D": {"tlx": {"1": run(1.0, d=9)}, "tlc": {}, "reference": {"distinct": 9, "source": "tlc-x"}},
        }}
        self.assertEqual([bench_report.scale_counts(h["models"][k]) for k in "ABCD"], ["✓", "✗", "?", "✓"])
        unfinished = {"tlx": {"1": run(1.0), "4": {"result": "timeout", "min": 9.0}}, "tlc": {"4": {"result": "killed", "wall_s": 3.0}}}
        self.assertEqual(bench_report.scale_counts(unfinished), "?")
        self.assertEqual(bench_report.scale_counts({**unfinished, "tlc": {**unfinished["tlc"], "1": tlc(9.0)}}), "✓")
        self.assertEqual(bench_report.scale_counts({**unfinished, "tlc": {"1": {**tlc(9.0), "result": "deadlock"}}}), "✗")
        out = bench_report.scale_report(h)
        rows = {(i // 5, table_cells(l)[2]): table_cells(l)[3:5] for i, l in enumerate(out[2:22])}
        self.assertEqual(rows[0, "tlx s"], ["64.00", "20.00"])
        self.assertEqual(rows[0, "tlx speedup over TLC"], ["10.0×", "16.0×"])
        self.assertEqual(rows[0, "tlx efficiency"], ["100%", "80%"])
        self.assertEqual(rows[0, "TLC efficiency"], ["100%", "50%"])
        self.assertEqual(rows[1, "TLC efficiency (vs 4w)"], ["-", "100%"])
        self.assertEqual(rows[1, "tlx speedup over TLC"], ["-", "10.0×"])
        gm = {table_cells(l)[0]: table_cells(l)[1:] for l in out[23:]}
        self.assertEqual(gm["tlx speedup over TLC"], ["10.0×", f"{(16.0 * 10.0) ** .5:.1f}×"])
        self.assertEqual(gm["TLC efficiency (models with a TLC 1w run)"], ["100%", "50%"])


class ExternalCorpora(unittest.TestCase):
    """corpus/external.json, scripts/fetch-external.py, the external models of scripts/corpus.py."""

    @classmethod
    def setUpClass(cls):
        cls.fx = external_fetch
        with open(os.path.join(tlxlib.ROOT, "corpus", "external.json")) as source:
            cls.manifest = json.load(source)

    def tarball(self, members):
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w:gz") as tar:
            for name, data in members.items():
                info = tarfile.TarInfo(name)
                if data is None:
                    info.type, info.linkname = tarfile.SYMTYPE, "/etc/passwd"
                    tar.addfile(info)
                else:
                    info.size = len(data)
                    tar.addfile(info, io.BytesIO(data))
        return buf.getvalue()

    def test_manifest(self):
        repos = {**self.manifest["repos"], **self.manifest["suites"]}
        for name, repo in repos.items():
            self.assertRegex(repo["commit"], r"^[0-9a-f]{40}$", name)
            self.assertTrue(repo.get("license") and repo.get("attribution"), name)
            self.assertIn(repo.get("fetch", "tarball"), ("tarball", "files"), name)
            if repo.get("fetch") == "files":
                self.assertTrue(repo.get("include"), name)
        ids = set()
        for m in self.manifest["models"]:
            self.assertIn(m["repo"], self.manifest["repos"], m["name"])
            self.assertIn(m["tier"], manifest.EXTERNAL_TIERS, m["name"])
            self.assertTrue(m["tla"].endswith(".tla") and m["cfg"].endswith(".cfg"), m["name"])
            self.assertNotIn((m["repo"], m["name"]), ids)
            ids.add((m["repo"], m["name"]))
            self.assertFalse(os.path.isabs(m["tla"]) or os.path.isabs(m["cfg"]), m["name"])
        overlay = os.path.join(tlxlib.ROOT, "corpus", "external")
        for name in os.listdir(overlay):
            self.assertIn(name, self.manifest["repos"])

    def test_cli_wrapper_lists_the_manifest(self):
        result = subprocess.run(
            [sys.executable, os.path.join(tlxlib.ROOT, "scripts", "fetch-external.py"), "--list"],
            capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("alpha-zk", result.stdout)

    def test_unpack_tarball(self):
        data = self.tarball({"repo-abc/": None, "repo-abc/root/a.tla": b"A", "repo-abc/root/sub/b.cfg": b"B", "repo-abc/other/c.tla": b"C",
                             "repo-abc/root/link": None, "repo-abc/root/../../escape": b"X"})
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(self.fx.unpack_tarball(data, tmp, "root"), 2)
            self.assertEqual(sorted(os.listdir(tmp)), ["a.tla", "sub"])
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(self.fx.unpack_tarball(data, tmp, "", ["other"]), 1)
            self.assertEqual(os.listdir(tmp), ["other"])
        self.assertIsNone(self.fx.safe_member("a/../b"))

    def test_overlay(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(self.fx, "OVERLAY", os.path.join(tmp, "overlay")):
            os.makedirs(os.path.join(tmp, "overlay", "r", "d"))
            with open(os.path.join(tmp, "overlay", "r", "d", "x.cfg"), "w") as f:
                f.write("ours")
            dest = os.path.join(tmp, "tree")
            os.makedirs(os.path.join(dest, "d"))
            with open(os.path.join(dest, "d", "x.cfg"), "w") as f:
                f.write("upstream")
            digest = self.fx.apply_overlay("r", dest)
            with open(os.path.join(dest, "d", "x.cfg")) as f:
                self.assertEqual(f.read(), "ours")
            self.assertEqual(digest, self.fx.apply_overlay("r", dest))
            self.assertEqual(self.fx.apply_overlay("none", dest), self.fx.apply_overlay("none2", dest))

    def test_external_models(self):
        ms = corpus.external_models(("small", "medium", "large", "huge"))
        self.assertEqual(len(ms), len(self.manifest["models"]))
        self.assertTrue(all(m["id"].startswith("ext/") and m["id"].count("/") == 2 for m in ms))
        self.assertTrue(all(m["tla"].startswith(manifest.EXTERNAL) and m["cfg"].startswith(manifest.EXTERNAL) for m in ms))
        default = {m["id"] for m in corpus.external_models()}
        self.assertTrue(all(m["tier"] in ("small", "medium") for m in ms if m["id"] in default))
        self.assertTrue(default <= {m["id"] for m in ms})

    def test_select(self):
        args = lambda **kw: SimpleNamespace(**{"source": "examples", "tier": "", "repos": "", "name": "", "min_runtime": 0, "max_runtime": 10, **kw})
        ms, name = corpus.select(args(source="external"))
        self.assertEqual(name, "tlc-ext")
        self.assertTrue(all(m["id"].startswith("ext/") for m in ms))
        self.assertEqual(corpus.select(args(source="external", tier="large"))[1], "tlc-ext-large")
        self.assertEqual(corpus.select(args(source="external", tier="small", name="mine"))[1], "mine")
        with patch.object(corpus, "models", return_value=[]) as models:
            self.assertEqual(corpus.select(args()), ([], "tlc"))
            self.assertEqual(models.call_args.args, (10, 0))
            self.assertEqual(corpus.select(args(tier="large")), ([], "tlc-large"))
            self.assertEqual(models.call_args.args, (700, 61))
            self.assertEqual(corpus.select(args(tier="huge")), ([], "tlc-huge"))
            self.assertEqual(models.call_args.args, (corpus.HUGE_MAX_RUNTIME, corpus.HUGE_MIN_RUNTIME))
        self.assertLess(corpus.HUGE_MAX_RUNTIME, manifest.secs("unknown"))
        self.assertGreater(manifest.secs("00:11:41"), 700)

    def test_load_oracle_external_only_by_name(self):
        with tempfile.TemporaryDirectory() as tmp:
            os.makedirs(os.path.join(tmp, "corpus", "out"))
            for name, key in (("tlc", "A/B"), ("tlc-ext", "ext/r/m")):
                with open(os.path.join(tmp, "corpus", "out", name + ".json"), "w") as f:
                    json.dump({key: {"id": key, "tla": "third_party/x.tla"}}, f)
            with patch.object(tlxlib, "ROOT", tmp):
                self.assertEqual(sorted(tlxlib.load_oracle()), ["A/B"])
                self.assertEqual(sorted(tlxlib.load_oracle("", "A/B")), ["A/B"])
                self.assertEqual(sorted(tlxlib.load_oracle("ext/")), ["ext/r/m"])
                self.assertEqual(sorted(tlxlib.load_oracle("", "A/B,ext/r/m")), ["A/B", "ext/r/m"])
            with open(os.path.join(tmp, "corpus", "out", "tlc-ext-large.json"), "w") as f:
                json.dump({"ext/r/big": {"id": "ext/r/big", "tla": "third_party/y.tla"}}, f)
            with patch.object(tlxlib, "ROOT", tmp):
                self.assertEqual(sorted(tlxlib.load_oracle("ext/", oracles="tlc-ext-large")), ["ext/r/big", "ext/r/m"])
                self.assertEqual(sorted(tlxlib.load_oracle("", oracles=["tlc-ext-large"])), ["A/B", "ext/r/big"])


class TlcSuite(unittest.TestCase):
    JUNIT = """package tlc2;
public class %s extends ModelCheckerTestCase {
	public %s() { super("Spec", "dir", new String[] { "-config", "X.tla", "-workers", "1" }, EC.ExitStatus.VIOLATION_SAFETY); }
	@Test public void testSpec() { assertTrue(recorder.recorded(EC.TLC_STATS)); assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "10", "7", "0")); }
	@Override protected boolean checkDeadLock() { return true; }
}
"""

    def tree(self, tmp):
        for pkg, cls in (("a", "OneTest"), ("b", "Dup"), ("c", "Dup")):
            os.makedirs(os.path.join(tmp, "test", pkg), exist_ok=True)
            with open(os.path.join(tmp, "test", pkg, cls + ".java"), "w") as f:
                f.write(self.JUNIT % (cls, cls))
        with open(os.path.join(tmp, "test", "a", "Other.java"), "w") as f:
            f.write("public class Other extends Something { }\n")
        with open(os.path.join(tmp, "test", "a", "Susp.java"), "w") as f:
            f.write('@Ignore public class Susp extends PCalModelCheckerTestCase { public Susp() { super("P", "pcal", new String[] { "-wf" }); } }\n')
        with open(os.path.join(tmp, "test", "a", "Lit.java"), "w") as f:
            f.write('public class Lit extends ModelCheckerTestCase { public Lit() { super("L", new String[] { ARG, "-x" }); } }\n')
        with open(os.path.join(tmp, "test", "a", "Sep.java"), "w") as f:
            f.write('public class Sep extends ModelCheckerTestCase { public Sep() { super("S", new String[] { "-dumpTrace", "json", "states" + File.separator + "S.json" /* comment */ }); } }\n')
        with open(os.path.join(tmp, "test", "a", "DynPath.java"), "w") as f:
            f.write('public class DynPath extends ModelCheckerTestCase { public DynPath() { super("D", new String[] { "-dumptrace", "tlcaction", "states" + FileUtil.separator + DynPath.class.getCanonicalName() + ".tla" }); } }\n')
        with open(os.path.join(tmp, "test", "a", "QuotedDelims.java"), "w") as f:
            f.write('public class QuotedDelims extends ModelCheckerTestCase { public QuotedDelims() { super("Q", new String[] { /* skip */ "-config", "a/*literal*/b.cfg", "{x,y}", "p\\tq\\"r\\\\s" // end\n }, ExitStatus.VIOLATION_SAFETY); } }\n')
        with open(os.path.join(tmp, "test", "a", "BadEsc.java"), "w") as f:
            f.write('public class BadEsc extends ModelCheckerTestCase { public BadEsc() { super("B", new String[] { "\\u0041" }); } }\n')
        with open(os.path.join(tmp, "test", "a", "SubSep.java"), "w") as f:
            f.write('public class SubSep extends ModelCheckerTestCase { public SubSep() { super("Spec", "dir" + File.separator + "sub", new String[] {"-config", "X.cfg"}, ExitStatus.VIOLATION_SAFETY); } }\n')
        with open(os.path.join(tmp, "test", "a", "BadExit.java"), "w") as f:
            f.write('public class BadExit extends ModelCheckerTestCase { public BadExit() { super("Spec", "dir" + dyn(), new String[] {"-config", "X.cfg"}, computeExit()); } }\n')
        with open(os.path.join(tmp, "test", "a", "CommentedSuper.java"), "w") as f:
            f.write('/** Uses a different overload from super(). */\n// super("Old")\n/* super("Other") */\npublic class CommentedSuper extends ModelCheckerTestCase { static class Helper { Helper() { super(); } } static final String TB = """\n    super("Wrong", new String[] {"-simulate"})\n    """; public CommentedSuper() { String s = "super(\\"Quoted\\")"; super("Clock", new String[] { "-config", "Clock.cfg" }); } }\n')
        with open(os.path.join(tmp, "test", "a", "UnicodeComment.java"), "w") as f:
            f.write('public class UnicodeComment extends ModelCheckerTestCase { public UnicodeComment() { super("Clock", new String[] { "-config", // config \\u000a "Clock.cfg"\n }); } }\n')
        with open(os.path.join(tmp, "test", "a", "Test7.java"), "w") as f:
            f.write('public class Test7 extends SuiteTestCase { /* super("99", "98", "97"); */ public Test7() { super("10", "7", "0"); } }\n')
        with open(os.path.join(tmp, "test", "a", "Test17.java"), "w") as f:
            f.write('public class Test17 extends SuiteTestCase { public Test17() { super("7", "2", "0", "1", "line 101: 0\\n" + "line 102: 0"); } }\n')
        with open(os.path.join(tmp, "test", "a", "Test18.java"), "w") as f:
            f.write('public class Test18 extends SuiteTestCase { public Test18() { super("14", "1", "0", "1"); } }\n')
        with open(os.path.join(tmp, "test", "a", "TestDefault.java"), "w") as f:
            f.write('public class TestDefault extends SuiteTestCase { }\n')
        with open(os.path.join(tmp, "test", "a", "TestBadSuite.java"), "w") as f:
            f.write('public class TestBadSuite extends SuiteTestCase { public TestBadSuite() { super(dyn(), "1", "0", "1"); } }\n')
        with open(os.path.join(tmp, "test", "a", "ETestSim.java"), "w") as f:
            f.write('public class ETestSim extends SuiteETestCase { public ETestSim() { super(new String[]{"-simulate"}, ExitStatus.ERROR /*comment*/); } }\n')

    def test_extract_cases(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.tree(tmp)
            cases = {c["cls"]: c for c in tlcsuite.extract_cases(tmp)}
        self.assertEqual(sorted(cases), ["BadEsc", "BadExit", "CommentedSuper", "DynPath", "ETestSim", "Lit", "OneTest", "QuotedDelims", "Sep", "SubSep", "Susp", "Test17", "Test18", "Test7", "TestBadSuite", "TestDefault", "UnicodeComment", "b.Dup", "c.Dup"])
        one = cases["OneTest"]
        self.assertEqual((one["spec"], one["path"], one["args"], one["exit"], one["deadlock"]), ("Spec", "dir", ["-config", "X.tla", "-workers", "1"], "VIOLATION_SAFETY", True))
        self.assertEqual(one["stats"], [["10", "7", "0"]])
        self.assertTrue(
            cases["Susp"]["ignored"]
            and cases["Lit"]["nonlit"]
            and cases["DynPath"]["nonlit"]
            and cases["BadEsc"]["nonlit"]
            and cases["BadExit"]["nonlit"]
            and cases["UnicodeComment"]["nonlit"]
            and cases["TestBadSuite"]["nonlit"]
        )
        self.assertEqual((cases["Sep"]["nonlit"], cases["Sep"]["args"]), (False, ["-dumpTrace", "json", "states/S.json"]))
        self.assertEqual(
            (cases["CommentedSuper"]["nonlit"], cases["CommentedSuper"]["spec"], cases["CommentedSuper"]["args"]),
            (False, "Clock", ["-config", "Clock.cfg"]),
        )
        self.assertEqual(
            (cases["SubSep"]["nonlit"], cases["SubSep"]["path"], cases["SubSep"]["args"], cases["SubSep"]["exit"]),
            (False, "dir/sub", ["-config", "X.cfg"], "VIOLATION_SAFETY"),
        )
        self.assertEqual(
            (cases["QuotedDelims"]["nonlit"], cases["QuotedDelims"]["args"], cases["QuotedDelims"]["exit"]),
            (False, ["-config", "a/*literal*/b.cfg", "{x,y}", 'p\tq"r\\s'], "VIOLATION_SAFETY"),
        )
        self.assertEqual((cases["Test7"]["nonlit"], cases["Test7"]["spec"], cases["Test7"]["path"], cases["Test7"]["stats"]), (False, "test7", "suite", [["10", "7", "0"]]))
        self.assertEqual((cases["Test17"]["nonlit"], cases["Test17"]["stats"]), (False, [["7", "2", "0"]]))
        self.assertEqual((cases["Test18"]["nonlit"], cases["Test18"]["stats"]), (False, [["14", "1", "0"]]))
        self.assertEqual((cases["TestDefault"]["nonlit"], cases["TestDefault"]["stats"]), (False, [["2", "1", "0"]]))
        self.assertEqual((cases["ETestSim"]["nonlit"], cases["ETestSim"]["args"], cases["ETestSim"]["exit"], cases["ETestSim"]["stats"]), (False, ["-simulate"], "ERROR", []))
        self.assertTrue(tlcsuite.junit_agrees(cases["ETestSim"], {"result": "error", "exit": 255}))
        self.assertFalse(tlcsuite.junit_agrees(cases["ETestSim"], {"result": "success", "exit": 0}))

    def test_prepare_skips_and_inline_config(self):
        with tempfile.TemporaryDirectory() as tmp:
            os.makedirs(os.path.join(tmp, "dir"))
            with open(os.path.join(tmp, "dir", "Spec.tla"), "w") as f:
                f.write("---- MODULE Spec ----\n====\n\n---- CONFIG Spec ----\nSPECIFICATION Spec\n====\n")
            base = dict(cls="T", base="ModelCheckerTestCase", spec="Spec", path="dir", args=["-config", "Spec.tla", "-lncheck", "final"], deadlock=False,
                        ignored=False, nonlit=False)
            case = tlcsuite.prepare(base, tmp, "unused.jar")
            self.assertIsNone(case["skip"])
            self.assertEqual(case["run_args"], ["-config", "_inline_T.cfg", "-deadlock"])
            with open(os.path.join(tmp, "dir", "_inline_T.cfg")) as f:
                self.assertIn("SPECIFICATION Spec", f.read())
            self.assertEqual(tlcsuite.prepare(dict(base, ignored=True), tmp, "j")["skip"], "ignored in the JUnit sources")
            self.assertEqual(tlcsuite.prepare(dict(base, spec="Missing"), tmp, "j")["skip"], "spec not found")
            self.assertNotIn("-deadlock", tlcsuite.prepare(dict(base, deadlock=True, args=[]), tmp, "j")["run_args"])

    def test_compare(self):
        res = lambda result, violated=None, d=5, g=9, depth=3: {"result": result, "violated": violated, "distinct": d, "generated": g, "depth": depth}
        case = {"run_args": ["-deadlock"]}
        sim = {"run_args": ["-simulate", "num=3"]}
        cmp = lambda case, tlc, tlx: tlcsuite.comparison(case, tlc, tlx).differs
        self.assertEqual(cmp(case, res("success"), res("success")), [])
        self.assertEqual(cmp(case, res("success"), res("success", d=6, depth=4)), ["distinct", "depth"])
        self.assertEqual(cmp(sim, res("success"), res("success", g=1)), [])
        self.assertEqual(cmp(case, res("success"), res("error")), ["result"])
        self.assertEqual(cmp(case, res("safety failure", "Inv"), res("safety failure", "Inv", d=1)), ["distinct"])
        self.assertEqual(cmp(case, res("safety failure", "Inv"), res("safety failure", "Other")), ["violated"])
        self.assertEqual(cmp(case, res("liveness failure", None), res("liveness failure", "P")), [])
        self.assertEqual(cmp(case, res("liveness failure", None), res("liveness failure", None)), ["violated"])
        self.assertEqual(cmp(case, res("error"), res("error")), [])

    def test_expected_failures(self):
        entries = [{"id": "Github*", "reason": "group"}, {"id": "Slow", "result": "timeout", "flaky": True, "reason": "load"}]
        self.assertEqual(tlcsuite.match_expected(entries, "Github12Test", "error")["reason"], "group")
        self.assertIsNone(tlcsuite.match_expected(entries, "Slow", "error"))
        self.assertEqual(tlcsuite.match_expected(entries, "Slow", "timeout")["reason"], "load")
        case = {"args": ["-dfid"], "cls": "C"}
        self.assertIn("-dfid", tlcsuite.reason_for(case, {"result": "success"}, {"result": "error"}, ["result"]))
        case = {"args": [], "cls": "C"}
        self.assertEqual(tlcsuite.reason_for(case, {"result": "success"}, {"result": "error", "error": "x\nError: boom\n"}, ["result"]), "TLC success, tlx error (Error: boom)")
        self.assertIn("distinct", tlcsuite.reason_for(case, {"result": "success"}, {"result": "success"}, ["distinct"]))
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "e.json")
            self.assertEqual(tlcsuite.load_expected(path), [])
            tlcsuite.write_expected(path, entries)
            self.assertEqual(tlcsuite.load_expected(path), entries)

    def test_verify_reads_the_output_lines(self):
        line = ("FAIL Github12Test                                 tlc=success/2/3/2 tlx=error/None/None/None (0.3s vs 0.02s) differs: result "
                "[expected: TLC success, tlx error]")
        self.assertEqual(re.search(r" tlx=(.*?)/\S+/\S+/\S+ \(", line).group(1), "error")
        self.assertEqual(re.search(r" tlx=(.*?)/\S+/\S+/\S+ \(", line.replace("error", "liveness failure")).group(1), "liveness failure")
        self.assertIn("tlcsuite", [s[0] for s in verify.SUITES])
        with open(os.path.join(tlxlib.ROOT, tlcsuite.EXPECTED)) as source:
            for e in json.load(source)["expected_failures"]:
                self.assertTrue(e["id"] and e["reason"], e)


class NativeCRequirement(unittest.TestCase):
    """`--require-native`: a sanitizer suite fails when generated C was not used."""

    def test_reports_a_disabled_native_build(self):
        out = "compile: native code disabled: cannot load /cache/1/model.so: dlopen failed\n4 states generated\n"
        self.assertIn("native code disabled", spectest.native_missing(out))

    def test_reports_a_failed_c_build(self):
        out = "compile: C build failed, keeping the JIT code: compiler not found\n"
        self.assertIn("C build failed", spectest.native_missing(out))

    def test_reports_a_whole_model_fallback(self):
        self.assertIsNotNone(spectest.native_missing("compile: IR verification failed; interpreting the model\n"))

    def test_accepts_a_native_run(self):
        self.assertIsNone(spectest.native_missing("compile: native code: 4/4 actions, 1/1 invariants, Init\n4 states generated\n"))


class FuzzJudgmentGuards(unittest.TestCase):
    """HARNESS-11 refusal and passing-control fixtures for the fuzz judgments."""

    RUNTIME_ERROR = {"result": "error", "error_class": "runtime", "distinct": 5, "generated": 5,
                     "depth": 2, "exit": 75, "trace": [], "lasso": ([], None)}
    SAFETY = {"result": "safety failure", "violated": "Inv", "distinct": 5, "generated": 5,
              "depth": 2, "exit": 12, "out": "", "trace": [("1: <Initial predicate>", "/\\ x = 0")],
              "lasso": ([[("x", "0")]], None)}

    def test_w4_racing_error_validates_traces_and_refuses_startup_or_deadlock(self):
        with tempfile.TemporaryDirectory() as root:
            with open(os.path.join(root, "S.cfg"), "w") as f:
                f.write("SPECIFICATION Spec\nINVARIANT Inv\n")
            with open(os.path.join(root, "Dead.cfg"), "w") as f:
                f.write("SPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n")
            with patch.object(tracecheck, "check_against", return_value=("invalid", "bad step")) as check:
                diffs, _ = fs_judgment.judge(root, "S", self.RUNTIME_ERROR, self.SAFETY, 4, {})
            self.assertEqual(diffs, ["trace"])
            self.assertEqual(check.call_args.args[3], "safety failure")
            self.assertEqual(check.call_args.args[5], ["Inv"])
            self.assertIsNone(check.call_args.args[6])
            with patch.object(tracecheck, "check_against", return_value=("valid", "")) as check:
                diffs, note = fs_judgment.judge(root, "S", self.RUNTIME_ERROR, self.SAFETY, 4, {})
            self.assertEqual(diffs, [])
            self.assertEqual(note, "trace differs, valid")
            check.assert_called_once()

            startup = tlc.parse("Error: Temporal formula is a tautology (its negation is unsatisfiable).\n", 0, 77)
            with patch.object(tracecheck, "check_against") as check:
                diffs, _ = fs_judgment.judge(root, "S", startup, self.SAFETY, 4, {})
            self.assertIn("result", diffs)
            check.assert_not_called()

            dead = {**self.SAFETY, "result": "deadlock", "violated": None, "exit": 11}
            with patch.object(tracecheck, "check_against", return_value=("valid", "")):
                diffs, _ = fs_judgment.judge(root, "Dead", self.RUNTIME_ERROR, dead, 4, {})
            self.assertIn("result", diffs)
            with patch.object(tracecheck, "check_against", return_value=("valid", "")):
                diffs, _ = fs_judgment.judge(root, "S", self.RUNTIME_ERROR, dead, 4, {})
            self.assertEqual(diffs, [])

            post = {**self.SAFETY, "result": "postcondition failure", "violated": "Post", "exit": 10}
            self.assertIn("result", fs_judgment.judge(root, "S", self.RUNTIME_ERROR, post, 4, {})[0])

    def test_runtime_error_does_not_match_startup_rejection(self):
        taut = tlc.parse("Error: Temporal formula is a tautology (its negation is unsatisfiable).\n", 0, 77)
        trivial = tlc.parse("@!@!@STARTMSG 2237:1 @!@!@\nThe spec is trivially false because Sane is false.\n@!@!@ENDMSG 2237 @!@!@\n", 0, 151)
        runtime = {"result": "error", "exit": 75, "out": "Error: The second argument of \\div is 0.\n"}
        for want in (taut, trivial):
            with self.subTest(kind=want["error_class"]):
                diffs, _ = fs_judgment.judge("", "S", want, runtime, 1, {})
                self.assertIn("error_class", diffs)
                control = {"result": "error", "exit": want["exit"], "error_class": want["error_class"],
                           "out": "Error: same startup rejection.\n"}
                self.assertEqual(fs_judgment.judge("", "S", want, control, 1, {})[0], [])
        leak = tlc.parse("@!@!@STARTMSG 2102:1 @!@!@\nIn evaluation, the identifier x is either undefined or not an operator.\n"
                         "While working on the initial state:\n/\\ x = 0\n@!@!@ENDMSG 2102 @!@!@\n", 0, 151)
        self.assertEqual(leak["error_class"], "runtime")
        self.assertEqual(fs_judgment.judge("", "S", leak, runtime, 1, {})[0], [])

    def test_exit_code_sanity_and_interp_failure(self):
        want_ok = {"result": "success", "exit": 0, "distinct": 2, "generated": 2, "depth": 1}
        error_zero = {"result": "error", "exit": 0, "out": "Error: boom\n"}
        self.assertIn("result", fs_judgment.judge("", "S", want_ok, error_zero, 1, {})[0])
        want_err = {"result": "error", "exit": 75, "error_class": "runtime", "distinct": None}
        same_error_zero = {"result": "error", "exit": 0, "out": "Error: boom\n"}
        self.assertIn("exit", fs_judgment.judge("", "S", want_err, same_error_zero, 1, {})[0])
        success_nonzero = {**want_ok, "exit": 7, "out": "Model checking completed. No error has been found.\n"}
        self.assertIn("exit", fs_judgment.judge("", "S", want_ok, success_nonzero, 1, {})[0])
        control = {"result": "error", "exit": 75, "out": "Error: boom\n"}
        self.assertEqual(fs_judgment.judge("", "S", want_err, control, 1, {})[0], [])

        spec = fs_generation.SpecGen(17, 3).spec()
        spec.symmetry = None
        want = {"result": "error", "error_class": "runtime", "exit": 75, "distinct": 2,
                "generated": 2, "depth": 1, "trace": [], "lasso": ([], None), "violated": None}
        err_out = "Error: The second argument of \\div is 0.\n"

        def got(exit_code):
            return {"result": "error", "exit": exit_code, "out": err_out, "distinct": 2,
                    "generated": 2, "depth": 1, "trace": [], "lasso": ([], None),
                    "violated": None, "wall": 0.1}

        with tempfile.TemporaryDirectory() as work:
            runner_obj = fs_runner.Runner(None, "tlx", work)
            with patch.object(fs_runner, "run_tlx", side_effect=[got(75), got(255)]), \
                 patch.object(fs_runner, "run_tlc", return_value=("TLC", 0, 0.1)), \
                 patch.object(fs_runner, "must", return_value=want), \
                 patch.object(fs_runner, "symmetry_ok", return_value=True):
                res = runner_obj.check(spec, work, ["interp", "compile"], tlc_out="TLC")
            self.assertEqual(res["status"], "fail")
            self.assertIn("exit", res["modes"]["compile"]["diffs"])
            self.assertIn("differs from interp", res["modes"]["compile"]["note"])
            runner_obj = fs_runner.Runner(None, "tlx", work)
            with patch.object(fs_runner, "run_tlx", side_effect=[got(75), got(75)]), \
                 patch.object(fs_runner, "run_tlc", return_value=("TLC", 0, 0.1)), \
                 patch.object(fs_runner, "must", return_value=want), \
                 patch.object(fs_runner, "symmetry_ok", return_value=True):
                res = runner_obj.check(spec, work, ["interp", "compile"], tlc_out="TLC")
            self.assertEqual(res["status"], "pass")

    def test_racing_violation_requires_complete_valid_trace(self):
        tlc_out = ("Error: Attempted to apply function outside its domain.\n"
                   "2 states generated, 2 distinct states found, 0 states left on queue.\n"
                   "The depth of the complete state graph search is 2.\n")
        tlx_empty = ("Error: Invariant Inv is violated.\n"
                     "2 states generated, 2 distinct states found, 0 states left on queue.\n"
                     "The depth of the complete state graph search is 2.\n")
        want = tracecheck.must(tlc_out, 75)
        got = tracecheck.must(tlx_empty, 12)
        self.assertEqual((got["result"], got["trace"], got["lasso"]), ("safety failure", [], ([], None)))
        with tempfile.TemporaryDirectory() as work:
            runner = fs_runner.Runner(None, "tlx", work)
            diffs, note = runner.compare(work, "S", want, got, 4)
        self.assertIn("trace", diffs)
        self.assertIn("no counterexample trace", note)
        # A missing liveness loop is refused structurally too.
        live_out = ("Error: Temporal property Prop was violated.\n"
                    "2 states generated, 2 distinct states found, 0 states left on queue.\n"
                    "The depth of the complete state graph search is 2.\n")
        live_want = tracecheck.must(tlc_out, 75)
        live = tracecheck.must(live_out, 13)
        self.assertEqual((live["result"], live["violated"], live["lasso"]), ("liveness failure", "Prop", ([], None)))
        with tempfile.TemporaryDirectory() as work:
            runner = fs_runner.Runner(None, "tlx", work)
            diffs, note = runner.compare(work, "S", live_want, live, 4)
        self.assertIn("trace", diffs)
        self.assertIn("no counterexample trace", note)
        # A structurally complete trace still needs TLC's verdict (unchecked is not valid).
        with tempfile.TemporaryDirectory() as work:
            with open(os.path.join(work, "S.tla"), "w") as f:
                f.write("---- MODULE S ----\nVARIABLE x\nInit == x = 0\nNext == x' = 0\n====\n")
            with open(os.path.join(work, "S.cfg"), "w") as f:
                f.write("INIT Init\nNEXT Next\nINVARIANT Inv\n")
            complete = {**got, "lasso": ([[("x", "0")]], None)}
            runner = fs_runner.Runner(None, "tlx", work)
            with patch.object(tracecheck, "java_available", return_value=False):
                diffs, note = runner.compare(work, "S", want, complete, 4)
        self.assertIn("trace", diffs)
        self.assertIn("unchecked", note)
        # Passing control: a TLC-validated trace is accepted.
        malformed = {**live, "lasso": ([[("x", "0")]], None)}
        with tempfile.TemporaryDirectory() as work:
            with open(os.path.join(work, "S.cfg"), "w") as f:
                f.write("SPECIFICATION Spec\nPROPERTY Prop\n")
            runner = fs_runner.Runner(None, "tlx", work)
            with patch.object(tracecheck, "check_against", return_value=("valid", "")):
                diffs, _ = runner.compare(work, "S", live_want, malformed, 4)
        self.assertIn("trace", diffs)  # liveness loop missing is rejected before the checker
        with tempfile.TemporaryDirectory() as work:
            with open(os.path.join(work, "S.cfg"), "w") as f:
                f.write("SPECIFICATION Spec\nPROPERTY Prop\n")
            runner = fs_runner.Runner(None, "tlx", work)
            looped = {**live, "lasso": ([[("x", "0")]], 1)}
            with patch.object(tracecheck, "check_against", return_value=("valid", "")):
                diffs, _ = runner.compare(work, "S", live_want, looped, 4)
        self.assertEqual(diffs, [])

    def test_disabled_deadlock_and_exit_inconsistency_are_not_rescued_by_fallback(self):
        want_err = {**self.RUNTIME_ERROR}
        deadlock = {**self.SAFETY, "result": "deadlock", "violated": None, "exit": 11}
        with tempfile.TemporaryDirectory() as root:
            with open(os.path.join(root, "Off.cfg"), "w") as f:
                f.write("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n")
            with open(os.path.join(root, "On.cfg"), "w") as f:
                f.write("INIT Init\nNEXT Next\nCHECK_DEADLOCK TRUE\n")
            runner = fs_runner.Runner(None, "tlx", root)
            with patch.object(tracecheck, "check", return_value=("valid", "")) as check:
                diffs, note = runner.compare(root, "Off", want_err, deadlock, 4)
            self.assertIn("result", diffs)
            check.assert_not_called()
            with patch.object(tracecheck, "check", return_value=("valid", "")) as check:
                diffs, _ = runner.compare(root, "On", want_err, deadlock, 4)
            self.assertEqual(diffs, [])
            check.assert_called_once()

            # A safety-vs-deadlock fallback is also refused when deadlocks are off.
            want_safety = {**self.SAFETY}
            got_dead = {**deadlock, "distinct": 5, "generated": 5, "depth": 2}
            with patch.object(tracecheck, "check", return_value=("valid", "")) as check:
                diffs, _ = runner.compare(root, "Off", want_safety, got_dead, 4)
            self.assertIn("result", diffs)
            check.assert_not_called()
            with patch.object(tracecheck, "check", return_value=("valid", "")) as check:
                diffs, _ = runner.compare(root, "On", want_safety, got_dead, 4)
            self.assertEqual(diffs, [])
            check.assert_called_once()

            # An exit status that contradicts the reported result is terminal:
            # the same-level fallback must not clear it.
            got_exit0 = {**self.SAFETY, "result": "property failure", "violated": "AP",
                         "exit": 0, "distinct": 5, "generated": 5, "depth": 2}
            want_safety_counts = {**self.SAFETY, "depth": 2}
            with patch.object(tracecheck, "check", return_value=("valid", "")) as check:
                diffs, note = runner.compare(root, "On", want_safety_counts, got_exit0, 4)
            self.assertIn("result", diffs)
            check.assert_not_called()

    def test_pre_init_rejection_rejects_explored_errors_and_keeps_d27_d39_controls(self):
        with open(os.path.join(tlxlib.ROOT, "tests", "fuzz", "specs", "tlc", "FzConstTemporalError.out")) as f:
            startup_out = f.read()
        with open(os.path.join(tlxlib.ROOT, "tests", "specs", "tlc", "LF7.out")) as f:
            lf7 = f.read().split("\n", 1)[1]
        want = tracecheck.must(startup_out, 255)
        got = tracecheck.must(lf7, 255)
        self.assertEqual((want["result"], got["result"], want["distinct"], got["distinct"]),
                         ("error", "error", None, 1))
        with tempfile.TemporaryDirectory() as work:
            runner = fs_runner.Runner(None, "tlx", work)
            diffs, _ = runner.compare(work, "FzConstTemporalError", want, got, 1, tlc_out=startup_out)
            self.assertIn("pre_init", diffs)
            same = tracecheck.must(startup_out, 255)
            same_diffs, _ = runner.compare(work, "FzConstTemporalError", want, same, 1, tlc_out=startup_out)
            self.assertEqual(same_diffs, [])
        # D-27 (leaked 2280 after initial states) and D-39 (successor-invariant
        # replay after the initial states) remain matching runtime errors.
        d27 = ("@!@!@STARTMSG 2102:1 @!@!@\nIn evaluation, the identifier x is either undefined or not an operator.\n"
               "While working on the initial state:\n/\\ x = 0\n@!@!@ENDMSG 2102 @!@!@\n"
               "1 states generated, 1 distinct states found, 1 states left on queue.\n")
        d27_got = ("Error: Evaluating liveness predicate failed.\n"
                   "1 states generated, 1 distinct states found, 1 states left on queue.\n")
        self.assertFalse(contract.compare(tlc.parse(d27, 0, 151), tlc.parse(d27_got, 0, 255)).differs)
        d39 = ("Computing initial states...\nFinished computing initial states: 1 distinct state generated.\n"
               "Error: Evaluating invariant Inv failed.\n2 states generated, 2 distinct states found, 0 states left on queue.\n")
        d39_got = ("Error: Evaluating invariant Inv failed.\n"
                   "2 states generated, 2 distinct states found, 0 states left on queue.\n")
        self.assertFalse(contract.compare(tlc.parse(d39, 0, 75), tlc.parse(d39_got, 0, 76)).differs)

    def test_simulation_error_overtakes_only_early_stopping_bfs_oracles(self):
        got = {"result": "error", "exit": 75, "out": "Error: division by zero\n"}
        for result, exit_code, expected in (
            ("liveness failure", 13, ["result"]),
            ("deadlock", 11, ["result"]),
            ("success", 0, ["result"]),
            ("safety failure", 12, []),
            ("property failure", 13, []),
            ("init property failure", 13, []),
            ("error", 75, []),
        ):
            with self.subTest(result=result):
                want = {"result": result, "violated": "Inv", "distinct": 3, "generated": 5,
                        "depth": 2, "exit": exit_code}
                self.assertEqual(fs_judgment.judge("", "S", want, got, 1, {}, mode="simulate")[0],
                                 expected)

    def test_mode_variants_cover_default_interp_no_native_and_prerun_reuse(self):
        names = [f"F1_{i}" for i in range(128)]
        default_flags = {tuple(fs_runner.mode_variant(n, "default")[0]) for n in names}
        self.assertEqual(default_flags, {("-compile",), ("-interp",)})
        paranoid = [fs_runner.mode_variant(n, "paranoid")[1] for n in names]
        self.assertIn({"TLX_PARANOID": "1", "TLX_NO_NATIVE": "1"}, paranoid)
        w4_compile = [fs_runner.mode_variant(n, "w4") for n in names]
        self.assertTrue(any(flags == ["-compile"] and env == {"TLX_PRERUN_REUSE": "0"}
                            for flags, env, _ in w4_compile))
        self.assertTrue(any(flags == [] and env == {} for flags, env, _ in w4_compile))
        recover_compile = [env for flags, env, _ in (fs_runner.mode_variant(n, "recover") for n in names)
                           if flags == ["-compile"]]
        self.assertTrue(recover_compile)
        self.assertTrue(all(env == {"TLX_PRERUN_REUSE": "0"} for env in recover_compile))

    def test_fuzz_expr_exit_sanity_and_tier_parity(self):
        err = "Error: Attempted to apply function outside its domain"
        success = "Model checking completed. No error has been found.\n"
        runner_obj = fuzz_runner.Runner(None, "/nonexistent")
        with patch.object(runner_obj, "state_run", side_effect=[(err, 255, {}), (err, 75, {})]):
            self.assertIn("exit code differs", runner_obj.eval_state("compile", [(None, "inv", None, 1)], "")[0])
        with patch.object(runner_obj, "state_run", side_effect=[(err, 75, {}), (err, 75, {})]):
            self.assertIsNone(runner_obj.eval_state("compile", [(None, "inv", None, 1)], "")[0])
        with patch.object(runner_obj, "state_run", side_effect=[(err, 0, {})]):
            self.assertIn("error reported with exit 0",
                          runner_obj.eval_state("compile", [(None, "inv", None, 1)], "")[0])
        with patch.object(runner_obj, "state_run", side_effect=[(success, 7, {})]):
            self.assertIn("success reported with exit 7",
                          runner_obj.eval_state("compile", [(None, "inv", "TRUE", 1)], "")[0])
        with tempfile.TemporaryDirectory() as work:
            const_runner = fuzz_runner.Runner(SimpleNamespace(keep=False), work)
            with patch.object(const_runner, "run", return_value=("Error: boom\n", 0)):
                self.assertEqual(const_runner.eval_const("interp", ["1"], "")[0][0], "infrastructure")


if __name__ == "__main__":
    unittest.main()
