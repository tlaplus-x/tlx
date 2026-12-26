"""Synthetic contract/coverage regressions: no TLC or cloud launches."""
import tlc

from benchmarking import models as bench_models
import contextlib
import io
import json
import os
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

import contract
from benchmarking.report import counts_check
import tlcsuite
import corpus
from modelcheck import manifest as mc_manifest
import difftest
import oracle
import tlxlib


class ContractTests(unittest.TestCase):
    def test_error_messages_and_exit_codes_do_not_change_the_verdict(self):
        want = dict(result='error', message='outside domain', exit=10)
        got = dict(result='error', message='integer domain', exit=12)
        self.assertFalse(contract.compare(want, got).differs)
        self.assertIn('result', contract.compare(want, dict(result='success')).differs)

    def test_deterministic_failures(self):
        for kind in ('success', 'safety failure', 'property failure', 'init property failure',
                     'postcondition failure', 'deadlock', 'error'):
            want = dict(result=kind, violated='P', distinct=2, generated=3, depth=2, trace=[1, 2])
            for key in ('distinct', 'generated', 'depth'):
                c = contract.compare(want, {**want, key: 7})
                self.assertIn(key, c.differs)
                self.assertIn(key, c.checked)
            if kind in contract.SAFETY:
                self.assertIn('trace length', contract.compare(want, {**want, 'trace': [1, 2, 3]}).differs)

    def test_exceptions_report_what_is_omitted(self):
        want = dict(result='safety failure', violated='P', distinct=2, generated=3, depth=2)
        got = {**want, 'distinct': 99, 'generated': 99, 'depth': 99}
        for args in (dict(workers=8), dict(oracle_workers=8), dict(simulation=True)):
            c = contract.compare(want, got, **args)
            self.assertFalse(c.differs)
            self.assertIn('depth', c.skipped)
        self.assertEqual(contract.compare(want, got, simulation=True, deterministic=True).differs, ['generated'])
        for r in (want, got):
            r['result'] = 'liveness failure'
        self.assertFalse(contract.compare(want, got).differs)
        self.assertIn('violated', contract.compare(want, {**got, 'violated': None}).differs)
        want['result'] = got['result'] = 'success'
        self.assertTrue(contract.compare(want, got, asymmetric_symmetry=True).differs)
        self.assertFalse(contract.compare(want, got, asymmetric_symmetry=True, workers=8).differs)

    def test_optimized_runs_are_not_compared_as_tlc(self):
        out = ("Optimizations: symmetry Permutations(RM) x Permutations(Acceptor) (proven; safety checks only).\n"
               "Model checking completed. No error has been found.\n"
               "2419208 states generated, 146376 distinct states found, 0 states left on queue (symmetry-reduced).\n"
               "The depth of the complete state graph search is 13.\n")
        got = tlc.parse(out, 0, 0)
        self.assertEqual(got["optimizations"], ["symmetry Permutations(RM) x Permutations(Acceptor) (proven; safety checks only)"])
        self.assertEqual(got["distinct"], 146376)
        want = dict(result="success", distinct=3409605, generated=56349379, depth=13)
        with self.assertRaises(contract.OptimizedRun):
            contract.compare(want, got)
        c = contract.compare(want, got, optimized=True)
        self.assertFalse(c.differs)
        self.assertIn("depth", c.checked)
        self.assertIn("distinct", c.skipped)
        self.assertIn("depth", contract.compare({**want, "depth": 12}, got, optimized=True).differs)
        violated = dict(result="safety failure", violated="Inv", distinct=10, depth=4, trace_length=4)
        got_v = {**violated, "distinct": 3, "depth": 3, "optimizations": got["optimizations"]}
        c = contract.compare(violated, got_v, optimized=True)
        self.assertFalse(c.differs)
        self.assertIn("trace length", c.checked)
        self.assertIn("depth", c.skipped)
        self.assertIn("trace length", contract.compare(violated, {**got_v, "trace_length": 5}, optimized=True).differs)
        plain = tlc.parse(out.replace(out.splitlines()[0], "Optimizations: none applicable."), 0, 0)
        self.assertEqual(plain["optimizations"], [])
        self.assertIn("distinct", contract.compare(want, plain).differs)
        self.assertEqual(contract.preserved(["sleep sets"]), set())
        self.assertEqual(contract.preserved(["symmetry X", "sleep sets"]), set())

    def test_random_state_choices(self):
        want = dict(result='safety failure', violated='Inv', distinct=2, generated=3, depth=2)
        got = {**want, 'distinct': 8}
        c = tlcsuite.comparison({'spec': 'RandomSubsetNext', 'run_args': []}, want, got)
        self.assertFalse(c.differs)
        self.assertIn('D-4', c.skipped['distinct'])

    def test_benchmark_non_equivariant_counts(self):
        ref = dict(result='success', distinct=2, workers=1)
        got = dict(result='success', distinct=3, workers=8)
        self.assertFalse(counts_check(got, ref))
        self.assertIsNone(counts_check(got, ref, asymmetric_symmetry=True))
        self.assertFalse(counts_check({**got, 'workers': 1}, ref, asymmetric_symmetry=True))
        self.assertFalse(counts_check({**got, 'result': 'deadlock'}, ref, asymmetric_symmetry=True))
        reduced = {**got, 'workers': 1, 'optimizations': ['symmetry Permutations(RM) (proven; safety checks only)']}
        self.assertTrue(counts_check(reduced, ref))
        self.assertFalse(counts_check({**reduced, 'result': 'deadlock'}, ref))

    def test_missing_fields_are_not_claimed_checked(self):
        c = contract.compare({'result': 'error'}, {'result': 'error'})
        self.assertEqual(c.checked, ['result'])
        self.assertIn('depth', c.skipped)

    def test_synthetic_debugger_invariant_names_match_without_loosening_real_names(self):
        want = dict(result='safety failure', violated='__DebuggerExpr__1795906647473', distinct=2, generated=2, depth=2, trace_length=2)
        got = {**want, 'violated': '__DebuggerExpr__1'}
        self.assertFalse(contract.compare(want, got).differs)
        self.assertIn('violated', contract.compare(want, {**want, 'violated': 'RealInv'}).differs)
        self.assertIn('violated', contract.compare({**want, 'violated': 'RealInv'}, got).differs)
        self.assertIn('violated', contract.compare(want, {**want, 'violated': '__DebuggerExpr__abc'}).differs)


class ErrorClassTests(unittest.TestCase):
    def test_parse_classifies_startup_and_runtime_failures(self):
        cases = [
            ("@!@!@STARTMSG 2253:1 @!@!@\nTemporal formula is a tautology (its negation is unsatisfiable).\n@!@!@ENDMSG 2253 @!@!@\n",
             77, "tautology"),
            ("@!@!@STARTMSG 2237:1 @!@!@\nThe spec is trivially false because Sane is false.\n@!@!@ENDMSG 2237 @!@!@\n",
             151, "config"),
            ("@!@!@STARTMSG 2104:1 @!@!@\nAssumption line 6, col 8 to line 6, col 12 of module K3 is false.\n@!@!@ENDMSG 2104 @!@!@\n",
             10, "assume"),
            ("Semantic errors:\nUnknown operator: `L'.\nError: Parsing or semantic analysis failed.\n", 150, "sany"),
            ("Error: The first argument of Assert evaluated to FALSE; the second argument was:\n\"boom\"\n", 14, "assert"),
            ("Error: The second argument of \\div is 0.\n", 75, "runtime"),
            ("Error: Evaluating invariant Inv failed.\n", 76, "runtime"),
        ]
        for out, exit_code, expected in cases:
            with self.subTest(expected=expected, exit_code=exit_code):
                parsed = tlc.parse(out, 0, exit_code)
                self.assertEqual(parsed["result"], "error")
                self.assertEqual(parsed["error_class"], expected)

    def test_d27_initial_replay_leak_is_runtime_not_config_or_sany(self):
        leak = ("@!@!@STARTMSG 2102:1 @!@!@\n"
                "In evaluation, the identifier x is either undefined or not an operator.\n"
                "While working on the initial state:\n/\\ x = 0\n@!@!@ENDMSG 2102 @!@!@\n")
        for exit_code in (150, 151):
            parsed = tlc.parse(leak, 0, exit_code)
            self.assertEqual(parsed["result"], "error")
            self.assertEqual(parsed["error_class"], "runtime")
        # A real `<-` substitution error still wraps 2280 inside 2281: config.
        subst = ("@!@!@STARTMSG 2281:1 @!@!@\nThe configuration file substitutes constant A with "
                 "non-constant D - specifically: @!@!@STARTMSG 2280:0 @!@!@\n"
                 "In evaluation, the identifier v is either undefined or not an operator.\n"
                 "@!@!@ENDMSG 2280 @!@!@\n@!@!@ENDMSG 2281 @!@!@\n")
        self.assertEqual(tlc.parse(subst, 0, 151)["error_class"], "config")
        # A successor invariant evaluation error (D-39) stays runtime for 75/76/255.
        d39 = "Error: Evaluating invariant Inv failed.\nThe second argument of \\div is 0.\n"
        for exit_code in (75, 76, 255):
            self.assertEqual(tlc.parse(d39, 0, exit_code)["error_class"], "runtime")

    def test_pre_init_evidence_is_separate_from_error_class(self):
        startup = ("@!@!@STARTMSG 1000:1 @!@!@\nTLC threw an unexpected exception.\n"
                   "This was probably caused by an error in the spec or model.\n"
                   "The exception was a java.lang.RuntimeException\n"
                   ": Attempted to apply function to argument 1, which is not in the domain.\n"
                   "@!@!@ENDMSG 1000 @!@!@\n")
        explored = ("Computing initial states...\n"
                    "Error: The second argument of \\div is 0.\n"
                    "1 states generated, 1 distinct states found, 0 states left on queue.\n"
                    "The depth of the complete state graph search is 1.\n")
        want = tlc.parse(startup, 0, 255)
        got = tlc.parse(explored, 0, 255)
        self.assertEqual((want["result"], want["error_class"], want["pre_init"]),
                         ("error", "runtime", True))
        self.assertEqual((got["result"], got["error_class"], got["pre_init"]),
                         ("error", "runtime", False))
        self.assertIn("pre_init", contract.compare(want, got).differs)
        same = tlc.parse(startup, 0, 255)
        self.assertFalse(contract.compare(want, same).differs)

        leak = ("@!@!@STARTMSG 2102:1 @!@!@\nIn evaluation, the identifier x is either undefined or not an operator.\n"
                "While working on the initial state:\n/\\ x = 0\n@!@!@ENDMSG 2102 @!@!@\n")
        parsed = tlc.parse(leak, 0, 151)
        self.assertEqual((parsed["error_class"], parsed["pre_init"]), ("runtime", False))
        d39 = ("Computing initial states...\nFinished computing initial states: 1 distinct state generated.\n"
               "Error: Evaluating invariant Inv failed.\n2 states generated, 2 distinct states found, 0 states left on queue.\n")
        parsed = tlc.parse(d39, 0, 75)
        self.assertEqual((parsed["error_class"], parsed["pre_init"]), ("runtime", False))

    def test_error_class_mismatch_is_a_difference(self):
        taut = tlc.parse("Error: Temporal formula is a tautology (its negation is unsatisfiable).\n", 0, 77)
        runtime = tlc.parse("Error: The second argument of \\div is 0.\n", 0, 75)
        c = contract.compare(taut, runtime)
        self.assertIn("error_class", c.differs)
        same = contract.compare(runtime, tlc.parse("Error: Attempted to apply function outside its domain.\n", 0, 255))
        self.assertFalse(same.differs)
        # Synthetic results without error_class keep the old result-only comparison.
        self.assertFalse(contract.compare({"result": "error"}, {"result": "error"}).differs)

    def test_racing_error_excludes_startup_postcondition_and_disabled_deadlock(self):
        want = {"result": "error", "error_class": "runtime", "distinct": 5, "generated": 5, "depth": 2, "exit": 75}
        def violation(kind, violated="Inv"):
            return {"result": kind, "violated": violated, "distinct": 5, "generated": 5, "depth": 2,
                    "trace": [], "exit": 12}
        for kind in ("safety failure", "deadlock", "liveness failure", "property failure"):
            got = violation(kind)
            if kind == "deadlock":
                got["violated"] = None
            self.assertEqual(contract.compare(want, got, workers=4).differs, [], kind)
        self.assertIn("result", contract.compare(want, violation("postcondition failure"), workers=4).differs)
        self.assertIn("result", contract.compare(
            {**want, "distinct": None, "generated": None}, violation("safety failure"), workers=4).differs)
        startup = {**want, "error_class": "tautology", "exit": 77, "distinct": None, "generated": None}
        self.assertIn("result", contract.compare(startup, violation("safety failure"), workers=4).differs)
        dead = violation("deadlock")
        dead["violated"] = None
        self.assertFalse(contract.compare(want, dead, workers=4, check_deadlock=True).differs)
        self.assertIn("result", contract.compare(want, dead, workers=4, check_deadlock=False).differs)
        self.assertFalse(contract.is_startup_error(want))
        self.assertTrue(contract.is_startup_error(startup))


class VocabularyTests(unittest.TestCase):
    """The shared acceptance vocabulary (HARNESS-05/21): golden counts and the
    refusal rule the auxiliary drivers exit on."""

    RESULTS = [
        {"result": "success"},                           # observed
        {"result": "safety failure", "violated": "I"},   # observed
        {"result": "error"},                             # observed
        {"result": "timeout"},                           # inconclusive
        {"result": "unknown"},                           # infra: crashed engine
        None,                                            # infra: run never happened
        {},                                              # infra: no parsed result
    ]

    def test_classify_golden(self):
        self.assertEqual([contract.classify(r) for r in self.RESULTS],
                         ["observed", "observed", "observed", "inconclusive",
                          "infra_failed", "infra_failed", "infra_failed"])

    def test_a_failure_of_the_machine_is_not_a_model_outcome(self):
        out = ("TLC2 Version 2.19 of 08 August 2024\nError: when writing the disk "
               "(StatePoolWriter.run):\nNo space left on device\n")
        r = tlc.parse(out, 1.0, 1)
        self.assertEqual(r["result"], "unknown")
        self.assertEqual(r["infra"], "disk full")
        self.assertIn("No space left on device", r["error"])
        self.assertEqual(contract.classify(r), contract.INFRA_FAILED)
        self.assertEqual(tlc.parse(out + "Error: Invariant Inv is violated.\n", 1.0, 12)["result"],
                         "safety failure")

    def test_counts_golden(self):
        o = contract.Observations(selected=7, eligible=7)
        for result in self.RESULTS:
            o.count_result(result)
        self.assertEqual(o.counts(), {"selected": 7, "eligible": 7, "executed": 7, "observed": 3,
                                      "skipped": 0, "inconclusive": 1, "infra_failed": 3})
        self.assertEqual(o.summary(), "selected=7, eligible=7, executed=7, observed=3, inconclusive=1, infra_failed=3")
        self.assertEqual(o.refusal(), "3 case(s) produced no usable engine output")

    def test_refusal_needs_an_observation(self):
        self.assertIn("observed nothing", contract.Observations(selected=4, skipped=4).refusal())
        self.assertIsNone(contract.Observations(selected=2, executed=1, observed=1).refusal())
        with self.assertRaises(ValueError):
            contract.Observations().count("ok")

    def test_no_observation_is_never_an_agreement(self):
        for want, got in (({}, {}), ({}, {"result": "unknown"}), ({"result": "unknown"}, {"result": "unknown"}),
                          ({"result": None}, {"result": None})):
            with self.assertRaises(contract.NoObservation):
                contract.compare(want, got)
        for want, got in (({"result": "success"}, {}), ({}, {"result": "success"}),
                          ({"result": "success"}, {"result": "unknown"}),
                          ({"result": "unknown"}, {"result": "success"})):
            self.assertEqual(contract.compare(want, got).differs, ["result"])


class OracleTests(unittest.TestCase):
    def test_cfg_digest_and_workers(self):
        with tempfile.TemporaryDirectory() as root:
            path = os.path.join(root, 'M.cfg')
            with open(path, 'w') as out:
                out.write('INIT Init')
            m = dict(id='M', cfg=path, tlc=dict(result='success', tlc_version='test'))
            m['provenance'] = oracle.provenance(m, 1, m['tlc'])
            self.assertIsNone(oracle.issue(m))
            self.assertEqual(set(m['provenance']), {'cfg_digest', 'workers', 'tlc_version', 'machine', 'date'})
            m['asymmetric_symmetry'] = True
            m['provenance']['workers'] = 8
            self.assertIn('workers 1', oracle.issue(m))
            m['provenance']['workers'] = 1
            with open(path, 'w') as out:
                out.write('INIT NewInit')
            self.assertIn('stale', oracle.issue(m))

    def test_manifest_denominator_survives_missing_and_errored_oracles(self):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, 'corpus', 'out'))
            cases = [dict(id=k, cfg='unused', flags=[]) for k in ('A', 'B')]
            good = dict(result='success', distinct=1, generated=2, depth=1)
            a = SimpleNamespace(filter='', ids='', oracle='', tiers='', tag='', workers=1,
                                failed=False, extra='', timeout=1, recover=0, v=False, j=1,
                                suite='corpus-interp', results_json=None)
            for bad in (None, {'result': 'collection error'}, {'result': 'unknown'}, {'result': 'timeout'}):
                records = {'A': {'id': 'A', 'tlc': good}}
                if bad:
                    records['B'] = {'id': 'B', 'tlc': bad}
                with patch.object(mc_manifest, 'models', return_value=cases), \
                     patch.object(tlxlib, 'load_oracle', return_value=records), \
                     patch.object(difftest, 'ROOT', root), \
                     patch.object(difftest, 'load_expected_cases', return_value=[]), \
                     patch.object(difftest, 'run_tlx', return_value=good) as run, \
                     contextlib.redirect_stdout(io.StringIO()):
                    report = difftest.run_models(a, 'unused')
                self.assertEqual(report['exit_code'], 1)
                self.assertEqual(report['coverage']['to_test'], 2)
                self.assertEqual(report['coverage']['verified'], 1)
                self.assertEqual(run.call_count, 1)

    def test_unknown_explicit_id_does_not_disappear(self):
        with patch.object(mc_manifest, 'models', return_value=[]), patch.object(tlxlib, 'load_oracle', return_value={}):
            self.assertIn('selection_error', oracle.select_models(ids='missing')['missing'])

    def test_single_worker_cache_preferred_by_both_drivers(self):
        with tempfile.TemporaryDirectory() as root:
            out = os.path.join(root, 'corpus', 'out')
            os.makedirs(out)
            cfg = os.path.join(root, 'M.cfg')
            with open(cfg, 'w') as stream:
                stream.write('INIT Init')
            m = dict(id='ext/neon/M', cfg=cfg, tla=cfg, tier='small', oracle_workers=1,
                     asymmetric_symmetry=True, tlc=dict(result='success', distinct=3))
            m['provenance'] = oracle.provenance(m, 8, m['tlc'])
            single = {**m, 'tlc': dict(result='success', distinct=2),
                      'provenance': oracle.provenance(m, 1, m['tlc'])}
            for name, data in [('tlc', {}), ('tlc-ext', {m['id']: m}), ('tlc-ext-1w', {m['id']: single})]:
                with open(os.path.join(out, name + '.json'), 'w') as stream:
                    json.dump(data, stream)
            manifest = {k: v for k, v in m.items() if k not in ('tlc', 'provenance')}
            with patch.object(tlxlib, 'ROOT', root), patch.object(mc_manifest, 'models', return_value=[]), \
                 patch.object(mc_manifest, 'external_models', return_value=[manifest]):
                for chosen in (oracle.select_models('ext/', tiers='small'), bench_models.oracle([m['id']])):
                    self.assertEqual(chosen[m['id']]['tlc']['distinct'], 2)
                    self.assertIsNone(oracle.issue(chosen[m['id']]))

    def test_neon_flags_are_in_manifest(self):
        models = [m for m in corpus.external_models(corpus.EXTERNAL_TIERS) if m['id'].startswith('ext/neon/')]
        self.assertEqual(len(models), 7)
        self.assertTrue(all(m['oracle_workers'] == 1 and m['asymmetric_symmetry'] for m in models))


class FailClosedContractTests(unittest.TestCase):
    """Fail-closed startup classification and comparison policy (HARNESS-01/11)."""

    def test_assume_precedes_assert_and_config_phrases_beat_bare_exit_150(self):
        assume_assert = ("@!@!@STARTMSG 2132:1 @!@!@\nAssert evaluated to FALSE\n@!@!@ENDMSG 2132 @!@!@\n"
                         "@!@!@STARTMSG 2104:1 @!@!@\nAssumption line 1 is false.\n@!@!@ENDMSG 2104 @!@!@\n")
        self.assertEqual(tlc.parse(assume_assert, 0, 10)["error_class"], "assume")
        for out, rc in (
            ("@!@!@STARTMSG 2230:1 @!@!@\nThe view function View cannot be a constant.\n@!@!@ENDMSG 2230 @!@!@\n", 151),
            ("@!@!@STARTMSG 2233:1 @!@!@\nThe invariant of Inv is equal to FALSE.\n@!@!@ENDMSG 2233 @!@!@\n", 151),
            ("Error: The view function View cannot be a constant.\n", 150),
            ("Error: Cannot find the next-state relation of the specification.\n", None),
        ):
            with self.subTest(out=out[:40]):
                self.assertEqual(tlc.parse(out, 0, rc)["error_class"], "config")

    def test_simulation_markers_are_post_init(self):
        for out in ("Simulation using seed 1\nError: boom\n",
                    "The number of states generated: 5\nSimulation using seed 1\nError: boom\n"):
            parsed = tlc.parse(out, 0, 75)
            self.assertEqual(parsed["result"], "error")
            self.assertFalse(parsed["pre_init"])

    def test_must_retains_error_class_and_pre_init(self):
        import tracecheck
        out = ("@!@!@STARTMSG 1000:1 @!@!@\nTLC threw an unexpected exception.\n"
               "The exception was a java.lang.RuntimeException\n: boom\n@!@!@ENDMSG 1000 @!@!@\n")
        got = tracecheck.must(out, 255)
        self.assertEqual((got["result"], got["error_class"], got["pre_init"]), ("error", "runtime", True))

    def test_two_way_pre_init_mismatch(self):
        explored = {"result": "error", "error_class": "runtime", "pre_init": False,
                    "distinct": 1, "generated": 1, "depth": 1}
        pre = {"result": "error", "error_class": "runtime", "pre_init": True}
        self.assertIn("pre_init", contract.compare(explored, pre).differs)
        self.assertIn("pre_init", contract.compare(pre, explored).differs)
        self.assertFalse(contract.compare(pre, dict(pre)).differs)

    def test_optimized_without_optimizations_skips_generated(self):
        want = {"result": "success", "distinct": 2, "generated": 3, "depth": 2}
        got = {**want, "generated": 9, "optimizations": []}
        c = contract.compare(want, got, optimized=True)
        self.assertFalse(c.differs)
        self.assertIn("generated", c.skipped)
        self.assertNotIn("generated", c.checked)
        self.assertIn("generated", contract.compare(want, got).differs)

    def test_fresh_alloc_symmetry_does_not_preserve_depth(self):
        self.assertEqual(contract.preserved(["symmetry Permutations(S)"], fresh_alloc=True), set())
        want = {"result": "success", "distinct": 10, "generated": 20, "depth": 3}
        fresh_out = (
            "Optimizations: symmetry Permutations(Hash) x Aut(Node; order 2) "
            "(certificate generated; safety checks only).\n"
            "Lean output: /tmp/Optimization.lean (not verified; parametric fresh-slot allocator "
            "orbit-symmetry rule-IR certificate; lowering, totality, group closure and runtime remain trusted).\n"
            "Model checking completed. No error has been found.\n"
            "10 states generated, 3 distinct states found, 0 states left on queue (symmetry-reduced).\n"
            "The depth of the complete state graph search is 2.\n")
        import tracecheck
        got = tracecheck.must(fresh_out, 0)
        self.assertTrue(got["fresh_alloc_symmetry"])
        c = contract.compare(want, got, optimized=True)
        self.assertFalse(c.differs)
        self.assertIn("depth", c.skipped)
        self.assertIn("trace length", c.skipped)
        equiv_out = fresh_out.replace(
            "parametric fresh-slot allocator orbit-symmetry rule-IR certificate",
            "parametric equivariant-symmetry rule-IR certificate")
        equiv = tracecheck.must(equiv_out, 0)
        self.assertFalse(equiv["fresh_alloc_symmetry"])
        self.assertIn("depth", contract.compare(want, equiv, optimized=True).differs)


if __name__ == '__main__':
    unittest.main()
