#!/usr/bin/env python3
"""Tests of scripts/tracecheck.py: TLC accepts TLC's own counterexamples of
tests/specs (from the cached tests/specs/tlc/NAME.out) and rejects them
once corrupted (a state changed, a step dropped, a wrong property). The
TLC runs need java (skipped without it); each starts one JVM.

usage: python3 scripts/tests/test_tracecheck.py [-v]
"""
import os, re, subprocess, sys, unittest
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import tempdirs, spectest, tracecheck
from modelcheck import structure
from tlc import parse

SPECS = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "tests", "specs")


def tlc_counterexample(name):
    """(cfg text, kind, states, loop, violated) of TLC's cached output."""
    out = tracecheck.read(os.path.join(SPECS, "tlc", name + ".out")).split("\n", 1)[1]
    r = parse(out, 0, 0)
    states, loop = tracecheck.lasso(tracecheck.trace_blocks(out))
    return tracecheck.read(os.path.join(SPECS, name + ".cfg")), r["result"], states, loop, r.get("violated")


def check(name, states=None, loop=None, names=None, kind=None):
    cfg, k, st, lp, violated = tlc_counterexample(name)
    k = kind or k
    if names is None:
        names = tracecheck.property_names(violated) if k == "liveness failure" else [violated]
    return tracecheck.check(SPECS, name, cfg, k, st if states is None else states, lp if loop is None else loop, names)


def change(states, i, var, value):
    """`states` with variable `var` of state i (0-based) set to `value`."""
    out = [list(s) for s in states]
    out[i] = [(k, value if k == var else v) for k, v in out[i]]
    return out


class Parsing(unittest.TestCase):
    def test_property_names(self):
        self.assertEqual(tracecheck.property_names("P"), ["P"])
        self.assertEqual(tracecheck.property_names("P8 and P7"), ["P8", "P7"])
        self.assertEqual(tracecheck.property_names("P3, Both, and P1"), ["P3", "Both", "P1"])
        self.assertEqual(tracecheck.property_names(None), [])

    def test_lasso(self):
        _, kind, states, loop, _ = tlc_counterexample("LC3")
        self.assertEqual(kind, "liveness failure")
        self.assertEqual(loop, 1)
        self.assertEqual(states[1], [("pc", '<<"cs", "idle">>'), ("turn", "1")])

    def test_single_variable_state(self):
        self.assertEqual(tracecheck.parse_state("x = 1\n"), [("x", "1")])

    def test_model_values(self):
        sections = tracecheck.cfg_sections("CONSTANTS Procs = {p1, p2} None = None\nSPECIFICATION Spec\n")
        states = [[("owner", "None"), ("cnt", '[p1 |-> 0, p2 |-> "p3"]'), ("f", "(p1 :> 1 @@ p2 :> -1)")]]
        self.assertEqual(tracecheck.model_values(states, sections, ["owner", "cnt", "f"]), ["p1", "p2"])
        self.assertEqual(tracecheck.modules_needed(states), ["Integers", "TLC"])

    def test_init_next_from_specification(self):
        sections = tracecheck.cfg_sections("SPECIFICATION Spec\nPROPERTY P\n")
        init, nxt = tracecheck.init_next(SPECS, "LC3", sections)
        self.assertEqual((init, nxt), ("(Init)", "(Next)"))


class Structure(unittest.TestCase):
    """The cfg/trace structures the checking module shares with the other
    drivers (modelcheck.structure): what each of them reads, and where the
    lightweight scanner stops being a parser."""

    def test_cfg_sections_drop_comments(self):
        cfg = ("\\* the model\nCONSTANT RM = {r1, r2} \\* resource managers\n(* a block\n   comment *)\n"
               "INVARIANT TypeOK\n")
        self.assertEqual(tracecheck.cfg_sections(cfg), [("CONSTANT", " RM = {r1, r2} \n \n"), ("INVARIANT", " TypeOK\n")])

    def test_cfg_sections_read_the_longer_keyword(self):
        sections = tracecheck.cfg_sections("CONSTANTS A = 1\nCONSTANT B = 2\nTYPE_CONSTRAINT TC\nTYPE T\n")
        self.assertEqual([k for k, _ in sections], ["CONSTANTS", "CONSTANT", "TYPE_CONSTRAINT", "TYPE"])

    def test_parse_state_joins_a_value_broken_over_lines(self):
        self.assertEqual(tracecheck.parse_state("/\\ x = 1\n/\\ y = <<1,\n   2>>\n"), [("x", "1"), ("y", "<<1, 2>>")])
        self.assertEqual(tracecheck.parse_state("/\\ y = {1,\n\n  2}\n"), [("y", "{1, 2}")])
        self.assertEqual(tracecheck.parse_state("/\\ s = \"a  b\"\n"), [("s", '"a b"')])
        self.assertEqual(tracecheck.parse_state("\n  \n"), [])

    def test_loop_target_of_both_output_forms(self):
        self.assertEqual(tracecheck.lasso([("1: Back to state: <Exit>", "")]), ([], 1))
        self.assertEqual(tracecheck.lasso([("Back to state 3: <Exit>", "")]), ([], 3))
        self.assertEqual(tracecheck.lasso([("4: Stuttering", "")]), ([], "stutter"))
        self.assertEqual(tracecheck.lasso([("State 4: Stuttering", "")]), ([], "stutter"))
        self.assertEqual(tracecheck.lasso([("2: <Enter(1) line 8>", "/\\ x = 1\n")]), ([[("x", "1")]], None))

    def test_initial_state_violation_is_one_state(self):
        out = tracecheck.read(os.path.join(SPECS, "tlc", "C3.out")).split("\n", 1)[1]
        blocks = tracecheck.trace_blocks(out)
        self.assertEqual(blocks, [("initial state:", "x = 1")])
        self.assertEqual(tracecheck.lasso(blocks), ([[("x", "1")]], None))

    def test_definition_body_ends_at_the_next_top_level_line(self):
        text = ("---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n"
                "Spec ==\n  Init\n  /\\ [][Next]_x\n  /\\ WF_x(Next)\n====\nOther == 1\n")
        self.assertEqual(structure.definition(text, "Spec"), "\n  Init\n  /\\ [][Next]_x\n  /\\ WF_x(Next)\n")
        self.assertEqual(structure.definition(text, "Other"), " 1\n")
        self.assertIsNone(structure.definition(text, "Missing"))

    def test_action_disjuncts_keep_scoped_expressions_intact(self):
        text = ("Next == Crash \\/ Branch\n"
                "Branch == IF x = 0 THEN x' = 1 ELSE x' = 0 \\/ x' = 2\n"
                "LetNext == LET y == 1 IN x' = y \\/ x' = 2\n"
                "CaseNext == CASE x = 0 -> x' = 1 [] OTHER -> x' = 0 \\/ x' = 2\n")
        self.assertEqual(structure.action_disjuncts("Next", text),
                         ["Crash", "IF x = 0 THEN x' = 1 ELSE x' = 0 \\/ x' = 2"])
        self.assertEqual(structure.action_disjuncts("LetNext", text),
                         ["LET y == 1 IN x' = y \\/ x' = 2"])
        self.assertEqual(structure.action_disjuncts("CaseNext", text),
                         ["CASE x = 0 -> x' = 1 [] OTHER -> x' = 0 \\/ x' = 2"])
        bulleted = ("Next ==\n"
                    "    \\/ Crash\n"
                    "    \\/ /\\ x = 1\n"
                    "       /\\ x' = 1 \\/ x' = 2\n"
                    "    \\/ x' = 1\n")
        self.assertEqual(structure.action_disjuncts("Next", bulleted),
                         ["Crash", "(x = 1) /\\ (x' = 1 \\/ x' = 2)", "x' = 1"])

    def test_action_disjuncts_keep_overrides_opaque_and_same_line_bullets(self):
        spec = ("Next == Crash \\/ Old\n"
                "Old == x' = 2\n"
                "Good == x' = 1\n"
                "Crash == F[3] = 3\n"
                "Wrapped == Old\n"
                "Next2 == Crash \\/ Wrapped\n"
                "Same == \\/ Crash\n"
                "        \\/ Good\n")
        opaque = frozenset({"Old"})
        self.assertEqual(structure.action_disjuncts("Next", spec, opaque=opaque),
                         ["F[3] = 3", "Old"])
        self.assertEqual(structure.action_disjuncts("Next2", spec, opaque=opaque),
                         ["F[3] = 3", "Old"])
        self.assertEqual(structure.action_disjuncts("Same", spec), ["F[3] = 3", "x' = 1"])
        same = "Same == \\/ Crash\n        \\/ Good\n"
        self.assertEqual(structure.definition(same, "Same"), " \\/ Crash\n        \\/ Good\n")
        self.assertEqual(structure.definition(same, "Same", preserve_columns=True),
                         "        \\/ Crash\n        \\/ Good\n")

    def test_definition_body_drops_a_line_comment(self):
        text = "---- MODULE M ----\nSpec == Init /\\ [][Next]_x \\* the root\nOther == 1\n"
        self.assertEqual(structure.definition(text, "Spec"), " Init /\\ [][Next]_x \n")

    def test_action_disjuncts_split_expand_and_distribute(self):
        text = ("Next ==\n"
                "    \\/ A1\n"
                "    \\/ \\E k \\in {1, 2} : Branch1(k) \\/ CrashingBranch(k)\n"
                "SubNext == A1 \\/ A2\n"
                "Expr == \\E k \\in {1, 2} : Branch1(k) \\/ CrashingBranch(k)\n"
                "CycleA == CycleB\n"
                "CycleB == CycleA\n"
                "Conj ==\n"
                "    /\\ \\/ A1\n"
                "       \\/ A2\n"
                "    /\\ B\n")
        self.assertEqual(structure.action_disjuncts("Next", text), [
            "A1",
            "\\E k \\in {1, 2} : (Branch1(k))",
            "\\E k \\in {1, 2} : (CrashingBranch(k))",
        ])
        self.assertEqual(structure.action_disjuncts("SubNext", text), ["A1", "A2"])
        self.assertEqual(structure.action_disjuncts("Expr", text), [
            "\\E k \\in {1, 2} : (Branch1(k))",
            "\\E k \\in {1, 2} : (CrashingBranch(k))",
        ])
        self.assertEqual(structure.action_disjuncts("CycleA", text), ["CycleA"])
        conj = structure.action_disjuncts("Conj", text)
        self.assertEqual(len(conj), 1)
        self.assertIn("(B)", conj[0])
        self.assertEqual(structure.action_disjuncts("A1 \\/ A2", text), ["A1", "A2"])
        bullet_def = "A1 ==\n    /\\ x = 0\n    /\\ x' = 1\n"
        self.assertEqual(structure.action_disjuncts("A1", bullet_def), ["(x = 0) /\\ (x' = 1)"])


@unittest.skipUnless(tracecheck.java_available(), "no java")
class Safety(unittest.TestCase):
    def test_invariant(self):
        _, _, states, _, _ = tlc_counterexample("B2")
        self.assertEqual(check("B2")[0], "valid")
        self.assertEqual(check("B2", change(states, 0, "x", "5"))[0], "invalid")
        self.assertEqual(check("B2", states[:1])[0], "invalid")

    def test_invariant_middle_state_changed(self):
        _, _, states, _, _ = tlc_counterexample("B5")
        self.assertEqual(len(states), 3)
        self.assertEqual(check("B5")[0], "valid")
        self.assertEqual(check("B5", change(states, 1, "x", "7"))[0], "invalid")

    def test_two_variables(self):
        _, _, states, _, _ = tlc_counterexample("O2")
        self.assertEqual(check("O2")[0], "valid")
        self.assertEqual(check("O2", change(states, 1, "et", "1"))[0], "invalid")

    def test_deadlock(self):
        _, _, states, _, _ = tlc_counterexample("K2")
        self.assertEqual(check("K2", names=[None])[0], "valid")
        var, value = states[1][0]
        self.assertEqual(check("K2", change(states, 1, var, str(int(value) + 7)), names=[None])[0], "invalid")
        self.assertEqual(check("K2", states[:-1], names=[None])[0], "invalid")

    def test_action_property(self):
        _, _, states, _, _ = tlc_counterexample("K1")
        self.assertEqual(check("K1")[0], "valid")
        self.assertEqual(check("K1", states[:-1])[0], "invalid")

    def test_init_property(self):
        _, _, states, _, _ = tlc_counterexample("C3")
        self.assertEqual(check("C3")[0], "valid")
        self.assertEqual(check("C3", change(states, 0, "x", "0"))[0], "invalid")


@unittest.skipUnless(tracecheck.java_available(), "no java")
class Liveness(unittest.TestCase):
    def test_lasso_back_to_state(self):
        _, _, states, loop, _ = tlc_counterexample("LC3")
        self.assertEqual(check("LC3")[0], "valid")
        self.assertEqual(check("LC3", change(states, 2, "turn", "1"))[0], "invalid")
        self.assertEqual(check("LC3", loop=2)[0], "invalid")

    def test_reported_names(self):
        self.assertEqual(check("LM2")[0], "valid")
        self.assertEqual(check("LM2", names=["P2"])[0], "invalid")

    def test_lasso_modulo_view(self):
        self.assertEqual(check("RT44View")[0], "valid")
        self.assertEqual(check("RT44View", loop=1)[0], "invalid")

    def test_lasso_modulo_symmetry(self):
        self.assertEqual(check("LV3C1")[0], "valid")
        self.assertEqual(check("LV3C1", loop=2)[0], "invalid")
        cfg, k, st, lp, violated = tlc_counterexample("LV3C1")
        self.assertEqual(tracecheck.check(SPECS, "LV3C1", cfg, k, st[:1], 1, ["Live"])[0], "invalid")

    def test_first_counterexample_only(self):
        # TLC reports a temporal violation after the invariant violation
        # (docs/compat.md D-14): the counterexample is the first one.
        _, k, st, lp, violated = tlc_counterexample("LV3A1")
        self.assertEqual((k, violated, len(st), lp), ("safety failure", "Inv", 5, None))


class NoJava(unittest.TestCase):
    def test_unchecked(self):
        java = tracecheck.JAVA
        tracecheck.JAVA = "/nonexistent/java"
        try:
            self.assertEqual(check("B2")[0], "unchecked")
        finally:
            tracecheck.JAVA = java


@unittest.skipUnless(tracecheck.java_available(), "no java")
class Spectest(unittest.TestCase):
    """spectest.py's comparison of a tlx output (here TLC's own, edited)."""

    def compare(self, name, edit, tlc_edited=False):
        """Compare TLC's output edited by `edit` (as tlx's) with TLC's (or,
        with `tlc_edited`, the other way round)."""
        out = tracecheck.read(os.path.join(SPECS, "tlc", name + ".out")).split("\n", 1)[1]
        edited = edit(out)
        self.assertNotEqual(edited, out)
        want, got = spectest.must(out, 0), spectest.must(edited, 0)
        if tlc_edited:
            want, got = got, want
        return spectest.compare(name, want, got, False, False, {})

    def test_more_violated_names_pass(self):
        diff, note, _ = self.compare("LM2", lambda out: out.replace("P3, Both, and P1", "P3 and P1"), tlc_edited=True)
        self.assertEqual((diff, note), ([], "violated properties differ, valid"))

    def test_unnamed_like_tlc(self):
        def unnamed(out):
            return out.replace("Temporal property Live1 was violated.", "Temporal properties were violated.")

        def other_loop(out):
            return unnamed(out).replace("5: Back to state", "1: Back to state")
        out = tracecheck.read(os.path.join(SPECS, "tlc", "RT44View.out")).split("\n", 1)[1]
        want = spectest.must(unnamed(out), 0)
        got = spectest.must(other_loop(out), 0)
        diff, _, detail = spectest.compare("RT44View", want, got, False, False, {})
        self.assertEqual(diff, ["trace"])
        self.assertIn("invalid", detail)
        diff, note, _ = spectest.compare("RT44View", want, spectest.must(unnamed(out) + "\n", 0), False, False, {})
        self.assertEqual(diff, [])

    def test_same_trace(self):
        self.assertEqual(self.compare("B5", lambda out: out + "\n"), ([], "", ""))

    def test_corrupted_safety_trace_fails(self):
        diff, note, detail = self.compare("B5", lambda out: out.replace("x = 1\n", "x = 7\n"))
        self.assertEqual(diff, ["trace"])
        self.assertIn("invalid", detail)

    def test_shorter_safety_trace_fails(self):
        def drop_second_state(out):
            blocks = list(re.finditer(r"@!@!@STARTMSG 2217:4 @!@!@\n2: .*?@!@!@ENDMSG 2217 @!@!@\n", out, re.S))
            return out.replace(blocks[0].group(0), "")
        self.assertEqual(self.compare("B5", drop_second_state)[0], ["trace length"])

    def test_wrong_loop_fails(self):
        diff, _, detail = self.compare("LC3", lambda out: out.replace("1: Back to state", "3: Back to state"))
        self.assertEqual(diff, ["trace"])
        self.assertIn("invalid", detail)

    def test_corrupted_lasso_fails(self):
        diff, note, detail = self.compare("LC3", lambda out: out.replace('/\\ pc = <<"idle", "cs">>\n/\\ turn = 2',
                                                                        '/\\ pc = <<"idle", "cs">>\n/\\ turn = 1'))
        self.assertEqual(diff, ["trace"])
        self.assertIn("invalid", detail)

    def test_unnamed_liveness_violation_fails(self):
        diff, _, _ = self.compare("LC3", lambda out: out.replace("Temporal property P was violated.",
                                                                 "Temporal properties were violated."))
        self.assertEqual(diff, ["violated"])


class StructuralAndConstraintChecks(unittest.TestCase):
    """Structural trace defects are invalid, not capability-unchecked."""

    def setUp(self):
        import tempfile
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        with open(os.path.join(self.tmp.name, "S.tla"), "w") as f:
            f.write("---- MODULE S ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n"
                    "AP == [][x' = x]_x\n====\n")
        self.cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY AP\n"
        self.states = [[("x", "0")], [("x", "1")]]

    def check(self, kind, states, loop=None, names=("Inv",), cfg=None):
        return tracecheck.check(self.tmp.name, "S", cfg or self.cfg, kind, states, loop, list(names) if names else names)

    def test_malformed_traces_are_invalid_not_unchecked(self):
        cases = [
            ("safety failure", [], None, ["Inv"]),
            ("safety failure", self.states, 1, ["Inv"]),
            ("liveness failure", self.states, None, ["AP"]),
            ("liveness failure", self.states, 3, ["AP"]),
            ("property failure", self.states[:1], None, ["AP"]),
            ("init property failure", self.states, None, ["AP"]),
            ("safety failure", [[("x", "0")], [("y", "1")]], None, ["Inv"]),
            ("safety failure", self.states, None, None),
            ("property failure", self.states, None, None),
        ]
        for kind, states, loop, names in cases:
            with self.subTest(kind=kind, loop=loop, names=names):
                self.assertEqual(self.check(kind, states, loop, names)[0], "invalid")

    def test_constraints_are_encoded_for_safety_and_property_traces(self):
        cfg = self.cfg + "CONSTRAINT C\nACTION_CONSTRAINT AC\n"
        tla, _, _ = tracecheck.trace_module(self.tmp.name, "S", cfg, "safety failure", self.states, None, ["Inv"])
        self.assertIn("(C)", tla)
        self.assertIn("(C)'", tla)
        self.assertIn("(AC)", tla)
        tla, _, _ = tracecheck.trace_module(self.tmp.name, "S", cfg, "property failure", self.states, None, ["AP"])
        self.assertIn("(C)'", tla)
        self.assertIn("(AC)", tla)

    def test_simulation_constraints_apply_to_intermediate_steps_only(self):
        cfg = self.cfg + "CONSTRAINT C\nACTION_CONSTRAINT AC\n"
        three = self.states + [[("x", "2")]]
        tla, _, _ = tracecheck.trace_module(self.tmp.name, "S", cfg, "safety failure", three, None,
                                            ["Inv"], simulation=True)
        self.assertIn("(tlx_pc = 2 \\/ (C)')", tla)
        self.assertIn("(tlx_pc = 2 \\/ (AC))", tla)
        self.assertNotIn("(tlx_pc = 1 \\/ (C)')", tla)
        # A one-state simulation safety trace skips initial CONSTRAINT (TLC
        # Simulator checks initial invariants before isInModel filtering).
        one, _, _ = tracecheck.trace_module(self.tmp.name, "S", cfg, "safety failure", self.states[:1],
                                            None, ["Inv"], simulation=True)
        init_line = next(line for line in one.splitlines() if line.startswith("tlx_Init =="))
        self.assertNotIn("(C)", init_line)
        exhaustive, _, _ = tracecheck.trace_module(self.tmp.name, "S", cfg, "safety failure", three, None,
                                                   ["Inv"])
        self.assertNotIn("tlx_pc = 2 \\/ (C)'", exhaustive)
        self.assertIn("(C)'", exhaustive)
        dispatch, _, _ = tracecheck.trace_module(self.tmp.name, "S", cfg, "safety failure", three, None,
                                                 ["Inv"], simulation=True, step_actions=["A1", "A2"])
        self.assertIn("\\/ /\\ tlx_pc = 1", dispatch)
        self.assertIn("/\\ (A1)", dispatch)
        self.assertIn("/\\ (A2)", dispatch)

    def test_simulation_liveness_constraints_and_no_quotient_closure(self):
        cfg = self.cfg + ("CONSTRAINT C\nACTION_CONSTRAINT AC\n"
                          "VIEW V\nSYMMETRY Sym\n")
        tla, _, _ = tracecheck.trace_module(self.tmp.name, "S", cfg, "liveness failure",
                                            self.states, "stutter", ["AP"], simulation=True)
        next_line = next(line for line in tla.splitlines() if line.startswith("tlx_Next =="))
        valid_line = next(line for line in tla.splitlines() if line.startswith("tlx_Valid =="))
        self.assertIn("(tlx_pc = 2 \\/ (C)')", next_line)
        self.assertIn("(tlx_pc = 2 \\/ (AC))", next_line)
        self.assertIn("[](C)", valid_line)
        self.assertNotIn("tlx_B ==", tla)
        self.assertNotIn("tlx_Perm", tla)
        nonstutter, _, _ = tracecheck.trace_module(self.tmp.name, "S", cfg, "liveness failure",
                                                   self.states, 1, ["AP"], simulation=True)
        loop_line = next(line for line in nonstutter.splitlines() if line.startswith("tlx_Next =="))
        self.assertNotIn("tlx_pc = 2 \\/", loop_line)
        self.assertIn("(C)'", loop_line)
        self.assertIn("(AC)", loop_line)
        exhaustive, _, _ = tracecheck.trace_module(self.tmp.name, "S", cfg, "liveness failure",
                                                   self.states, 1, ["AP"])
        self.assertIn("tlx_B ==", exhaustive)

    def test_view_with_operator_override_is_unchecked(self):
        cfg = "SPECIFICATION Spec\nPROPERTY Prop\nVIEW View\nCONSTANT Op <- Alt\n"
        verdict, why = self.check("liveness failure", self.states, 1, ["Prop"], cfg=cfg)
        self.assertEqual(verdict, "unchecked")
        self.assertIn("override", why)

    def test_structural_checks_precede_capability_skips(self):
        alias_cfg = "INIT Init\nNEXT Next\nALIAS A\n"
        self.assertEqual(self.check("liveness failure", self.states, None, ["P"], cfg=alias_cfg)[0], "invalid")
        no_init_cfg = "SPECIFICATION Spec\nPROPERTY AP\n"
        self.assertEqual(self.check("property failure", self.states[:1], None, ["AP"], cfg=no_init_cfg)[0], "invalid")
        missing_later = [[("x", "0")], [("x", "1"), ("y", "2")]]
        self.assertEqual(self.check("safety failure", missing_later, None, ["Inv"])[0], "invalid")

    def test_validation_deadline_is_shared_and_expired_runs_stay_uncached(self):
        tla = """---- MODULE S ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Inv == TRUE
A1 == x' = 1
A2 == x' = 2
A3 == x' = 3
A4 == x' = 4
Next == A1 \\/ A2 \\/ A3 \\/ A4
====
"""
        cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        states = [[("x", "0")], [("x", "1")]]
        failure = SimpleNamespace(stdout="Error: boom\n", stderr="", returncode=75)
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as d:
            with open(os.path.join(d, "S.tla"), "w") as f:
                f.write(tla)
            with open(os.path.join(d, "S.cfg"), "w") as f:
                f.write(cfg)
            now = [0.0]
            timeouts = []

            def fake_run(cmd, timeout, cwd=None, env=None):
                timeouts.append(timeout)
                now[0] += 3.0
                return failure

            cache = {}
            with patch.object(tracecheck, "java_available", return_value=True), \
                    patch.object(tracecheck.time, "monotonic", side_effect=lambda: now[0]), \
                    patch.object(tracecheck, "run_proc", side_effect=fake_run):
                verdict, detail = tracecheck.check(d, "S", cfg, "safety failure", states, None,
                                                   ["Inv"], simulation=True, cache=cache, timeout=10)
            self.assertEqual(verdict, "unchecked")
            self.assertIn("timed out", detail)
            self.assertEqual(timeouts, [10.0, 7.0, 4.0, 1.0])
            self.assertEqual(cache, {})

            # A timed-out probe is inconclusive, not a failed candidate.
            probe_timeouts = []

            def fake_timeout(cmd, timeout, cwd=None, env=None):
                probe_timeouts.append(timeout)
                if len(probe_timeouts) == 1:
                    return failure
                raise subprocess.TimeoutExpired(cmd, timeout)

            cache = {}
            with patch.object(tracecheck, "java_available", return_value=True), \
                    patch.object(tracecheck.time, "monotonic", return_value=0.0), \
                    patch.object(tracecheck, "run_proc", side_effect=fake_timeout):
                verdict, detail = tracecheck.check(d, "S", cfg, "safety failure", states, None,
                                                   ["Inv"], simulation=True, cache=cache, timeout=10)
            self.assertEqual(verdict, "unchecked")
            self.assertIn("timed out", detail)
            self.assertEqual(len(probe_timeouts), 2)
            self.assertEqual(cache, {})

    def test_uncached_tlc_validation_returns_flat_verdict(self):
        cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT C\n"
        with open(os.path.join(self.tmp.name, "S.tla"), "w") as f:
            f.write("---- MODULE S ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n"
                    "C == x >= 0\nInv == x >= 0\n====\n")
        seen = []

        def fake_run(cmd, timeout, cwd=None, env=None):
            tla = tracecheck.read(os.path.join(cwd, "tlxTC.tla"))
            seen.append(tla)
            if "(C)'" not in tla:
                return SimpleNamespace(stdout="Error: Deadlock reached.\n", stderr="", returncode=11)
            if "-1" in tla:
                return SimpleNamespace(stdout="Error: Deadlock reached.\n", stderr="", returncode=11)
            return SimpleNamespace(stdout="Error: Invariant tlx_Reached is violated.\n", stderr="", returncode=12)

        with patch.object(tracecheck, "java_available", return_value=True), \
                patch.object(tracecheck, "run_proc", side_effect=fake_run):
            valid, _ = tracecheck.check(self.tmp.name, "S", cfg, "safety failure",
                                        [[("x", "0")], [("x", "1")]], None, ["Inv"])
            invalid, _ = tracecheck.check(self.tmp.name, "S", cfg, "safety failure",
                                          [[("x", "0")], [("x", "-1")]], None, ["Inv"])
        self.assertEqual(valid, "valid")
        self.assertEqual(invalid, "invalid")
        self.assertTrue(seen and all("(C)'" in tla for tla in seen))


class SpectestStructural(unittest.TestCase):
    def test_multi_worker_empty_counterexample_is_rejected(self):
        out = tracecheck.read(os.path.join(SPECS, "tlc", "B2.out")).split("\n", 1)[1]
        want = spectest.must(out, 0)
        got = {**want, "trace": [], "lasso": ([], None)}
        diff, _, detail = spectest.compare_workers("B2", want, got, False)
        self.assertEqual(diff, ["trace"])
        self.assertIn("empty counterexample", detail)

    def test_schedule_dependent_multi_worker_only_checks_completion(self):
        want = {"result": "success", "violated": None, "distinct": 4, "generated": 4, "depth": 4, "exit": 0}
        got = {"result": "safety failure", "violated": "Inv", "distinct": 3, "generated": 3,
               "depth": 3, "exit": 12, "trace": [], "lasso": ([], None)}
        with patch.object(spectest, "schedule_dependent", return_value=True):
            diff, _, _ = spectest.compare_workers("IR2", want, got, False)
        self.assertEqual(diff, [])

    def test_optimized_trace_length_skip_is_not_rechecked(self):
        cfg = "SPECIFICATION Spec\nINVARIANT Inv\n"
        fresh_out = (
            "Optimizations: symmetry Permutations(S) (certificate generated; safety checks only).\n"
            "Lean output: /tmp/Optimization.lean (not verified; parametric fresh-slot allocator "
            "orbit-symmetry rule-IR certificate; lowering, totality, group closure and runtime remain trusted).\n"
            "Error: Invariant Inv is violated.\n"
            "2 states generated, 2 distinct states found, 0 states left on queue (symmetry-reduced).\n"
            "The depth of the complete state graph search is 2.\n"
            "@!@!@STARTMSG 2217:4 @!@!@\n1: <Initial predicate>\n/\\ x = 0\n@!@!@ENDMSG 2217 @!@!@\n"
            "@!@!@STARTMSG 2217:4 @!@!@\n2: <Next>\n/\\ x = 2\n@!@!@ENDMSG 2217 @!@!@\n"
            "@!@!@STARTMSG 2217:4 @!@!@\n3: <Next>\n/\\ x = 1\n@!@!@ENDMSG 2217 @!@!@\n")
        got = tracecheck.must(fresh_out, 12)
        self.assertTrue(got["fresh_alloc_symmetry"])
        want = {"result": "safety failure", "violated": "Inv", "distinct": 5, "generated": 5,
                "depth": 2, "exit": 12, "trace": [("1: <Init>", "/\\ x = 0"), ("2: <Next>", "/\\ x = 1")],
                "lasso": ([[("x", "0")], [("x", "1")]], None)}
        with patch.object(tracecheck, "check_against", return_value=("valid", "")):
            diff, note, _ = spectest.compare("S", want, got, False, False, {}, optimized=True, cfg=cfg)
        self.assertEqual(diff, [])
        self.assertEqual(note, "trace differs, valid")


@unittest.skipUnless(tracecheck.java_available(), "no java")
class SimulationActionFallback(unittest.TestCase):
    """TLC validates a simulation trace through individual action disjuncts
    when an untaken sibling disjunct crashes under monolithic Next evaluation."""

    BASE = """---- MODULE S ----
EXTENDS Integers
VARIABLES x, y
ActFn[i \\in 1..2] == i
Init == x = 0 /\\ y = 0
A1 ==
    /\\ x = 0
    /\\ x' = 1
    /\\ y' = 0
A2 ==
    /\\ x = 1
    /\\ x' = 1
    /\\ y' = 1
A3 == FALSE
A4 == ActFn[3] = 3 /\\ x' = x /\\ y' = y
%s
Spec == Init /\\ [][Next]_<<x, y>>
Inv == x + y < 2
====
"""
    CFG = "SPECIFICATION Spec\nINVARIANT Inv\n"

    def test_untaken_crashing_siblings_and_perturbations(self):
        variants = {
            "inline": "Next == A1 \\/ A2 \\/ A3 \\/ A4",
            "bulleted": "Next ==\n    \\/ A1\n    \\/ A2\n    \\/ A3\n    \\/ A4",
            "wrapper": "SubNext == A1 \\/ A2\nNext == SubNext \\/ A3 \\/ A4",
            "existential": ("Branch1(k) == (x = 0 /\\ k = 1 /\\ x' = 1 /\\ y' = 0) \\/ "
                            "(x = 0 /\\ k = 2 /\\ x' = 1 /\\ y' = 0) \\/ "
                            "(x = 1 /\\ k = 2 /\\ x' = 1 /\\ y' = 1)\n"
                            "CrashingBranch(k) == ActFn[3] = k /\\ x' = x /\\ y' = y\n"
                            "Next == \\E k \\in {1, 2} : Branch1(k) \\/ CrashingBranch(k)"),
        }
        good = [[("x", "0"), ("y", "0")], [("x", "1"), ("y", "0")], [("x", "1"), ("y", "1")]]
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as d:
            for label, decl in variants.items():
                with open(os.path.join(d, "S.tla"), "w") as f:
                    f.write(self.BASE % decl)
                verdict, why = tracecheck.check(d, "S", self.CFG, "safety failure", good, None,
                                                ["Inv"], simulation=True)
                self.assertEqual(verdict, "valid", (label, why))
            # A mutated State 2 that no non-crashing disjunct produces stays invalid.
            bad = [[("x", "0"), ("y", "0")], [("x", "2"), ("y", "0")], [("x", "1"), ("y", "1")]]
            with open(os.path.join(d, "S.tla"), "w") as f:
                f.write(self.BASE % variants["inline"])
            verdict, why = tracecheck.check(d, "S", self.CFG, "safety failure", bad, None,
                                            ["Inv"], simulation=True)
            self.assertEqual(verdict, "invalid")
            self.assertIn("no action disjunct", why)


    def test_guard_preserving_disjunct_fallback(self):
        spec = """---- MODULE S ----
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
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as d:
            with open(os.path.join(d, "S.tla"), "w") as f:
                f.write(spec)
            good = [[("x", "0")], [("x", "1")]]
            bad = [[("x", "0")], [("x", "2")]]
            self.assertEqual(tracecheck.check(d, "S", cfg, "safety failure", good, None,
                                              ["Inv"], simulation=True)[0], "valid")
            verdict, why = tracecheck.check(d, "S", cfg, "safety failure", bad, None,
                                            ["Inv"], simulation=True)
            self.assertEqual(verdict, "invalid")
            self.assertIn("no action disjunct", why)
            # Removing the crashing sibling makes TLC reject the same spoofed walk.
            with open(os.path.join(d, "S.tla"), "w") as f:
                f.write(spec.replace("Next == Crash \\/ Branch", "Next == Branch"))
            self.assertEqual(tracecheck.check(d, "S", cfg, "safety failure", bad, None,
                                              ["Inv"], simulation=True)[0], "invalid")
            nested = spec.replace(
                "Next == Crash \\/ Branch",
                "Next ==\n"
                "    \\/ Crash\n"
                "    \\/ /\\ x = 1\n"
                "       /\\ x' = 1 \\/ x' = 2\n"
                "    \\/ x' = 1")
            with open(os.path.join(d, "S.tla"), "w") as f:
                f.write(nested)
            self.assertEqual(tracecheck.check(d, "S", cfg, "safety failure", good, None,
                                              ["Inv"], simulation=True)[0], "valid")
            self.assertEqual(tracecheck.check(d, "S", cfg, "safety failure", bad, None,
                                              ["Inv"], simulation=True)[0], "invalid")
            with open(os.path.join(d, "S.tla"), "w") as f:
                f.write(nested.replace("    \\/ Crash\n", ""))
            self.assertEqual(tracecheck.check(d, "S", cfg, "safety failure", bad, None,
                                              ["Inv"], simulation=True)[0], "invalid")

    def test_simulation_and_exhaustive_cache_entries_are_distinct(self):
        spec = """---- MODULE S ----
EXTENDS Integers
VARIABLES x
ActFn[i \\in 1..2] == i
Init == x = 0
Crash == ActFn[3] = 3 /\\ x' = x
A1 == x = 0 /\\ x' = 1
Next == Crash \\/ A1
Spec == Init /\\ [][Next]_x
Inv == x = 0
====
"""
        cfg = "SPECIFICATION Spec\nINVARIANT Inv\n"
        states = [[("x", "0")], [("x", "1")]]
        with tempdirs.TemporaryDirectory(prefix="tlx-test-") as d:
            with open(os.path.join(d, "S.tla"), "w") as f:
                f.write(spec)
            first = {}
            sim_first = tracecheck.check(d, "S", cfg, "safety failure", states, None,
                                         ["Inv"], simulation=True, cache=first)
            exh_after_sim = tracecheck.check(d, "S", cfg, "safety failure", states, None,
                                             ["Inv"], simulation=False, cache=first)
            second = {}
            exh_cold = tracecheck.check(d, "S", cfg, "safety failure", states, None,
                                        ["Inv"], simulation=False, cache=second)
            sim_after_exh = tracecheck.check(d, "S", cfg, "safety failure", states, None,
                                             ["Inv"], simulation=True, cache=second)
        self.assertEqual(sim_first[0], "valid")
        self.assertEqual(exh_after_sim, exh_cold)
        self.assertEqual(exh_cold[0], "invalid")
        self.assertEqual(sim_after_exh, sim_first)
        self.assertEqual(sim_after_exh[0], "valid")


if __name__ == "__main__":
    unittest.main()
