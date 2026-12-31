//! Regression tests for `WF_v(A)` translation as `[]<>(~ENABLED <<A>>_v \/ <<A>>_v)`.
//!
//! Translating `WF_v(A)` as `[]<>(~ENABLED <<A>>_v \/ <<A>>_v)` (matching TLC's
//! `Liveness.astToLiveAppl`) lets `<><>X -> <>X` idempotence collapse negated
//! `[](WF_v(A))` into a tableau-free `<>[]` PEM cycle check so safety invariants
//! fail before liveness atoms are evaluated, while preserving liveness violation
//! detection, error reporting when invariants hold, and `[](SF_v)` rejection.

use std::path::Path;

use tlx_testkit::TempDir;

const EXIT_OK: i32 = 0;
const EXIT_INVARIANT: i32 = 12;
const EXIT_TEMPORAL: i32 = 13;
const EXIT_EVAL: i32 = 255;

const MODES: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("-tlc -compile", &["-tlc", "-compile", "-workers", "1"], &[]),
    ("-tlc -interp", &["-tlc", "-interp", "-workers", "1"], &[]),
    ("default -compile", &["-compile", "-workers", "1"], &[]),
    ("default -interp", &["-interp", "-workers", "1"], &[]),
    ("-tlc -compile paranoid", &["-tlc", "-compile", "-workers", "1"], &[("TLX_PARANOID", "1")]),
    ("default -compile paranoid", &["-compile", "-workers", "1"], &[("TLX_PARANOID", "1")]),
];

fn write_spec(tag: &str, name: &str, tla: &str, cfg: &str) -> TempDir {
    let dir = TempDir::new(tag);
    dir.write(&format!("{name}.tla"), tla);
    dir.write(&format!("{name}.cfg"), cfg);
    dir
}

fn run(dir: &Path, name: &str, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let out = tlx_testkit::tlx_default!().check(format!("{name}.tla")).args(args).dir(dir).envs(env.iter().copied()).run();
    (out.code, out.text())
}

#[test]
fn boxed_wf_defers_liveness_eval_until_after_invariant_check() {
    let cases: &[(&str, &str, &str, &str, i32, &str)] = &[
        (
            "init_inv_x_ne_0",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x # 0\nProp == [](WF_x(CASE FALSE -> TRUE))\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
            "Invariant Inv is violated",
            EXIT_INVARIANT,
            "1 branches.",
        ),
        (
            "init_inv_state_false",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x = 0 /\\ FALSE\nProp == [](WF_x(CASE FALSE -> TRUE))\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
            "Invariant Inv is violated",
            EXIT_INVARIANT,
            "1 branches.",
        ),
        (
            "init_prop_box_false",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInvProp == []FALSE\nProp == [](WF_x(CASE FALSE -> TRUE))\n====\n",
            "INIT Init\nNEXT Next\nPROPERTY InvProp\nPROPERTY Prop\n",
            "Invariant FALSE is violated",
            EXIT_INVARIANT,
            "1 branches.",
        ),
        (
            "successor_inv_violation",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == x = 0\nProp == [](WF_x(CASE FALSE -> TRUE))\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
            "Invariant Inv is violated",
            EXIT_INVARIANT,
            "1 branches.",
        ),
        (
            "bare_wf_init_inv",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x # 0\nProp == WF_x(CASE FALSE -> TRUE)\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
            "Invariant Inv is violated",
            EXIT_INVARIANT,
            "1 branches.",
        ),
        (
            "inv_holds_reports_wf_case_error",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == TRUE\nProp == [](WF_x(CASE FALSE -> TRUE))\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
            "CASE",
            EXIT_EVAL,
            "1 branches.",
        ),
    ];

    for &(case, tla, cfg, expected_msg, expected_code, branches_msg) in cases {
        let dir = write_spec("fairness_order", "M", tla, cfg);
        for &(mode_name, mode_args, env) in MODES {
            let (code, out) = run(&dir, "M", mode_args, env);
            assert_eq!(code, expected_code, "{case} [{mode_name}] exit {code} != {expected_code}:\n{out}");
            assert!(out.contains(expected_msg), "{case} [{mode_name}] missing {expected_msg:?}:\n{out}");
            if mode_args.contains(&"-tlc") {
                assert!(out.contains(branches_msg), "{case} [{mode_name}] missing {branches_msg:?}:\n{out}");
            }
        }
    }
}

#[test]
fn boxed_wf_soundness_and_sf_tableau_behavior() {
    // Valid `[](WF_x(x = 0 /\ x' = 1))` with a stuttering cycle at `x = 0` must
    // still report a liveness violation with a valid lasso counterexample.
    let violated_tla = "\
---- MODULE BoxWfViol ----
VARIABLE x
Init == x = 0
Step == x = 0 /\\ x' = 1
Next == Step \\/ UNCHANGED x
Prop == [](WF_x(Step))
====
";
    let violated_cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let dir = write_spec("fairness_sound", "BoxWfViol", violated_tla, violated_cfg);
    for &(mode_name, mode_args, env) in MODES {
        let (code, out) = run(&dir, "BoxWfViol", mode_args, env);
        assert_eq!(code, EXIT_TEMPORAL, "BoxWfViol [{mode_name}]:\n{out}");
        assert!(out.contains("Temporal property Prop was violated."), "BoxWfViol [{mode_name}]:\n{out}");
        assert!(out.contains("x = 0"), "BoxWfViol [{mode_name}] missing state x = 0:\n{out}");
        assert!(out.contains("Stuttering") || out.contains("Back to state"), "BoxWfViol [{mode_name}] missing lasso:\n{out}");
    }

    // Satisfied `[](WF_x(Step))` under `Spec` with `WF_x(Step)` passes cleanly.
    let ok_tla = "\
---- MODULE BoxWfOk ----
VARIABLE x
Init == x = 0
Step == x = 0 /\\ x' = 1
Next == Step \\/ (x = 1 /\\ UNCHANGED x)
Spec == Init /\\ [][Next]_x /\\ WF_x(Step)
Prop == [](WF_x(Step))
====
";
    let ok_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir = write_spec("fairness_ok", "BoxWfOk", ok_tla, ok_cfg);
    for &(mode_name, mode_args, env) in MODES {
        let (code, out) = run(&dir, "BoxWfOk", mode_args, env);
        assert_eq!(code, EXIT_OK, "BoxWfOk [{mode_name}]:\n{out}");
    }

    // `[](SF_x(...))` negates to `<>([]<>en /\ <>[]~taken)` (non-PEM action formula),
    // which TLC rejects at startup (`EC.TLC_LIVE_WRONG_FORMULA_FORMAT`, exit 75 in tlx).
    let sf_tla = "\
---- MODULE BoxSfErr ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x # 0
Prop == [](SF_x(CASE FALSE -> TRUE))
====
";
    let sf_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n";
    let dir = write_spec("fairness_sf", "BoxSfErr", sf_tla, sf_cfg);
    for &(mode_name, mode_args, env) in MODES {
        let (code, out) = run(&dir, "BoxSfErr", mode_args, env);
        assert_eq!(code, 75, "BoxSfErr [{mode_name}]:\n{out}");
        assert!(out.contains("Temporal formulas containing actions must be of forms <>[]A or []<>A."), "BoxSfErr [{mode_name}]:\n{out}");
    }
}

#[test]
fn syntactic_perturbations_of_boxed_wf_all_defer_liveness_eval() {
    let variants: &[(&str, &str)] = &[
        (
            "nested_boxes",
            "---- MODULE P ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x # 0\nProp == [][](WF_x(CASE FALSE -> TRUE))\n====\n",
        ),
        (
            "conjunction_of_boxed_wf",
            "---- MODULE P ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x # 0\nProp == [](WF_x(CASE FALSE -> TRUE)) /\\ [](WF_x(x' = x))\n====\n",
        ),
        (
            "quantified_boxed_wf",
            "---- MODULE P ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x # 0\nProp == \\A k \\in {1, 2} : [](WF_x(CASE k > 10 -> TRUE))\n====\n",
        ),
        (
            "helper_wrapped_boxed_wf",
            "---- MODULE P ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x # 0\nBoxFair(v) == [](WF_v(CASE FALSE -> TRUE))\nProp == BoxFair(x)\n====\n",
        ),
        (
            "implication_guarded_boxed_wf_init",
            "---- MODULE P ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x # 0\nProp == (x = 0) => [](WF_x(CASE FALSE -> TRUE))\n====\n",
        ),
        (
            "implication_guarded_boxed_wf_succ",
            "---- MODULE P ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == x = 0\nProp == (x = 0) => [](WF_x(CASE FALSE -> TRUE))\n====\n",
        ),
    ];
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n";

    for &(name, tla) in variants {
        let dir = write_spec("fairness_perturb", "P", tla, cfg);
        for &(mode_name, mode_args, env) in MODES {
            let (code, out) = run(&dir, "P", mode_args, env);
            assert_eq!(code, EXIT_INVARIANT, "{name} [{mode_name}]:\n{out}");
            assert!(out.contains("Invariant Inv is violated"), "{name} [{mode_name}]:\n{out}");
            if mode_args.contains(&"-tlc") {
                assert!(out.contains("1 branches."), "{name} [{mode_name}] expected 1 branch:\n{out}");
            }
        }
    }
}

const BACKEND_MODES: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("-tlc -interp", &["-tlc", "-interp", "-workers", "1", "-deadlock"], &[]),
    (
        "-tlc -compile (c)",
        &["-tlc", "-compile", "-workers", "1", "-deadlock"],
        &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")],
    ),
    ("-tlc -compile (jit)", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_JIT", "only"), ("TLX_PRERUN_REUSE", "0")]),
    ("-tlc -compile (closure)", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ("default -compile", &["-compile", "-workers", "1", "-deadlock"], &[]),
    ("-tlc -compile (paranoid)", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
    ("default -compile (paranoid)", &["-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
];

fn assert_backend_cases(tag: &str, cases: &[(&str, String, &str, i32, &str)]) {
    for (name, tla, cfg, expected_code, needle) in cases {
        let dir = write_spec(&format!("{tag}-{name}"), "M", tla, cfg);
        for &(mode, args, env) in BACKEND_MODES {
            let (code, text) = run(dir.path(), "M", args, env);
            assert_eq!(code, *expected_code, "{name} [{mode}]: expected exit {expected_code}, got {code}\n{text}");
            assert!(text.contains(needle), "{name} [{mode}]: expected output containing {needle:?}\n{text}");
        }
    }
}

const WF_SC_HEADER: &str =
    "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nBad == Head(<<>>)\n";

#[test]
fn wf_disabled_short_circuits_subscript_across_all_backends_and_modes() {
    let ok = "No error has been found";
    let head = "Head";
    let base_header = WF_SC_HEADER;

    // All 9 upstream matrix rows for disabled/enabled `WF` and `SF` subscript short-circuiting.
    let cases: &[(&str, String, &str, i32, &str)] = &[
        // Row 1: `WF_Bad(FALSE)` in PROPERTY -> 0
        ("row1_wf_bad_false", format!("{base_header}Prop == WF_Bad(FALSE)\n====\n"), "INIT Init\nNEXT Next\nPROPERTY Prop\n", EXIT_OK, ok),
        // Row 2: `WF_Bad(x > 5)` in PROPERTY -> 0
        ("row2_wf_bad_disabled_guard", format!("{base_header}Prop == WF_Bad(x > 5)\n====\n"), "INIT Init\nNEXT Next\nPROPERTY Prop\n", EXIT_OK, ok),
        // Row 3: `WF_<<x, Bad>>(FALSE)` in PROPERTY -> 0
        ("row3_wf_tuple_bad_false", format!("{base_header}Prop == WF_<<x, Bad>>(FALSE)\n====\n"), "INIT Init\nNEXT Next\nPROPERTY Prop\n", EXIT_OK, ok),
        // Row 4: `[](WF_Bad(FALSE))` in PROPERTY -> 0
        ("row4_boxed_wf_bad_false", format!("{base_header}Prop == [](WF_Bad(FALSE))\n====\n"), "INIT Init\nNEXT Next\nPROPERTY Prop\n", EXIT_OK, ok),
        // Row 5: `Spec` with `WF_Bad(FALSE)` + `Prop == <>(x = 0)` -> 0
        (
            "row5_spec_wf_bad_false_holds",
            format!("{base_header}Spec == Init /\\ [][Next]_x /\\ WF_Bad(FALSE)\nProp == <>(x = 0)\n====\n"),
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_OK,
            ok,
        ),
        // Row 6: `Spec` with `WF_Bad(FALSE)` + `Prop == <>(x = 2)` (with x staying in {0, 1}) -> 13 (also exercises TLX_PARANOID=1 lasso verification!)
        (
            "row6_spec_wf_bad_false_violated",
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = x + 1\nBad == Head(<<>>)\nSpec == Init /\\ [][Next]_x /\\ WF_Bad(FALSE)\nProp == <>(x = 2)\n====\n".to_string(),
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_TEMPORAL,
            "Temporal property Prop was violated",
        ),
        // Row 7: `Inv == x < 2` + `Prop == WF_Bad(FALSE)` -> 12 (Invariant violated, exercises `find_error` / `InterpSearchAtoms`)
        (
            "row7_inv_violated_before_wf_bad_false",
            format!("{base_header}Inv == x < 2\nProp == WF_Bad(FALSE)\n====\n"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
            EXIT_INVARIANT,
            "Invariant Inv is violated",
        ),
        // Row 8: `SF_Bad(FALSE)` -> 255 (`<>[]~<<FALSE>>_Bad` is unguarded)
        ("row8_sf_bad_false_prop", format!("{base_header}Prop == SF_Bad(FALSE)\n====\n"), "INIT Init\nNEXT Next\nPROPERTY Prop\n", EXIT_EVAL, head),
        (
            "row8_sf_bad_false_spec",
            format!("{base_header}Spec == Init /\\ [][Next]_x /\\ SF_Bad(FALSE)\nProp == <>(x = 0)\n====\n"),
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_EVAL,
            head,
        ),
        // Row 9: `WF_Bad(TRUE)` -> 255 (`ENABLED <<TRUE>>_Bad` evaluates `Bad`)
        ("row9_wf_bad_true_prop", format!("{base_header}Prop == WF_Bad(TRUE)\n====\n"), "INIT Init\nNEXT Next\nPROPERTY Prop\n", EXIT_EVAL, head),
        (
            "row9_wf_bad_true_spec",
            format!("{base_header}Spec == Init /\\ [][Next]_x /\\ WF_Bad(TRUE)\nProp == <>(x = 0)\n====\n"),
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_EVAL,
            head,
        ),
    ];
    assert_backend_cases("wf-sc", cases);
}

#[test]
fn covered_subaction_merged_ae_and_guarded_tableau_actions_short_circuit() {
    let ok = "No error has been found";
    let head = "Head";
    let base_header = WF_SC_HEADER;

    let cases: &[(&str, String, &str, i32, &str)] = &[
        // Covered sub-action `EnabledVia` + `ActionMasks`: `x > 5 /\ x' = 0` is a disjunct of `Next`.
        (
            "covered_subaction_enabled_via_disabled",
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nA == x < 2 /\\ x' = x + 1\nB == x > 5 /\\ x' = 0\nNext == A \\/ B\nBad == Head(<<>>)\nSpec == Init /\\ [][Next]_x /\\ WF_Bad(B)\nProp == <>(x = 0)\n====\n".to_string(),
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_OK,
            ok,
        ),
        (
            "covered_subaction_enabled_via_prop",
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nA == x < 2 /\\ x' = x + 1\nB == x > 5 /\\ x' = 0\nNext == A \\/ B\nBad == Head(<<>>)\nProp == WF_Bad(B)\n====\n".to_string(),
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            EXIT_OK,
            ok,
        ),
        // Disabled `Next` with `WF_Bad(Next)` -> 0.
        (
            "disabled_next_wf_bad_next",
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nNext == x > 5 /\\ x' = 1\nBad == Head(<<>>)\nSpec == Init /\\ [][Next]_x /\\ WF_Bad(Next)\nProp == <>(x = 0)\n====\n".to_string(),
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_OK,
            ok,
        ),
        // State-dependent partial subscript `Bad == IF x = 2 THEN Head(<<>>) ELSE x`:
        // Enabled only at `x = 0` (`x = 0 /\ x' = 1`): skips `Bad` on `(1, 2)` and `(2, 2)` -> 0.
        (
            "state_dep_sub_enabled_at_0_skips_2",
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nA == x = 0 /\\ x' = 1\nB == x = 1 /\\ x' = 2\nNext == A \\/ B\nBad == IF x = 2 THEN Head(<<>>) ELSE x\nSpec == Init /\\ [][Next]_x /\\ WF_Bad(A)\nProp == <>(x = 0)\n====\n".to_string(),
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_OK,
            ok,
        ),
        // Enabled at `x = 1` (`x = 1 /\ x' = 0`): on outgoing `B`-step `1 -> 2`, `ENABLED` is true,
        // so `<<A>>_Bad` (and `check_masked_action_sub`) MUST run and fail on `Bad(2)` -> 255!
        (
            "state_dep_sub_enabled_at_1_errors_on_2",
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nA == x = 1 /\\ x' = 0\nB == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 2)\nNext == A \\/ B\nBad == IF x = 2 THEN Head(<<>>) ELSE x\nSpec == Init /\\ [][Next]_x /\\ WF_Bad(A)\nProp == <>(x = 0)\n====\n".to_string(),
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_EVAL,
            head,
        ),
        // Merged `[]<>` disjunctions (`LNDisj.toDNF` general short-circuiting):
        (
            "merged_ae_action_short_circuits_angle",
            format!("{base_header}Prop == ~([]<>(x >= 0) \\/ []<>(<<FALSE>>_Bad))\n====\n"),
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            EXIT_TEMPORAL,
            "Temporal property Prop was violated",
        ),
        (
            "merged_ae_action_short_circuits_wf_enabled_and_taken",
            format!("{base_header}Prop == ~([]<>(x >= 0) \\/ WF_Bad(TRUE))\n====\n"),
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            EXIT_TEMPORAL,
            "Temporal property Prop was violated",
        ),
        (
            "merged_ae_state_short_circuits_head",
            format!("{base_header}Prop == ~([]<>(x >= 0) \\/ []<>(Head(<<>>) = x))\n====\n"),
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            EXIT_TEMPORAL,
            "Temporal property Prop was violated",
        ),
        // Negative controls for merged `[]<>` disjunctions: when guard `x < 0` is false, RHS errors!
        (
            "merged_ae_action_false_guard_errors",
            format!("{base_header}Prop == ~([]<>(x < 0) \\/ WF_Bad(TRUE))\n====\n"),
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            EXIT_EVAL,
            head,
        ),
        (
            "merged_ae_state_false_guard_errors",
            format!("{base_header}Prop == ~([]<>(x < 0) \\/ []<>(Head(<<>>) = x))\n====\n"),
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            EXIT_EVAL,
            head,
        ),
        // Non-PEM action formula `[](x = ...) ~> <>(<<FALSE>>_Bad)` is rejected at startup
        // (`EC.TLC_LIVE_WRONG_FORMULA_FORMAT`, exit 75) matching TLC.
        (
            "non_pem_tableau_action_99",
            format!("{base_header}Prop == [](x = 99) ~> <>(<<FALSE>>_Bad)\n====\n"),
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            75,
            "Temporal formulas containing actions must be of forms <>[]A or []<>A.",
        ),
        (
            "non_pem_tableau_action_0",
            format!("{base_header}Prop == [](x = 0) ~> <>(<<FALSE>>_Bad)\n====\n"),
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            75,
            "Temporal formulas containing actions must be of forms <>[]A or []<>A.",
        ),
    ];
    assert_backend_cases("wf-sc-gen", cases);
}

#[test]
fn overlapping_generator_action_guards_exclude_mask_and_preserve_short_circuit() {
    let head = "Head";
    let base_header = WF_SC_HEADER;
    let cases: &[(&str, String, &str, i32, &str)] = &[
        // Overlapping `Next` disjuncts where `<<A>>_x` guards a short-circuited RHS:
        // `A` must not be provisionally masked to false on `B`'s copy of `0 -> 1`.
        (
            "overlapping_generator_guard_skips_rhs",
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nA == x' = 1 - x\nB == x = 0 /\\ x' = 1\nNext == A \\/ B\nProp == ~([]<>(<<A>>_x) \\/ []<>(<<Head(<<>>) = x'>>_x))\n====\n".to_string(),
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            EXIT_TEMPORAL,
            "Temporal property Prop was violated",
        ),
        // Control where `B` generates a genuine non-`A` changing step (`0 -> 2`):
        // `<<A>>_x` is truly false on `0 -> 2`, so the RHS MUST evaluate and error.
        (
            "overlapping_generator_non_a_step_errors",
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nA == x = 0 /\\ x' = 1\nB == x = 0 /\\ x' = 2\nNext == A \\/ B\nProp == ~([]<>(<<A>>_x) \\/ []<>(<<Head(<<>>) = x'>>_x))\n====\n".to_string(),
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            EXIT_EVAL,
            head,
        ),
        // Same action atom `<<A>>_x` in BOTH standalone `WF_x(A)` (tail) and a
        // merged `[]<>` guard (non-tail): must remain unmasked everywhere.
        (
            "overlapping_generator_wf_and_guard_skips_rhs",
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nA == x' = 1 - x\nB == x = 0 /\\ x' = 1\nNext == A \\/ B\nSpec == Init /\\ [][Next]_x /\\ WF_x(A)\nProp == ~([]<>(<<A>>_x) \\/ []<>(<<Head(<<>>) = x'>>_x))\n====\n".to_string(),
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_TEMPORAL,
            "Temporal property Prop was violated",
        ),
        // `WF_x(A)` merged into an outer `[]<>` disjunction moves `<<A>>_x` from
        // tail into a non-tail guard position: must stay unmasked on `B`'s copy of `0 -> 1`.
        (
            "overlapping_generator_merged_wf_guard_skips_rhs",
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nA == x' = 1 - x\nB == x = 0 /\\ x' = 1\nNext == A \\/ B\nProp == ~(WF_x(A) \\/ []<>(<<Head(<<>>) = x'>>_x))\n====\n".to_string(),
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            EXIT_TEMPORAL,
            "Temporal property Prop was violated",
        ),
        // Disabled `WF_Bad(FALSE)` sharing action atom `<<FALSE>>_Bad` with an
        // unguarded `~[]<><<FALSE>>_Bad` must still report the `Head` error.
        (
            "disabled_wf_and_unguarded_same_action_errors",
            format!("{base_header}Spec == Init /\\ [][Next]_x /\\ WF_Bad(FALSE)\nProp == ~[]<>(<<FALSE>>_Bad)\n====\n"),
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_EVAL,
            head,
        ),
    ];
    assert_backend_cases("wf-sc-mask", cases);
}

#[test]
fn wf_disabled_short_circuits_under_view_symmetry_and_simulate() {
    let ok = "No error has been found";

    // 1. VIEW (`Concrete` liveness path: `expand.rs` / `concrete.rs`):
    let view_ok_tla = "\
---- MODULE ViewWf ----
EXTENDS Integers, Sequences
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == x < 2 /\\ x' = x + 1 /\\ y' = y
View == x
Bad == Head(<<>>)
Spec == Init /\\ [][Next]_<<x, y>> /\\ WF_Bad(FALSE)
Prop == WF_Bad(x > 5)
====
";
    let view_ok_cfg = "SPECIFICATION Spec\nVIEW View\nPROPERTY Prop\n";
    let dir_vok = write_spec("wf-view-ok", "ViewWf", view_ok_tla, view_ok_cfg);
    for &(mode, args, env) in &[
        ("-tlc -interp", &["-tlc", "-interp", "-workers", "1", "-deadlock"][..], &[][..]),
        ("-tlc -compile", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[]),
        ("paranoid", &["-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
    ] {
        let (code, text) = run(dir_vok.path(), "ViewWf", args, env);
        assert_eq!(code, EXIT_OK, "view_ok [{mode}]:\n{text}");
        assert!(text.contains(ok), "view_ok [{mode}]:\n{text}");
    }

    // 2. VIEW violation (Row 6 + merged `[]<>` under VIEW):
    let view_viol_tla = "\
---- MODULE ViewWfViol ----
EXTENDS Integers, Sequences
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == x < 1 /\\ x' = x + 1 /\\ y' = y
View == x
Bad == Head(<<>>)
Spec == Init /\\ [][Next]_<<x, y>> /\\ WF_Bad(FALSE)
Prop == ~([]<>(x >= 0) \\/ WF_Bad(TRUE))
====
";
    let view_viol_cfg = "SPECIFICATION Spec\nVIEW View\nPROPERTY Prop\n";
    let dir_vviol = write_spec("wf-view-viol", "ViewWfViol", view_viol_tla, view_viol_cfg);
    for &(mode, args, env) in &[
        ("-tlc -interp", &["-tlc", "-interp", "-workers", "1", "-deadlock"][..], &[][..]),
        ("-tlc -compile", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[]),
        ("paranoid", &["-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
    ] {
        let (code, text) = run(dir_vviol.path(), "ViewWfViol", args, env);
        assert_eq!(code, EXIT_TEMPORAL, "view_viol [{mode}]:\n{text}");
        assert!(text.contains("Temporal property Prop was violated"), "view_viol [{mode}]:\n{text}");
    }

    // 3. SYMMETRY (`Concrete` liveness path):
    let sym_tla = "\
---- MODULE SymWf ----
EXTENDS Integers, Sequences, TLC
CONSTANTS a, b
VARIABLES p, x
Sym == Permutations({a, b})
Init == p = a /\\ x = 0
Next == (p = a /\\ p' = b /\\ x' = 1) \\/ (p = b /\\ p' = a /\\ x' = 0)
Bad == Head(<<>>)
Spec == Init /\\ [][Next]_<<p, x>> /\\ WF_Bad(FALSE)
Prop == <>(x = 0)
====
";
    let sym_cfg = "CONSTANTS a = a b = b\nSPECIFICATION Spec\nSYMMETRY Sym\nPROPERTY Prop\n";
    let dir_sym = write_spec("wf-sym", "SymWf", sym_tla, sym_cfg);
    for &(mode, args, env) in &[
        ("-tlc -interp", &["-tlc", "-interp", "-workers", "1", "-deadlock"][..], &[][..]),
        ("-tlc -compile", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[]),
        ("paranoid", &["-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
    ] {
        let (code, text) = run(dir_sym.path(), "SymWf", args, env);
        assert_eq!(code, EXIT_OK, "sym_ok [{mode}]:\n{text}");
        assert!(text.contains(ok), "sym_ok [{mode}]:\n{text}");
    }

    // 4. Simulation (`-simulate`, exercises `trace.rs`):
    let sim_ok_tla = "\
---- MODULE SimWf ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Bad == Head(<<>>)
Spec == Init /\\ [][Next]_x /\\ WF_Bad(FALSE)
Prop == WF_Bad(x > 5)
====
";
    let sim_ok_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir_sok = write_spec("wf-sim-ok", "SimWf", sim_ok_tla, sim_ok_cfg);
    for &(mode, args, env) in &[
        ("sim -interp", &["-interp", "-simulate", "num=3", "-depth", "5", "-seed", "1", "-deadlock"][..], &[][..]),
        ("sim -compile", &["-compile", "-simulate", "num=3", "-depth", "5", "-seed", "1", "-deadlock"], &[]),
        ("sim -compile paranoid", &["-compile", "-simulate", "num=3", "-depth", "5", "-seed", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
    ] {
        let (code, text) = run(dir_sok.path(), "SimWf", args, env);
        assert_eq!(code, EXIT_OK, "sim_ok [{mode}]:\n{text}");
    }

    let sim_viol_tla = "\
---- MODULE SimWfViol ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Bad == Head(<<>>)
Spec == Init /\\ [][Next]_x /\\ WF_Bad(FALSE)
Prop == ~([]<>(x >= 0) \\/ WF_Bad(TRUE))
====
";
    let sim_viol_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir_sviol = write_spec("wf-sim-viol", "SimWfViol", sim_viol_tla, sim_viol_cfg);
    for &(mode, args, env) in &[
        ("sim -interp", &["-interp", "-simulate", "num=3", "-depth", "5", "-seed", "1", "-deadlock"][..], &[][..]),
        ("sim -compile", &["-compile", "-simulate", "num=3", "-depth", "5", "-seed", "1", "-deadlock"], &[]),
        ("sim -compile paranoid", &["-compile", "-simulate", "num=3", "-depth", "5", "-seed", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
    ] {
        let (code, text) = run(dir_sviol.path(), "SimWfViol", args, env);
        assert_eq!(code, EXIT_TEMPORAL, "sim_viol [{mode}]:\n{text}");
        assert!(text.contains("Temporal property Prop was violated"), "sim_viol [{mode}]:\n{text}");
    }
}

const DISTRIB_MODES: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("-tlc -interp", &["-tlc", "-interp", "-workers", "1", "-deadlock"], &[]),
    (
        "-tlc -compile (c)",
        &["-tlc", "-compile", "-workers", "1", "-deadlock"],
        &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")],
    ),
    ("-tlc -compile (jit)", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_JIT", "only"), ("TLX_PRERUN_REUSE", "0")]),
    ("-tlc -compile (closure)", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ("-tlc -compile (paranoid)", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
    ("default -interp", &["-interp", "-workers", "1", "-deadlock"], &[]),
    ("default -compile", &["-compile", "-workers", "1", "-deadlock"], &[]),
    ("default -compile (paranoid)", &["-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
];

fn assert_distrib_case(tag: &str, name: &str, tla: &str, cfg: &str, want_code: i32, needles: &[&str], tlc_needles: &[&str]) {
    let dir = write_spec(&format!("dist-{tag}"), name, tla, cfg);
    for &(mode, args, env) in DISTRIB_MODES {
        let (code, text) = run(dir.path(), name, args, env);
        assert_eq!(code, want_code, "{tag} [{mode}]: exit {code} != {want_code}\n{text}");
        for needle in needles {
            assert!(text.contains(needle), "{tag} [{mode}]: missing {needle:?}\n{text}");
        }
        if args.contains(&"-tlc") {
            for needle in tlc_needles {
                assert!(text.contains(needle), "{tag} [{mode}]: missing -tlc needle {needle:?}\n{text}");
            }
        }
    }
}

#[test]
fn distributive_temporal_groups_match_distributed_controls() {
    let toggle_spec = |prop: &str| {
        format!(
            "---- MODULE BoxFairConj ----\n\
             EXTENDS Integers\n\
             VARIABLE x\n\
             Next == x' = 1 - x\n\
             Spec == x = 0 /\\ [][Next]_x /\\ WF_x(Next)\n\
             Prop == {prop}\n\
             ====\n"
        )
    };
    let toggle_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let ok = &["Model checking completed. No error has been found."];
    let counts_3_2_2 =
        &["1 branches.", "3 states generated, 2 distinct states found", "The depth of the complete state graph search is 2."];

    // Exact tlc-023 repro pair, quantified WF, dual <> over \/, helper/LET/nested wrappers, and <><<Next>>_x pair.
    let toggle_pass: &[(&str, &str)] = &[
        ("wf_pair_grouped", "[](WF_x(Next) /\\ WF_x(Next))"),
        ("wf_pair_dist", "[]WF_x(Next) /\\ []WF_x(Next)"),
        ("wf_quant_3_grouped", "[](\\A q \\in {1, 2, 3} : WF_x(Next))"),
        ("wf_quant_3_dist", "\\A q \\in {1, 2, 3} : []WF_x(Next)"),
        ("wf_nested_box_grouped", "[]([](WF_x(Next) /\\ WF_x(Next)) /\\ WF_x(Next))"),
        ("wf_let_grouped", "LET F == WF_x(Next) IN [](F /\\ F)"),
        ("ae_angle_pair_grouped", "[]([]<><<Next>>_x /\\ []<><<Next>>_x)"),
        ("ev_angle_pair_grouped", "[](<><<Next>>_x /\\ <><<Next>>_x)"),
        ("dual_ea_grouped", "<>(<>[](x \\in {0, 1}) \\/ <>[][Next]_x)"),
        ("dual_ea_dist", "<>(<>[](x \\in {0, 1})) \\/ <>(<>[][Next]_x)"),
    ];
    for &(tag, prop) in toggle_pass {
        assert_distrib_case(tag, "BoxFairConj", &toggle_spec(prop), toggle_cfg, EXIT_OK, ok, counts_3_2_2);
    }

    // Distinct actions (2-way and 3-way) plus higher-order operator wrapper perturbation.
    let three_act_tla = |prop: &str| {
        format!(
            "---- MODULE ThreeAct ----\n\
             EXTENDS Integers\n\
             VARIABLE x\n\
             A == x = 0 /\\ x' = 1\n\
             B == x = 1 /\\ x' = 2\n\
             C == x = 2 /\\ x' = 0\n\
             Next == A \\/ B \\/ C\n\
             Spec == x = 0 /\\ [][Next]_x /\\ WF_x(A) /\\ WF_x(B) /\\ WF_x(C)\n\
             Pair(F(_), G(_)) == [](F(0) /\\ G(0))\n\
             WFA(k) == WF_x(A)\n\
             WFB(k) == WF_x(B)\n\
             Prop == {prop}\n\
             ====\n"
        )
    };
    let counts_4_3_3 =
        &["1 branches.", "4 states generated, 3 distinct states found", "The depth of the complete state graph search is 3."];
    for &(tag, prop) in &[
        ("distinct_2_grouped", "[](WF_x(A) /\\ WF_x(B))"),
        ("distinct_2_dist", "[]WF_x(A) /\\ []WF_x(B)"),
        ("distinct_2_ho_helper", "Pair(WFA, WFB)"),
        ("distinct_3_grouped", "[](WF_x(A) /\\ WF_x(B) /\\ WF_x(C))"),
        ("distinct_3_dist", "[]WF_x(A) /\\ []WF_x(B) /\\ []WF_x(C)"),
        ("distinct_3_nested", "[](WF_x(A) /\\ (WF_x(B) /\\ WF_x(C)))"),
    ] {
        assert_distrib_case(tag, "ThreeAct", &three_act_tla(prop), toggle_cfg, EXIT_OK, ok, counts_4_3_3);
    }

    // Grouped WF in SPECIFICATION temporal assumptions (All(And) path).
    let spec_group_tla = "\
---- MODULE SpecGroup ----
EXTENDS Integers
VARIABLE x
A == x = 0 /\\ x' = 1
B == x = 1 /\\ x' = 0
Next == A \\/ B
Spec == x = 0 /\\ [][Next]_x /\\ [](WF_x(A) /\\ WF_x(B))
Prop == []<>(x = 1)
====
";
    assert_distrib_case("spec_grouped_wf", "SpecGroup", spec_group_tla, toggle_cfg, EXIT_OK, ok, counts_3_2_2);

    // Passing mixed WF/state case `[](WF_x(Next) /\ (x \in {0, 1}))` (temporal: 2 branches).
    assert_distrib_case(
        "mixed_wf_state_ok",
        "BoxFairConj",
        &toggle_spec("[](WF_x(Next) /\\ (x \\in {0, 1}))"),
        toggle_cfg,
        EXIT_OK,
        ok,
        &["2 branches.", "3 states generated, 2 distinct states found", "The depth of the complete state graph search is 2."],
    );
}

#[test]
fn distributive_temporal_groups_mixed_safety_and_false_conjuncts() {
    let toggle_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";

    // 1. Grouped mixed WF/state violation `[](WF_x(Next) /\ (x = 0))` reports a real TEMPORAL
    //    violation (exit 13, reaching `x = 1`), whereas distributed `[]WF_x(Next) /\ [](x = 0)`
    //    splits `[](x = 0)` into a SAFETY invariant violation on State 2 (exit 12, 2/2/2).
    let mixed_grouped_tla = "\
---- MODULE MixedViol ----
EXTENDS Integers
VARIABLE x
Next == x' = 1 - x
Spec == x = 0 /\\ [][Next]_x /\\ WF_x(Next)
Prop == [](WF_x(Next) /\\ (x = 0))
====
";
    assert_distrib_case(
        "mixed_wf_state_viol_grouped",
        "MixedViol",
        mixed_grouped_tla,
        toggle_cfg,
        EXIT_TEMPORAL,
        &["Temporal property Prop was violated.", "x = 1"],
        &["2 branches.", "3 states generated, 2 distinct states found", "The depth of the complete state graph search is 2."],
    );

    let mixed_dist_tla = "\
---- MODULE MixedDist ----
EXTENDS Integers
VARIABLE x
Next == x' = 1 - x
Spec == x = 0 /\\ [][Next]_x /\\ WF_x(Next)
Prop == []WF_x(Next) /\\ [](x = 0)
====
";
    assert_distrib_case(
        "mixed_wf_state_viol_dist_safety",
        "MixedDist",
        mixed_dist_tla,
        toggle_cfg,
        EXIT_INVARIANT,
        &["Invariant ", "is violated.", "x = 1"],
        &["1 branches.", "2 states generated, 2 distinct states found", "The depth of the complete state graph search is 2."],
    );

    // 2. False conjuncts: constant FALSE (`[](WF /\ FALSE)`) and unsatisfied second WF conjunct.
    let false_const_tla = "\
---- MODULE FalseConst ----
EXTENDS Integers
VARIABLE x
Next == x' = 1 - x
Spec == x = 0 /\\ [][Next]_x /\\ WF_x(Next)
Prop == [](WF_x(Next) /\\ FALSE)
====
";
    assert_distrib_case(
        "wf_and_false_const",
        "FalseConst",
        false_const_tla,
        toggle_cfg,
        EXIT_TEMPORAL,
        &["Temporal property Prop was violated."],
        &["1 branches.", "3 states generated, 2 distinct states found", "The depth of the complete state graph search is 2."],
    );

    let unfair_second_tla = "\
---- MODULE UnfairSecond ----
EXTENDS Integers
VARIABLE x
A == x = 0 /\\ x' = 1
B == x = 1 /\\ x' = 0
Next == A \\/ B
Spec == x = 0 /\\ [][Next]_x /\\ WF_x(A)
Prop == [](WF_x(A) /\\ WF_x(B))
====
";
    assert_distrib_case(
        "wf_unfair_second_conjunct",
        "UnfairSecond",
        unfair_second_tla,
        toggle_cfg,
        EXIT_TEMPORAL,
        &["Temporal property Prop was violated.", "x = 1", "Stuttering"],
        &["1 branches.", "3 states generated, 2 distinct states found", "The depth of the complete state graph search is 2."],
    );
}

#[test]
fn distributive_temporal_groups_stuttering_dual_and_antecedent_violations() {
    let toggle_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";

    // 1. Omitted fairness with stuttering counterexample (both Even(Or) and All(And) groups).
    let no_fair_wf_tla = "\
---- MODULE NoFairWf ----
EXTENDS Integers
VARIABLE x
Next == x' = 1 - x
Spec == x = 0 /\\ [][Next]_x
Prop == [](WF_x(Next) /\\ WF_x(Next))
====
";
    assert_distrib_case(
        "omitted_fairness_grouped_wf",
        "NoFairWf",
        no_fair_wf_tla,
        toggle_cfg,
        EXIT_TEMPORAL,
        &["Temporal property Prop was violated.", "Stuttering", "fairness constraint"],
        &["1 branches.", "3 states generated, 2 distinct states found", "The depth of the complete state graph search is 2."],
    );

    let no_fair_antecedent_tla = "\
---- MODULE NoFairAntecedent ----
EXTENDS Integers
VARIABLE x
Next == x < 1 /\\ x' = 1
Spec == x = 0 /\\ [][Next]_x
Prop == [](WF_x(FALSE) /\\ WF_x(FALSE)) => FALSE
====
";
    assert_distrib_case(
        "omitted_fairness_antecedent_all_and_group",
        "NoFairAntecedent",
        no_fair_antecedent_tla,
        toggle_cfg,
        EXIT_TEMPORAL,
        &["Temporal property Prop was violated.", "Stuttering", "fairness constraint"],
        &["1 branches.", "2 states generated, 2 distinct states found", "The depth of the complete state graph search is 2."],
    );

    let dual_viol_tla = "\
---- MODULE DualViol ----
EXTENDS Integers
VARIABLE x
Next == x' = 1 - x
Spec == x = 0 /\\ [][Next]_x /\\ WF_x(Next)
Prop == <>(<>[](x = 99) \\/ <>[][FALSE]_x)
====
";
    assert_distrib_case(
        "dual_group_violated_fair_cycle",
        "DualViol",
        dual_viol_tla,
        toggle_cfg,
        EXIT_TEMPORAL,
        &["Temporal property Prop was violated.", "Back to state"],
        &["1 branches.", "3 states generated, 2 distinct states found", "The depth of the complete state graph search is 2."],
    );

    // 4. Grouped antecedent `[](WF /\ WF) => FALSE` (All(And) negation path) violates with genuine lasso.
    let imp_false_tla = "\
---- MODULE ImpFalse ----
EXTENDS Integers
VARIABLE x
Next == x' = 1 - x
Spec == x = 0 /\\ [][Next]_x /\\ WF_x(Next)
Prop == [](WF_x(Next) /\\ WF_x(Next)) => FALSE
====
";
    assert_distrib_case(
        "grouped_wf_implies_false",
        "ImpFalse",
        imp_false_tla,
        toggle_cfg,
        EXIT_TEMPORAL,
        &["Temporal property Prop was violated.", "Back to state"],
        &["1 branches.", "3 states generated, 2 distinct states found", "The depth of the complete state graph search is 2."],
    );
}

#[test]
fn distributive_temporal_groups_partial_predicates_precedence_and_rejections() {
    // 1. Reachable state-dependent partial predicate inside grouped mixed WF/state reports eval error at x = 1.
    let partial_state_tla = "\
---- MODULE PartialState ----
EXTENDS Integers
VARIABLE x
Next == x' = 1 - x
Spec == x = 0 /\\ [][Next]_x /\\ WF_x(Next)
Prop == [](WF_x(Next) /\\ (IF x = 1 THEN (1 \\div (x - 1) = 0) ELSE TRUE))
====
";
    assert_distrib_case(
        "reachable_partial_state_pred",
        "PartialState",
        partial_state_tla,
        "SPECIFICATION Spec\nPROPERTY Prop\n",
        EXIT_EVAL,
        &["\\div is 0"],
        &["2 branches.", "2 states generated, 2 distinct states found"],
    );

    // 2. Safety precedence + reachable partial WF predicate + disabled WF short-circuiting + operand error order.
    let wf_partial_tla = "\
---- MODULE PartialWf ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
InvFail == x # 0
InvOk == TRUE
Bad == Head(<<>>)
PropCase == [](WF_x(Next) /\\ WF_x(CASE FALSE -> TRUE))
PropDisabled == [](WF_Bad(FALSE) /\\ WF_x(Next))
PropDivFirst == [](WF_x(1 \\div 0 = 0) /\\ WF_x(CASE FALSE -> TRUE))
PropCaseFirst == [](WF_x(CASE FALSE -> TRUE) /\\ WF_x(1 \\div 0 = 0))
====
";
    assert_distrib_case(
        "grouped_wf_safety_precedence",
        "PartialWf",
        wf_partial_tla,
        "INIT Init\nNEXT Next\nINVARIANT InvFail\nPROPERTY PropCase\n",
        EXIT_INVARIANT,
        &["Invariant InvFail is violated"],
        &["1 branches."],
    );
    assert_distrib_case(
        "grouped_wf_partial_case_error",
        "PartialWf",
        wf_partial_tla,
        "INIT Init\nNEXT Next\nINVARIANT InvOk\nPROPERTY PropCase\n",
        EXIT_EVAL,
        &["CASE"],
        &["1 branches."],
    );
    assert_distrib_case(
        "grouped_wf_disabled_short_circuit",
        "PartialWf",
        wf_partial_tla,
        "INIT Init\nNEXT Next\nPROPERTY PropDisabled\n",
        EXIT_OK,
        &["Model checking completed. No error has been found."],
        &["1 branches."],
    );
    assert_distrib_case(
        "grouped_wf_error_order_div_first",
        "PartialWf",
        wf_partial_tla,
        "INIT Init\nNEXT Next\nPROPERTY PropDivFirst\n",
        EXIT_EVAL,
        &["\\div is 0"],
        &["1 branches."],
    );
    assert_distrib_case(
        "grouped_wf_error_order_case_first",
        "PartialWf",
        wf_partial_tla,
        "INIT Init\nNEXT Next\nPROPERTY PropCaseFirst\n",
        EXIT_EVAL,
        &["CASE"],
        &["1 branches."],
    );

    // 3. Invalid non-distributive and unsupported grouped forms stay rejected at startup (exit 75).
    let wrong_action = "Temporal formulas containing actions must be of forms <>[]A or []<>A.";
    for &(tag, prop) in &[
        ("reject_box_or_wf", "[](WF_x(Next) \\/ WF_x(Next))"),
        ("reject_ev_or_wf", "<>(WF_x(Next) \\/ WF_x(Next))"),
        ("reject_ev_and_ea", "<>(<>[](x \\in {0, 1}) /\\ <>[][Next]_x)"),
        ("reject_box_wf_and_sf", "[](WF_x(Next) /\\ SF_x(Next))"),
        ("reject_box_wf_and_box_act", "[](WF_x(Next) /\\ [][Next]_x)"),
    ] {
        let tla = format!(
            "---- MODULE BadGroup ----\n\
             EXTENDS Integers\n\
             VARIABLE x\n\
             Next == x' = 1 - x\n\
             Inv == x # 0\n\
             Spec == x = 0 /\\ [][Next]_x /\\ WF_x(Next)\n\
             Prop == {prop}\n\
             ====\n"
        );
        assert_distrib_case(tag, "BadGroup", &tla, "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n", 75, &[wrong_action], &[]);
    }
}

#[test]
fn distributive_temporal_groups_view_symmetry_and_simulate() {
    // VIEW, SYMMETRY, and -simulate (`ConcreteChecker` and `check_trace` paths).
    let view_tla = "\
---- MODULE ViewGroup ----
EXTENDS Integers
VARIABLES x, y
Next == x' = 1 - x /\\ y' = y
View == x
Spec == x = 0 /\\ y = 0 /\\ [][Next]_<<x, y>> /\\ WF_<<x, y>>(Next)
Prop == [](WF_<<x, y>>(Next) /\\ WF_<<x, y>>(Next))
PropDual == <>(<>[](x \\in {0, 1}) \\/ <>[][Next]_<<x, y>>)
====
";
    assert_distrib_case(
        "view_grouped_wf_and_dual",
        "ViewGroup",
        view_tla,
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Prop\nPROPERTY PropDual\n",
        EXIT_OK,
        &["Model checking completed. No error has been found."],
        &["1 branches."],
    );

    let sym_tla = "\
---- MODULE SymGroup ----
EXTENDS Integers, TLC
CONSTANTS a, b
VARIABLES p, x
Sym == Permutations({a, b})
Next == (p = a /\\ p' = b /\\ x' = 1) \\/ (p = b /\\ p' = a /\\ x' = 0)
Spec == p = a /\\ x = 0 /\\ [][Next]_<<p, x>> /\\ WF_<<p, x>>(Next)
Prop == [](WF_<<p, x>>(Next) /\\ WF_<<p, x>>(Next))
====
";
    assert_distrib_case(
        "sym_grouped_wf",
        "SymGroup",
        sym_tla,
        "CONSTANTS a = a b = b\nSPECIFICATION Spec\nSYMMETRY Sym\nPROPERTY Prop\n",
        EXIT_OK,
        &["Model checking completed. No error has been found."],
        &["1 branches."],
    );

    let sim_dir = write_spec(
        "dist-sim",
        "SimGroup",
        "---- MODULE SimGroup ----\nEXTENDS Integers\nVARIABLE x\nNext == x' = 1 - x\nSpec == x = 0 /\\ [][Next]_x /\\ WF_x(Next)\nProp == [](WF_x(Next) /\\ WF_x(Next))\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\n",
    );
    for &(mode, args, env) in &[
        ("sim -interp", &["-interp", "-simulate", "num=3", "-depth", "5", "-seed", "1", "-deadlock"][..], &[][..]),
        ("sim -compile", &["-compile", "-simulate", "num=3", "-depth", "5", "-seed", "1", "-deadlock"], &[]),
        ("sim -compile paranoid", &["-compile", "-simulate", "num=3", "-depth", "5", "-seed", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
    ] {
        let (code, text) = run(sim_dir.path(), "SimGroup", args, env);
        assert_eq!(code, EXIT_OK, "sim_group [{mode}]:\n{text}");
    }
}

#[test]
fn distributive_temporal_groups_bounded_dual_and_compact_wf_product() {
    // 1. Recorded-graph dual `<>(\E i \in 1..7 : [][x' = i + 1]_x)` must stay 1-state tableau
    //    (matching distributed `\E i \in 1..7 : <>[][x' = i + 1]_x`), never building 2^7 states.
    let dual_tla = "\
---- MODULE DualScale ----
EXTENDS Integers
VARIABLE x
Next == x' = 1 - x
Spec == x = 0 /\\ [][Next]_x
PropGrouped == <>(\\E i \\in 1..7 : [][x' = i + 1]_x)
PropDist == \\E i \\in 1..7 : <>[][x' = i + 1]_x
====
";
    for (tag, prop) in [("grouped_dual_7", "PropGrouped"), ("dist_dual_7", "PropDist")] {
        let dir = write_spec(tag, "DualScale", dual_tla, &format!("SPECIFICATION Spec\nPROPERTY {prop}\n"));
        let (code, text) = run(dir.path(), "DualScale", &["-interp", "-deadlock", "-stats"], &[]);
        assert_eq!(code, 13, "{tag}:\n{text}");
        assert!(text.contains(&format!("Temporal property {prop} was violated.")), "{tag}:\n{text}");
        let has_stat = |label: &str, val: &str| {
            text.lines().any(|line| line.trim_start().starts_with(label) && line.split_whitespace().last() == Some(val))
        };
        assert!(has_stat("liveness: tableau states (largest)", "1"), "{tag} must use 1-state recurrence tableau (not 2^7):\n{text}");
        assert!(has_stat("liveness: product edges (largest)", "4"), "{tag} must use 4 product edges (not 33,024):\n{text}");
    }

    // 2. Below-overflow 24-group WF product `\E i \in 1..24 : [](WF_x(A(i)) /\ WF_x(B(i)))`:
    //    ordinary recorded checking (preserving separate WF(Next)), VIEW, SYMMETRY, and -simulate
    //    must stay compact (1-state tableau / 1 slot, zero 2^24 DNF or 4^24 GPVW expansion) on
    //    both holding and violating specs, while k = 32 preserves TLC's DNF overflow diagnostic.
    let wf24_tla = "\
---- MODULE Wf24 ----
EXTENDS Integers, TLC
CONSTANTS a, b
VARIABLES p, x
Sym == Permutations({a, b})
View == <<p, x>>
Next == (p = a /\\ p' = b /\\ x' = 1) \\/ (p = b /\\ p' = a /\\ x' = 0)
A(i) == p = a /\\ p' = b /\\ x = 0 /\\ x' = 1 /\\ i = i
B(i) == p = b /\\ p' = a /\\ x = 1 /\\ x' = 0 /\\ i = i
SpecHold == p = a /\\ x = 0 /\\ [][Next]_<<p, x>> /\\ WF_<<p, x>>(Next)
SpecViol == p = a /\\ x = 0 /\\ [][Next]_<<p, x>>
Prop24 == \\E i \\in 1..24 : [](WF_<<p, x>>(A(i)) /\\ WF_<<p, x>>(B(i)))
Prop32 == \\E i \\in 1..32 : [](WF_<<p, x>>(A(i)) /\\ WF_<<p, x>>(B(i)))
====
";
    let has_stat = |text: &str, label: &str, val: &str| {
        text.lines().any(|line| line.trim_start().starts_with(label) && line.split_whitespace().last() == Some(val))
    };
    let dir_rec_hold = write_spec("wf24-rec-hold", "Wf24", wf24_tla, "CONSTANTS a = a b = b\nSPECIFICATION SpecHold\nPROPERTY Prop24\n");
    let (code, text) = run(dir_rec_hold.path(), "Wf24", &["-interp", "-deadlock", "-stats"], &[]);
    assert_eq!(code, EXIT_OK, "wf24 recorded hold:\n{text}");
    assert!(has_stat(&text, "liveness: tableau states (largest)", "1"), "wf24 recorded hold must use 1-state tableau:\n{text}");
    assert!(has_stat(&text, "liveness: product edges (largest)", "4"), "wf24 recorded hold must use 4 product edges:\n{text}");

    let dir_rec_viol = write_spec("wf24-rec-viol", "Wf24", wf24_tla, "CONSTANTS a = a b = b\nSPECIFICATION SpecViol\nPROPERTY Prop24\n");
    let (code, text) = run(dir_rec_viol.path(), "Wf24", &["-interp", "-deadlock", "-stats"], &[]);
    assert_eq!(code, 13, "wf24 recorded viol:\n{text}");
    assert!(text.contains("Temporal property Prop24 was violated."), "wf24 recorded viol:\n{text}");
    assert!(has_stat(&text, "liveness: tableau states (largest)", "1"), "wf24 recorded viol must use 1-state tableau:\n{text}");
    assert!(has_stat(&text, "liveness: product edges (largest)", "4"), "wf24 recorded viol must use 4 product edges:\n{text}");

    let dir_view_hold =
        write_spec("wf24-view-hold", "Wf24", wf24_tla, "CONSTANTS a = a b = b\nSPECIFICATION SpecHold\nVIEW View\nPROPERTY Prop24\n");
    let (code, text) = run(dir_view_hold.path(), "Wf24", &["-interp", "-deadlock"], &[]);
    assert_eq!(code, EXIT_OK, "wf24 view hold:\n{text}");

    let dir_view_viol =
        write_spec("wf24-view-viol", "Wf24", wf24_tla, "CONSTANTS a = a b = b\nSPECIFICATION SpecViol\nVIEW View\nPROPERTY Prop24\n");
    let (code, text) = run(dir_view_viol.path(), "Wf24", &["-interp", "-deadlock"], &[]);
    assert_eq!(code, 13, "wf24 view viol:\n{text}");
    assert!(text.contains("Temporal property Prop24 was violated."), "wf24 view viol:\n{text}");

    let dir_sym_hold =
        write_spec("wf24-sym-hold", "Wf24", wf24_tla, "CONSTANTS a = a b = b\nSPECIFICATION SpecHold\nSYMMETRY Sym\nPROPERTY Prop24\n");
    let (code, text) = run(dir_sym_hold.path(), "Wf24", &["-interp", "-deadlock"], &[]);
    assert_eq!(code, EXIT_OK, "wf24 sym hold:\n{text}");

    let (code, text) = run(dir_view_hold.path(), "Wf24", &["-interp", "-simulate", "num=2", "-depth", "4", "-seed", "1", "-deadlock"], &[]);
    assert_eq!(code, EXIT_OK, "wf24 sim hold:\n{text}");

    let dir_ovf = write_spec("wf32-ovf", "Wf24", wf24_tla, "CONSTANTS a = a b = b\nSPECIFICATION SpecHold\nVIEW View\nPROPERTY Prop32\n");
    let (code, text) = run(dir_ovf.path(), "Wf24", &["-interp", "-deadlock"], &[]);
    assert_eq!(code, 75, "wf32 overflow:\n{text}");
    assert!(
        text.contains("exceeds the maximum supported size in disjunctive normal form"),
        "wf32 overflow must preserve DNF diagnostic:\n{text}"
    );
}
