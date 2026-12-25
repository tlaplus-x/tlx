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
