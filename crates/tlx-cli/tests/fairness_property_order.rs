//! Regression tests for `WF_v(A)` translation as `[]<>(~ENABLED <<A>>_v \/ <<A>>_v)`.
//!
//! Translating `WF_v(A)` as `[]<>(~ENABLED <<A>>_v \/ <<A>>_v)` (matching TLC's
//! `Liveness.astToLiveAppl`) lets `<><>X -> <>X` idempotence collapse negated
//! `[](WF_v(A))` into a tableau-free `<>[]` PEM cycle check so safety invariants
//! fail before liveness atoms are evaluated, while preserving liveness violation
//! detection, error reporting when invariants hold, and `SF_v` tableau behavior.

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

    // `[](SF_x(CASE FALSE -> TRUE))` still builds a tableau and exits 255 under `-tlc`.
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
        if !mode_args.contains(&"-tlc") {
            continue;
        }
        let (code, out) = run(&dir, "BoxSfErr", mode_args, env);
        assert_eq!(code, EXIT_EVAL, "BoxSfErr [{mode_name}]:\n{out}");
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
