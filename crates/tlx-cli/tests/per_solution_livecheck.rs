//! Per-`OrderOfSolution` `LiveCheck.addInitState` / `addNextState` evaluation
//! order and early accepting-sink termination in `LiveErrors` across `-interp`,
//! `-compile`, `-workers 1`, `-workers 2`, `-continue`, and `TLX_PARANOID=1`.

use std::time::Duration;

const MATRIX: &[(&str, bool, &[&str], &[(&str, &str)])] = &[
    ("tlc-interp-1w", false, &["-interp", "-workers", "1"], &[]),
    ("tlc-interp-2w", false, &["-interp", "-workers", "2"], &[]),
    ("tlc-compile-1w", false, &["-compile", "-workers", "1"], &[]),
    ("tlc-compile-2w", false, &["-compile", "-workers", "2"], &[]),
    ("tlc-compile-1w-paranoid", false, &["-compile", "-workers", "1"], &[("TLX_PARANOID", "1")]),
    ("tlc-compile-2w-paranoid", false, &["-compile", "-workers", "2"], &[("TLX_PARANOID", "1")]),
    ("default-compile-2w-paranoid", true, &["-compile", "-workers", "2"], &[("TLX_PARANOID", "1")]),
];

fn run_matrix(tag: &str, module: &str, tla: &str, cfg: &str, extra_args: &[&str], check: impl Fn(&str, bool, i32, &str)) {
    let dir = tlx_testkit::TempDir::with_spec(tag, tla, cfg);
    for &(label, use_default, mode_args, envs) in MATRIX {
        let mut cmd = if use_default { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
        let out = cmd
            .dir(&dir)
            .args(["check", &format!("{module}.tla")])
            .args(extra_args)
            .args(mode_args)
            .envs(envs.iter().copied())
            .timeout(Duration::from_secs(60))
            .run();
        check(label, use_default, out.code, &out.text());
    }
}

fn counter_spec(module: &str, extra_defs: &str) -> String {
    format!(
        "---- MODULE {module} ----\n\
         EXTENDS Integers, Sequences\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x < 3 /\\ x' = x + 1\n\
         Spec == Init /\\ [][Next]_x\n\
         {extra_defs}\n\
         ====\n"
    )
}

#[test]
fn manyan_030_v3_and_variants_match_tlc_per_solution_termination() {
    // 1. Canonical `manyan-030-v3`: slot 0 (`x # 1`) reaches its accepting sink
    //    on `s0 -> s0` during `addNextState(s0)` and terminates immediately with
    //    exit 12 (1-state trace `x = 0`, 2 generated / 2 distinct / 1 left / depth 2)
    //    before slot 1 (`[]~(x > 0 /\ <<>>[x] = 1)`) evaluates `<<>>[1]`.
    let v3_tla = counter_spec("Manyan030V3", "Prop == IF x = 1 THEN <>(x > 0 /\\ <<>>[x] = 1) ELSE FALSE");
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    run_matrix("manyan-030-v3", "Manyan030V3", &v3_tla, cfg, &[], |label, use_default, code, text| {
        assert_eq!(code, 12, "{label}:\n{text}");
        assert!(text.contains("Temporal property Prop was violated."), "{label}:\n{text}");
        assert!(text.contains("State 1: <Initial predicate>\nx = 0"), "{label}:\n{text}");
        assert!(text.contains("State 2: Stuttering"), "{label}:\n{text}");
        assert!(!text.contains("Attempted to access index"), "{label} leaked slot 1 error:\n{text}");
        if !use_default {
            assert!(
                text.contains("2 states generated, 2 distinct states found, 1 states left on queue."),
                "{label} wrong TLC counts:\n{text}"
            );
            assert!(text.contains("The depth of the complete state graph search is 2."), "{label} wrong depth:\n{text}");
        }
    });

    // `-continue` with `manyan-030-v3` also terminates with exit 12 and no slot-1 error.
    let dir_cont = tlx_testkit::TempDir::with_spec("manyan-030-v3-cont", &v3_tla, cfg);
    for tier in ["-interp", "-compile"] {
        let out = tlx_testkit::tlx!()
            .dir(&dir_cont)
            .args(["check", "Manyan030V3.tla", "-continue", tier, "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .timeout(Duration::from_secs(60))
            .run();
        let text = out.text();
        assert_eq!(out.code, 12, "continue {tier}:\n{text}");
        assert!(text.contains("Temporal property Prop was violated."), "continue {tier}:\n{text}");
        assert!(!text.contains("Attempted to access index"), "continue {tier}:\n{text}");
    }

    // 2. Remaining `manyan-030` variant matrix covering early-sink violations (12),
    //    post-search liveness violations (13), and runtime atom errors (255).
    let variants: &[(&str, &str, &str, i32, &str)] = &[
        ("v1_early_plain", "IF x = 1 THEN <>(x = 9) ELSE FALSE", "", 12, "Temporal property Prop was violated."),
        ("v2_early_div", "IF x = 1 THEN <>(x > 0 /\\ (1 \\div (x - 1) = 0)) ELSE FALSE", "", 12, "Temporal property Prop was violated."),
        ("v4_post_search", "IF x = 0 THEN <>(x = 9) ELSE FALSE", "CHECK_DEADLOCK FALSE\n", 13, "Temporal property Prop was violated."),
        ("v5_post_stutter", "IF x = 0 THEN <>(x = 2) ELSE FALSE", "CHECK_DEADLOCK FALSE\n", 13, "Temporal property Prop was violated."),
        ("v6_box_oob_err", "IF x = 0 THEN [](x < 2 \\/ <<1>>[x] = 1) ELSE FALSE", "", 255, "Attempted to access index 2 of tuple"),
        ("v7_early_before_box_err", "IF x = 1 THEN [](x < 2 \\/ <<1>>[x] = 1) ELSE FALSE", "", 12, "Temporal property Prop was violated."),
        (
            "v8_early_conj_err",
            "IF x = 1 THEN <>(x = 9) /\\ [](x < 2 \\/ <<1>>[x] = 1) ELSE FALSE",
            "",
            12,
            "Temporal property Prop was violated.",
        ),
        (
            "v9_neg_control_err",
            "IF x = 0 THEN <>(x = 9) /\\ [](x < 2 \\/ <<1>>[x] = 1) ELSE FALSE",
            "",
            255,
            "Attempted to access index 2 of tuple",
        ),
    ];
    for &(name, prop, cfg_extra, want_code, want_msg) in variants {
        let tla = counter_spec("Manyan030Var", &format!("Prop == {prop}"));
        let var_cfg = format!("{cfg}{cfg_extra}");
        run_matrix(&format!("manyan-030-{name}"), "Manyan030Var", &tla, &var_cfg, &[], |label, _, code, text| {
            assert_eq!(code, want_code, "{name} ({label}):\n{text}");
            assert!(text.contains(want_msg), "{name} ({label}): missing {want_msg:?}\n{text}");
        });
    }
}

#[test]
fn syntactic_perturbations_and_multi_property_ordering_match_tlc() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";

    // Positive syntactic perturbations: slot 0 is the accepting-sink disjunct -> exit 12.
    let positive_cases: &[(&str, &str)] = &[
        ("if_flipped", "IF x # 1 THEN FALSE ELSE <>(x > 0 /\\ <<>>[x] = 1)"),
        ("or_false_right", "(x = 1 /\\ <>(x > 0 /\\ <<>>[x] = 1)) \\/ FALSE"),
        ("or_false_left", "FALSE \\/ (x = 1 /\\ <>(x > 0 /\\ <<>>[x] = 1))"),
    ];
    for &(name, prop) in positive_cases {
        let tla = counter_spec("PertPos", &format!("Prop == {prop}"));
        run_matrix(&format!("pert-{name}"), "PertPos", &tla, cfg, &[], |label, _, code, text| {
            assert_eq!(code, 12, "{name} ({label}):\n{text}");
            assert!(text.contains("Temporal property Prop was violated."), "{name} ({label}):\n{text}");
            assert!(!text.contains("Attempted to access index"), "{name} ({label}):\n{text}");
        });
    }

    // Reversed single-property disjunct order & `ELSE TRUE` negative control -> exit 255.
    let negative_cases: &[(&str, &str)] = &[
        ("reversed_conj", "(<>(x > 0 /\\ <<>>[x] = 1) /\\ x = 1) \\/ FALSE"),
        ("else_true", "IF x = 1 THEN <>(x > 0 /\\ <<>>[x] = 1) ELSE TRUE"),
    ];
    for &(name, prop) in negative_cases {
        let tla = counter_spec("PertNeg", &format!("Prop == {prop}"));
        run_matrix(&format!("pert-{name}"), "PertNeg", &tla, cfg, &[], |label, _, code, text| {
            assert_eq!(code, 255, "{name} ({label}):\n{text}");
            assert!(text.contains("Attempted to access index 1 of tuple"), "{name} ({label}):\n{text}");
        });
    }

    // Two `.cfg` properties: `PropViol` before `PropErr` -> exit 12; reversed -> exit 255.
    let multi_tla = counter_spec(
        "MultiOrder",
        "PropViol == IF x = 1 THEN <>(x = 9) ELSE FALSE\n\
         PropErr == IF x = 1 THEN <>(x > 0 /\\ <<>>[x] = 1) ELSE TRUE\n\
         PropErrPem == []<>(<<>>[x + 1] = 1)",
    );
    let viol_first_cfg = "SPECIFICATION Spec\nPROPERTY PropViol\nPROPERTY PropErr\n";
    run_matrix("multi-viol-first", "MultiOrder", &multi_tla, viol_first_cfg, &[], |label, _, code, text| {
        assert_eq!(code, 12, "viol-first ({label}):\n{text}");
        assert!(text.contains("Temporal property PropViol was violated."), "viol-first ({label}):\n{text}");
        assert!(!text.contains("Attempted to access index"), "viol-first ({label}):\n{text}");
    });

    let viol_before_pem_cfg = "SPECIFICATION Spec\nPROPERTY PropViol\nPROPERTY PropErrPem\n";
    run_matrix("multi-viol-before-pem", "MultiOrder", &multi_tla, viol_before_pem_cfg, &[], |label, _, code, text| {
        assert_eq!(code, 12, "viol-before-pem ({label}):\n{text}");
        assert!(text.contains("Temporal property PropViol was violated."), "viol-before-pem ({label}):\n{text}");
        assert!(!text.contains("Attempted to access index"), "viol-before-pem ({label}):\n{text}");
    });

    let err_first_cfg = "SPECIFICATION Spec\nPROPERTY PropErr\nPROPERTY PropViol\n";
    run_matrix("multi-err-first", "MultiOrder", &multi_tla, err_first_cfg, &[], |label, _, code, text| {
        assert_eq!(code, 255, "err-first ({label}):\n{text}");
        assert!(text.contains("Attempted to access index 1 of tuple"), "err-first ({label}):\n{text}");
    });
}

#[test]
fn single_solution_check_action_then_check_state_then_tableau_stutter_last() {
    // Within a single `OrderOfSolution`:
    // 1. `check_action` runs first across `[admitted..., stutter]` (stuttering LAST).
    // 2. `check_state` runs second on `s`.
    // 3. `tableau` runs third across `[admitted..., stutter]` (stuttering LAST).
    let tla = counter_spec(
        "SingleSlotOrder",
        "PropActAdmittedFirst == ~((x = 1 => (<<>>[x] = 1)) /\\ []<>(<<1>>[x + 2] = 1) /\\ <>[][(x' = 1 /\\ (1 \\div (x' - 1) = 0)) \\/ (x' = 0 /\\ Head(SubSeq(<<>>, 1, x')) = 0)]_x)\n\
         PropActStutterBeforeState == ~((x = 1 => (<<>>[x] = 1)) /\\ []<>(<<1>>[x + 2] = 1) /\\ <>[][x' = 0 /\\ Head(SubSeq(<<>>, 1, x')) = 0]_x)\n\
         PropStateBeforeTableau == ~((x = 1 => (<<>>[x] = 1)) /\\ []<>(<<1>>[x + 2] = 1) /\\ []<><<x' # x>>_x)\n\
         PropTableauAdmitted == ~((x = 1 => (<<>>[x] = 1)) /\\ []<>(x = 0) /\\ []<><<x' # x>>_x)",
    );
    let cases: &[(&str, &str, &str)] = &[
        ("act_admitted_before_stutter", "PropActAdmittedFirst", "The second argument of \\div is 0."),
        ("act_stutter_before_state", "PropActStutterBeforeState", "Attempted to apply Head to the empty sequence"),
        ("state_before_tableau", "PropStateBeforeTableau", "Attempted to access index 2 of tuple"),
        ("tableau_admitted_last", "PropTableauAdmitted", "Attempted to access index 1 of tuple"),
    ];
    for &(name, prop, want_err) in cases {
        let cfg = format!("SPECIFICATION Spec\nPROPERTY {prop}\n");
        run_matrix(&format!("single-order-{name}"), "SingleSlotOrder", &tla, &cfg, &[], |label, _, code, text| {
            assert_eq!(code, 255, "{name} ({label}):\n{text}");
            assert!(text.contains(want_err), "{name} ({label}): expected {want_err:?}\n{text}");
        });
    }
}

#[test]
fn pruned_state_and_action_atoms_do_not_panic_in_early_reporting_or_paranoid_witness() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";

    // Pruned state atom (`x = 9`) and pruned action atom (`<<Next>>_x`) remain
    // as tail indices in `LiveSpec::{alone, props}`; both early-fired naming
    // (`violation_with_atoms`) and `TLX_PARANOID=1` witness verification must
    // read pruned tail indices as `false` instead of indexing out of bounds.
    let early_cases: &[(&str, &str)] = &[
        ("pruned_state_early", "(<>(x = 9) /\\ FALSE) \\/ (IF x = 1 THEN <>(x = 8) ELSE FALSE)"),
        ("pruned_action_early", "([]<><<Next>>_x /\\ FALSE) \\/ (IF x = 1 THEN <>(x = 8) ELSE FALSE)"),
    ];
    for &(name, prop) in early_cases {
        let tla = counter_spec("PrunedEarly", &format!("Prop == {prop}"));
        run_matrix(name, "PrunedEarly", &tla, cfg, &[], |label, _, code, text| {
            assert_eq!(code, 12, "{name} ({label}):\n{text}");
            assert!(text.contains("Temporal property Prop was violated."), "{name} ({label}):\n{text}");
        });
    }

    // Post-search liveness violation with pruned state/action atoms under `TLX_PARANOID=1`.
    let post_cases: &[(&str, &str)] =
        &[("pruned_state_post", "(<>(x = 9) /\\ FALSE) \\/ <>(x = 8)"), ("pruned_action_post", "([]<><<Next>>_x /\\ FALSE) \\/ <>(x = 8)")];
    let post_cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
    for &(name, prop) in post_cases {
        let tla = counter_spec("PrunedPost", &format!("Prop == {prop}"));
        run_matrix(name, "PrunedPost", &tla, post_cfg, &[], |label, _, code, text| {
            assert_eq!(code, 13, "{name} ({label}):\n{text}");
            assert!(text.contains("Temporal property Prop was violated."), "{name} ({label}):\n{text}");
        });
    }
}

#[test]
fn many_slots_with_many_fairness_constraints_share_fairness_prefix_within_budget() {
    let tla = "\
---- MODULE ManySlotsFair ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' \\in 1..500
Spec == Init /\\ [][Next]_x /\\ (\\A i \\in 1..500 : WF_x(x' = i))
Prop == \\A i \\in 1..500 : <>(<<>>[x + 1] = i)
====
";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir = tlx_testkit::TempDir::with_spec("many-slots-fair", tla, cfg);
    for tier in ["-interp", "-compile"] {
        let out = tlx_testkit::tlx!()
            .dir(&dir)
            .args(["check", "ManySlotsFair.tla", tier, "-workers", "1", "-maxmem", "64M"])
            .timeout(Duration::from_secs(60))
            .run();
        let text = out.text();
        assert_eq!(out.code, 255, "many-slots-fair ({tier}):\n{text}");
        assert!(text.contains("Attempted to access index 1 of tuple"), "many-slots-fair ({tier}):\n{text}");
    }
}
