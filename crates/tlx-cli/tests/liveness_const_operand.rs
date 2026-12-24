//! Constant subformula evaluation during liveness translation and startup
//! evaluation error exit codes across compatibility (`-tlc`), default,
//! interpreter, compiled, and `TLX_PARANOID=1` modes.

use std::path::Path;
use std::time::Duration;

use tlx_testkit::cli::Run;

const MODES: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("tlc-interp", &["-tlc", "-interp"], &[]),
    ("tlc-compile", &["-tlc", "-compile"], &[]),
    ("default-interp", &["-interp"], &[]),
    ("default-compile", &["-compile"], &[]),
    ("paranoid-compile", &["-compile"], &[("TLX_PARANOID", "1")]),
];

fn check(dir: &Path, args: &[&str], envs: &[(&str, &str)]) -> Run {
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.check("M.tla").args(args).envs(envs.iter().copied()).dir(dir).timeout(Duration::from_secs(60));
    cmd.run()
}

fn assert_modes(label: &str, dir: &Path, expected_code: i32, expected_text: &str) {
    for &(mode, args, envs) in MODES {
        let out = check(dir, args, envs);
        assert_eq!(out.code, expected_code, "{label} ({mode}): unexpected exit code\n{}", out.text());
        assert!(out.text().contains(expected_text), "{label} ({mode}): missing {expected_text:?}\n{}", out.text());
    }
}

fn spec(extra: &str, init: &str, prop: &str) -> (String, &'static str) {
    let tla = format!(
        "---- MODULE M ----\nEXTENDS Sequences, Integers\nVARIABLE x\nInit == {init}\nNext == UNCHANGED x\n{extra}\nProp == {prop}\n====\n"
    );
    (tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n")
}

#[test]
fn non_temporal_equiv_skips_startup_const_eval_on_empty_init() {
    let cases: &[(&str, &str, &str)] = &[
        ("equiv_leadsto", "", "((CASE FALSE -> FALSE) <=> (x = 0)) ~> FALSE"),
        ("equiv_eventually", "", "<>((CASE FALSE -> FALSE) <=> (x = 0))"),
        // SANY forbids `<>` directly on an unsubscripted action; wrapping the
        // action-level `<=>` in a `LET` reaches `Builder::formula`'s `B::Equiv`
        // arm directly, while `<<...>>_x` exercises subscripted action `<=>`.
        ("equiv_action_let", "", "[]<>(LET d == 0 IN ((CASE FALSE -> FALSE) <=> (x' = x)))"),
        ("equiv_action_angle", "", "[]<><< (CASE FALSE -> FALSE) <=> (x' = x) >>_x"),
        ("equiv_nested_and", "", "(((CASE FALSE -> FALSE) /\\ (x = 0)) <=> (x = 0)) ~> FALSE"),
        ("equiv_under_if", "", "(IF x = 0 THEN ((CASE FALSE -> FALSE) <=> (x = 0)) ELSE TRUE) ~> FALSE"),
    ];
    for &(label, extra, prop) in cases {
        let (tla, cfg) = spec(extra, r"x \in {}", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-{label}"), &tla, cfg);
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }
}

#[test]
fn startup_const_eval_errors_in_liveness_exit_75() {
    let cases: &[(&str, &str, &str)] = &[
        ("const_leadsto", "(CASE FALSE -> FALSE) ~> (x = 0)", "CASE"),
        ("const_implies", "((CASE FALSE -> FALSE) => (x = 0)) ~> FALSE", "CASE"),
        ("const_and", "((CASE FALSE -> FALSE) /\\ (x = 0)) ~> FALSE", "CASE"),
        ("const_or", "((CASE FALSE -> FALSE) \\/ (x = 0)) ~> FALSE", "CASE"),
        ("const_not_and", "(~(CASE FALSE -> FALSE) /\\ (x = 0)) ~> FALSE", "CASE"),
        ("const_ev_box_head", "<>[](Head(<<>>) = 1)", "Head"),
        // Entire `<=>` is constant (`level == 0`): TLC still evaluates it at startup.
        ("const_all_equiv", "<>((CASE FALSE -> FALSE) <=> TRUE)", "CASE"),
        // Constant quantifier domain in a temporal formula fails at startup.
        ("const_quant_domain", r"\A i \in Head(<<>>) : <>(x = i)", "Head"),
    ];
    for &(label, prop, expected_err) in cases {
        let (tla, cfg) = spec("", r"x \in {}", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-{label}"), &tla, cfg);
        assert_modes(label, &dir, 75, expected_err);
    }

    // Startup evaluation error in a SPECIFICATION temporal assumption also exits 75.
    let tla = "---- MODULE M ----\n\
        EXTENDS Sequences, Integers\n\
        VARIABLE x\n\
        Init == x \\in {}\n\
        Next == UNCHANGED x\n\
        Spec == Init /\\ [][Next]_x /\\ (\\A i \\in Head(<<>>) : WF_x(Next))\n\
        Prop == <>(x = 0)\n\
        ====\n";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir = tlx_testkit::TempDir::with_spec("lco-spec-assumption-err", tla, cfg);
    assert_modes("spec_assumption_err", &dir, 75, "Head");

    // Specific ErrorKind (DivisionByZero) preserves its TLC message code under `-tool`.
    let (tla, cfg) = spec("", r"x \in {}", r"(1 \div 0 = 0) ~> (x = 0)");
    let dir = tlx_testkit::TempDir::with_spec("lco-div0-tool", &tla, cfg);
    let out = check(&dir, &["-tlc", "-interp", "-tool"], &[]);
    assert_eq!(out.code, 75, "div0_tool: unexpected exit code\n{}", out.text());
    assert!(out.text().contains("@!@!@STARTMSG 2179:1 @!@!@"), "div0_tool: missing TLC_MODULE_DIVISION_BY_ZERO code\n{}", out.text());
}

#[test]
fn nonempty_init_evaluates_equiv_and_preserves_setup_and_config_exit_codes() {
    // State-level `<=>` on a reachable state must evaluate and report the error.
    let (tla, cfg) = spec("", "x = 0", "<>((CASE FALSE -> FALSE) <=> (x = 0))");
    let dir = tlx_testkit::TempDir::with_spec("lco-nonempty-state", &tla, cfg);
    for &(mode, args, envs) in MODES {
        let out = check(&dir, args, envs);
        assert_ne!(out.code, 0, "nonempty_state ({mode}): must not silently pass\n{}", out.text());
        assert!(out.text().contains("CASE"), "nonempty_state ({mode}): missing CASE error\n{}", out.text());
    }

    // Action-level `<=>` on a reachable step must evaluate and report the error.
    let (tla, cfg) = spec("", "x = 0", "[]<>(LET d == 0 IN ((CASE FALSE -> FALSE) <=> (x' = x)))");
    let dir = tlx_testkit::TempDir::with_spec("lco-nonempty-action", &tla, cfg);
    for &(mode, args, envs) in MODES {
        let out = check(&dir, args, envs);
        assert_ne!(out.code, 0, "nonempty_action ({mode}): must not silently pass\n{}", out.text());
        assert!(out.text().contains("CASE"), "nonempty_action ({mode}): missing CASE error\n{}", out.text());
    }

    // Config and setup errors must retain their existing exit statuses (151, 150, 77).
    let (tla, _) = spec("", "x = 0", "<>(x = 0)");
    let dir_undef = tlx_testkit::TempDir::with_spec("lco-undef-prop", &tla, "INIT Init\nNEXT Next\nPROPERTY NonExistent\n");
    assert_modes("undef_prop", &dir_undef, 151, "NonExistent");

    let (tla, cfg) = spec("", "x = 0", "FALSE");
    let dir_false = tlx_testkit::TempDir::with_spec("lco-prop-false", &tla, cfg);
    assert_modes("prop_false", &dir_false, 151, "Error: The property of Prop is equal to FALSE");

    let (tla, cfg) = spec("", "x = 0", r"\A i \in {} : <>(x = i)");
    let dir_taut = tlx_testkit::TempDir::with_spec("lco-tautology", &tla, cfg);
    assert_modes("tautology", &dir_taut, 77, "tautology");

    let tla_no_next = "---- MODULE M ----\nVARIABLE x\nSpec == x = 0\n====\n";
    let dir_setup = tlx_testkit::TempDir::with_spec("lco-setup-err", tla_no_next, "SPECIFICATION Spec\n");
    assert_modes("setup_err", &dir_setup, 150, "Cannot find the next-state relation");
}

#[test]
fn syntactic_perturbations_preserve_equiv_deferral_and_temporal_equiv() {
    let pass_cases: &[(&str, &str, &str)] = &[
        ("reversed_state", "", "((x = 0) <=> (CASE FALSE -> FALSE)) ~> FALSE"),
        ("reversed_action", "", "[]<>(LET d == 0 IN ((x' = x) <=> (CASE FALSE -> FALSE)))"),
        ("op_wrapped", "Eqv(a, b) == (a <=> b)", "Eqv(Head(<<>>) = 1, x = 0) ~> FALSE"),
        ("let_inner_eq", "", "(LET bad == 1 \\div 0 IN ((bad = 0) <=> (x = 0))) ~> FALSE"),
        ("let_outer_eq", "", "LET bad == 1 \\div 0 IN (((bad = 0) <=> (x = 0)) ~> FALSE)"),
        ("let_inner_bool", "", "(LET bad == (1 \\div 0 = 0) IN (bad <=> (x = 0))) ~> FALSE"),
        ("let_outer_bool", "", "LET bad == (1 \\div 0 = 0) IN ((bad <=> (x = 0)) ~> FALSE)"),
    ];
    for &(label, extra, prop) in pass_cases {
        let (tla, cfg) = spec(extra, r"x \in {}", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-pert-{label}"), &tla, cfg);
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }

    // Contrast: replacing `<=>` with `/\` under the same boolean `LET` evaluates
    // `bad` at startup and exits 75.
    let (tla, cfg) = spec("", r"x \in {}", "(LET bad == (1 \\div 0 = 0) IN (bad /\\ (x = 0))) ~> FALSE");
    let dir = tlx_testkit::TempDir::with_spec("lco-pert-let-and", &tla, cfg);
    assert_modes("let_and_control", &dir, 75, "\\div");

    // Temporal `<=>` continues to work in default mode (both holding and violated).
    let (tla, cfg) = spec("", "x = 0", "(<>(x = 0)) <=> (<>(x = 0))");
    let dir = tlx_testkit::TempDir::with_spec("lco-temporal-equiv-ok", &tla, cfg);
    for &(mode, args, envs) in &MODES[2..] {
        let out = check(&dir, args, envs);
        assert_eq!(out.code, 0, "temporal_equiv_ok ({mode}): unexpected exit code\n{}", out.text());
    }

    let (tla, cfg) = spec("", "x = 0", "(<>(x = 0)) <=> (<>(x = 1))");
    let dir = tlx_testkit::TempDir::with_spec("lco-temporal-equiv-fail", &tla, cfg);
    for &(mode, args, envs) in &MODES[2..] {
        let out = check(&dir, args, envs);
        assert_eq!(out.code, 13, "temporal_equiv_fail ({mode}): unexpected exit code\n{}", out.text());
    }
}

#[test]
fn empty_quant_const_if_and_let_fold_in_liveness_across_modes() {
    let pass_cases: &[(&str, &str, &str)] = &[
        // Upstream EmptyExists variants (exit 0)
        ("empty_lit", "", r"(\E q \in {} : x = q) ~> (Head(<<>>) = x)"),
        ("empty_def", "E == {}", r"(\E q \in E : x = q) ~> (Head(<<>>) = x)"),
        ("empty_diff", "", r"(\E q \in ({1} \ {1}) : x = q) ~> (Head(<<>>) = x)"),
        ("empty_conj_rhs", "", r"(\E q \in {} : x = q) ~> (x = 1 /\ Head(<<>>) = x)"),
        ("empty_temporal_body", "", r"(\E q \in {} : <>(x = q)) ~> (Head(<<>>) = x)"),
        ("const_if_false", "", r"(IF 1 = 2 THEN x = 1 ELSE FALSE) ~> (Head(<<>>) = x)"),
        ("empty_const_body", "", r"(\E q \in {} : TRUE) ~> (Head(<<>>) = x)"),
        ("empty_safe_rhs", "", r"(\E q \in {} : x = q) ~> (x = 5)"),
        // Multi-binder, tuple-binder, and streamed SUBSET empty bounds
        ("multi_left", "", r"(\E q \in {}, r \in {1} : x = q + r) ~> (Head(<<>>) = x)"),
        ("multi_right", "", r"(\E q \in {1}, r \in {} : x = q + r) ~> (Head(<<>>) = x)"),
        ("tuple_empty", "", r"(\E <<a, b>> \in {} : x = a) ~> (Head(<<>>) = x)"),
        ("stream_subset_empty", "", r"(\E q \in (SUBSET {1}) \ {{}, {1}} : x \in q) ~> (Head(<<>>) = x)"),
        ("empty_before_stream_tuple", "", r"(\E q \in {}, <<a, b>> \in SUBSET {1} : x = a) ~> (Head(<<>>) = x)"),
        // LET and label wrappers
        ("let_unused_state_def", "", r"(LET D == x = 1 IN FALSE) ~> (Head(<<>>) = x)"),
        ("let_empty_set", "", r"(LET E == {} IN \E q \in E : x = q) ~> (Head(<<>>) = x)"),
        ("quant_let_empty_set", "", r"\A S \in {{}} : ((LET E == S IN \E q \in E : x = q) ~> (Head(<<>>) = x))"),
        ("label_empty_exists", "", r"(Lbl :: (\E q \in {} : x = q)) ~> (Head(<<>>) = x)"),
        // Short-circuiting IF conditions
        ("if_cond_empty_exists", "", r"(IF (\E q \in {} : x = q) THEN x = 1 ELSE FALSE) ~> (Head(<<>>) = x)"),
        ("if_cond_short_or_state", "", r"(IF (1 = 1 \/ x = 1) THEN FALSE ELSE x = 1) ~> (Head(<<>>) = x)"),
        ("if_cond_short_and_state", "", r"(IF (1 = 2 /\ x = 1) THEN x = 1 ELSE FALSE) ~> (Head(<<>>) = x)"),
        ("if_cond_short_or_action", "", r"~[]<>(LET d == 0 IN (IF (1 = 1 \/ <<x' = 1>>_x) THEN FALSE ELSE (Head(<<>>) = x')))"),
    ];
    for &(label, extra, prop) in pass_cases {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-fold-{label}"), &tla, cfg);
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }

    let tautology_cases: &[(&str, &str)] = &[
        ("taut_empty_exists_imp", r"(\E q \in {} : x = q) => <>(Head(<<>>) = x)"),
        ("taut_empty_forall_or", r"(\A q \in {} : x = q) \/ <>(Head(<<>>) = x)"),
        ("taut_empty_forall_imp", r"<>(Head(<<>>) = x) => (\A q \in {} : x = q)"),
        ("taut_empty_forall_temp", r"(\A q \in {} : <>(x = q)) \/ <>(Head(<<>>) = x)"),
    ];
    for &(label, prop) in tautology_cases {
        let (tla, cfg) = spec("", "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-taut-{label}"), &tla, cfg);
        assert_modes(label, &dir, 77, "tautology");
    }
}

#[test]
fn liveness_nonfolding_controls_preserve_tlc_errors() {
    // Negative controls matching TLC: invalid/state second bounds after an
    // empty first bound, operator-wrapped quantifiers, propositional compounds,
    // and state-dependent empty bounds must NOT fold away at translation time
    // and must fail on the reachable state `x = 0`.
    let fail_cases: &[(&str, &str, &str)] = &[
        ("empty_then_div0", "", r"(\E q \in {}, r \in (1 \div 0) : x = q) ~> (Head(<<>>) = x)"),
        ("empty_then_nat", "", r"(\E q \in {}, r \in Nat : x = q) ~> (Head(<<>>) = x)"),
        ("empty_then_state_set", "", r"(\E q \in {}, r \in {x} : x = r) ~> (Head(<<>>) = x)"),
        ("op_wrapped_empty", r"Wrap(S) == \E q \in S : x = q", r"Wrap({}) ~> (Head(<<>>) = x)"),
        ("and_compound_empty", "", r"((\E q \in {} : x = q) /\ (x = 0)) ~> (Head(<<>>) = x)"),
        ("state_filtered_empty", "", r"(\E q \in {y \in {1} : x > 10} : x = q) ~> (Head(<<>>) = x)"),
    ];
    for &(label, extra, prop) in fail_cases {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-nofold-{label}"), &tla, cfg);
        for &(mode, args, envs) in MODES {
            let out = check(&dir, args, envs);
            assert_ne!(out.code, 0, "{label} ({mode}): must fail on reachable state x = 0\n{}", out.text());
        }
    }
}

#[test]
fn effectful_if_and_quant_bounds_preserve_effects_and_pure_siblings_fold() {
    let eff_spec = |extra: &str, init: &str, prop: &str| {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Sequences, Integers, TLC, IOUtils\nVARIABLE x\nInit == {init}\nNext == UNCHANGED x\n{extra}\nProp == {prop}\n====\n"
        );
        (tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n")
    };

    // 1. Register writes inside IF guards and \E bounds must not be discarded by speculative folding.
    for &(label, prop) in &[
        ("tlcset_if_guard", r"<>(IF TLCSet(1, 0) THEN TLCGet(1) = x ELSE FALSE)"),
        ("tlcset_quant_bound", r"(\E q \in (IF TLCSet(1, 0) THEN {} ELSE {1}) : x = q) \/ <>(TLCGet(1) = x)"),
    ] {
        let (tla, cfg) = eff_spec("", "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-eff-{label}"), &tla, cfg);
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }

    // 2. IOExec in IF guards and \E bounds must not run during startup (0 runs on empty init;
    //    exactly 1 run on a single reachable state in non-paranoid modes).
    for &(label, prop) in &[
        ("ioexec_if_guard", r#"<>(IF IOExec(<<"sh", "-c", "echo ran >> marker">>).exitValue = 0 /\ x = 0 THEN x = 0 ELSE FALSE)"#),
        (
            "ioexec_quant_bound",
            r#"(\E q \in (IF IOExec(<<"sh", "-c", "echo ran >> marker">>).exitValue = 0 THEN {x} ELSE {}) : x = q) ~> (x = 0)"#,
        ),
    ] {
        let (tla_empty, cfg) = eff_spec("", r"x \in {}", prop);
        let dir_empty = tlx_testkit::TempDir::with_spec(&format!("lco-io-empty-{label}"), &tla_empty, cfg);
        assert_modes(&format!("{label}_empty"), &dir_empty, 0, "Model checking completed. No error has been found.");
        assert!(!dir_empty.path().join("marker").exists(), "{label}_empty: startup must not run IOExec");
    }

    // Pure-PEM `[]<>` evaluates the retained state atom once in `check_state`
    // (no separate `init_tableau` probe on `s0`).
    let (tla_one, cfg_one) =
        eff_spec("", "x = 0", r#"[]<>(IF IOExec(<<"sh", "-c", "echo ran >> marker">>).exitValue = 0 /\ x = 0 THEN x = 0 ELSE FALSE)"#);
    for &(mode, args, envs) in &MODES[..4] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-io-one-{mode}"), &tla_one, cfg_one);
        let out = check(&dir, args, envs);
        assert_eq!(out.code, 0, "ioexec_if_one ({mode}): unexpected exit code\n{}", out.text());
        let marker = std::fs::read_to_string(dir.path().join("marker")).unwrap();
        assert_eq!(marker.lines().count(), 1, "ioexec_if_one ({mode}): expected 1 marker line, got: {marker:?}");
    }

    // 3. Pure short-circuiting IF (including ENABLED and action guards) and empty \E
    //    still fold identically inside a module with unrelated effectful definitions (`Debug`).
    for &(label, prop) in &[
        ("pure_short_if_in_eff_mod", r"(IF (1 = 1 \/ x = 1) THEN FALSE ELSE x = 1) ~> (Head(<<>>) = x)"),
        ("pure_empty_quant_in_eff_mod", r"(\E q \in {} : x = q) ~> (Head(<<>>) = x)"),
        ("pure_action_if_in_eff_mod", r"~[]<>(LET d == 0 IN (IF (1 = 1 \/ <<x' = 1>>_x) THEN FALSE ELSE (Head(<<>>) = x')))"),
    ] {
        let (tla, cfg) = eff_spec("Debug == TLCSet(9, 1)", "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-eff-pure-{label}"), &tla, cfg);
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }
    for &(label, prop) in &[
        ("pure_enabled_if_taut_in_eff_mod", r"(IF Monitor /\ ENABLED Next THEN x = 1 ELSE FALSE) => <>(x = 0)"),
        ("pure_enabled_quant_taut_in_eff_mod", r"(\E q \in (IF Monitor /\ ENABLED Next THEN {1} ELSE {}) : x = q) => <>(x = 0)"),
    ] {
        let (tla, cfg) = eff_spec("Monitor == FALSE\nDebug == TLCSet(9, 1)", "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-eff-taut-{label}"), &tla, cfg);
        assert_modes(label, &dir, 77, "tautology");
    }
}
