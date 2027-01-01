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
    assert_modes("setup_err", &dir_setup, 151, "Cannot find the next-state relation");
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

    // Temporal `<=>` is rejected at startup across all modes (matching TLC's `astToLiveAppl`).
    for (label, prop) in [("temporal_equiv_same", "(<>(x = 0)) <=> (<>(x = 0))"), ("temporal_equiv_diff", "(<>(x = 0)) <=> (<>(x = 1))")] {
        let (tla, cfg) = spec("", "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-{label}"), &tla, cfg);
        assert_modes(label, &dir, 75, "TLC cannot handle the temporal formula");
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

#[test]
fn parameterized_temporal_ops_param_const_and_spec_assumptions_match_tlc() {
    let pass_cases: &[(&str, &str, &str)] = &[
        ("always_of_ho", "AlwaysOf(P(_)) == []P(0)\nEv(k) == <>(x = k)", "AlwaysOf(Ev)"),
        ("always_act", "AlwaysAct(A) == []<>A", "AlwaysAct(x' = x)"),
        ("apply_param_always_ho", "Ev(k) == <>(x = k)\nApply(Op(_), k) == []Op(k)", "Apply(Ev, 0)"),
        ("apply_param_act", "AlwaysAct(A) == []<>A\nApply(Op(_), arg) == Op(arg)", "Apply(AlwaysAct, x' = x)"),
        ("apply_lambda_act", "Apply(Op(_), arg) == Op(arg)", "Apply(LAMBDA p : []<>p, x' = x)"),
        ("let_capture_temp_ho", "WrapLet(P(_)) == LET Q == []P(0) IN Q\nEv(k) == <>(x = k)", "WrapLet(Ev)"),
        ("let_capture_act", "WrapLetAct(A) == LET Q == A IN []<>Q", "WrapLetAct(x' = x)"),
    ];
    for &(label, extra, prop) in pass_cases {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-param-{label}"), &tla, cfg);
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }

    // 0-ary call-by-name temporal `LazyValue` arguments inside temporal operators
    // are rejected at startup (exit 75, matching TLC `Liveness.astToLiveAppl`).
    let reject_lazy_temp_cases: &[(&str, &str, &str)] = &[
        ("always_of_lazy_temp", "AlwaysOf(P) == []P", "AlwaysOf(<>(x = 0))"),
        ("apply_param_always_lazy_temp", "AlwaysOf(P) == []P\nApply(Op(_), arg) == Op(arg)", "Apply(AlwaysOf, <>(x = 0))"),
        ("let_capture_lazy_temp", "WrapLet(P) == LET Q == []P IN Q", "WrapLet(<>(x = 0))"),
    ];
    for &(label, extra, prop) in reject_lazy_temp_cases {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-param-rej-{label}"), &tla, cfg);
        assert_modes(label, &dir, 75, "TLC cannot handle the temporal formula");
    }

    // 0-ary call-by-name level-1 `LazyValue` arguments stay monolithic `StateAtom`s
    // (no empty-`\E` fold inside the thunk), so `Head(<<>>)` fails at runtime (exit 255).
    let lazy_state_head_cases: &[(&str, &str, &str)] = &[
        ("leads_lazy_state", "Leads(P, Q) == P ~> Q", r"Leads(\E q \in {} : x = q, Head(<<>>) = x)"),
        (
            "apply2_param_leads_lazy_state",
            "Leads(P, Q) == P ~> Q\nApply2(Op(_, _), a, b) == Op(a, b)",
            r"Apply2(Leads, \E q \in {} : x = q, Head(<<>>) = x)",
        ),
        ("apply2_builtin_leads_lazy_state", "Apply2(Op(_, _), a, b) == Op(a, b)", r"Apply2(~>, \E q \in {} : x = q, Head(<<>>) = x)"),
    ];
    for &(label, extra, prop) in lazy_state_head_cases {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-param-head-{label}"), &tla, cfg);
        assert_modes(label, &dir, 255, "Head");
    }

    // Violated negative controls prove parameterized temporal properties are checked, not dropped.
    for &(label, extra, prop) in &[
        ("always_of_ho_violated", "AlwaysOf(P(_)) == []P(1)\nEv(k) == <>(x = k)", "AlwaysOf(Ev)"),
        ("apply_param_ho_violated", "Ev(k) == <>(x = k)\nApply(Op(_), k) == []Op(k)", "Apply(Ev, 1)"),
    ] {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-param-fail-{label}"), &tla, cfg);
        assert_modes(label, &dir, 13, "Temporal property Prop was violated.");
    }

    // `.cfg` operator-constant substitution `C <- TemporalOp` (`OpRef::Const`), both passing and violated.
    for &(label, target, prop, expected_code, expected_text) in &[
        ("const_op_state", "TemporalOp", "C(x = 0)", 0, "Model checking completed. No error has been found."),
        ("const_op_act", "TemporalAct", "C(x = 0)", 0, "Model checking completed. No error has been found."),
        ("const_op_nested_lazy_temp", "TemporalOp", "C(<>(x = 0))", 75, "TLC cannot handle the temporal formula"),
        ("const_op_violated", "TemporalOp", "C(x = 1)", 13, "Temporal property Prop was violated."),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers\nCONSTANT C(_)\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nTemporalOp(P) == []<>P\nTemporalAct(P) == []<>(LET d == 0 IN (P /\\ (x' = x)))\nProp == {prop}\n====\n"
        );
        let cfg = format!("CONSTANT C <- {target}\nINIT Init\nNEXT Next\nPROPERTY Prop\n");
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-constop-{label}"), &tla, &cfg);
        assert_modes(label, &dir, expected_code, expected_text);
    }

    // Parameterized `SPECIFICATION` temporal fairness assumptions (`Local` + `OpRef::Param`).
    let tla_fair = "---- MODULE M ----\n\
        EXTENDS Integers\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = 1 - x\n\
        WrapFair(F) == F\n\
        MakeFair(A) == WF_x(A)\n\
        ApplyFair(Op(_), A) == Op(A)\n\
        Spec == Init /\\ [][Next]_x /\\ WrapFair(ApplyFair(MakeFair, Next))\n\
        Prop == []<>(x = 1)\n\
        ====\n";
    let dir_fair = tlx_testkit::TempDir::with_spec("lco-param-spec-fair", tla_fair, "SPECIFICATION Spec\nPROPERTY Prop\n");
    assert_modes("param_spec_fair", &dir_fair, 0, "Model checking completed. No error has been found.");

    // Non-boolean `Binding::Val` in temporal quantifier fails cleanly at startup (exit 75).
    let (tla_nb, cfg_nb) = spec("", "x = 0", r"\A b \in {1} : []b");
    let dir_nb = tlx_testkit::TempDir::with_spec("lco-nonbool-val", &tla_nb, cfg_nb);
    assert_modes("nonbool_val", &dir_nb, 75, "boolean");
}

#[test]
fn action_level_compounds_collapse_to_single_atom_and_check_const_subformulas() {
    // 1. Level-2 action compounds must stay monolithic `ActionAtom`s and fail on LHS division by zero (exit 255).
    // SANY forbids `<>` directly on an unsubscripted action; `LET d == 0 IN ...`,
    // `AlwaysAct(A) == []<>A`, and action compounds alongside `<>` all reach
    // `Builder::formula` directly on the action-level compound.
    let runtime_div0_cases: &[(&str, &str, &str)] = &[
        ("act_or_true", "", r"[]<>(LET d == 0 IN ((1 \div x' = 1) \/ TRUE))"),
        ("act_or_true_param", "AlwaysAct(A) == []<>A", r"AlwaysAct((1 \div x' = 1) \/ TRUE)"),
        ("act_and_false", "", r"[]<>(LET d == 0 IN ((1 \div x' = 1) /\ FALSE))"),
        ("act_implies_true", "", r"[]<>(LET d == 0 IN ((1 \div x' = 1) => TRUE))"),
        ("act_and_empty_quant", "", r"[]<>(LET d == 0 IN ((1 \div x' = 1) /\ (\E q \in {} : x = q)))"),
        ("act_not_or_true", "", r"[]<>(LET d == 0 IN (~(1 \div x' = 1) \/ TRUE))"),
        ("act_empty_quant_or_div0", "", r"[]<>(LET d == 0 IN ((\E q \in {} : x' = q) \/ (1 \div x' = 1)))"),
    ];
    for &(label, extra, prop) in runtime_div0_cases {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-act-{label}"), &tla, cfg);
        assert_modes(label, &dir, 255, "\\div");
    }

    // 2. Left-to-right short-circuiting inside the monolithic `ActionAtom` still passes (exit 0).
    let short_circuit_cases: &[(&str, &str)] = &[
        ("act_true_or_div0", r"[]<>(LET d == 0 IN (TRUE \/ (1 \div x' = 1)))"),
        ("act_not_false_and_div0", r"[]<>(LET d == 0 IN (~(FALSE /\ (1 \div x' = 1))))"),
        ("act_false_imp_div0", r"[]<>(LET d == 0 IN (FALSE => (1 \div x' = 1)))"),
    ];
    for &(label, prop) in short_circuit_cases {
        let (tla, cfg) = spec("", "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-act-ok-{label}"), &tla, cfg);
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }

    // 3. Action-level `IF`, propositional compounds, and level-0 `Local` thunks check constant subformulas at startup (exit 75),
    //    while level-1 `Local` thunks are NOT descended into (matching TLC's `Liveness.astToLiveAppl`).
    let startup_div0_cases: &[(&str, &str, &str)] = &[
        ("act_if_const_err", "", r"[]<>(LET d == 0 IN (IF x' = 1 THEN (1 \div 0 = 1) ELSE TRUE))"),
        ("act_or_const_err", "", r"[]<>(LET d == 0 IN ((1 \div 0 = 1) \/ (x' = 1)))"),
        ("act_local_const_pure", "ActAnd(A, B) == []<>(LET d == 0 IN (A /\\ B))", r"ActAnd(x' = 1, 1 \div 0 = 1)"),
    ];
    for &(label, extra, prop) in startup_div0_cases {
        let (tla, cfg) = spec(extra, r"x \in {}", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-act-start-{label}"), &tla, cfg);
        assert_modes(label, &dir, 75, "\\div");
    }
    let (tla_lazy_st, cfg_lazy_st) =
        spec("ActAnd(A, B) == []<>(LET d == 0 IN (A /\\ B))", r"x \in {}", r"ActAnd(x' = 1, (1 \div 0 = 1) /\ (x = 0))");
    let dir_lazy_st = tlx_testkit::TempDir::with_spec("lco-act-start-lazy-state", &tla_lazy_st, cfg_lazy_st);
    assert_modes("act_local_lazy_state_no_startup_err", &dir_lazy_st, 0, "Model checking completed. No error has been found.");
}

#[test]
fn temporal_case_rejected_at_startup_and_huge_quantifiers_capped() {
    // 1. Temporal `CASE` fails at startup even when the temporal arm is untaken (`Init == x = 1`) or `Init` is empty.
    let case_reject_cases: &[(&str, &str, &str)] = &[
        ("case_arm_untaken", "x = 1", "[]<>(CASE x = 0 -> <>(x = 1) [] OTHER -> TRUE)"),
        ("case_arm_empty_init", r"x \in {}", "[]<>(CASE x = 0 -> <>(x = 1) [] OTHER -> TRUE)"),
        ("case_top_level", "x = 1", "CASE x = 0 -> <>(x = 1) [] OTHER -> TRUE"),
        ("case_guard_temp", "x = 1", "[]<>(CASE <>(x = 0) -> TRUE [] OTHER -> TRUE)"),
        ("case_other_temp", "x = 1", "[]<>(CASE x = 0 -> TRUE [] OTHER -> <>(x = 1))"),
    ];
    for &(label, init, prop) in case_reject_cases {
        let (tla, cfg) = spec("", init, prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-case-rej-{label}"), &tla, cfg);
        assert_modes(label, &dir, 75, "cannot handle the temporal formula");
    }

    // Non-temporal state/action `CASE` continues to pass.
    for &(label, prop) in &[
        ("case_action_ok", "[]<>(LET d == 0 IN (CASE x' = 0 -> TRUE [] OTHER -> TRUE))"),
        ("case_action_angle_ok", "~[]<><<(CASE x' = 0 -> TRUE [] OTHER -> TRUE)>>_x"),
        ("case_state_ok", "[]<>(CASE x = 0 -> TRUE [] OTHER -> FALSE)"),
    ] {
        let (tla, cfg) = spec("", "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-case-ok-{label}"), &tla, cfg);
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }

    // 2. Huge temporal quantifier unrolling fails deterministically in < 1s without OOM across all 5 modes.
    let (tla_q, cfg_q) = spec("", "x = 0", r"\A S \in SUBSET (1..25) : <>(x \in S)");
    let dir_q = tlx_testkit::TempDir::with_spec("lco-huge-quant", &tla_q, cfg_q);
    for &(mode, args, envs) in MODES {
        let start = std::time::Instant::now();
        let out = check(&dir_q, args, envs);
        let elapsed = start.elapsed();
        assert_eq!(out.code, 75, "huge_quant ({mode}): unexpected exit code\n{}", out.text());
        assert!(out.text().contains("cannot handle the temporal formula"), "huge_quant ({mode}): missing limit error\n{}", out.text());
        assert!(elapsed < Duration::from_secs(1), "huge_quant ({mode}) took {elapsed:?}, expected < 1s");
    }

    // 3. Direct `.cfg` configured fairness (`C <- Fair` in `SPECIFICATION`) matches its inlined equivalent.
    let tla_cfg_fair = "---- MODULE M ----\n\
        EXTENDS Integers\n\
        CONSTANT C(_)\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = 1 - x\n\
        Fair(A) == WF_x(A /\\ Next)\n\
        SpecCfg == Init /\\ [][Next]_x /\\ C(x = 0)\n\
        SpecInline == Init /\\ [][Next]_x /\\ WF_x((x = 0) /\\ Next)\n\
        SpecNoFair == Init /\\ [][Next]_x\n\
        Prop == <>(x = 1)\n\
        ====\n";
    let dir_cfg_fair =
        tlx_testkit::TempDir::with_spec("lco-cfg-fair", tla_cfg_fair, "CONSTANT C <- Fair\nSPECIFICATION SpecCfg\nPROPERTY Prop\n");
    let dir_inline_fair =
        tlx_testkit::TempDir::with_spec("lco-inline-fair", tla_cfg_fair, "CONSTANT C <- Fair\nSPECIFICATION SpecInline\nPROPERTY Prop\n");
    let dir_no_fair =
        tlx_testkit::TempDir::with_spec("lco-no-fair", tla_cfg_fair, "CONSTANT C <- Fair\nSPECIFICATION SpecNoFair\nPROPERTY Prop\n");
    assert_modes("cfg_fair", &dir_cfg_fair, 0, "Model checking completed. No error has been found.");
    assert_modes("inline_fair", &dir_inline_fair, 0, "Model checking completed. No error has been found.");
    assert_modes("no_fair_control", &dir_no_fair, 13, "Temporal property Prop was violated.");

    // 4. Shared 0-ary DAG invariant (`B0..B16`, `Big == []B16`) stays a state invariant and catches
    //    violation when `x` changes to `1` across all 5 modes.
    let mut dag_tla = String::from("---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nB0 == x = 0\n");
    for i in 1..=16 {
        dag_tla.push_str(&format!("B{i} == B{} /\\ B{}\n", i - 1, i - 1));
    }
    dag_tla.push_str("Big == []B16\n====\n");
    let dir_dag = tlx_testkit::TempDir::with_spec("lco-dag-inv", &dag_tla, "INIT Init\nNEXT Next\nPROPERTY Big\n");
    assert_modes("dag_inv_violation", &dir_dag, 12, "Invariant B16 is violated.");

    // 5. Exponential temporal DAG duplication fails deterministically in < 1s without OOM,
    //    while a small passing control succeeds across all 5 modes.
    let mut dup_defs = String::from("D0 == <>(x = 0)\n");
    for i in 1..=25 {
        dup_defs.push_str(&format!("D{i} == D{} \\/ D{}\n", i - 1, i - 1));
    }
    let (tla_small, cfg_small) = spec(&dup_defs, "x = 0", "<>D4");
    let dir_small = tlx_testkit::TempDir::with_spec("lco-dup-small", &tla_small, cfg_small);
    assert_modes("dup_small_control", &dir_small, 0, "Model checking completed. No error has been found.");

    let (tla_dup25, cfg_dup25) = spec(&dup_defs, "x = 0", "<>D25");
    let dir_dup25 = tlx_testkit::TempDir::with_spec("lco-dup-25", &tla_dup25, cfg_dup25);
    for &(mode, args, envs) in MODES {
        let start = std::time::Instant::now();
        let out = check(&dir_dup25, args, envs);
        let elapsed = start.elapsed();
        assert_eq!(out.code, 75, "dup25 ({mode}): unexpected exit code\n{}", out.text());
        assert!(out.text().contains("cannot handle the temporal formula"), "dup25 ({mode}): missing limit error\n{}", out.text());
        assert!(elapsed < Duration::from_secs(1), "dup25 ({mode}) took {elapsed:?}, expected < 1s");
    }

    // 6. Configured mixed Init+Fairness operator (`C <- Pick`), wrapper count & conjunct order,
    //    and 0-ary temporal DAG splitting bounds across safety-only and liveness configs.
    let nest_op = |depth: usize, op: &str, leaf: &str| {
        let mut s = leaf.to_string();
        for _ in 0..depth {
            s = format!("{op}({s})");
        }
        s
    };
    let mut split_tla = format!(
        "---- MODULE M ----\n\
         EXTENDS Naturals\n\
         CONSTANT C(_)\n\
         VARIABLE x\n\
         Init == x \\in {{0, 1}}\n\
         Next == UNCHANGED x\n\
         Inv == x = 0\n\
         Base == Init /\\ [][Next]_x\n\
         Pick(p) == p /\\ WF_x(Next)\n\
         PickLet(p) == LET Start == x = p IN Start /\\ WF_x(Next)\n\
         FairFnLet(p) == LET r[i \\in 0..p] == IF i = 0 THEN 0 ELSE r[i - 1] IN WF_x(x = r[p] /\\ Next)\n\
         PickFnLet(p) == LET r[i \\in 0..p] == IF i = 0 THEN 0 ELSE r[i - 1] IN (x = r[p]) /\\ WF_x(Next)\n\
         DA(p) == p /\\ p\n\
         Inline == Base /\\ Pick(x = 0)\n\
         Cfg == Base /\\ C(x = 0)\n\
         DirectLet == Base /\\ PickLet(0)\n\
         CfgZero == Base /\\ C(0)\n\
         DirectFairFnLet == (x = 0) /\\ [][Next]_x /\\ FairFnLet(0)\n\
         DirectPickFnLet == Base /\\ PickFnLet(0)\n\
         Order9A == Base /\\ {} /\\ Pick(x = 0)\n\
         Order9B == Base /\\ Pick(x = 0) /\\ {}\n\
         Order25A == Base /\\ {} /\\ Pick(x = 0)\n\
         Order25B == Base /\\ Pick(x = 0) /\\ {}\n\
         Prop == <>(x = 0)\n\
         F0 == WF_x(Next)\n",
        nest_op(9, "DA", "WF_x(Next)"),
        nest_op(9, "DA", "WF_x(Next)"),
        nest_op(25, "DA", "WF_x(Next)"),
        nest_op(25, "DA", "WF_x(Next)"),
    );
    for i in 1..=25 {
        split_tla.push_str(&format!("F{i} == F{} /\\ F{}\n", i - 1, i - 1));
    }
    split_tla.push_str("SpecF25 == Base /\\ F25\n====\n");

    for (label, cfg) in [
        ("cfg_pick_safety", "CONSTANT C <- Pick\nSPECIFICATION Cfg\nINVARIANT Inv\n"),
        ("cfg_pick_live", "CONSTANT C <- Pick\nSPECIFICATION Cfg\nINVARIANT Inv\nPROPERTY Prop\n"),
        ("direct_let_safety", "CONSTANT C <- PickLet\nSPECIFICATION DirectLet\nINVARIANT Inv\n"),
        ("direct_let_live", "CONSTANT C <- PickLet\nSPECIFICATION DirectLet\nINVARIANT Inv\nPROPERTY Prop\n"),
        ("cfg_let_safety", "CONSTANT C <- PickLet\nSPECIFICATION CfgZero\nINVARIANT Inv\n"),
        ("cfg_let_live", "CONSTANT C <- PickLet\nSPECIFICATION CfgZero\nINVARIANT Inv\nPROPERTY Prop\n"),
        ("pure_fn_let_live", "CONSTANT C <- FairFnLet\nSPECIFICATION DirectFairFnLet\nINVARIANT Inv\nPROPERTY Prop\n"),
        ("order9_a", "CONSTANT C <- Pick\nSPECIFICATION Order9A\nINVARIANT Inv\n"),
        ("order9_b", "CONSTANT C <- Pick\nSPECIFICATION Order9B\nINVARIANT Inv\n"),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-split-{label}"), &split_tla, cfg);
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }

    for (label, cfg) in [
        ("order25_a", "CONSTANT C <- Pick\nSPECIFICATION Order25A\nINVARIANT Inv\n"),
        ("order25_b", "CONSTANT C <- Pick\nSPECIFICATION Order25B\nINVARIANT Inv\n"),
        ("spec_f25_safety", "CONSTANT C <- Pick\nSPECIFICATION SpecF25\nINVARIANT Inv\n"),
        ("spec_f25_live", "CONSTANT C <- Pick\nSPECIFICATION SpecF25\nPROPERTY Prop\n"),
        ("mixed_fn_let_direct", "CONSTANT C <- PickFnLet\nSPECIFICATION DirectPickFnLet\nINVARIANT Inv\n"),
        ("mixed_fn_let_cfg", "CONSTANT C <- PickFnLet\nSPECIFICATION CfgZero\nINVARIANT Inv\nPROPERTY Prop\n"),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-split-lim-{label}"), &split_tla, cfg);
        for &(mode, args, envs) in MODES {
            let start = std::time::Instant::now();
            let out = check(&dir, args, envs);
            let elapsed = start.elapsed();
            assert_eq!(out.code, 75, "{label} ({mode}): unexpected exit code\n{}", out.text());
            assert!(out.text().contains("cannot handle the temporal formula"), "{label} ({mode}): missing limit error\n{}", out.text());
            assert!(elapsed < Duration::from_secs(1), "{label} ({mode}) took {elapsed:?}, expected < 1s");
        }
    }
}

#[test]
fn temporal_equiv_and_non_pem_action_forms_rejected_at_startup() {
    const ALL_MODES: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("tlc-interp", &["-tlc", "-interp"], &[]),
        ("tlc-compile", &["-tlc", "-compile"], &[]),
        ("tlc-closure", &["-tlc", "-compile"], &[("TLX_NO_NATIVE", "1")]),
        ("tlc-paranoid", &["-tlc", "-compile"], &[("TLX_PARANOID", "1")]),
        ("default-interp", &["-interp"], &[]),
        ("default-compile", &["-compile"], &[]),
        ("default-paranoid", &["-compile"], &[("TLX_PARANOID", "1")]),
    ];
    let assert_all = |label: &str, dir: &Path, expected_code: i32, expected_text: &str| {
        for &(mode, args, envs) in ALL_MODES {
            let out = check(dir, args, envs);
            assert_eq!(out.code, expected_code, "{label} ({mode}): unexpected exit code\n{}", out.text());
            assert!(out.text().contains(expected_text), "{label} ({mode}): missing {expected_text:?}\n{}", out.text());
        }
    };
    let wrong_action = "Temporal formulas containing actions must be of forms <>[]A or []<>A.";
    let bad_formula = "TLC cannot handle the temporal formula";

    // 1. Non-PEM action-containing properties must fail at startup (before initial invariant failure!).
    let bad_action_props: &[(&str, &str, &str)] = &[
        ("sf_false_leadsto", "", "SF_FALSE(x = 0) ~> (x = 0)"),
        ("sf_var_false_leadsto", "", "SF_x(FALSE) ~> FALSE"),
        ("wf_leadsto", "", "WF_x(x' = x) ~> (x = 0)"),
        ("ev_sf", "", "<>(SF_x(x' = x))"),
        ("box_sf", "", "[](SF_x(x' = x))"),
        ("box_box_act", "", "[]([]([x' = x]_x))"),
        ("ev_angle_act", "", "<>(<<x' = x>>_x)"),
        ("ev_box_act_and_ev_st", "", "<>([]([x' = x]_x) /\\ <>(x = 0))"),
        ("ae_st_and_ev_act", "", "[]<>((x = 0) /\\ <><<x' = x>>_x)"),
        ("merged_ae_act_and_temp", "", "~([]<><<x' = x>>_x \\/ []<>([] (x = 0)))"),
        // Syntactic perturbations: higher-order operator indirection, LET, IF TRUE, 2 variables.
        ("leadsto_ho_wrap", "Leads(A(_), B) == A(0) ~> B\nSF0(k) == SF_x(x' = x)", "Leads(SF0, x = 0)"),
        ("let_wrap_ev_act", "", "LET P == <><<x' = x>>_x IN P"),
        ("if_true_wrap_box_box", "", "IF TRUE THEN []([]([x' = x]_x)) ELSE TRUE"),
    ];
    for &(label, extra, prop) in bad_action_props {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == UNCHANGED <<x, y>>\nInv == x # 0\n{extra}\nProp == {prop}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n";
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-actform-{label}"), &tla, cfg);
        assert_all(label, &dir, 75, wrong_action);
    }

    // 0-ary `Leads(SF_x(x' = x), x = 0)` passes a temporal argument to a 0-ary formal
    // parameter and rejects with TLC error 2213 at startup (before invariant checks).
    {
        let tla = "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == UNCHANGED <<x, y>>\nInv == x # 0\nLeads(A, B) == A ~> B\nProp == Leads(SF_x(x' = x), x = 0)\n====\n";
        let dir = tlx_testkit::TempDir::with_spec("lco-actform-leadsto-0ary", tla, "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n");
        assert_all("leadsto_0ary_lazy_temp", &dir, 75, bad_formula);
    }

    // 2. Temporal `<=>` fails at startup before tautology/invariant checks (including operator/LET/IF wrappers).
    let bad_equiv_props: &[(&str, &str, &str)] = &[
        ("box_equiv_box", "", "[](x = 0) <=> [](x = 0)"),
        ("false_imp_nested_equiv", "", "FALSE => [](<>(<>(<>([]<>FALSE ~> FALSE)) <=> FALSE)) ~> FALSE"),
        ("op_equiv", "Op(P, Q) == P <=> Q", "Op([](x = 0), <>(y = 0))"),
        ("let_equiv", "", "LET P == [](x = 0) IN (P <=> <>(y = 0))"),
        ("if_true_equiv", "", "IF TRUE THEN ([](x = 0) <=> <>(y = 0)) ELSE TRUE"),
        ("apply2_equiv", "Apply2(F(_, _), a, b) == F(a, b)", "Apply2(<=>, [](x = 0), FALSE)"),
    ];
    for &(label, extra, prop) in bad_equiv_props {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == UNCHANGED <<x, y>>\nInv == x # 0\n{extra}\nProp == {prop}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n";
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-tequiv-{label}"), &tla, cfg);
        assert_all(label, &dir, 75, bad_formula);
    }

    // 3. SPECIFICATION temporal assumptions:
    //    - `FALSE => (temporal <=>)` fails at startup when a PROPERTY is configured.
    //    - Invalid action assumption `<><<x' = x>>_x` fails even when PROPERTY is tautological,
    //      but passes when NO PROPERTY is configured.
    //    - `FALSE => <><<x' = x>>_x` passes because TLC simplifies it before classifyExpr.
    let spec_tla = "---- MODULE M ----\n\
        EXTENDS Integers\n\
        VARIABLES x, y\n\
        Init == x = 0 /\\ y = 0\n\
        Next == UNCHANGED <<x, y>>\n\
        SpecFalseEquiv == Init /\\ [][Next]_<<x, y>> /\\ (FALSE => ([](x = 0) <=> <>(y = 0)))\n\
        SpecBadAct == Init /\\ [][Next]_<<x, y>> /\\ <><<x' = x>>_x\n\
        SpecFalseBadAct == Init /\\ [][Next]_<<x, y>> /\\ (FALSE => <><<x' = x>>_x)\n\
        Prop == <>(x = 0)\n\
        PropTaut == <>(x = 0 \\/ TRUE)\n\
        ====\n";
    let dir_s1 = tlx_testkit::TempDir::with_spec("lco-spec-false-equiv", spec_tla, "SPECIFICATION SpecFalseEquiv\nPROPERTY Prop\n");
    assert_all("spec_false_equiv", &dir_s1, 75, bad_formula);

    let dir_s2 = tlx_testkit::TempDir::with_spec("lco-spec-bad-act-taut", spec_tla, "SPECIFICATION SpecBadAct\nPROPERTY PropTaut\n");
    assert_all("spec_bad_act_taut", &dir_s2, 75, wrong_action);

    let dir_s3 = tlx_testkit::TempDir::with_spec("lco-spec-bad-act-noprop", spec_tla, "SPECIFICATION SpecBadAct\n");
    assert_all("spec_bad_act_noprop", &dir_s3, 0, "Model checking completed. No error has been found.");

    let dir_s4 = tlx_testkit::TempDir::with_spec("lco-spec-false-bad-act", spec_tla, "SPECIFICATION SpecFalseBadAct\nPROPERTY Prop\n");
    assert_all("spec_false_bad_act", &dir_s4, 0, "Model checking completed. No error has been found.");

    // 4. Negative controls: valid action properties, non-temporal `<=>`, and tautology ordering.
    let valid_cases: &[(&str, &str, &str)] = &[
        ("safety_box_act", "x = 0 /\\ y = 0", "[][x' = x]_x"),
        ("ae_angle_act", "x = 0 /\\ y = 0", "[]<><<x' = x>>_x"),
        ("ea_box_act", "x = 0 /\\ y = 0", "<>[][x' = x]_x"),
        ("boxed_wf", "x = 0 /\\ y = 0", "[](WF_x(x' = x))"),
        ("bare_sf", "x = 0 /\\ y = 0", "SF_x(x' = x)"),
        ("ae_act_or_ae_st", "x = 0 /\\ y = 0", "[]<><<x' = x>>_x \\/ []<>(x = 0)"),
        ("state_equiv", "x = 0 /\\ y = 0", "[](x = 0 <=> y = 0)"),
        ("action_equiv", "x = 0 /\\ y = 0", "[]<>(LET d == 0 IN (x' = x <=> y' = y))"),
        ("empty_init_div0_equiv", r"x \in {} /\ y = 0", r"[]((1 \div 0 = 0) <=> (x = 0))"),
    ];
    for &(label, init, prop) in valid_cases {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nInit == {init}\nNext == UNCHANGED <<x, y>>\nProp == {prop}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-valid-{label}"), &tla, cfg);
        // `[]<><<x' = x>>_x` is violated (stuttering never satisfies `<<...>>_x`), others pass;
        // verify it is accepted at startup and reaches checking rather than failing with exit 75.
        let (want_code, want_text) = if label == "ae_angle_act" {
            (13, "Temporal property Prop was violated.")
        } else {
            (0, "Model checking completed. No error has been found.")
        };
        assert_all(label, &dir, want_code, want_text);
    }

    for &(label, prop) in &[("taut_false_imp_ev_act", "FALSE => <><<x' = x>>_x"), ("taut_true_or_ev_act", "TRUE \\/ <><<x' = x>>_x")] {
        let (tla, cfg) = spec("", "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-taut-act-{label}"), &tla, cfg);
        assert_all(label, &dir, 77, "tautology");
    }
}

#[test]
fn higher_order_const_level_folding_and_negative_controls_match_tlc() {
    let ok = "Model checking completed. No error has been found.";
    let wrong_action = "Temporal formulas containing actions must be of forms <>[]A or []<>A.";

    // 1. All 14 FuzzTLA higher-order cases (`manyan-015-{repro,v2..v6}` and
    //    `everystate-012-{repro,v2,v3,v7..v11}`) fold constant-level operands and exit 0.
    let positive_cases: &[(&str, &str, &str)] = &[
        // manyan-015-{repro,v2..v6}
        ("m015_repro", "Op(P(_)) == FALSE\nL(p) == x", "Op(L) ~> []<><<x' # x>>_x"),
        ("m015_v2", "Op(P(_)) == FALSE", "Op(LAMBDA p : x) ~> []<><<x' # x>>_x"),
        ("m015_v3", "Op(P(_)) == FALSE", "(LET L2(p) == x IN Op(L2)) ~> [][x' = x]_x"),
        ("m015_v4", "Op(P(_)) == FALSE\nL(p) == x", "Op(L) ~> WF_x(x' = x)"),
        ("m015_v5", "Op(P(_)) == FALSE\nL(p) == x", "Op(L) ~> SF_x(x' = x)"),
        ("m015_v6", "Op(P(_)) == FALSE\nL(p) == x", "[](Op(L) => []<><<x' # x>>_x)"),
        // everystate-012-{repro,v2,v3,v7..v11}
        ("e012_fwd", "Op(P(_)) == FALSE\nOp2(P(_)) == Op(P)\nL(p) == x", "Op2(L) ~> []<><<x' # x>>_x"),
        ("e012_fwd_lam", "Op(P(_)) == FALSE\nOp2(P(_)) == Op(LAMBDA p : P(p))\nL(p) == x", "Op2(L) ~> []<><<x' # x>>_x"),
        ("e012_let_op", "Op(P(_)) == LET Q(z) == P(z) IN FALSE\nL(p) == x", "Op(L) ~> []<><<x' # x>>_x"),
        ("e012_let_val", "Op(P(_)) == LET Q == P(1) IN FALSE\nL(p) == x", "Op(L) ~> []<><<x' # x>>_x"),
        ("e012_let_fn", "Op(P(_)) == LET Q[z \\in {1}] == P(z) IN FALSE\nL(p) == x", "Op(L) ~> []<><<x' # x>>_x"),
        ("e012_fwd_let_op", "Op(P(_)) == LET Q(z) == P(z) IN FALSE\nOp2(P(_)) == Op(P)\nL(p) == x", "Op2(L) ~> []<><<x' # x>>_x"),
        (
            "e012_fwd_lam_let_val",
            "Op(P(_)) == LET Q == P(1) IN FALSE\nOp2(P(_)) == Op(LAMBDA p : P(p))\nL(p) == x",
            "Op2(L) ~> []<><<x' # x>>_x",
        ),
        ("e012_let_val_lam_arg", "Op(P(_)) == LET Q == P(1) IN FALSE", "Op(LAMBDA p : x) ~> []<><<x' # x>>_x"),
        // Named, chained, and 0-ary-wrapped higher-order guards preserve post-unfold unbound-formal checks.
        ("pert_named_guard", "Op(P(_)) == LET Q == P(1) IN FALSE\nL(p) == x\nGuard == Op(L)", "Guard ~> []<><<x' # x>>_x"),
        (
            "pert_named_guard_chain",
            "Op(P(_)) == LET Q == P(1) IN FALSE\nL(p) == x\nGuard == Op(L)\nGuard2 == Guard",
            "Guard2 ~> []<><<x' # x>>_x",
        ),
        (
            "pert_named_guard_wrap",
            "Op(P(_)) == LET Q == P(1) IN FALSE\nL(p) == x\nWrapId(a) == a\nGuard == WrapId(Op(L))",
            "Guard ~> []<><<x' # x>>_x",
        ),
        // Syntactic perturbations: multi-param HO (unused + used), binary/ternary HO, IF cond,
        // non-propositional / builtin / recursive HO soundness controls (must NOT crash in Ctx::NONE).
        ("pert_two_ho_const", "Op(P(_), R(_)) == R(1) = 2\nStateOp(p) == x\nConstOp(p) == 1", "Op(StateOp, ConstOp) ~> []<><<x' # x>>_x"),
        ("pert_bin_ho", "Op(P(_, _)) == FALSE\nL2(a, b) == x + a + b", "Op(L2) ~> []<><<x' # x>>_x"),
        ("pert_tri_ho_let", "Op(P(_, _, _)) == LET Q == P(1, 2, 3) IN FALSE\nL3(a, b, c) == x + a + b + c", "Op(L3) ~> []<><<x' # x>>_x"),
        ("pert_if_ho", "Op(P(_)) == TRUE\nL(p) == x", "(IF Op(L) THEN FALSE ELSE x = 1) ~> []<><<x' # x>>_x"),
        ("sound_apply_eq", "F(P(_)) == P(1)\nL(p) == x", "(F(L) = 0) ~> (x = 0)"),
        ("sound_named_apply_eq", "F(P(_)) == P(1)\nL(p) == x\nGuard == (F(L) = 0)", "Guard ~> (x = 0)"),
        ("sound_select_pred", "Pred(a) == a = x", "(SelectSeq(<<0, 1>>, Pred) = <<0>>) ~> (x = 0)"),
        ("sound_select_lam", "", "(SelectSeq(<<0, 1>>, LAMBDA a : a = x) = <<0>>) ~> (x = 0)"),
        ("sound_rec_ho", "RECURSIVE Rec(_)\nRec(P(_)) == IF FALSE THEN Rec(P) ELSE P(1) = 0\nL(p) == x", "Rec(L) ~> (x = 0)"),
    ];
    for &(label, extra, prop) in positive_cases {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-ho-ok-{label}"), &tla, cfg);
        assert_modes(label, &dir, 0, ok);
    }

    // 2. Negative controls MUST stay rejected at startup with exit 75 (matching TLC).
    let negative_cases: &[(&str, &str, &str)] = &[
        ("m015_v11", "OpU(P(_)) == P(1) /\\ FALSE\nL(p) == x", "OpU(L) ~> []<><<x' # x>>_x"),
        ("m015_v11_rev", "OpU(P(_)) == FALSE /\\ P(1)\nL(p) == x", "OpU(L) ~> []<><<x' # x>>_x"),
        ("m015_v12", "OpX(P(_)) == x\nL(p) == x", "OpX(L) ~> []<><<x' # x>>_x"),
        ("neg_zero_arg", "Op(a) == FALSE", "Op(x) ~> []<><<x' # x>>_x"),
        ("neg_named_zero_arg", "Op(a) == FALSE\nGuard == Op(x)", "Guard ~> []<><<x' # x>>_x"),
        ("neg_let_x", "Op == LET Q == x IN FALSE", "Op ~> []<><<x' # x>>_x"),
        ("neg_eq_let_p", "Op(P(_)) == (LET Q == P(1) IN 1) = 2\nL(p) == x", "Op(L) ~> []<><<x' # x>>_x"),
        ("neg_named_eq_let_p", "Op(P(_)) == (LET Q == P(1) IN 1) = 2\nL(p) == x\nGuard == Op(L)", "Guard ~> []<><<x' # x>>_x"),
        ("neg_two_ho_state", "Op(P(_), R(_)) == R(1) = 2\nStateOp(p) == x\nConstOp(p) == 1", "Op(ConstOp, StateOp) ~> []<><<x' # x>>_x"),
    ];
    for &(label, extra, prop) in negative_cases {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-ho-neg-{label}"), &tla, cfg);
        assert_modes(label, &dir, 75, wrong_action);
    }

    // Volatile/effectful operator body MUST NOT fold at startup.
    let tla_rand = "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
        Op(P(_)) == RandomElement({FALSE})\nL(p) == x\nProp == Op(L) ~> []<><<x' # x>>_x\n====\n";
    let dir_rand = tlx_testkit::TempDir::with_spec("lco-ho-neg-rand", tla_rand, "INIT Init\nNEXT Next\nPROPERTY Prop\n");
    assert_modes("neg_rand", &dir_rand, 75, wrong_action);

    // Startup error inside constant-level HO operand is caught even under `/\` with empty Init.
    let (tla_err, cfg_err) = spec("Op(P(_)) == 1 \\div 0 = 0\nL(p) == x", r"x \in {}", "(Op(L) /\\ (x = 0)) ~> FALSE");
    let dir_err = tlx_testkit::TempDir::with_spec("lco-ho-const-sub-err", &tla_err, cfg_err);
    assert_modes("ho_const_sub_err", &dir_err, 75, "\\div");

    // 3. `.cfg` `CONSTANT Op <- Op2` redirections (both positive and negative control).
    let tla_cfg = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
        L(p) == x\nOp(P(_)) == x\nOpFalse(P(_)) == FALSE\nOp2(P(_)) == OpFalse(P)\nOpUsed(P(_)) == P(1) /\\ FALSE\n\
        Prop == Op(L) ~> []<><<x' # x>>_x\n====\n";
    let dir_cfg_ok = tlx_testkit::TempDir::with_spec("lco-ho-cfg-ok", tla_cfg, "CONSTANT Op <- Op2\nINIT Init\nNEXT Next\nPROPERTY Prop\n");
    assert_modes("ho_cfg_ok", &dir_cfg_ok, 0, ok);
    let dir_cfg_neg =
        tlx_testkit::TempDir::with_spec("lco-ho-cfg-neg", tla_cfg, "CONSTANT Op <- OpUsed\nINIT Init\nNEXT Next\nPROPERTY Prop\n");
    assert_modes("ho_cfg_neg", &dir_cfg_neg, 75, wrong_action);

    // 4. Conditional `SPECIFICATION` fairness `Op(L) => WF_x(Next)` (TRUE enforces fairness; FALSE drops it).
    let tla_fair = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n\
        L(p) == x\nOpTrue(P(_)) == TRUE\nOpFalse(P(_)) == FALSE\n\
        SpecTrue == Init /\\ [][Next]_x /\\ (OpTrue(L) => WF_x(Next))\n\
        SpecFalse == Init /\\ [][Next]_x /\\ (OpFalse(L) => WF_x(Next))\n\
        Prop == []<>(x = 1)\n====\n";
    let dir_ft = tlx_testkit::TempDir::with_spec("lco-ho-fair-true", tla_fair, "SPECIFICATION SpecTrue\nPROPERTY Prop\n");
    assert_modes("ho_fair_true", &dir_ft, 0, ok);
    let dir_ff = tlx_testkit::TempDir::with_spec("lco-ho-fair-false", tla_fair, "SPECIFICATION SpecFalse\nPROPERTY Prop\n");
    assert_modes("ho_fair_false", &dir_ff, 13, "Temporal property Prop was violated.");
}

const GUARDED_MODES: &[(&str, &[&str], &[(&str, &str)], bool)] = &[
    ("tlc-interp", &["-tlc", "-interp", "-workers", "1", "-deadlock"], &[], true),
    ("tlc-compile", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[], true),
    ("tlc-closure", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")], true),
    ("tlc-jit", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_JIT", "only"), ("TLX_PRERUN_REUSE", "0")], true),
    ("tlc-paranoid", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1")], true),
    ("default-interp", &["-interp", "-deadlock"], &[], false),
    ("default-compile", &["-compile", "-deadlock"], &[], false),
    ("default-closure", &["-compile", "-deadlock"], &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")], false),
    ("default-paranoid", &["-compile", "-deadlock"], &[("TLX_PARANOID", "1")], false),
];

fn assert_guarded_modes(
    label: &str,
    dir: &Path,
    expected_code: i32,
    required: &[&str],
    forbidden: &[&str],
    tlc_counts: Option<(&str, &str)>,
) {
    for &(mode, args, envs, is_tlc) in GUARDED_MODES {
        let out = check(dir, args, envs);
        let text = out.text();
        assert_eq!(out.code, expected_code, "{label} ({mode}): unexpected exit code\n{text}");
        for &needle in required {
            assert!(text.contains(needle), "{label} ({mode}): missing {needle:?}\n{text}");
        }
        for &needle in forbidden {
            assert!(!text.contains(needle), "{label} ({mode}): unexpected {needle:?}\n{text}");
        }
        if is_tlc {
            if let Some((counts, depth)) = tlc_counts {
                assert!(text.contains(counts), "{label} ({mode}): missing counts {counts:?}\n{text}");
                assert!(text.contains(depth), "{label} ({mode}): missing depth {depth:?}\n{text}");
            }
        }
    }
}

fn guarded_counter_spec(fair: bool, extra: &str, prop: &str) -> (String, &'static str) {
    let spec_line = if fair { "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)" } else { "Spec == Init /\\ [][Next]_x" };
    let tla = format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\n\
         Init == x = 0\n\
         Next == (x < 3 /\\ x' = x + 1) \\/ UNCHANGED x\n\
         {spec_line}\n\
         {extra}\n\
         Prop == {prop}\n====\n"
    );
    (tla, "SPECIFICATION Spec\nPROPERTY Prop\n")
}

#[test]
fn guarded_const_operands_in_liveness_state_predicates_follow_demand() {
    let ok = "Model checking completed. No error has been found.";
    let counts_4 = Some(("8 states generated, 4 distinct states found", "The depth of the complete state graph search is 4."));
    let counts_1 = Some(("1 states generated, 1 distinct states found", "The depth of the complete state graph search is 1."));

    // 1. Reported 4-state reproducer, CASE control, and syntactic/logical perturbations pass with fairness
    //    and agree with TLC's 8 generated / 4 distinct / depth 4 counts under `-tlc -workers 1`.
    let pass_cases: &[(&str, &str, &str)] = &[
        ("repro_if", "", "<>(IF x > 5 THEN Head(<<>>) = 1 ELSE x = 3)"),
        ("case_control", "", "<>(CASE x > 5 -> Head(<<>>) = 1 [] OTHER -> x = 3)"),
        ("reversed_guard", "", "<>(IF 5 < x THEN Head(<<>>) = 1 ELSE x = 3)"),
        ("let_outer", "", "LET k == 5 IN <>(IF x > k THEN Head(<<>>) = 1 ELSE x = 3)"),
        ("let_inner", "", "<>(LET bad == Head(<<>>) = 1 IN IF x > 5 THEN bad ELSE x = 3)"),
        ("param_k", "Wrap(k) == <>(IF x > k THEN Head(<<>>) = 1 ELSE x = 3)", "Wrap(5)"),
        ("param_p", "Wrap(P) == <>(P)", "Wrap(IF x > 5 THEN Head(<<>>) = 1 ELSE x = 3)"),
        ("param_pred", "Pred(k) == IF x > k THEN Head(<<>>) = 1 ELSE x = 3", "<>(Pred(5))"),
        ("div0_arm", "", "<>(IF x > 5 THEN (1 \\div 0 = 1) ELSE x = 3)"),
        ("and_guard_or_goal", "", "<>((x > 5 /\\ Head(<<>>) = 1) \\/ x = 3)"),
        ("dual_or_guard", "", "<>(x <= 5 \\/ Head(<<>>) = 1)"),
        ("implies_guard", "", "<>(x > 5 => Head(<<>>) = 1)"),
        ("not_and_guard", "", "<>(~(x > 5 /\\ Head(<<>>) = 1) /\\ x = 3)"),
        ("const_false_if", "", "<>(IF FALSE THEN Head(<<>>) = 1 ELSE x = 3)"),
        ("false_short_bad_if", "", "<>((FALSE /\\ (IF (1 \\div 0 = 0) THEN FALSE ELSE x = 3)) \\/ x = 3)"),
    ];
    for &(label, extra, prop) in pass_cases {
        let (tla, cfg) = guarded_counter_spec(true, extra, prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-guard-ok-{label}"), &tla, cfg);
        assert_guarded_modes(label, &dir, 0, &[ok], &[], counts_4);
    }

    // 2. Without fairness, the reproducer reports a genuine stuttering violation (matching CASE control).
    let (tla_nofair, cfg_nofair) = guarded_counter_spec(false, "", "<>(IF x > 5 THEN Head(<<>>) = 1 ELSE x = 3)");
    let dir_nofair = tlx_testkit::TempDir::with_spec("lco-guard-nofair", &tla_nofair, cfg_nofair);
    assert_guarded_modes("repro_nofair", &dir_nofair, 13, &["Temporal property Prop was violated.", "Stuttering"], &[], counts_4);

    // 3. Safe replacement targeting unreachable 4 violates liveness even with fairness.
    let (tla_unreach, cfg_unreach) = guarded_counter_spec(true, "", "<>(IF x > 5 THEN Head(<<>>) = 1 ELSE x = 4)");
    let dir_unreach = tlx_testkit::TempDir::with_spec("lco-guard-unreach4", &tla_unreach, cfg_unreach);
    assert_guarded_modes("unreach_4", &dir_unreach, 13, &["Temporal property Prop was violated."], &[], counts_4);

    // 4. Reachable guards evaluate the deferred operand at runtime and report Head (exit 255, 1/1/1).
    let reachable_cases: &[(&str, &str, &str)] = &[
        ("reach_if", "", "<>(IF x = 0 THEN Head(<<>>) = 1 ELSE x = 3)"),
        ("reach_case_ctrl", "", "<>(CASE x = 0 -> Head(<<>>) = 1 [] OTHER -> x = 3)"),
        ("reach_and", "", "<>((x = 0 /\\ Head(<<>>) = 1) \\/ x = 3)"),
        ("reach_or", "", "<>(x # 0 \\/ Head(<<>>) = 1)"),
        ("reach_implies", "", "<>(x = 0 => Head(<<>>) = 1)"),
        ("reach_param_k", "Wrap(k) == <>(IF x = k THEN Head(<<>>) = 1 ELSE x = 3)", "Wrap(0)"),
    ];
    for &(label, extra, prop) in reachable_cases {
        let (tla, cfg) = guarded_counter_spec(true, extra, prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-guard-reach-{label}"), &tla, cfg);
        assert_guarded_modes(label, &dir, 255, &["Head"], &[], counts_1);
    }

    // 5. Earlier unconditional startup errors remain first ahead of later guarded/reachable Head errors.
    let earlier_cases: &[(&str, &str)] = &[
        ("earlier_and_reach_if", "<>((1 \\div 0 = 0) /\\ (IF x = 0 THEN Head(<<>>) = 1 ELSE x = 3))"),
        ("earlier_and_bad_guard", "<>((1 \\div 0 = 0) /\\ (IF Head(<<>>) = 1 THEN FALSE ELSE x = 3))"),
        ("earlier_in_if_cond", "<>(IF ((1 \\div 0 = 0) /\\ x > 5) THEN Head(<<>>) = 1 ELSE x = 3)"),
    ];
    for &(label, prop) in earlier_cases {
        let (tla, cfg) = guarded_counter_spec(true, "", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-guard-early-{label}"), &tla, cfg);
        assert_guarded_modes(label, &dir, 75, &["\\div"], &["Head"], None);
    }

    // 6. Empty Init: guarded operands pass; unconditionally required operands and selected constant
    //    arms still fail at startup (exit 75).
    let (tla_empty_ok, cfg_empty_ok) = spec("", r"x \in {}", "<>(IF x > 5 THEN Head(<<>>) = 1 ELSE x = 3)");
    let dir_empty_ok = tlx_testkit::TempDir::with_spec("lco-guard-empty-ok", &tla_empty_ok, cfg_empty_ok);
    assert_guarded_modes("empty_init_guarded", &dir_empty_ok, 0, &[ok], &[], None);

    let empty_err_cases: &[(&str, &str, &str, &[&str])] = &[
        ("empty_const_true_if", "<>(IF TRUE THEN Head(<<>>) = 1 ELSE x = 3)", "Head", &[]),
        ("empty_nested_true_if", "<>(TRUE /\\ (IF TRUE THEN Head(<<>>) = 1 ELSE x = 3))", "Head", &[]),
        ("empty_true_and_head", "<>(TRUE /\\ Head(<<>>) = 1 /\\ x = 3)", "Head", &[]),
        ("empty_false_or_head", "<>(FALSE \\/ Head(<<>>) = 1 \\/ x = 3)", "Head", &[]),
        ("empty_true_imp_head", "<>(TRUE => (Head(<<>>) = 1 /\\ x = 3))", "Head", &[]),
        ("empty_earlier_div0", "<>((1 \\div 0 = 0) /\\ (IF x > 5 THEN Head(<<>>) = 1 ELSE x = 3))", "\\div", &["Head"]),
    ];
    for &(label, prop, want, forbid) in empty_err_cases {
        let (tla, cfg) = spec("", r"x \in {}", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lco-guard-empty-err-{label}"), &tla, cfg);
        assert_guarded_modes(label, &dir, 75, &[want], forbid, None);
    }
}

#[test]
fn action_atom_nested_state_subformulas_keep_startup_const_checks() {
    let ok = "Model checking completed. No error has been found.";
    let counts_1 = Some(("2 states generated, 1 distinct states found", "The depth of the complete state graph search is 1."));

    // 1. State-only subformulas nested inside an ActionAtom keep TLC's unconditional startup checks
    //    for both non-empty and empty Init (exit 75 with Head).
    let mixed_action_cases: &[(&str, &str)] = &[
        ("act_and_imp", "[]<>(LET d == 0 IN (x' = x /\\ (x # 0 => Head(<<>>) = 1)))"),
        ("act_if_imp", "[]<>(LET d == 0 IN (IF x' = x THEN (x # 0 => Head(<<>>) = 1) ELSE TRUE))"),
        ("act_and_if", "[]<>(LET d == 0 IN (x' = x /\\ (IF x > 5 THEN Head(<<>>) = 1 ELSE x = 3)))"),
        ("act_const_true_if", "[]<>(LET d == 0 IN (x' = x /\\ (IF TRUE THEN Head(<<>>) = 1 ELSE x = 0)))"),
    ];
    for &(init_label, init) in &[("nonempty", "x = 0"), ("empty", r"x \in {}")] {
        for &(label, prop) in mixed_action_cases {
            let (tla, cfg) = spec("", init, prop);
            let dir = tlx_testkit::TempDir::with_spec(&format!("lco-actmix-{init_label}-{label}"), &tla, cfg);
            assert_guarded_modes(&format!("{init_label}_{label}"), &dir, 75, &["Head"], &[], None);
        }
    }

    // 2. Constant-guard arm selection inside an ActionAtom still skips the untaken arm.
    let (tla_skip, cfg_skip) = spec("", "x = 0", "[]<>(LET d == 0 IN (x' = x /\\ (IF FALSE THEN Head(<<>>) = 1 ELSE x = 0)))");
    let dir_skip = tlx_testkit::TempDir::with_spec("lco-actmix-const-false-skip", &tla_skip, cfg_skip);
    assert_guarded_modes("act_const_false_skip", &dir_skip, 0, &[ok], &[], counts_1);

    // 3. Standalone state-atom control with the identical implication passes on both Init shapes.
    let (tla_st_ne, cfg_st_ne) = spec("", "x = 0", "[]<>(x # 0 => Head(<<>>) = 1)");
    let dir_st_ne = tlx_testkit::TempDir::with_spec("lco-actmix-state-ctrl-ne", &tla_st_ne, cfg_st_ne);
    assert_guarded_modes("state_ctrl_nonempty", &dir_st_ne, 0, &[ok], &[], counts_1);

    let (tla_st_em, cfg_st_em) = spec("", r"x \in {}", "[]<>(x # 0 => Head(<<>>) = 1)");
    let dir_st_em = tlx_testkit::TempDir::with_spec("lco-actmix-state-ctrl-em", &tla_st_em, cfg_st_em);
    assert_guarded_modes("state_ctrl_empty", &dir_st_em, 0, &[ok], &[], None);
}
