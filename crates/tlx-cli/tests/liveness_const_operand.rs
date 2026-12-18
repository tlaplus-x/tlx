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
