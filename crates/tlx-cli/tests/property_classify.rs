//! PROPERTY decomposition into BFS-checked initial predicates, invariants,
//! action properties and liveness obligations (SpecProcessor.processConfigProps):
//! non-temporal operators, LET scopes, lazy arguments and empty-state-evaluable
//! `\A` bounds, across compatibility (`-tlc`) and default modes and every
//! executor.

use std::path::Path;
use std::time::Duration;

use tlx_testkit::cli::Run;

/// Every execution mode the classification is shared across.
const MODES: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("tlc-interp", &["-tlc", "-interp"], &[]),
    ("tlc-compile", &["-tlc", "-compile"], &[]),
    ("default-interp", &["-interp"], &[]),
    ("default-compile", &["-compile"], &[]),
    ("paranoid-compile", &["-compile"], &[("TLX_PARANOID", "1")]),
];

fn check(dir: &Path, args: &[&str], envs: &[(&str, &str)]) -> Run {
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.check("P.tla").args(args).envs(envs.iter().copied()).dir(dir).timeout(Duration::from_secs(60));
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
    let tla = format!("---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == {init}\nNext == x' = x\n{extra}\nProp == {prop}\n====\n");
    (tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n")
}

fn assert_trivial_false(label: &str, extra: &str, prop: &str, expected_name: &str) {
    let (tla, cfg) = spec(extra, "x = 0", prop);
    let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, cfg);
    let msg = format!("Error: The spec is trivially false because {expected_name} is false.");
    assert_modes(label, &dir, 151, &msg);
}

#[test]
fn non_temporal_operators_and_let_scopes_exit_151() {
    let cases: &[(&str, &str, &str, &str)] = &[
        ("never_false", "Never(v) == FALSE", "Never(x)", "FALSE"),
        ("let_param_false", "", "LET N(v) == FALSE IN N(x)", "FALSE"),
        ("never_let_false", "Never(v) == LET y == v IN FALSE", "Never(x)", "FALSE"),
        ("pick_false", "Pick(a, b) == b", "Pick(x, FALSE)", "FALSE"),
        ("pick_nested", "Pick(a, b) == b", "Pick(x, Pick(x, FALSE))", "FALSE"),
        ("pick_const_false", "Pick(a, b) == b\nBoolConstFalse == FALSE", "Pick(x, BoolConstFalse)", "BoolConstFalse"),
    ];
    for &(label, extra, prop, expected_name) in cases {
        assert_trivial_false(label, extra, prop, expected_name);
    }
}

#[test]
fn forall_empty_state_bounds_detect_false_and_empty() {
    let (tla, cfg) = spec("", "x = 0", r"\A q \in {IF FALSE THEN x ELSE 1} : FALSE");
    let dir = tlx_testkit::TempDir::with_spec("pc-forall-branch-false", &tla, cfg);
    assert_modes("forall_branch_false", &dir, 151, "Error: The spec is trivially false because FALSE is false.");

    let (tla, cfg) = spec("", "x = 0", r"\A q \in ({IF FALSE THEN x ELSE 1} \ {1}) : FALSE");
    let dir = tlx_testkit::TempDir::with_spec("pc-forall-branch-empty", &tla, cfg);
    assert_modes("forall_branch_empty", &dir, 77, "Error: Temporal formula is a tautology (its negation is unsatisfiable).");
}

#[test]
fn quantifier_binder_values_and_perturbed_helper_chains_exit_151() {
    let cases: &[(&str, &str, &str, &str)] = &[
        ("multi_binder", "Pick(a, b) == b", r"\A a \in {1, 2}, b \in {IF FALSE THEN x ELSE 3} : Pick(a + b, FALSE)", "FALSE"),
        ("tuple_binder", "Never(v) == FALSE", r"\A <<a, b>> \in {<<1, IF FALSE THEN x ELSE 2>>} : Never(a)", "FALSE"),
        ("nested_chain_literal", "G(p, q) == p\nF(a, b, c) == G(c, a)", "F(x, x + 1, FALSE)", "FALSE"),
        (
            "nested_chain_const_def",
            "BoolConstFalse == FALSE\nG(p, q) == p\nF(a, b, c) == G(c, a)",
            "F(x, x + 1, BoolConstFalse)",
            "BoolConstFalse",
        ),
    ];
    for &(label, extra, prop, expected_name) in cases {
        assert_trivial_false(label, extra, prop, expected_name);
    }

    // A bound variable evaluated to FALSE is reported by its own name (TLC's
    // quantifier body name in processConfigProps).
    let extra = "";
    let prop = r"[](x >= 0) /\ (\A q \in {FALSE} : q)";
    let (tla, cfg) = spec(extra, "x = 0", prop);
    let dir = tlx_testkit::TempDir::with_spec("pc-bound-local-false", &tla, cfg);
    assert_modes("bound_local_false", &dir, 151, "Error: The spec is trivially false because q is false.");

    let prop = r"[](x >= 0) /\ (\A q \in {TRUE} : q)";
    let (tla, cfg) = spec(extra, "x = 0", prop);
    let dir = tlx_testkit::TempDir::with_spec("pc-bound-local-true", &tla, cfg);
    assert_modes("bound_local_true", &dir, 0, "Model checking completed. No error has been found.");
}

#[test]
fn compound_constant_booleans_are_checked_on_initial_states() {
    // Inside a parameterized operator body TLC holds `1 = 2` as an OpApplNode,
    // not a BoolValue: it is checked on initial states (13 if one exists, 0
    // with no initial states), not rejected as a startup trivial atom.
    let extra = "Never(v) == (1 = 2)";
    let (tla, cfg) = spec(extra, "x = 0", "Never(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-compound-nonempty", &tla, cfg);
    assert_modes("compound_nonempty", &dir, 13, "Error: Property Never is violated by the initial state:");

    let (tla, cfg) = spec(extra, r"x \in {}", "Never(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-compound-empty", &tla, cfg);
    assert_modes("compound_empty", &dir, 0, "Model checking completed. No error has been found.");

    // A compound constant boolean conjunct of a non-constant property is a
    // state predicate, not a startup trivial atom (matches `-tlc`).
    let (tla, cfg) = spec("", "x = 0", "[](x >= 0) /\\ (1 = 2)");
    let dir = tlx_testkit::TempDir::with_spec("pc-compound-conjunct", &tla, cfg);
    assert_modes("compound_conjunct", &dir, 13, "is violated by the initial state:");
}

#[test]
fn top_level_constant_false_property_matches_pinned_tlc() {
    // TLC's processConstantDefns evaluates the 0-ary constant-level PROPERTY
    // definition `Prop == (1 = 2)` to a BoolValue false before
    // processConfigProps, rejecting it as EC.TLC_CONFIG_ID_HAS_VALUE (2230)
    // regardless of whether Init has states (verified with tests/deps/tla2tools.jar).
    let (tla, cfg) = spec("", "x = 0", "(1 = 2)");
    let dir = tlx_testkit::TempDir::with_spec("pc-top-eq12", &tla, cfg);
    assert_modes("top_level_eq12", &dir, 151, "Error: The property of Prop is equal to FALSE");

    let (tla, cfg) = spec("", r"x \in {}", "(1 = 2)");
    let dir = tlx_testkit::TempDir::with_spec("pc-top-eq12-empty", &tla, cfg);
    assert_modes("top_level_eq12_empty", &dir, 151, "Error: The property of Prop is equal to FALSE");
}

#[test]
fn failed_forall_bound_probe_does_not_leak_side_effects() {
    // The Ctx::NONE probe of the `\A` bound calls TLCSet(1, 99) and then fails
    // on state variable x. Without `without_effects`, Init's TLCGet(1) would see
    // 99; with restored registers it sees no value and fails at evaluation.
    let tla = "---- MODULE P ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = TLCGet(1)\nNext == x' = x\nProp == \\A q \\in (IF TLCSet(1, 99) THEN {x} ELSE {}) : x = q\n====\n";
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let dir = tlx_testkit::TempDir::with_spec("pc-side-effect", tla, cfg);
    for &(mode, args, envs) in MODES {
        let out = check(&dir, args, envs);
        assert_eq!(out.code, 75, "side_effect ({mode}): unexpected exit code\n{}", out.text());
        assert!(
            out.text().contains("TLCGet(1) was called but no value was set by TLCSet(1, ...)."),
            "side_effect ({mode}): leaked TLCSet into Init\n{}",
            out.text()
        );
    }
}

#[test]
fn mixed_parameterized_operator_splits_invariant_and_liveness() {
    let extra = "Wrap(v) == TRUE /\\ [](v >= 0) /\\ <>(v = 1)";
    // The invariant fails on the initial state (safety exit 12): `[]` became an
    // invariant checked during search, while TRUE was dropped.
    let (tla, cfg) = spec(extra, "x = -1", "Wrap(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-wrap-inv", &tla, cfg);
    for &(mode, args, envs) in MODES {
        let out = check(&dir, args, envs);
        assert_eq!(out.code, 12, "wrap_invariant ({mode}): unexpected exit code\n{}", out.text());
        assert!(out.text().contains("Error: Invariant"), "wrap_invariant ({mode}): {}\n{}", out.text(), out.text());
    }

    // The invariant holds and the liveness conjunct fails as a temporal
    // property (13): the split also kept the `<>` obligation.
    let (tla, cfg) = spec(extra, "x = 0", "Wrap(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-wrap-live", &tla, cfg);
    for &(mode, args, envs) in MODES {
        let out = check(&dir, args, envs);
        assert_eq!(out.code, 13, "wrap_liveness ({mode}): unexpected exit code\n{}", out.text());
        assert!(out.text().contains("Error: Temporal property Prop was violated."), "wrap_liveness ({mode}): {}", out.text());
    }
}

#[test]
fn captured_let_bindings_preserve_invariants_and_operator_arguments() {
    // A LET definition and a parameterized LET operator capturing the lazy
    // argument: the invariant part is lowered with the caller's argument and
    // the callee's own argument expression.
    let extra = "Wrap(v) == LET Y == v\n  K(z) == z\nIN [](K(Y) = 0)";
    let (tla, cfg) = spec(extra, "x = 0", "Wrap(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-let-captured-pass", &tla, cfg);
    assert_modes("let_captured_pass", &dir, 0, "Model checking completed. No error has been found.");

    let (tla, cfg) = spec(extra, "x = 1", "Wrap(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-let-captured-fail", &tla, cfg);
    assert_modes("let_captured_fail", &dir, 12, "Error: Invariant Wrap is violated by the initial state:");

    // Mixed invariant and liveness conjuncts through a capturing LET keep the
    // invariant's safety violation (12 on the initial state).
    let extra = "Wrap(v) == LET Y == v IN [](Y >= 0) /\\ <>(v = 1)";
    let (tla, cfg) = spec(extra, "x = -1", "Wrap(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-let-mixed-inv", &tla, cfg);
    for &(mode, args, envs) in MODES {
        let out = check(&dir, args, envs);
        assert_eq!(out.code, 12, "let_mixed_invariant ({mode}): unexpected exit code\n{}", out.text());
        assert!(
            out.text().contains("Error: Invariant") && out.text().contains("is violated by the initial state:"),
            "let_mixed_invariant ({mode}): {}",
            out.text()
        );
    }

    // With the invariant satisfied, the same LET-wrapped conjunct stays a
    // liveness obligation.
    let (tla, cfg) = spec(extra, "x = 0", "Wrap(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-let-mixed-live", &tla, cfg);
    assert_modes("let_mixed_liveness", &dir, 13, "Error: Temporal property Prop was violated.");
}

#[test]
fn nested_let_parameters_and_function_captures_preserve_invariants() {
    // A callee parameter captured by a nested LET must be carried through
    // inlining (`Y == z` sees `z == 1`), so the invariant is a true state
    // predicate of the caller's argument.
    let extra = "Wrap(v) == LET K(z) == LET Y == z IN Y + v IN [](K(1) = 1)";
    let (tla, cfg) = spec(extra, "x = 0", "Wrap(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-nested-let-pass", &tla, cfg);
    assert_modes("nested_let_pass", &dir, 0, "Model checking completed. No error has been found.");

    let (tla, cfg) = spec(extra, "x = 1", "Wrap(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-nested-let-fail", &tla, cfg);
    assert_modes("nested_let_fail", &dir, 12, "Error: Invariant Wrap is violated by the initial state:");

    // A LET-defined function capturing the lazy argument keeps its invariant
    // classification (FnConstruct lowered with the caller's argument).
    let extra = r"Wrap(v) == LET F[i \in {0}] == v + i IN [](F[0] = 0)";
    let (tla, cfg) = spec(extra, "x = 0", "Wrap(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-let-fn-pass", &tla, cfg);
    assert_modes("let_fn_pass", &dir, 0, "Model checking completed. No error has been found.");

    let (tla, cfg) = spec(extra, "x = 1", "Wrap(x)");
    let dir = tlx_testkit::TempDir::with_spec("pc-let-fn-fail", &tla, cfg);
    assert_modes("let_fn_fail", &dir, 12, "Error: Invariant Wrap is violated by the initial state:");
}

#[test]
fn dependent_quantifier_bounds_preserve_invariant_split() {
    // The inner quantifier's bound depends on the outer quantifier's element
    // `S`; the outer concrete probe resolves it, and the emitted part keeps
    // the invariant classification on the initial state instead of becoming
    // one liveness formula.
    let (tla, cfg) = spec("", "x = 0", r"\A S \in {{0}, {1}} : \A y \in S : [](x = y)");
    let dir = tlx_testkit::TempDir::with_spec("pc-dependent-forall", &tla, cfg);
    for &(mode, args, envs) in MODES {
        let out = check(&dir, args, envs);
        assert_eq!(out.code, 12, "dependent_forall ({mode}): unexpected exit code\n{}", out.text());
        assert!(
            out.text().contains("Error: Invariant")
                && out.text().contains("is violated by the initial state:")
                && !out.text().contains("Temporal property Prop was violated."),
            "dependent_forall ({mode}): {}",
            out.text()
        );
    }
}

#[test]
fn state_dependent_quantifier_domain_stays_a_runtime_quantifier() {
    // With x = {}, the inner domain `S \cap x` is empty only at runtime; the
    // compiler must not descend into the FALSE body and reject the property as
    // trivially false at startup.
    let prop = r"\A S \in {{1}} : \A y \in (S \cap x) : FALSE";
    let (tla, cfg) = spec("", "x = {}", prop);
    let dir = tlx_testkit::TempDir::with_spec("pc-state-domain-empty", &tla, cfg);
    assert_modes("state_domain_empty", &dir, 0, "Model checking completed. No error has been found.");

    // The same runtime quantifier reports the initial-state property violation
    // when x = {1} makes the domain nonempty (TLC exit 13).
    let (tla, cfg) = spec("", "x = {1}", prop);
    let dir = tlx_testkit::TempDir::with_spec("pc-state-domain-fail", &tla, cfg);
    assert_modes("state_domain_fail", &dir, 13, "is violated by the initial state:");
}

#[test]
fn passed_let_operator_argument_keeps_parameter_binding() {
    // Passing the LET operator K as a higher-order argument must carry K's
    // own parameter z through the nested LET definition Y == z.
    let extra = "Check(F(_), v) == [](F(v) = 0)";
    let prop = "LET K(z) == LET Y == z IN Y IN Check(K, x)";
    let (tla, cfg) = spec(extra, "x = 0", prop);
    let dir = tlx_testkit::TempDir::with_spec("pc-let-operator-arg-pass", &tla, cfg);
    assert_modes("let_operator_arg_pass", &dir, 0, "Model checking completed. No error has been found.");

    let (tla, cfg) = spec(extra, "x = 1", prop);
    let dir = tlx_testkit::TempDir::with_spec("pc-let-operator-arg-fail", &tla, cfg);
    assert_modes("let_operator_arg_fail", &dir, 12, "Error: Invariant Check is violated by the initial state:");
}

#[test]
fn dependent_quantifier_through_helper_preserves_invariant_split() {
    let extra = "Check(group) == \\A y \\in group : [](x = y)";
    let prop = r"\A S \in {{0}, {1}} : Check(S)";

    // Next changes x, so a lost invariant split would reach the deadlock
    // (exit 11) instead of reporting the initial invariant violation.
    let tla = format!(
        "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x = 1 /\\ x' = 0\n{extra}\nProp == {prop}\n====\n"
    );
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let dir = tlx_testkit::TempDir::with_spec("pc-dependent-helper-deadlock", &tla, cfg);
    for &(mode, args, envs) in MODES {
        let out = check(&dir, args, envs);
        assert_eq!(out.code, 12, "dependent_helper_deadlock ({mode}): unexpected exit code\n{}", out.text());
        assert!(
            out.text().contains("Error: Invariant")
                && out.text().contains("is violated by the initial state:")
                && !out.text().contains("deadlock"),
            "dependent_helper_deadlock ({mode}): {}",
            out.text()
        );
    }

    // The control graph finishes exploring; the initial invariant violation
    // still wins over the temporal outcome.
    let (tla, cfg) = spec(extra, "x = 0", prop);
    let dir = tlx_testkit::TempDir::with_spec("pc-dependent-helper-control", &tla, cfg);
    assert_modes("dependent_helper_control", &dir, 12, "is violated by the initial state:");
    for &(mode, args, envs) in MODES {
        let out = check(&dir, args, envs);
        assert!(out.text().contains("Error: Invariant"), "dependent_helper_control ({mode}): {}", out.text());
    }
}
