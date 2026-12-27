//! PROPERTY decomposition into BFS-checked initial predicates, invariants,
//! action properties and liveness obligations (SpecProcessor.processConfigProps):
//! non-temporal operators, LET scopes, lazy arguments and empty-state-evaluable
//! `\A` bounds, across compatibility (`-tlc`) and default modes and every
//! executor.

use std::path::Path;
use std::time::{Duration, Instant};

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

fn assert_modes_within(label: &str, dir: &Path, expected_code: i32, expected_text: &str, limit: Duration) {
    for &(mode, args, envs) in MODES {
        let started = Instant::now();
        let out = check(dir, args, envs);
        let elapsed = started.elapsed();
        assert_eq!(out.code, expected_code, "{label} ({mode}): unexpected exit code\n{}", out.text());
        assert!(out.text().contains(expected_text), "{label} ({mode}): missing {expected_text:?}\n{}", out.text());
        assert!(elapsed < limit, "{label} ({mode}) took {elapsed:?} (limit {limit:?})\n{}", out.text());
    }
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

const BIG_LITERAL: &str = "TLC can't handle a number this big.";
const REAL_LITERAL: &str = "TLC can't handle real numbers.";

fn assert_literal_case(label: &str, tla: &str, cfg: &str, code: i32, text: &str) {
    let dir = tlx_testkit::TempDir::with_spec(&format!("pc-lit-{label}"), tla, cfg);
    assert_modes(label, &dir, code, text);
}

fn literal_spec(body: &str) -> String {
    format!("---- MODULE P ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = x\n{body}\n====\n")
}

#[test]
fn out_of_range_literal_precedes_invariant_property_assume_and_cfg_errors() {
    let big_msg = format!("{BIG_LITERAL}\n2147483648");
    let cases: &[(&str, String, &str)] = &[
        ("inv_false", literal_spec("Big == 2147483648\nInv == FALSE"), "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
        ("prop_false", literal_spec("Big == 2147483648\nProp == FALSE"), "INIT Init\nNEXT Next\nPROPERTY Prop\n"),
        ("prop_false_conjunct", literal_spec("Big == 2147483648\nProp == [](x >= 0) /\\ FALSE"), "INIT Init\nNEXT Next\nPROPERTY Prop\n"),
        ("prop_liveness_head", literal_spec("Big == 2147483648\nProp == <>(Head(<<>>) = 1)"), "INIT Init\nNEXT Next\nPROPERTY Prop\n"),
        ("assume_false", literal_spec("Big == 2147483648\nASSUME FALSE"), "INIT Init\nNEXT Next\n"),
        (
            "missing_constant",
            "---- MODULE P ----\nEXTENDS Integers\nCONSTANT K\nVARIABLE x\nInit == x = 0\nNext == x' = x\nBig == 2147483648\n====\n"
                .to_string(),
            "INIT Init\nNEXT Next\n",
        ),
        ("prop_liveness_comparison", literal_spec("Prop == <>(1 < 2147483648)"), "INIT Init\nNEXT Next\nPROPERTY Prop\n"),
    ];
    for (label, tla, cfg) in cases {
        assert_literal_case(label, tla, cfg, 255, &big_msg);
    }
}

#[test]
fn literal_boundaries_and_radix_forms_match_tlc_ranges() {
    let ok_spec = "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 2147483647\nNext == x' = x\nInv == x = 2147483647\n====\n";
    assert_literal_case(
        "i32_max_ok",
        ok_spec,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        0,
        "Model checking completed. No error has been found.",
    );

    let neg_ok =
        "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0 /\\ -2147483647 - 1 < 0\n====\n";
    assert_literal_case(
        "negated_min_ok",
        neg_ok,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        0,
        "Model checking completed. No error has been found.",
    );

    let neg_bad = "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == 1 < -2147483648\n====\n";
    assert_literal_case(
        "negated_min_operand_bad",
        neg_bad,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        255,
        &format!("{BIG_LITERAL}\n2147483648"),
    );

    for (label, literal) in
        [("hex_over_i32", "\\h80000000"), ("octal_over_i32", "\\o20000000000"), ("binary_over_i32", "\\b10000000000000000000000000000000")]
    {
        let tla = format!("---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = {literal}\nNext == x' = x\n====\n");
        assert_literal_case(label, &tla, "INIT Init\nNEXT Next\n", 255, &format!("{BIG_LITERAL}\n2147483648"));
    }

    let huge = "9999999999999999999999999999999999999999";
    let huge_tla = format!("---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = {huge}\nNext == x' = x\n====\n");
    assert_literal_case("decimal_over_i128", &huge_tla, "INIT Init\nNEXT Next\n", 255, &format!("{BIG_LITERAL}\n{huge}"));

    let huge_radix = "\\h80000000000000000000000000000000";
    let huge_radix_tla = format!("---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = {huge_radix}\nNext == x' = x\n====\n");
    assert_literal_case(
        "hex_over_i128",
        &huge_radix_tla,
        "INIT Init\nNEXT Next\n",
        255,
        &format!("{BIG_LITERAL}\n170141183460469231731687303715884105728"),
    );
}

#[test]
fn literal_audit_walks_inner_modules_instances_and_theorems() {
    let big_msg = format!("{BIG_LITERAL}\n2147483648");
    let inner = "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\n---- MODULE Inner ----\nBIG == 2147483648\n====\n====\n";
    assert_literal_case("uninstantiated_inner_module", inner, "INIT Init\nNEXT Next\n", 255, &big_msg);

    let p = "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nI == INSTANCE Other\n====\n";
    let other = "---- MODULE Other ----\nEXTENDS Integers\nBIG == 2147483648\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("pc-lit-instance-module", p, "INIT Init\nNEXT Next\n");
    dir.write("Other.tla", other);
    assert_modes("instance_module", &dir, 255, &big_msg);

    let theorem = "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nTHEOREM 1 < 2147483648\n====\n";
    assert_literal_case("theorem_statement", theorem, "INIT Init\nNEXT Next\n", 255, &big_msg);

    let named_theorem =
        "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nTHEOREM BigThm == 1 < 2147483648\n====\n";
    assert_literal_case("named_theorem_statement", named_theorem, "INIT Init\nNEXT Next\n", 255, &big_msg);
}

#[test]
fn real_literal_rejection_precedes_formula_classification() {
    let real_msg = format!("{REAL_LITERAL}\n1.5");
    let inv_false = literal_spec("Real == 1.5\nInv == FALSE");
    assert_literal_case("real_inv_false", &inv_false, "INIT Init\nNEXT Next\nINVARIANT Inv\n", 151, &real_msg);

    let prop_false = literal_spec("Real == 1.5\nProp == FALSE");
    assert_literal_case("real_prop_false", &prop_false, "INIT Init\nNEXT Next\nPROPERTY Prop\n", 151, &real_msg);

    let nested = "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = CASE x = 0 -> IF FALSE THEN 1.5 ELSE 0 [] OTHER -> 0\n====\n";
    assert_literal_case("real_nested_case", nested, "INIT Init\nNEXT Next\n", 151, &real_msg);
}

#[test]
fn literal_audit_visits_nested_expression_forms_and_repairs_cleanly() {
    let big_msg = format!("{BIG_LITERAL}\n2147483648");
    let bad_forms = [
        ("let_body", "Unused == LET y == 2147483648 IN y"),
        ("case_arm", "Unused == CASE x = 0 -> 2147483648 [] OTHER -> 0"),
        ("record_field", "Unused == [a |-> 2147483648]"),
        ("set_quantifier_bound", "Unused == \\A i \\in {2147483648} : TRUE"),
        ("except_value", "R == [a |-> 0]\nUnused == [R EXCEPT !.a = 2147483648]"),
        ("function_body", "Unused == [i \\in {1} |-> 2147483648]"),
        ("tuple_element", "Unused == <<0, {2147483648}>>"),
    ];
    for (label, body) in bad_forms {
        let tla = literal_spec(body);
        assert_literal_case(label, &tla, "INIT Init\nNEXT Next\n", 255, &big_msg);
    }

    // Repairing every literal to the in-range boundary passes.
    let repaired = literal_spec(
        "Unused1 == LET y == 2147483647 IN y\nUnused2 == CASE x = 0 -> 2147483647 [] OTHER -> 0\nUnused3 == [a |-> 2147483647]\nUnused4 == \\A i \\in {2147483647} : TRUE\nUnused5 == <<0, {2147483647}>>",
    );
    assert_literal_case("repaired_nested", &repaired, "INIT Init\nNEXT Next\n", 0, "Model checking completed. No error has been found.");
}

#[test]
fn large_and_nested_constant_quantifiers_check_cleanly() {
    let cases: &[(&str, &str, &str)] = &[
        ("scale-40000", "", r"\A i \in 1..40000 : [](x # i)"),
        ("scale-4m-product", "", r"\A i \in 1..300 : \A j \in 1..300 : \A k \in 1..50 : [](x # i + j + k)"),
        ("scale-helper", "Helper(a, b) == [](x # a) /\\ []<>(x >= 0)", r"\A i \in 1..300, j \in 1..300 : Helper(i, j)"),
        ("scale-deep-dependent", "", r"\A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : [](x >= 0)"),
    ];
    for &(label, extra, prop) in cases {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, cfg);
        assert_modes_within(label, &dir, 0, "Model checking completed. No error has been found.", Duration::from_secs(10));
    }

    // The deep dependent chain stays an invariant (not a giant liveness
    // tableau): a violated state predicate still reports the invariant error.
    let (tla, cfg) = spec("", "x = -1", r"\A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : [](x >= 0)");
    let dir = tlx_testkit::TempDir::with_spec("pc-deep-dependent-inv", &tla, cfg);
    assert_modes_within("deep_dependent_invariant", &dir, 12, "Error: Invariant", Duration::from_secs(10));
}

#[test]
fn spine_observing_constant_quantifiers_preserve_rejections_and_controls() {
    // A bound variable read directly on the classification spine still probes
    // its concrete values and rejects a false element.
    for (label, extra, prop, expected_name) in [
        ("spine-direct", "", r"[](x >= 0) /\ (\A b \in {TRUE, FALSE} : b)", "b"),
        ("spine-let", "", r"[](x >= 0) /\ (\A a \in {1}, b \in {TRUE, FALSE} : (LET K(v) == v IN K(b)))", "b"),
        ("spine-helper-arg", "Wrap(v) == v", r"[](x >= 0) /\ (\A b \in {TRUE, FALSE} : Wrap(b))", "b"),
    ] {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, cfg);
        let msg = format!("Error: The spec is trivially false because {expected_name} is false.");
        assert_modes(label, &dir, 151, &msg);
    }

    // Constant empty dependent domains remain startup tautologies through
    // both direct nesting and a parameterized helper operator.
    for (extra, prop) in
        [("", r"\A S \in {{1}, {}} : \A y \in S : [](x = y)"), ("Check(S) == \\A y \\in S : [](x = y)", r"\A S \in {{1}, {}} : Check(S)")]
    {
        let (tla, cfg) = spec(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec("pc-empty-dependent", &tla, cfg);
        assert_modes("empty_dependent", &dir, 77, "Error: Temporal formula is a tautology (its negation is unsatisfiable).");
    }

    // A compound constant quantifier body is checked on initial states, while
    // a true element probe drops the quantifier entirely.
    let (tla, cfg) = spec("", "x = 0", r"[](x >= 0) /\ (\A i \in 1..3 : (i < 3))");
    let dir = tlx_testkit::TempDir::with_spec("pc-compound-quant", &tla, cfg);
    assert_modes("compound_quant", &dir, 13, "is violated by the initial state:");

    let (tla, cfg) = spec("", "x = 0", r"[](x >= 0) /\ (\A b \in {TRUE} : b)");
    let dir = tlx_testkit::TempDir::with_spec("pc-true-quant", &tla, cfg);
    assert_modes("true_quant_dropped", &dir, 0, "Model checking completed. No error has been found.");

    // Labelled bodies stay opaque to binder probing and classification.
    let (tla, cfg) = spec("", "x = 0", r"[](x >= 0) /\ (\A i \in 1..3 : (L(i) :: FALSE))");
    let dir = tlx_testkit::TempDir::with_spec("pc-labelled-forall-false", &tla, cfg);
    assert_modes("labelled_forall_false", &dir, 13, "is violated by the initial state:");

    let (tla, cfg) = spec("", "x = 0", r"\A i \in 1..3 : (L(i) :: [](x = i))");
    let dir = tlx_testkit::TempDir::with_spec("pc-labelled-forall-always", &tla, cfg);
    assert_modes("labelled_forall_always", &dir, 12, "Error: Temporal property Prop was violated.");
}

#[test]
fn captured_let_binders_and_deferred_domains_are_preserved() {
    // A quantifier binder captured through a stripped LET definition keeps its
    // wrapper; evaluation must not report an unbound local and must check both
    // passing and failing initial states.
    for (label, init, code, text) in [
        ("let-capture-pass", "x = 0", 0, "Model checking completed. No error has been found."),
        ("let-capture-fail", "x = 1", 12, "is violated by the initial state:"),
    ] {
        let (tla, cfg) = spec("", init, r"\A i \in 1..3 : LET K == i IN [](x # K)");
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, cfg);
        assert_modes(label, &dir, code, text);
    }

    // A dependent empty domain reached through a LAMBDA captured by an
    // operator parameter is still a startup tautology.
    let (tla, cfg) = spec("Check(F(_)) == \\A j \\in F(0) : [](x = j)", "x = 0", r"\A S \in {{1}, {}} : Check(LAMBDA a : S)");
    let dir = tlx_testkit::TempDir::with_spec("pc-param-captured-domain", &tla, cfg);
    assert_modes("param_captured_domain", &dir, 77, "Error: Temporal formula is a tautology (its negation is unsatisfiable).");

    // A domain that becomes empty beyond the probe budget is still rejected at
    // startup by the deferred validation pass within the default growth limit.
    let (tla, cfg) = spec("", "x = 0", r"\A i \in 1..200000 : \A j \in 1..(IF i = 200000 THEN 0 ELSE 1) : [](x >= 0)");
    let dir = tlx_testkit::TempDir::with_spec("pc-deferred-empty-domain", &tla, cfg);
    assert_modes_within(
        "deferred_empty_domain",
        &dir,
        77,
        "Error: Temporal formula is a tautology (its negation is unsatisfiable).",
        Duration::from_secs(10),
    );

    // A LAMBDA captured by an operator parameter through a lazy argument still
    // reaches its dependent bound domain.
    let (tla, cfg) =
        spec("Over(D) == \\A j \\in D : [](x = j)\nCheck(F(_)) == Over(F(0))", "x = 0", r"\A S \in {{1}, {}} : Check(LAMBDA a : S)");
    let dir = tlx_testkit::TempDir::with_spec("pc-lazy-param-captured-domain", &tla, cfg);
    assert_modes("lazy_param_captured_domain", &dir, 77, "Error: Temporal formula is a tautology (its negation is unsatisfiable).");
}

#[test]
fn deferred_checks_survive_an_exhausted_prefix_conjunct() {
    let prefix = r"\A i \in 1..10000 : \A j \in {i} : [](x >= 0)";

    // A false Boolean binder in an independent conjunct after the budget was
    // exhausted still raises SpecTrivial.
    let prop = format!("({prefix}) /\\ (\\A b \\in {{FALSE}} : b)");
    let (tla, cfg) = spec("", "x = 0", &prop);
    let dir = tlx_testkit::TempDir::with_spec("pc-exhausted-false-binder", &tla, cfg);
    assert_modes("exhausted_false_binder", &dir, 151, "Error: The spec is trivially false because b is false.");

    // A dependent invariant in an independent conjunct after the budget was
    // exhausted still classifies as an invariant and is checked before a
    // deadlocking Next.
    let prop = format!("({prefix}) /\\ (\\A S \\in {{{{0}}, {{1}}}} : \\A y \\in S : [](x = y))");
    let tla = format!("---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x = 1 /\\ x' = 0\nProp == {prop}\n====\n");
    let dir = tlx_testkit::TempDir::with_spec("pc-exhausted-dependent-inv", &tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n");
    assert_modes("exhausted_dependent_invariant", &dir, 12, "Error: Invariant");
}

#[test]
fn domain_fuel_incomplete_controls_preserve_verdicts() {
    for n in [20usize, 200_000] {
        // An empty set-comprehension domain must reject at startup rather than
        // being mistaken for a state-dependent bound after fuel exhaustion.
        let (tla, cfg) = spec("", "x = 0", &format!(r"[](x >= 0) /\ (\A j \in {{k \in 1..{n} : k + 1 < 1}} : FALSE)"));
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-fuel-empty-{n}"), &tla, cfg);
        assert_modes_within(
            &format!("fuel_empty_{n}"),
            &dir,
            77,
            "Error: Temporal formula is a tautology (its negation is unsatisfiable).",
            Duration::from_secs(10),
        );

        // A nonempty set-comprehension domain stays an invariant, checked on
        // the initial state before the deadlocking Next.
        let tla = format!(
            "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x = 1 /\\ x' = 0\nProp == \\A j \\in {{k \\in 1..{n} : k + 1 = 2}} : [](x = j)\n====\n"
        );
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-fuel-inv-{n}"), &tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n");
        assert_modes_within(&format!("fuel_invariant_{n}"), &dir, 12, "Error: Invariant", Duration::from_secs(10));
    }
}

#[test]
fn post_cap_spec_trivial_conjuncts_reject_on_empty_init() {
    let prefix = r"\A i \in 1..20000 : \A j \in {i} : [](x >= 0)";
    // Mix constant and state-dependent inner bounds so normal mode cannot
    // descend into the inner quantifier; deferred validation must itself
    // reject literal FALSE, boolean CONSTANT F = FALSE, and 0-ary F == FALSE.
    let cases: &[(&str, &str, &str, &str, &str)] = &[
        ("post-cap-false-lit", "", "", r"\A a \in {1, 2} : \A b \in (IF a = 1 THEN {1} ELSE {x}) : FALSE", "FALSE"),
        (
            "post-cap-false-const",
            "CONSTANT F\n",
            "CONSTANT F = FALSE\n",
            r"\A a \in {1, 2} : \A b \in (IF a = 1 THEN {1} ELSE {x}) : F",
            "F",
        ),
        ("post-cap-false-def", "F == FALSE\n", "", r"\A a \in {1, 2} : \A b \in (IF a = 1 THEN {1} ELSE {x}) : F", "F"),
        (
            "post-cap-late-index-false",
            "Wrap(v) == v\nF == FALSE\n",
            "",
            r"\A k \in 1..20000 : \A b \in (IF k = 19999 THEN {1} ELSE {x}) : Wrap(F)",
            "F",
        ),
    ];
    for &(label, decls, cfg_extra, tail, expected_name) in cases {
        let tla = format!(
            "---- MODULE P ----\nEXTENDS Integers\n{decls}VARIABLE x\nInit == x \\in {{}}\nNext == x' = x\nProp == ({prefix}) /\\ ({tail})\n====\n"
        );
        let cfg = format!("{cfg_extra}INIT Init\nNEXT Next\nPROPERTY Prop\n");
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, &cfg);
        let msg = format!("Error: The spec is trivially false because {expected_name} is false.");
        assert_modes(label, &dir, 151, &msg);
    }

    // Positive controls: TRUE / CONSTANT T = TRUE / 0-ary T == TRUE pass on empty Init.
    for (label, decls, cfg_extra, atom) in [
        ("post-cap-true-lit", "", "", "TRUE"),
        ("post-cap-true-const", "CONSTANT T\n", "CONSTANT T = TRUE\n", "T"),
        ("post-cap-true-def", "T == TRUE\n", "", "T"),
    ] {
        let tla = format!(
            "---- MODULE P ----\nEXTENDS Integers\n{decls}VARIABLE x\nInit == x \\in {{}}\nNext == x' = x\nProp == ({prefix}) /\\ (\\A a \\in {{1, 2}} : \\A b \\in (IF a = 1 THEN {{1}} ELSE {{x}}) : {atom})\n====\n"
        );
        let cfg = format!("{cfg_extra}INIT Init\nNEXT Next\nPROPERTY Prop\n");
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, &cfg);
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }
}

#[test]
fn failing_property_forall_domains_defer_to_leaf_with_tuple_exceptions() {
    let spec_seq = |extra: &str, init: &str, prop: &str| {
        format!(
            "---- MODULE P ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == {init}\nNext == x' = x\n{extra}\nProp == {prop}\n====\n"
        )
    };
    let cases: &[(&str, &str, &str)] = &[
        ("direct-tuple-index", "", r"\A q \in {<<1>>[2]} : q = 0"),
        ("direct-div0", "", r"\A j \in {1 \div 0} : x # j"),
        ("direct-head-empty", "", r"\A q \in Head(<<>>) : q = 0"),
        ("direct-head-in-set", "", r"\A q \in {Head(<<>>), x} : q = 0"),
        ("direct-head-in-set-rev", "", r"\A q \in {x, Head(<<>>)} : q = 0"),
        ("direct-nat", "", r"\A j \in Nat : x # j"),
        ("direct-nonset", "", r"\A j \in 42 : x # j"),
        ("direct-choose-empty", "", r"\A j \in {CHOOSE y \in {} : TRUE} : x # j"),
        ("direct-empty-then-tuple-index", "", r"\A a \in {}, j \in {<<1>>[2]} : x # j"),
        ("direct-tuple-index-then-empty", "", r"\A j \in {<<1>>[2]}, a \in {} : x # j"),
        ("direct-let-tuple-index", "", r"\A j \in {k \in 1..2 : LET G == k IN (<<1>>[2]) = G} : x # j"),
        ("direct-multi-binder", "", r"\A q, r \in {<<1>>[2]} : q = r"),
        ("direct-helper", "Wrap(s) == \\A q \\in {<<1>>[2]} : q = s", r"Wrap(0)"),
        ("direct-let-wrapped", "", r"LET W == \A q \in {<<1>>[2]} : q = 0 IN W"),
        ("direct-exists", "", r"\E q \in {<<1>>[2]} : q = 0"),
        ("box-forall-head", "", r"[](\A q \in Head(<<>>) : q = 0)"),
        ("postcap-tuple-index", "", r"\A i \in 1..20000 : \A j \in (IF i = 19999 THEN {<<1>>[2]} ELSE {1}) : x # j"),
        ("postcap-zero-based-range", "", r"\A i \in 0..19999 : \A j \in (IF i = 19998 THEN {<<1>>[2]} ELSE {1}) : x # j"),
        ("postcap-div0", "", r"\A i \in 1..20000 : \A j \in (IF i = 19999 THEN {1 \div 0} ELSE {1}) : x # j"),
        ("postcap-head", "", r"\A i \in 1..20000 : \A j \in (IF i = 19999 THEN {Head(<<>>)} ELSE {1}) : x # j"),
        ("postcap-nat", "", r"\A i \in 1..20000 : \A j \in (IF i = 19999 THEN Nat ELSE {1}) : x # j"),
        ("postcap-nonset", "", r"\A i \in 1..20000 : \A j \in (IF i = 19999 THEN 42 ELSE {1}) : x # j"),
    ];

    for &(label, extra, prop) in cases {
        // State-level quantifier: empty Init never evaluates the leaf.
        let tla = spec_seq(extra, r"x \in {}", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}-empty"), &tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n");
        assert_modes(&format!("{label}-empty"), &dir, 0, "Model checking completed. No error has been found.");

        // A failing INVARIANT is checked before the initial property leaf.
        let tla = spec_seq(&format!("Inv == x = 1\n{extra}"), "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}-inv"), &tla, "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n");
        assert_modes(&format!("{label}-inv"), &dir, 12, "Error: Invariant Inv is violated by the initial state:");

        // With a valid initial state the deferred leaf evaluates and fails.
        let tla = spec_seq(extra, "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}-state"), &tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n");
        assert_modes(&format!("{label}-state"), &dir, 75, "Error:");
    }

    // Temporal bodies still fail at startup through liveness translation,
    // even when Init produces no states.
    for (label, prop) in [
        ("temporal-forall-tuple-index", r"\A q \in {<<1>>[2]} : [](q = 0)"),
        ("temporal-forall-head", r"\A q \in Head(<<>>) : [](q = 0)"),
        ("temporal-forall-nat", r"\A j \in Nat : [](x # j)"),
        ("temporal-forall-nonset", r"\A j \in 42 : [](x # j)"),
        ("temporal-forall-div0-eventually", r"\A j \in {1 \div 0} : <>(x = j)"),
        ("temporal-forall-leads-to", r"\A j \in {1 \div 0} : (x = j) ~> (x = j + 1)"),
        ("temporal-postcap-tuple-index", r"\A i \in 1..20000 : \A j \in (IF i = 19999 THEN {<<1>>[2]} ELSE {1}) : [](x # j)"),
    ] {
        let tla = spec_seq("", r"x \in {}", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n");
        assert_modes(label, &dir, 75, "Error:");
    }

    // Non-empty closed constant tuple-binder mismatches fail at startup even
    // with empty Init, while an empty sibling bound reports the tautology first.
    for (label, prop) in [
        ("tuple-arity", r"\A <<a, b>> \in {1} : x # a"),
        ("tuple-stream", r"\A <<a, b>> \in SUBSET {1} : x # a"),
        ("tuple-postcap", r"\A i \in 1..20000 : \A <<a, b>> \in (IF i = 19999 THEN {1} ELSE {<<1, 2>>}) : x # a"),
    ] {
        let tla = spec_seq("", r"x \in {}", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n");
        assert_modes(label, &dir, 75, "Error:");
    }
    for (label, prop) in
        [("tuple-then-empty", r"\A <<a, b>> \in {1}, c \in {} : x # a"), ("empty-then-tuple", r"\A c \in {}, <<a, b>> \in {1} : x # a")]
    {
        let tla = spec_seq("", r"x \in {}", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n");
        assert_modes(label, &dir, 77, "Error: Temporal formula is a tautology (its negation is unsatisfiable).");
    }

    // Genuinely state-dependent domains must stay runtime quantifiers and pass on empty Init.
    for (label, prop) in [
        ("state-div-x", r"\A j \in {1 \div x} : x # j"),
        ("state-x-then-div0", r"\A a \in {x}, j \in {1 \div 0} : x # j"),
        ("state-postcap-div-x", r"\A i \in 1..20000 : \A j \in (IF i = 19999 THEN {1 \div x} ELSE {1}) : x # j"),
    ] {
        let tla = spec_seq("", r"x \in {}", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n");
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }
}

#[test]
fn variable_free_post_cap_all_true_quantifier_exits_zero() {
    let varfree_tla = |prop: &str| format!("---- MODULE P ----\nEXTENDS Integers\nSpec == TRUE /\\ [][TRUE]_<<>>\nProp == {prop}\n====\n");
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";

    // Both plain constant Prop and non-constant-level (LET u == []TRUE IN ...)
    // variable-free Prop (which bypasses `tlc_has_value` and exercises
    // `handle_forall` + `validate_aborted_forall`) exit 0.
    for (label, prop) in [
        ("varfree-all-true", r"\A i \in 1..20000 : \A b \in (IF i > 0 THEN {TRUE} ELSE {FALSE}) : b"),
        ("varfree-all-true-let-box", r"\A i \in 1..20000 : \A b \in (IF i > 0 THEN {TRUE} ELSE {FALSE}) : (LET u == []TRUE IN b)"),
        (
            "varfree-after-exhausted-prefix",
            r"(\A i \in 1..20000 : \A b \in (IF i > 0 THEN {TRUE} ELSE {FALSE}) : (LET u == []TRUE IN b)) /\ (\A j \in 1..10 : \A c \in (IF j > 0 THEN {TRUE} ELSE {FALSE}) : c)",
        ),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &varfree_tla(prop), cfg);
        assert_modes(label, &dir, 0, "Model checking completed. No error has been found.");
    }

    // Negative controls: a late non-Boolean element still requires state checking
    // (missing INIT, exit 151), and a late FALSE raises SpecTrivial (exit 151).
    let nonbool = r"\A i \in 1..20000 : \A b \in (IF i = 20000 THEN {1} ELSE {TRUE}) : (LET u == []TRUE IN b)";
    let dir = tlx_testkit::TempDir::with_spec("pc-varfree-late-nonbool", &varfree_tla(nonbool), cfg);
    assert_modes("varfree_late_nonbool", &dir, 151, "Error:");

    let late_false = r"\A i \in 1..20000 : \A b \in (IF i = 20000 THEN {FALSE} ELSE {TRUE}) : (LET u == []TRUE IN b)";
    let dir = tlx_testkit::TempDir::with_spec("pc-varfree-late-false", &varfree_tla(late_false), cfg);
    assert_modes("varfree_late_false", &dir, 151, "Error: The spec is trivially false because b is false.");
}

#[test]
fn streamed_validation_rejects_late_empty_domain_above_growth_limit() {
    for (label, prop) in [
        ("above-growth-pair", r"\A a, b \in 1..1001 : \A k \in (IF a = 1001 /\ b = 1001 THEN {} ELSE {1}) : [](x # k)"),
        ("above-growth-nested", r"\A a \in 1..1001 : \A b \in 1..1001 : \A k \in (IF a = 1001 /\ b = 1001 THEN {} ELSE {1}) : [](x # k)"),
    ] {
        let (tla, cfg) = spec("", "x = 0", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, cfg);
        assert_modes_within(
            label,
            &dir,
            77,
            "Error: Temporal formula is a tautology (its negation is unsatisfiable).",
            Duration::from_secs(30),
        );
    }
}

#[test]
fn nested_dependent_interval_ranges_reuse_validated_prefixes() {
    // Reviewer regressions: 2,001,000 raw `(i, j)` bindings with only 2,000
    // unique `j` values — direct, right-growing, helper-wrapped, and multi-bound.
    for (label, extra, prop) in [
        ("triangle-empty", "", r"\A i \in 1..2000 : \A j \in 1..i : \A k \in (IF j = 2000 THEN {} ELSE {j}) : x # k"),
        ("triangle-right-empty", "", r"\A i \in 1..2000 : \A j \in (2001 - i)..2000 : \A k \in (IF j = 1 THEN {} ELSE {j}) : x # k"),
        (
            "triangle-helper-empty",
            "Check(v) == \\A k \\in (IF v = 2000 THEN {} ELSE {v}) : x # k\n",
            r"\A i \in 1..2000 : \A j \in 1..i : Check(j)",
        ),
        (
            "triangle-multibound-empty",
            "",
            r"\A i \in 1..2000 : \A a \in {1, 2}, j \in 1..i : \A k \in (IF a = 2 /\ j = 2000 THEN {} ELSE {j}) : x # k",
        ),
    ] {
        let (tla, cfg) = spec(extra, r"x \in {}", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("pc-{label}"), &tla, cfg);
        assert_modes_within(
            label,
            &dir,
            77,
            "Error: Temporal formula is a tautology (its negation is unsatisfiable).",
            Duration::from_secs(10),
        );
    }

    // Valid nested dependent invariant preserves its invariant classification
    // instead of falling back to liveness expansion.
    let (tla, cfg) = spec("", "x = 0", r"\A i \in 1..2000 : \A j \in 1..i : \A k \in {j} : [](x # k)");
    let dir = tlx_testkit::TempDir::with_spec("pc-triangle-inv-ok", &tla, cfg);
    assert_modes_within("triangle_inv_ok", &dir, 0, "Model checking completed. No error has been found.", Duration::from_secs(10));

    let (tla, cfg) = spec("", "x = 2000", r"\A i \in 1..2000 : \A j \in 1..i : \A k \in {j} : [](x # k)");
    let dir = tlx_testkit::TempDir::with_spec("pc-triangle-inv-violated", &tla, cfg);
    assert_modes_within("triangle_inv_violated", &dir, 12, "Error: Invariant", Duration::from_secs(10));

    // Outer-variable dependency in the body prevents false cross-`i` prefix
    // reuse and still completes across full `1..2000` nested domains.
    let (tla, cfg) = spec("", r"x \in {}", r"\A i \in 1..2000 : \A j \in 1..i : \A k \in (IF i = 2000 /\ j = 1 THEN {} ELSE {j}) : x # k");
    let dir = tlx_testkit::TempDir::with_spec("pc-triangle-outer-dep-taut", &tla, cfg);
    assert_modes_within(
        "triangle_outer_dep_taut",
        &dir,
        77,
        "Error: Temporal formula is a tautology (its negation is unsatisfiable).",
        Duration::from_secs(30),
    );

    let (tla, cfg) = spec("", "x = 0", r"\A i \in 1..2000 : \A j \in 1..i : \A k \in {i + j} : [](x # k)");
    let dir = tlx_testkit::TempDir::with_spec("pc-triangle-outer-dep-inv", &tla, cfg);
    assert_modes_within("triangle_outer_dep_inv", &dir, 0, "Model checking completed. No error has been found.", Duration::from_secs(30));
}
