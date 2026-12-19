//! Expressions wrapped in TLA+ labels (`lbl :: e`) remain SANY `LabelNode`
//! leaves during `PROPERTY` classification and `SPECIFICATION` splitting, so
//! labelled constant/temporal/action properties match TLC across compatibility
//! (`-tlc`) and default modes and every executor.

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

fn check(dir: &Path, module: &str, args: &[&str], envs: &[(&str, &str)]) -> Run {
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.check(format!("{module}.tla")).args(args).envs(envs.iter().copied()).dir(dir).timeout(Duration::from_secs(60));
    cmd.run()
}

fn assert_modes(label: &str, dir: &Path, module: &str, expected_code: i32, expected_text: &[&str]) {
    for &(mode, args, envs) in MODES {
        let out = check(dir, module, args, envs);
        let text = out.text();
        assert_eq!(out.code, expected_code, "{label} ({mode}): unexpected exit code\n{text}");
        for expected in expected_text {
            assert!(text.contains(expected), "{label} ({mode}): missing {expected:?}\n{text}");
        }
    }
}

/// `Prop == <prop>` with `Next == x' = x`; `extra` definitions precede `Next`.
fn prop_spec(extra: &str, prop: &str) -> (String, &'static str) {
    let tla = format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\n{extra}Next == x' = x\nProp == {prop}\n====\n"
    );
    (tla, "INIT Init\nNEXT Next\nPROPERTY Prop\n")
}

fn assert_prop(label: &str, extra: &str, prop: &str, expected_code: i32, expected_text: &[&str]) {
    let (tla, cfg) = prop_spec(extra, prop);
    let dir = tlx_testkit::TempDir::with_spec(&format!("lp-{label}"), &tla, cfg);
    assert_modes(label, &dir, "M", expected_code, expected_text);
}

#[test]
fn labelled_constant_property_variants_match_tlc() {
    // A labelled leaf is opaque, not a pre-evaluated BoolValue atom: the
    // conjunct is checked as an initial property at the outer label span.
    let cases: &[(&str, &str, &str, i32, &[&str])] = &[
        (
            "conj_label_false",
            "",
            r"[](x >= 0) /\ lbl :: FALSE",
            13,
            &["Error: Property line 6, col 23 to line 6, col 34 of module M is violated by the initial state:"],
        ),
        ("labelled_temporal_with_false", "", r"lbl :: ([](x >= 0) /\ FALSE)", 12, &["Error: Temporal property Prop was violated."]),
        ("labelled_let_false", "", r"lbl :: (LET y == x IN FALSE)", 13, &["Error: Property Prop is violated by the initial state:"]),
        (
            "labelled_helper_false",
            "Never(v) == FALSE\n",
            r"lbl :: Never(x)",
            13,
            &["Error: Property Prop is violated by the initial state:"],
        ),
        (
            "labelled_parameterized_helper",
            "Id(a, v) == lbl :: a\n",
            r"Id(FALSE, x)",
            13,
            &["Error: Property Id is violated by the initial state:"],
        ),
        ("control_let_false", "", r"LET y == x IN FALSE", 151, &["Error: The spec is trivially false because FALSE is false."]),
        ("control_conj_false", "", r"[](x >= 0) /\ FALSE", 151, &["Error: The spec is trivially false because FALSE is false."]),
        ("control_top_label_false", "", r"lbl :: FALSE", 151, &["Error: The property of Prop is equal to FALSE"]),
    ];
    for &(label, extra, prop, expected_code, expected_text) in cases {
        assert_prop(label, extra, prop, expected_code, expected_text);
    }
}

#[test]
fn labelled_temporal_property_variants_match_tlc() {
    let with_case_next = |prop: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = CASE x = 1 -> 1\nProp == {prop}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let case_error = &["Attempted to evaluate a CASE with no conditions true."][..];
    for (label, prop, expected_code, expected_text) in [
        ("case_next_labelled_always", r"L :: [](x = 1)", 75, case_error),
        ("always_outside_label", r"[](L :: (x = 1))", 12, &["Error: Invariant Prop is violated by the initial state:"][..]),
        ("case_next_labelled_eventually_always", r"L :: <>[](x = 1)", 75, case_error),
        ("control_always", r"[](x = 1)", 12, &["Error: Invariant Prop is violated by the initial state:"][..]),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(&format!("lp-{label}"), &with_case_next(prop), cfg);
        assert_modes(label, &dir, "M", expected_code, expected_text);
    }

    // Without a failing Next, the labelled temporal property runs to liveness
    // checking and reports a temporal counterexample.
    let (tla, cfg) = prop_spec("", r"L :: [](x = 1)");
    let dir = tlx_testkit::TempDir::with_spec("lp-labelled_always_liveness", &tla, cfg);
    assert_modes("labelled_always_liveness", &dir, "M", 12, &["Error: Temporal property Prop was violated."]);
}

#[test]
fn labelled_property_syntactic_perturbations_match_tlc() {
    assert_prop(
        "parameterized_label_pos",
        "",
        r"\A a \in {1, 2}, b \in {3} : ([](x >= 0) /\ lbl(a, b) :: FALSE)",
        13,
        &["is violated by the initial state:"],
    );
    assert_prop(
        "parameterized_label_constant_false",
        "",
        r"\A a \in {1} : lbl(a) :: FALSE",
        151,
        &["Error: The property of Prop is equal to FALSE"],
    );
    assert_prop(
        "wrap_operator_parameter",
        "Wrap(p, v) == p /\\ (v = v)\n",
        r"Wrap(lbl :: FALSE, x)",
        13,
        &["is violated by the initial state:"],
    );
    assert_prop("action_level_label", "", r"lbl :: [x' = 1]_x", 151, &["is an action-level formula"]);

    let nested = "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = CASE x = 1 -> 1\nProp == l1 :: (l2 :: [](x = 1))\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-nested-label", nested, "INIT Init\nNEXT Next\nPROPERTY Prop\n");
    assert_modes("nested_label", &dir, "M", 75, &["Attempted to evaluate a CASE with no conditions true."]);

    // A labelled property exported through an INSTANCE keeps its temporal leaf.
    let inst = tlx_testkit::TempDir::new("lp-instance");
    inst.write_modules(&[
        ("I", "---- MODULE I ----\nVARIABLE x\nIProp == L :: [](x = 1)\n====\n"),
        (
            "M",
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nI == INSTANCE I WITH x <- x\nInit == x = 0\nNext == x' = CASE x = 1 -> 1\nProp == I!IProp\n====\n",
        ),
    ]);
    inst.write("M.cfg", "INIT Init\nNEXT Next\nPROPERTY Prop\n");
    assert_modes("instance_label", &inst, "M", 75, &["Attempted to evaluate a CASE with no conditions true."]);

    // A labelled `[][Next]_vars` in a SPECIFICATION is not decomposed into Next:
    // the initial state is computed, then the no-next-action error is reported.
    let spec =
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ lbl :: ([][Next]_x)\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-spec-label", spec, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
    assert_modes("specification_labelled_next", &dir, "M", 75, &["No next state actions defined to generate successor states from."]);
}

#[test]
fn reviewer_round_1_labelled_regressions() {
    // A single labelled initial conjunction keeps its LabelNode opacity: it is
    // not decomposed by spec_init, so it is evaluated as one nontrivial
    // initial predicate (zero states, no startup triviality error).
    let spec = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == (L :: (x = 0 /\\ FALSE)) /\\ [][Next]_x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-labelled-single-init", spec, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
    assert_modes("specification_labelled_single_init", &dir, "M", 0, &["0 distinct states found"]);

    // Parameter substitution preserves the wrapper's outer label, so the
    // labelled temporal argument is not unfolded into Next; the unlabelled
    // wrapper control still extracts Next.
    let wrapped = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nWrap(p) == L :: p\nSpec == Init /\\ Wrap([][Next]_x)\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-labelled-wrapper", wrapped, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
    assert_modes("specification_labelled_wrapper", &dir, "M", 75, &["No next state actions defined to generate successor states from."]);

    let control = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nWrap(p) == p\nSpec == Init /\\ Wrap([][Next]_x)\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-unlabelled-wrapper", control, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
    assert_modes("specification_unlabelled_wrapper", &dir, "M", 0, &["No error has been found."]);

    // A labelled state operand under `[]` keeps the incoming PROPERTY name
    // instead of reading the inner definition's name through the label.
    let named = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nP == x = 1\nProp == [](L :: P)\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-labelled-always-name", named, "INIT Init\nNEXT Next\nPROPERTY Prop\n");
    assert_modes("always_labelled_named_operand", &dir, "M", 12, &["Error: Invariant Prop is violated by the initial state:"]);
}

#[test]
fn reviewer_round_2_labelled_next_initial_state_handling() {
    // A labelled [][Next] leaves no next-state action: TLC still computes the
    // initial states and succeeds with zero of them, and reports the no-next
    // error (75) when one or more initial states exist.
    let tla = "---- MODULE M ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\nInit == x \\in 1..N\nNext == x' = x\nSpec == Init /\\ L :: ([][Next]_x)\n====\n";
    for (n, expected_code, expected_text) in
        [("0", 0, "0 distinct states found"), ("1", 75, "No next state actions defined to generate successor states from.")]
    {
        let cfg = format!("CONSTANT N = {n}\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
        let dir = tlx_testkit::TempDir::with_spec(&format!("lp-label-next-n{n}"), tla, &cfg);
        assert_modes(&format!("labelled_next_n{n}"), &dir, "M", expected_code, &[expected_text]);
    }

    // Configurations that require a next-state action (invariant or temporal
    // property) still get the setup error when the only next is labelled.
    let prop_tla = "---- MODULE M ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\nInit == x \\in 1..N\nNext == x' = x\nProp == <>(x = 1)\nSpec == Init /\\ L :: ([][Next]_x)\n====\n";
    let cfg = "CONSTANT N = 0\nSPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-label-next-prop", prop_tla, cfg);
    assert_modes(
        "labelled_next_with_temporal_property",
        &dir,
        "M",
        151,
        &["The configuration file did not specify the next state predicate."],
    );

    let inv_tla = "---- MODULE M ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\nInit == x \\in 1..N\nNext == x' = x\nInv == x >= 0\nSpec == Init /\\ L :: ([][Next]_x)\n====\n";
    let cfg = "CONSTANT N = 0\nSPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-label-next-inv", inv_tla, cfg);
    assert_modes("labelled_next_with_invariant", &dir, "M", 151, &["The configuration file did not specify the next state predicate."]);

    // A failing state-level PROPERTY is checked on initial states, so its
    // violation (exit 13 with the counterexample state) wins over the no-next
    // error; a passing state-level property still reaches the no-next error.
    let state_prop_tla =
        "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ L :: ([][Next]_x)\nProp == x = 1\n====\n";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-label-next-state-prop-fail", state_prop_tla, cfg);
    assert_modes(
        "labelled_next_initial_property_violated",
        &dir,
        "M",
        13,
        &["Error: Property Prop is violated by the initial state:", "x = 0"],
    );

    let passing_tla =
        "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ L :: ([][Next]_x)\nProp == x = 0\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-label-next-state-prop-pass", passing_tla, cfg);
    assert_modes(
        "labelled_next_initial_property_passes",
        &dir,
        "M",
        75,
        &["No next state actions defined to generate successor states from."],
    );
}
