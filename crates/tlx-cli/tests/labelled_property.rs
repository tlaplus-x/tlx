//! Expressions wrapped in TLA+ labels (`lbl :: e`) remain SANY `LabelNode`
//! leaves during `PROPERTY` classification and `SPECIFICATION` splitting,
//! except that a labelled `[][A]_v` in a `PROPERTY` routes through the
//! existing action-property checker (`docs/compat.md` D-40) instead of
//! reproducing TLC's error 2214 rejection. All modes and executors share the
//! same classification boundary.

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

/// Execution matrix for labelled boxed-action properties (`CODE-19`, `CODE-20`):
/// covers `-interp` and `-compile` in both `-tlc` and default modes, plus
/// `TLX_NO_NATIVE=1` (closure IR) and `TLX_PARANOID=1` compiled cross-checks
/// with `TLX_PRERUN_REUSE=0` so small bounded models enter compiled execution.
/// `(name, is_tlc_mode, args, envs)`
const ACTION_PROP_MODES: &[(&str, bool, &[&str], &[(&str, &str)])] = &[
    ("tlc-interp", true, &["-tlc", "-interp", "-workers", "1", "-deadlock"], &[]),
    ("tlc-compile", true, &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[]),
    ("default-interp", false, &["-interp", "-workers", "1", "-deadlock"], &[]),
    ("default-compile", false, &["-compile", "-workers", "1", "-deadlock"], &[]),
    ("tlc-no-native", true, &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ("default-no-native", false, &["-compile", "-workers", "1", "-deadlock"], &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ("tlc-paranoid", true, &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ("default-paranoid", false, &["-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
];

struct ActionPropExpect<'a> {
    code: i32,
    all_mode_text: &'a [&'a str],
    tlc_only_text: &'a [&'a str],
}

fn check_with_cfg(dir: &Path, module: &str, cfg: &str, args: &[&str], envs: &[(&str, &str)]) -> Run {
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.check(format!("{module}.tla"))
        .args(["-config", cfg])
        .args(args)
        .envs(envs.iter().copied())
        .dir(dir)
        .timeout(Duration::from_secs(60));
    cmd.run()
}

fn assert_action_modes(label: &str, dir: &Path, module: &str, cfg: &str, expect: &ActionPropExpect<'_>) {
    for &(mode, is_tlc, args, envs) in ACTION_PROP_MODES {
        let out = check_with_cfg(dir, module, cfg, args, envs);
        let text = out.text();
        assert_eq!(out.code, expect.code, "{label} ({mode}): unexpected exit code\n{text}");
        for expected in expect.all_mode_text {
            assert!(text.contains(expected), "{label} ({mode}): missing {expected:?}\n{text}");
        }
        if is_tlc {
            for expected in expect.tlc_only_text {
                assert!(text.contains(expected), "{label} ({mode}): missing -tlc expectation {expected:?}\n{text}");
            }
        }
    }
}

fn inc_graph_spec(extra: &str, prop: &str) -> (String, &'static str) {
    let tla = format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\n{extra}Prop == {prop}\n====\n"
    );
    (tla, "SPECIFICATION Spec\nPROPERTY Prop\n")
}

#[test]
fn labelled_boxed_action_passes_and_matches_unlabelled_control() {
    let pass_4_4 = ActionPropExpect {
        code: 0,
        all_mode_text: &["Model checking completed. No error has been found."],
        tlc_only_text: &[
            "4 states generated, 4 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 4.",
        ],
    };

    // Upstream repro, unlabelled control, renamed/nested labels, LET inside
    // and outside the action, parameterized helper, constant subscript/action,
    // and quantified wrappers.
    let cases: &[(&str, &str, &str)] = &[
        ("upstream_labelled", "", "lbl :: [][x' >= x]_x"),
        ("upstream_unlabelled_control", "", "[][x' >= x]_x"),
        ("renamed_label", "", "mono_check :: [][x' >= x]_x"),
        ("nested_parens", "", "l1 :: (l2 :: [][x' >= x]_x)"),
        ("nested_bare", "", "l1 :: l2 :: [][x' >= x]_x"),
        ("let_inside_action", "", "lbl :: [][LET d == x' - x IN d >= 0]_x"),
        ("let_outside_label", "", "LET A == x' >= x IN lbl :: [][A]_x"),
        ("param_helper_let", "Check(v) == lbl :: [][LET d == v' - v IN d >= 0]_v\n", "Check(x)"),
        ("const_action_sub", "", "lbl :: [][FALSE]_FALSE"),
        ("quant_wrapper", "", r"\A i \in {0, 1} : lbl(i) :: [][x' >= x - i]_x"),
        ("dependent_quant_wrapper", "", r"\A S \in {{0}, {1}} : \A i \in S : lbl(S, i) :: [][x' >= x - i]_x"),
    ];
    for &(label, extra, prop) in cases {
        let (tla, cfg) = inc_graph_spec(extra, prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lp-act-pass-{label}"), &tla, cfg);
        assert_action_modes(label, &dir, "M", "M.cfg", &pass_4_4);
    }

    // Tuple subscript passing case.
    let tuple_pass = "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x < 3 /\\ x' = x + 1 /\\ y' = y\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == lbl :: [][x' >= x /\\ y' = y]_<<x, y>>\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-act-tuple-pass", tuple_pass, "SPECIFICATION Spec\nPROPERTY Prop\n");
    assert_action_modes("tuple_sub_pass", &dir, "M", "M.cfg", &pass_4_4);

    // Exported through an INSTANCE.
    let inst = tlx_testkit::TempDir::new("lp-act-instance");
    inst.write_modules(&[
        ("I", "---- MODULE I ----\nEXTENDS Integers\nVARIABLE y\nIProp == lbl :: [][y' >= y]_y\n====\n"),
        (
            "M",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nI == INSTANCE I WITH y <- x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nProp == I!IProp\n====\n",
        ),
    ]);
    inst.write("M.cfg", "SPECIFICATION Spec\nPROPERTY Prop\n");
    assert_action_modes("instance_labelled_box_action", &inst, "M", "M.cfg", &pass_4_4);
}

#[test]
fn labelled_boxed_action_violations_and_part_names_match_controls() {
    // Violating action property `lbl :: [][x' = x]_x` matches its unlabelled
    // control on the incrementing graph: Prop violated on 0 -> 1, exit 13,
    // 2 generated / 2 distinct / depth 2.
    let fail_prop = ActionPropExpect {
        code: 13,
        all_mode_text: &["Error: Action property Prop is violated.", "State 1: <Initial predicate>", "x = 0", "State 2: <Next", "x = 1"],
        tlc_only_text: &[
            "2 states generated, 2 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 2.",
        ],
    };
    for (label, prop) in [("labelled_fail", "lbl :: [][x' = x]_x"), ("unlabelled_fail_control", "[][x' = x]_x")] {
        let (tla, cfg) = inc_graph_spec("", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lp-act-{label}"), &tla, cfg);
        assert_action_modes(label, &dir, "M", "M.cfg", &fail_prop);
    }

    // Tuple subscript violation preserves Prop name and 0 -> 1 witness.
    let tuple_fail = "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x < 2 /\\ x' = x + 1 /\\ y' = y + 1\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == lbl :: [][x' = x]_<<x, y>>\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-act-tuple-fail", tuple_fail, "SPECIFICATION Spec\nPROPERTY Prop\n");
    assert_action_modes("tuple_sub_fail", &dir, "M", "M.cfg", &fail_prop);

    // Helper name, conjunct label span, and quantified label span match part-naming rules.
    let (tla, cfg) = inc_graph_spec("Check(v) == lbl :: [][v' = v]_v\n", "Check(x)");
    let dir = tlx_testkit::TempDir::with_spec("lp-act-helper-fail", &tla, cfg);
    assert_action_modes(
        "helper_fail_name",
        &dir,
        "M",
        "M.cfg",
        &ActionPropExpect {
            code: 13,
            all_mode_text: &["Error: Action property Check is violated.", "x = 0", "x = 1"],
            tlc_only_text: &[
                "2 states generated, 2 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 2.",
            ],
        },
    );

    let (tla, cfg) = inc_graph_spec("", r"[](x >= 0) /\ lbl :: [][x' = x]_x");
    let dir = tlx_testkit::TempDir::with_spec("lp-act-conj-fail", &tla, cfg);
    assert_action_modes(
        "conj_fail_label_span",
        &dir,
        "M",
        "M.cfg",
        &ActionPropExpect {
            code: 13,
            all_mode_text: &["Error: Action property line 7, col 23 to line 7, col 41 of module M is violated.", "x = 0", "x = 1"],
            tlc_only_text: &[
                "2 states generated, 2 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 2.",
            ],
        },
    );

    let (tla, cfg) = inc_graph_spec("", r"\A i \in {0, 1} : lbl(i) :: [][x' = x + i]_x");
    let dir = tlx_testkit::TempDir::with_spec("lp-act-quant-fail", &tla, cfg);
    assert_action_modes(
        "quant_fail_label_span",
        &dir,
        "M",
        "M.cfg",
        &ActionPropExpect {
            code: 13,
            all_mode_text: &["Error: Action property line 7, col 27 to line 7, col 52 of module M is violated.", "x = 0", "x = 1"],
            tlc_only_text: &[
                "2 states generated, 2 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 2.",
            ],
        },
    );
}

#[test]
fn labelled_boxed_action_stuttering_and_error_order_match_controls() {
    // Stuttering semantics: pure stutter and mixed stutter + increment both hold.
    let pure_stutter = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nProp == lbl :: [][FALSE]_x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-act-stutter-pure", pure_stutter, "SPECIFICATION Spec\nPROPERTY Prop\n");
    assert_action_modes(
        "stutter_pure",
        &dir,
        "M",
        "M.cfg",
        &ActionPropExpect {
            code: 0,
            all_mode_text: &["Model checking completed. No error has been found."],
            tlc_only_text: &[
                "2 states generated, 1 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 1.",
            ],
        },
    );

    let mixed_stutter = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x \\/ (x < 3 /\\ x' = x + 1)\nSpec == Init /\\ [][Next]_x\nProp == lbl :: [][x' > x]_x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-act-stutter-mixed", mixed_stutter, "SPECIFICATION Spec\nPROPERTY Prop\n");
    assert_action_modes(
        "stutter_mixed",
        &dir,
        "M",
        "M.cfg",
        &ActionPropExpect {
            code: 0,
            all_mode_text: &["Model checking completed. No error has been found."],
            tlc_only_text: &[
                "8 states generated, 4 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 4.",
            ],
        },
    );

    // Reachable action evaluation error on transition 1 -> 2 matches unlabelled control.
    let err_expect = ActionPropExpect {
        code: 75,
        all_mode_text: &["Error: Evaluating action property Prop failed.", "x = 0", "x = 1", "x = 2"],
        tlc_only_text: &[
            "3 states generated, 3 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 3.",
        ],
    };
    for (label, prop) in [
        ("reachable_error_labelled", r"lbl :: [][IF x = 1 THEN 1 \div 0 = 0 ELSE x' >= x]_x"),
        ("reachable_error_unlabelled_control", r"[][IF x = 1 THEN 1 \div 0 = 0 ELSE x' >= x]_x"),
    ] {
        let (tla, cfg) = inc_graph_spec("", prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lp-act-{label}"), &tla, cfg);
        assert_action_modes(label, &dir, "M", "M.cfg", &err_expect);
    }

    // Error ordering: invariant violation precedes same-transition action property error,
    // and `[A]_v` evaluates `A` before the stuttering check `v' = v`.
    let (tla, _) = inc_graph_spec("Inv == x # 1\n", r"lbl :: [][1 \div 0 = 0]_x");
    let inv_cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-act-inv-before-err", &tla, inv_cfg);
    assert_action_modes(
        "invariant_before_action_error",
        &dir,
        "M",
        "M.cfg",
        &ActionPropExpect {
            code: 12,
            all_mode_text: &["Error: Invariant Inv is violated.", "x = 0", "x = 1"],
            tlc_only_text: &[
                "2 states generated, 2 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 2.",
            ],
        },
    );

    let act_before_sub = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nProp == lbl :: [][1 \\div 0 = 0]_x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("lp-act-before-sub", act_before_sub, "SPECIFICATION Spec\nPROPERTY Prop\n");
    assert_action_modes(
        "action_eval_before_stutter_sub",
        &dir,
        "M",
        "M.cfg",
        &ActionPropExpect {
            code: 75,
            all_mode_text: &["Error: Evaluating action property Prop failed.", "x = 0"],
            tlc_only_text: &[
                "2 states generated, 1 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 1.",
            ],
        },
    );
}

#[test]
fn labelled_boxed_action_rejects_non_boxed_temporal_actions_and_empty_quant() {
    // Retained rejections: `lbl :: <><<A>>_v`, nested temporal `lbl :: [][][A]_v`,
    // parameterized non-syntactic `BoxAction`, and empty quantifier tautology.
    for (label, extra, prop) in [
        ("labelled_ev_angle", "", "lbl :: <><<x' = x>>_x"),
        ("labelled_nested_always", "", "lbl :: [][][x' >= x]_x"),
        ("labelled_param_always_action", "Wrap(A) == lbl :: []A\n", "Wrap([x' >= x]_x)"),
    ] {
        let (tla, cfg) = inc_graph_spec(extra, prop);
        let dir = tlx_testkit::TempDir::with_spec(&format!("lp-act-reject-{label}"), &tla, cfg);
        assert_action_modes(
            label,
            &dir,
            "M",
            "M.cfg",
            &ActionPropExpect {
                code: 75,
                all_mode_text: &["Error: Temporal formulas containing actions must be of forms <>[]A or []<>A."],
                tlc_only_text: &[],
            },
        );
    }

    let (tla, cfg) = inc_graph_spec("", r"\A i \in {} : lbl(i) :: [][x' >= x]_x");
    let dir = tlx_testkit::TempDir::with_spec("lp-act-empty-quant", &tla, cfg);
    assert_action_modes(
        "empty_quant_tautology",
        &dir,
        "M",
        "M.cfg",
        &ActionPropExpect {
            code: 77,
            all_mode_text: &["Error: Temporal formula is a tautology (its negation is unsatisfiable)."],
            tlc_only_text: &[],
        },
    );
}

#[test]
fn labelled_boxed_action_participates_in_closure_jit_c_mixed_and_paranoid_executors() {
    // Verify actual compiled-tier participation (`CODE-19`) on the upstream
    // passing model, a mixed-mode host-region action property, and the
    // violating incrementing model across closure IR, Cranelift JIT, generated
    // C, and `TLX_PARANOID=1`.
    let (pass_tla, cfg) = inc_graph_spec("", "lbl :: [][x' >= x]_x");
    let pass_dir = tlx_testkit::TempDir::with_spec("lp-act-exec-pass", &pass_tla, cfg);
    for (label, envs, marker, calls_marker) in [
        ("closure_ir", &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")][..], "compile: IR action properties: 1 lowered", r#""ir":3"#),
        (
            "jit",
            &[("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1"), ("TLX_PRERUN_REUSE", "0")][..],
            "compile: native code (JIT) ready",
            r#""native":3"#,
        ),
        (
            "cgen",
            &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")][..],
            "compile: native code (-O2) ready",
            r#""native":3"#,
        ),
        (
            "paranoid",
            &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")][..],
            "compile: native code: 1/1 actions, 0/0 invariants, Init, 1/1 action properties",
            r#""native":3"#,
        ),
    ] {
        let out = check_with_cfg(&pass_dir, "M", "M.cfg", &["-tlc", "-compile", "-workers", "1", "-deadlock", "-stats", "json"], envs);
        let text = out.text();
        assert_eq!(out.code, 0, "{label}: unexpected exit code\n{text}");
        assert!(text.contains(marker), "{label}: missing {marker:?}\n{text}");
        assert!(text.contains(calls_marker), "{label}: missing stats count {calls_marker:?}\n{text}");
        assert!(text.contains("4 states generated, 4 distinct states found, 0 states left on queue."), "{label}:\n{text}");
    }

    // Mixed-mode host-region fallback through C (`ToString` inside labelled action property).
    let mixed_tla = "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nProp == lbl :: [][ToString(x') # \"\" /\\ x' >= x]_x\n====\n";
    let mixed_dir = tlx_testkit::TempDir::with_spec("lp-act-exec-mixed", mixed_tla, cfg);
    let out = check_with_cfg(
        &mixed_dir,
        "M",
        "M.cfg",
        &["-tlc", "-compile", "-workers", "1", "-deadlock", "-stats", "json"],
        &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")],
    );
    let text = out.text();
    assert_eq!(out.code, 0, "mixed_fallback: unexpected exit code\n{text}");
    assert!(text.contains(r#""mixed":3"#), "mixed_fallback: expected mixed execution stats\n{text}");

    // Violating action property through JIT and C as well.
    let (fail_tla, cfg) = inc_graph_spec("", "lbl :: [][x' = x]_x");
    let fail_dir = tlx_testkit::TempDir::with_spec("lp-act-exec-fail", &fail_tla, cfg);
    for (label, envs) in [
        ("fail_jit", &[("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1"), ("TLX_PRERUN_REUSE", "0")][..]),
        ("fail_cgen", &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")][..]),
    ] {
        let out = check_with_cfg(&fail_dir, "M", "M.cfg", &["-tlc", "-compile", "-workers", "1", "-deadlock"], envs);
        let text = out.text();
        assert_eq!(out.code, 13, "{label}: unexpected exit code\n{text}");
        assert!(text.contains("Error: Action property Prop is violated."), "{label}:\n{text}");
        assert!(text.contains("2 states generated, 2 distinct states found, 0 states left on queue."), "{label}:\n{text}");
    }
}
