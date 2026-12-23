//! CLI end-to-end regressions for `tlc-equality` fixes:
//! - `S-6` (`FairUncovered`, uncovered primed expression),
//! - `E-7` (`SubscriptPanic`, `SubscriptTypeMismatch`),
//! - `Section 4 #3` (`LiveLevel`),
//! - `E-1` (`SeqFilterPanic`),
//! - `C-5` (`StructuralMemberErrorBug`),
//! - `Section 4 #4` (`ComposeInstVar`).

use tlx_testkit::cli::tests_specs;
use tlx_testkit::TempDir;

#[test]
fn fair_uncovered_violates_property_in_cli() {
    let dir = TempDir::new("cli-fair-uncovered");
    dir.write(
        "FairUncovered.tla",
        &tlx_testkit::module(
            "FairUncovered",
            "\
VARIABLES x, y
Keep(v) == UNCHANGED v
Init == x = 0 /\\ y = 0
Next == UNCHANGED <<x, y>>
A == x' = 1 /\\ Keep(y)
Spec == Init /\\ [][Next]_<<x, y>>
Prop == WF_<<x, y>>(A)
",
        ),
    );
    dir.write("FairUncovered.cfg", "SPECIFICATION Spec\nPROPERTY Prop\n");
    for extra in [&[][..], &["-tlc"][..]] {
        let mut cmd = tlx_testkit::tlx!();
        cmd.check("FairUncovered.tla").cfg("FairUncovered.cfg").dir(dir.path()).args(extra);
        let out = cmd.run();
        assert_eq!(out.code, 13, "extra={extra:?}\n{}", out.text());
        assert!(out.text().contains("Temporal"), "{}", out.text());
    }
}

#[test]
fn fair_uncovered_primed_expr_violates_property_in_cli() {
    let dir = TempDir::new("cli-fair-uncovered-primed");
    dir.write(
        "FairUncoveredPrimed.tla",
        &tlx_testkit::module(
            "FairUncoveredPrimed",
            "\
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
A == x' = 1 /\\ (x + 1)' = 2
Spec == Init /\\ [][Next]_x
Prop == WF_x(A)
",
        ),
    );
    dir.write("FairUncoveredPrimed.cfg", "SPECIFICATION Spec\nPROPERTY Prop\n");
    let mut cmd = tlx_testkit::tlx!();
    cmd.check("FairUncoveredPrimed.tla").cfg("FairUncoveredPrimed.cfg").dir(dir.path()).arg("-tlc");
    let out = cmd.run();
    assert_eq!(out.code, 13, "{}", out.text());
}

#[test]
fn subscript_lazy_and_type_mismatch_fail_without_panicking() {
    let dir = TempDir::new("cli-subscript");
    dir.write(
        "SubscriptPanic.tla",
        &tlx_testkit::module(
            "SubscriptPanic",
            "\
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Spec == Init /\\ [][Next]_x /\\ WF_<<x, [n \\in Nat |-> n]>>(Next)
Prop == <>(x = 2)
",
        ),
    );
    dir.write("SubscriptPanic.cfg", "SPECIFICATION Spec\nPROPERTY Prop\n");
    let mut cmd = tlx_testkit::tlx!();
    cmd.check("SubscriptPanic.tla").cfg("SubscriptPanic.cfg").dir(dir.path()).arg("-tlc");
    let out = cmd.run();
    assert_ne!(out.code, 0, "{}", out.text());
    assert_ne!(out.code, 13, "must fail with evaluation error, not liveness violation:\n{}", out.text());
    assert_ne!(out.code, 101, "must not panic:\n{}", out.text());

    dir.write(
        "SubscriptTypeMismatch.tla",
        &tlx_testkit::module(
            "SubscriptTypeMismatch",
            "\
VARIABLE x
Init == x = 1
Next == IF x = 1 THEN x' = \"a\" ELSE UNCHANGED x
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Prop == <>(x = \"a\")
",
        ),
    );
    dir.write("SubscriptTypeMismatch.cfg", "SPECIFICATION Spec\nPROPERTY Prop\n");
    let mut cmd = tlx_testkit::tlx!();
    cmd.check("SubscriptTypeMismatch.tla").cfg("SubscriptTypeMismatch.cfg").dir(dir.path()).arg("-tlc");
    let out = cmd.run();
    assert_eq!(out.code, 255, "{}", out.text());
    assert!(out.text().contains("Attempted to check equality of integer 1 with non-integer"), "{}", out.text());
}

#[test]
fn live_level_threads_bfs_level_through_steps() {
    let dir = TempDir::new("cli-live-level");
    dir.write(
        "LiveLevel.tla",
        &tlx_testkit::module(
            "LiveLevel",
            "\
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 1)
A == TLCGet(\"level\") = 2 /\\ x' = 2
Spec == Init /\\ [][Next]_x
Prop == WF_x(A)
",
        ),
    );
    dir.write("LiveLevel.cfg", "SPECIFICATION Spec\nPROPERTY Prop\n");
    let mut cmd = tlx_testkit::tlx!();
    cmd.check("LiveLevel.tla").cfg("LiveLevel.cfg").dir(dir.path()).arg("-tlc");
    let out = cmd.run();
    assert_eq!(out.code, 13, "expected liveness violation at BFS level 2:\n{}", out.text());
}

#[test]
fn seq_filter_panic_succeeds_in_cli() {
    let dir = TempDir::new("cli-seqfilter");
    dir.write(
        "SeqFilterPanic.tla",
        &tlx_testkit::module(
            "SeqFilterPanic",
            "\
EXTENDS Naturals
VARIABLE x
Op(f, g) == {s \\in [1..2 -> 1..5] : (IF s[1] = 1 THEN f ELSE g) \\in {}}
Init == x = Op([n \\in Nat |-> n], [n \\in Nat |-> n + 1])
Next == UNCHANGED x
Inv == x = {}
",
        ),
    );
    dir.write("SeqFilterPanic.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let mut cmd = tlx_testkit::tlx!();
    cmd.check("SeqFilterPanic.tla").cfg("SeqFilterPanic.cfg").dir(dir.path()).arg("-tlc");
    let out = cmd.run();
    assert_eq!(out.code, 0, "{}", out.text());
}

#[test]
fn structural_member_errors_match_between_interp_and_compile() {
    let dir = TempDir::new("cli-structural-member");
    dir.write(
        "StructuralMemberErrorBug.tla",
        &tlx_testkit::module(
            "StructuralMemberErrorBug",
            "\
EXTENDS Naturals
VARIABLE x
Init == x = <<1>>
Next == UNCHANGED x
Inv == ~(x \\in [a : Nat])
",
        ),
    );
    dir.write("StructuralMemberErrorBug.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    for (mode, args, envs) in
        [("interp", vec!["-interp"], vec![]), ("compile", vec!["-compile"], vec![("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1")])]
    {
        let mut cmd = tlx_testkit::tlx!();
        cmd.check("StructuralMemberErrorBug.tla")
            .cfg("StructuralMemberErrorBug.cfg")
            .dir(dir.path())
            .args(&args)
            .envs(envs.iter().copied());
        let out = cmd.run();
        assert_eq!(out.code, 75, "mode={mode}\n{}", out.text());
    }
}

#[test]
fn enabled_compose_with_inst_var_succeeds_in_cli() {
    let dir = TempDir::new("cli-compose-instvar");
    dir.write(
        "Sub.tla",
        &tlx_testkit::module(
            "Sub",
            "\
EXTENDS Naturals
VARIABLES u, v
A == u' = u + 1 /\\ UNCHANGED v
B == v' = 2
Ok == ENABLED (v' = 2 /\\ (A \\cdot B)) /\\ ~ENABLED (v' = 3 /\\ (A \\cdot B))
",
        ),
    );
    dir.write(
        "Main.tla",
        &tlx_testkit::module(
            "Main",
            "\
EXTENDS Naturals
VARIABLE x
I == INSTANCE Sub WITH u <- x + 1, v <- x + 10
Init == x = 0
Next == UNCHANGED x
Inv == I!Ok
",
        ),
    );
    dir.write("Main.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let mut cmd = tlx_testkit::tlx!();
    cmd.check("Main.tla").cfg("Main.cfg").dir(dir.path()).arg("-tlc");
    let out = cmd.run();
    assert_eq!(out.code, 0, "{}", out.text());
}

#[test]
fn inline_call_does_not_duplicate_compiled_deferred_thunk() {
    let dir = TempDir::new("cli-inline-deferred-thunk");
    dir.write(
        "DeferredThunkInline.tla",
        &tlx_testkit::module(
            "DeferredThunkInline",
            "\
EXTENDS Integers, TLC
VARIABLE x
Same(a) == a = a
Bump == IF TLCSet(1, TLCGet(1) + 1) THEN TLCGet(1) ELSE 0
Bar(p) == Same(p)
Init == x = 0 /\\ TLCSet(1, 0)
Next == UNCHANGED x
Inv == Bar(<<Bump, 1>>)
",
        ),
    );
    dir.write("DeferredThunkInline.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    for (mode, args, envs) in
        [("interp", vec!["-interp"], vec![]), ("compile", vec!["-compile"], vec![("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1")])]
    {
        let mut cmd = tlx_testkit::tlx!();
        cmd.check("DeferredThunkInline.tla").cfg("DeferredThunkInline.cfg").dir(dir.path()).args(&args).envs(envs.iter().copied());
        let out = cmd.run();
        assert_eq!(out.code, 0, "mode={mode}\n{}", out.text());
    }
}

#[test]
fn filtered_powerset_of_powerset_runs_natively_and_matches_interp() {
    let dir = TempDir::new("cli-subset-filter-5nodes");
    dir.write(
        "SubsetEdges.tla",
        &tlx_testkit::module(
            "SubsetEdges",
            "\
EXTENDS Integers, FiniteSets
CONSTANTS Nodes
VARIABLES Edges, seen
Nbrs(n) == {m \\in Nodes : {m, n} \\in Edges}
Init ==
    /\\ Edges \\in {E \\in SUBSET (SUBSET Nodes) : \\A e \\in E : Cardinality(e) = 2}
    /\\ seen = {}
Next ==
    /\\ seen = {}
    /\\ seen' = {n \\in Nodes : Nbrs(n) /= {}}
    /\\ UNCHANGED Edges
Inv == \\A e \\in Edges : (e \\subseteq Nodes) /\\ (Cardinality(e) = 2)
",
        ),
    );
    dir.write("SubsetEdges.cfg", "CONSTANTS\n  Nodes = {n1, n2, n3, n4, n5}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
    dir.write("SubsetEdges4.cfg", "CONSTANTS\n  Nodes = {n1, n2, n3, n4}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
    // Five nodes (|SUBSET (SUBSET Nodes)| = 2^32): verifies native lowering and
    // subset-filter pruning across interpreter and compiled tiers.
    for (mode, args, envs) in
        [("interp-5", vec!["-interp", "-tlc"], vec![]), ("compile-5", vec!["-compile", "-tlc"], vec![("TLX_PRERUN_REUSE", "0")])]
    {
        let mut cmd = tlx_testkit::tlx!();
        cmd.check("SubsetEdges.tla").cfg("SubsetEdges.cfg").dir(dir.path()).args(&args).envs(envs.iter().copied());
        let out = cmd.run();
        assert_eq!(out.code, 0, "mode={mode}\n{}", out.text());
        assert!(out.text().contains("2047 distinct states found"), "mode={mode}\n{}", out.text());
        if mode == "compile-5" {
            assert!(out.text().contains("0 boxed, 0 interpreter"), "expected fully native lowering:\n{}", out.text());
        }
    }
    // Four nodes (|SUBSET (SUBSET Nodes)| = 2^16 = 65,536): cross-checks native
    // compiled execution against the independent unpruned TLX_PARANOID=1 oracle.
    for (mode, args, envs) in [
        ("interp-4", vec!["-interp", "-tlc"], vec![]),
        ("compile-4-paranoid", vec!["-compile", "-tlc"], vec![("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1")]),
    ] {
        let mut cmd = tlx_testkit::tlx!();
        cmd.check("SubsetEdges.tla").cfg("SubsetEdges4.cfg").dir(dir.path()).args(&args).envs(envs.iter().copied());
        let out = cmd.run();
        assert_eq!(out.code, 0, "mode={mode}\n{}", out.text());
        assert!(out.text().contains("127 distinct states found"), "mode={mode}\n{}", out.text());
        if mode == "compile-4-paranoid" {
            assert!(out.text().contains("0 boxed, 0 interpreter"), "expected fully native lowering:\n{}", out.text());
        }
    }
}

/// A failed immediate-tag check replays the predicate with TLC's rules.
#[test]
fn dynamic_scalar_fallback_preserves_verdicts() {
    for (value, predicate, error) in [
        ("\"abc\"", "x = 1", true),
        ("TRUE", "x = 1", true),
        ("a_1", "x = 3", true),
        ("\"abc\"", "x < 3", true),
        ("m", "x # 1", false),
        ("\"abc\"", r"x \notin Int", true),
    ] {
        let src = tlx_testkit::module(
            "ScalarFallback",
            &format!(
                r#"EXTENDS Integers
CONSTANTS a_1, m
VARIABLES n, x
Init == n = 0 /\ x = -7
Next == n < 8 /\ n' = n + 1 /\ x' = IF n = 7 THEN {value} ELSE x
Inv == n < 8 \/ ({predicate})"#
            ),
        );
        let dir = TempDir::with_spec(
            "scalar-fallback",
            &src,
            "CONSTANTS a_1 = a_1 m = m\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for (mode, backend) in [
            ("-interp", &[][..]),
            ("-compile", &[("TLX_NO_NATIVE", "1")]),
            ("-compile", &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")]),
            ("-compile", &[("TLX_JIT", "only")]),
        ] {
            let mut cmd = tlx_testkit::tlx!();
            cmd.check("ScalarFallback.tla")
                .cfg("ScalarFallback.cfg")
                .dir(dir.path())
                .args([mode, "-workers", "1"])
                .envs(backend.iter().copied())
                .envs([("TLX_PRERUN", "2"), ("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1")]);
            let out = cmd.run();
            assert_eq!(out.code, if error { 76 } else { 0 }, "{value} {predicate} {backend:?}\n{}", out.text());
        }
    }
}

/// State and action atoms eliminated by `negated_simplified` must never be
/// evaluated (matching TLC's `pushNeg(false).simplify()`), while non-constant
/// antecedents and `Bad ~> TRUE` (`[]FALSE` does not simplify away) still fail.
#[test]
fn liveness_dead_branch_atoms_match_tlc_simplification() {
    let cases = [
        ("leads_to_false", "FALSE ~> Bad", 0),
        ("always_leads_to_false", "[](FALSE ~> Bad)", 0),
        ("always_implies_false", "[](FALSE => <>Bad)", 0),
        ("always_or_true_left", r"[](TRUE \/ <>Bad)", 0),
        ("always_or_true_right", r"[](<>Bad \/ TRUE)", 0),
        ("leads_to_const_def", "F ~> Bad", 0),
        ("leads_to_const_expr", "(1 = 2) ~> Bad", 0),
        ("leads_to_dead_angle_action", "FALSE ~> <><<BadAct>>_x", 0),
        ("leads_to_dead_square_action", "FALSE ~> [][BadAct]_x", 0),
        ("leads_to_dead_fairness", "FALSE ~> WF_x(BadAct)", 0),
        ("eventually_false_conj", r"<>(FALSE /\ []Bad)", 13),
        ("mixed_dead_and_live_pass", r"(FALSE ~> Bad) /\ (<>(x = 1))", 0),
        ("mixed_dead_and_live_fail", r"(FALSE ~> Bad) /\ ([]<>(x = 2))", 13),
        ("non_const_leads_to", "(x > 5) ~> Bad", 255),
        ("non_const_implies", "[](x > 5 => <>Bad)", 255),
        ("leads_to_true_retains_lhs", "Bad ~> TRUE", 255),
        ("live_angle_action_errors", "TRUE ~> <><<BadAct>>_x", 255),
    ];
    let modes: [(&str, &[&str], &[(&str, &str)]); 3] = [
        ("tlc-interp", &["-tlc", "-interp", "-workers", "1"], &[]),
        ("tlc-compile-paranoid", &["-tlc", "-compile", "-workers", "1"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
        ("default", &["-workers", "1"], &[]),
    ];

    for (name, prop, expected) in cases {
        let src = tlx_testkit::module(
            "DeadLivenessAtoms",
            &format!(
                "\
EXTENDS Naturals, Sequences
VARIABLE x
F == FALSE
Bad == <<TRUE>>[x]
BadAct == x' = <<TRUE>>[x]
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 0
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Prop == {prop}
"
            ),
        );
        let dir = TempDir::with_spec("dead-live-atoms", &src, "SPECIFICATION Spec\nPROPERTY Prop\n");
        for (mode, args, envs) in modes {
            let mut cmd = tlx_testkit::tlx!();
            cmd.check("DeadLivenessAtoms.tla").cfg("DeadLivenessAtoms.cfg").dir(dir.path()).args(args).envs(envs.iter().copied());
            let out = cmd.run();
            assert_eq!(out.code, expected, "case={name} mode={mode} prop={prop}\n{}", out.text());
            if expected == 13 {
                assert!(out.text().contains("Temporal"), "case={name} mode={mode}\n{}", out.text());
            }
        }
    }
}

/// Atoms that never appear before `FALSE` in any reachable `TBGraph` particle
/// (for example `[]TRUE \/ <>[](CASE ...)` under a sibling `[]TRUE` conjunct, or
/// a predicate after `[]FALSE` in particle order) must stay unevaluated, while
/// genuine stuttering counterexamples and required `CASE` errors are preserved
/// across `-tlc`, default mode, compiled/interpreted tiers, fairness, and `VIEW`.
#[test]
fn liveness_unreachable_tableau_case_preserves_stuttering_witness() {
    let modes: [(&str, &[&str], &[(&str, &str)]); 4] = [
        ("tlc-interp", &["-tlc", "-interp", "-workers", "1"], &[]),
        ("tlc-compile-paranoid", &["-tlc", "-compile", "-workers", "1"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
        ("default-compile-paranoid", &["-workers", "1"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
        ("default-interp", &["-interp", "-workers", "1"], &[]),
    ];

    // 1. Original end-to-end control (nested eventually + leads-to + double-negated
    // box over an undefined CASE, with INVARIANT and implicit stuttering edges).
    let orig_src = tlx_testkit::module(
        "UnreachableTemporalCase",
        "\
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES var0, step
Init ==
  var0 \\in {
    (LET LocalOp(p1, p2) == <<{[a \\in {1} |-> \"v1\"]}, {[b \\in {2} |-> \"v2\"]}, {[c \\in {3} |-> \"v3\"]}>>
     IN <<{[a \\in {1} |-> \"v1\"]}, {[b \\in {2} |-> \"v2\"]}, {[c \\in {3} |-> \"v3\"]}>>),
    <<{[a \\in {1} |-> \"v1\"]}, {[b \\in {2} |-> \"v2\"]}, {[c \\in {3} |-> \"v3\"]}>>
  } /\\ step = 0
Next ==
  ((step < 5
    /\\ var0' = <<{[a \\in {1} |-> \"v1\"]}, {[b \\in {2} |-> \"v2\"]}, {[c \\in {3} |-> \"v3\"]}>>
    /\\ step' = step + 1))
  \\/ UNCHANGED <<var0, step>>
Inv == -step <= step
Fairness == TRUE
Spec == Init /\\ [][Next]_<<var0, step>> /\\ Fairness
Prop == <>((<>FALSE ~> (([](CASE step > 1 -> FALSE) => FALSE) => FALSE)) ~> FALSE)
",
    );
    let orig_cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    let orig_dir = TempDir::with_spec("unreachable-temporal-orig", &orig_src, orig_cfg);
    for (mode, args, envs) in modes {
        let mut cmd = tlx_testkit::tlx!();
        cmd.check("UnreachableTemporalCase.tla")
            .cfg("UnreachableTemporalCase.cfg")
            .dir(orig_dir.path())
            .args(args)
            .envs(envs.iter().copied());
        let out = cmd.run();
        let text = out.text();
        assert_eq!(out.code, 13, "orig mode={mode}\n{text}");
        assert!(text.contains("Temporal property Prop was violated."), "orig mode={mode}\n{text}");
        assert!(text.contains("State 7: Stuttering"), "orig mode={mode}\n{text}");
        assert!(text.contains("12 states generated, 6 distinct states found"), "orig mode={mode}\n{text}");
    }

    // 2. Reduced property, syntactic perturbations (spelled-out leads-to, helper +
    // binder, fairness with explicit stuttering edges, passing properties, and
    // required undefined CASE controls).
    let cases: [(&str, &str, &str, i32, Option<&str>); 11] = [
        ("reduced_nested", "<>((<>FALSE ~> [](CASE step > 1 -> FALSE)) ~> FALSE)", "", 13, Some("Stuttering")),
        ("spelled_out_leads_to", r"<>([]((~([](~<>FALSE \/ <>[](CASE step > 1 -> FALSE)))) \/ <>FALSE))", "", 13, Some("Stuttering")),
        ("helper_and_binder", r"\E k \in {1} : Helper(CASE step > k -> FALSE)", "", 13, Some("Stuttering")),
        ("with_weak_fairness", "<>((<>FALSE ~> [](CASE step > 1 -> FALSE)) ~> FALSE)", "/\\ WF_step(Next)", 13, Some("Stuttering")),
        ("with_strong_fairness", "<>((<>FALSE ~> [](CASE step > 1 -> FALSE)) ~> FALSE)", "/\\ SF_step(Next)", 13, Some("Stuttering")),
        ("passing_nested_true", "<>((<>FALSE ~> [](CASE step > 1 -> FALSE)) ~> TRUE)", "", 0, None),
        ("passing_three_conj_non_taut", r"~([]FALSE /\ []TRUE /\ (CASE step > 1 -> FALSE))", "", 0, None),
        (
            "required_case_leads_to_true",
            "<>((<>TRUE ~> [](CASE step > 1 -> FALSE)) ~> FALSE)",
            "",
            255,
            Some("CASE with no conditions true"),
        ),
        ("required_case_before_false", r"~([](CASE step > 1 -> FALSE) /\ []FALSE)", "", 255, Some("CASE with no conditions true")),
        (
            "required_case_top_dnf_split",
            r"~([]TRUE /\ ([]TRUE \/ (CASE step > 1 -> FALSE)))",
            "",
            255,
            Some("CASE with no conditions true"),
        ),
        (
            "required_case_state_pred_antecedent",
            "<>((<>(step = 0) ~> [](CASE step > 1 -> FALSE)) ~> FALSE)",
            "",
            255,
            Some("CASE with no conditions true"),
        ),
    ];

    for (name, prop, fair, expected, needle) in cases {
        let src = tlx_testkit::module(
            "ReducedTemporalCase",
            &format!(
                "\
EXTENDS Integers
VARIABLE step
Init == step = 0
Next == (step < 5 /\\ step' = step + 1) \\/ UNCHANGED step
Spec == Init /\\ [][Next]_step {fair}
Helper(Q) == <>((<>FALSE ~> (([](Q) => FALSE) => FALSE)) ~> FALSE)
Prop == {prop}
"
            ),
        );
        let dir = TempDir::with_spec("reduced-temporal-case", &src, "SPECIFICATION Spec\nPROPERTY Prop\n");
        for (mode, args, envs) in modes {
            let mut cmd = tlx_testkit::tlx!();
            cmd.check("ReducedTemporalCase.tla").cfg("ReducedTemporalCase.cfg").dir(dir.path()).args(args).envs(envs.iter().copied());
            let out = cmd.run();
            let text = out.text();
            assert_eq!(out.code, expected, "case={name} mode={mode} prop={prop}\n{text}");
            if let Some(sub) = needle {
                assert!(text.contains(sub), "case={name} mode={mode} missing `{sub}`\n{text}");
            }
            if expected == 0 {
                assert!(text.contains("Model checking completed. No error has been found."), "case={name} mode={mode}\n{text}");
            }
        }
    }

    // 3. VIEW (ConcreteChecker path) preserves the stuttering violation without evaluating CASE.
    let view_src = tlx_testkit::module(
        "ViewTemporalCase",
        "\
EXTENDS Integers
VARIABLES step, tag
Init == step = 0 /\\ tag \\in {0, 1}
Next == ((step < 3 /\\ step' = step + 1) \\/ UNCHANGED step) /\\ UNCHANGED tag
Spec == Init /\\ [][Next]_<<step, tag>>
View == step
Prop == <>((<>FALSE ~> (([](CASE step > 1 -> FALSE) => FALSE) => FALSE)) ~> FALSE)
",
    );
    let view_dir = TempDir::with_spec("view-temporal-case", &view_src, "SPECIFICATION Spec\nVIEW View\nPROPERTY Prop\n");
    for (mode, args, envs) in modes {
        let mut cmd = tlx_testkit::tlx!();
        cmd.check("ViewTemporalCase.tla").cfg("ViewTemporalCase.cfg").dir(view_dir.path()).args(args).envs(envs.iter().copied());
        let out = cmd.run();
        let text = out.text();
        assert_eq!(out.code, 13, "view mode={mode}\n{text}");
        assert!(text.contains("Temporal property Prop was violated."), "view mode={mode}\n{text}");
        assert!(text.contains("Stuttering"), "view mode={mode}\n{text}");
    }

    // 4. Pruning a trailing unreachable atom behind `[]FALSE` must preserve
    // ordered initial-state and successor-state checks on earlier live atoms,
    // including when an invariant violation competes on a later state.
    let ordered_cases: [(&str, &str, &str, &str, &str, i32, &str, &str); 5] = [
        (
            "competing_invariant_init_case",
            "x' = 1",
            "Inv == x = 0\n",
            "INVARIANT Inv\n",
            r"~((CASE x > 0 -> TRUE) /\ []FALSE /\ []TRUE /\ []TRUE /\ (x = 7))",
            255,
            "CASE with no conditions true",
            "1 states generated, 1 distinct states found, 1 states left on queue.",
        ),
        (
            "unchanged_init_case_immediate",
            "UNCHANGED x",
            "",
            "",
            r"~((CASE x > 0 -> TRUE) /\ []FALSE /\ []TRUE /\ []TRUE /\ (x = 7))",
            255,
            "CASE with no conditions true",
            "1 states generated, 1 distinct states found, 1 states left on queue.",
        ),
        (
            "competing_invariant_negated_trailing",
            "x' = 1",
            "Inv == x = 0\n",
            "INVARIANT Inv\n",
            r"~((CASE x > 0 -> TRUE) /\ []FALSE /\ []TRUE /\ []TRUE /\ ~(x = 7))",
            255,
            "CASE with no conditions true",
            "1 states generated, 1 distinct states found, 1 states left on queue.",
        ),
        (
            "successor_case_with_pruned_trailing_case",
            "x' = 1",
            "Inv == x < 2\n",
            "INVARIANT Inv\n",
            r"~((CASE x = 0 -> TRUE) /\ []FALSE /\ []TRUE /\ []TRUE /\ (CASE x = 99 -> TRUE))",
            255,
            "CASE with no conditions true",
            "2 states generated, 2 distinct states found, 1 states left on queue.",
        ),
        (
            "passing_with_pruned_trailing_case",
            "UNCHANGED x",
            "",
            "",
            r"~((CASE x = 0 -> TRUE) /\ []FALSE /\ []TRUE /\ []TRUE /\ (CASE x = 99 -> TRUE))",
            0,
            "Model checking completed. No error has been found.",
            "2 states generated, 1 distinct states found, 0 states left on queue.",
        ),
    ];
    for (name, next, inv_def, inv_cfg, prop, expected, needle, tlc_stats) in ordered_cases {
        let src = tlx_testkit::module(
            "OrderedPruneCase",
            &format!("EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == {next}\nSpec == Init /\\ [][Next]_x\n{inv_def}Prop == {prop}\n"),
        );
        let cfg = format!("SPECIFICATION Spec\n{inv_cfg}PROPERTY Prop\n");
        let dir = TempDir::with_spec("ordered-prune-case", &src, &cfg);
        for (mode, args, envs) in modes {
            let mut cmd = tlx_testkit::tlx!();
            cmd.check("OrderedPruneCase.tla").cfg("OrderedPruneCase.cfg").dir(dir.path()).args(args).envs(envs.iter().copied());
            let out = cmd.run();
            let text = out.text();
            assert_eq!(out.code, expected, "case={name} mode={mode}\n{text}");
            assert!(text.contains(needle), "case={name} mode={mode} missing `{needle}`\n{text}");
            if mode.starts_with("tlc-") {
                assert!(text.contains(tlc_stats), "case={name} mode={mode} missing `{tlc_stats}`\n{text}");
            }
        }
    }
}

// Cached TLC regressions for fallible comparisons in set fast paths.

#[test]
fn set_comparison_errors_and_effects_on_every_executor() {
    for store in ["0", "1", "all"] {
        for (backend, env) in [
            ("interpreter", vec![]),
            ("closure", vec![("TLX_NO_NATIVE", "1")]),
            ("C", vec![("TLX_JIT", "0")]),
            ("JIT", vec![("TLX_JIT", "1"), ("TLX_JIT_VERIFY", "1")]),
        ] {
            for (spec, error, generated, distinct) in [
                ("UnionComparisonError", true, 1, 1),
                ("UnionAssignmentComparisonError", true, 2, 2),
                ("UnionSubsetComparison", false, 2, 1),
                ("UnionTailComparison", true, 1, 1),
                ("SetDifferenceComparisonEffects", false, 2, 1),
            ] {
                let mut cmd = tlx_testkit::tlx!();
                cmd.check(format!("{spec}.tla"))
                    .cfg(format!("{spec}.cfg"))
                    .dir(tests_specs())
                    .args(["-workers", "1"])
                    .env("TLX_VALUE_STORE", store)
                    .env("TLX_NATIVE_SYNC", "1")
                    .env("TLX_IR_VERIFY_HARD", "1")
                    .envs(env.iter().copied());
                if backend != "interpreter" {
                    cmd.arg("-compile").env("TLX_PARANOID", "1");
                }
                let out = cmd.run();
                let text = out.text();
                let context = format!("{spec}, {backend}, store {store}\n{text}");
                assert_ne!(out.code, 101, "{context}");
                assert_eq!(out.code != 0, error, "{context}");
                assert!(text.contains(&format!("{generated} states generated, {distinct} distinct states found,")), "{context}");
                assert!(text.contains("The depth of the complete state graph search is 1."), "{context}");
            }
        }
    }
}
