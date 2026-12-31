use std::time::{Duration, Instant};

use super::*;
use crate::model::InterpModel;

fn model(body: &str) -> EResult<InterpModel> {
    let tla = format!("---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\n{body}\n====\n");
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let dir = tlx_testkit::TempDir::with_spec("spec-classify", &tla, cfg);
    let prog = tlx_sema::Program::load(&dir.join("M.tla"), &[]).unwrap_or_else(|e| panic!("load: {e:?}"));
    let cfg = tlx_front::cfg::parse_cfg(cfg).expect("cfg");
    InterpModel::new(Interp::new(prog, cfg).unwrap_or_else(|e| panic!("interp: {e}")))
}

fn init_next(prop: &str) -> String {
    format!("Init == x = 0\nNext == x' = x\n{prop}")
}

#[test]
fn parameterized_and_let_trivial_bodies_are_rejected() {
    let cases = [
        ("Never(v) == FALSE\nProp == Never(x)", "FALSE"),
        ("Prop == LET N(v) == FALSE IN N(x)", "FALSE"),
        ("Never(v) == LET y == v IN FALSE\nProp == Never(x)", "FALSE"),
        ("Pick(a, b) == b\nProp == Pick(x, FALSE)", "FALSE"),
    ];
    for (body, expected) in cases {
        let err = model(&init_next(body)).err().expect("trivial property must be rejected");
        assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial), "{body}");
        assert_eq!(err.message, format!("The spec is trivially false because {expected} is false."), "{body}");
    }
}

#[test]
fn forall_empty_state_probe_and_element_bindings() {
    let body = init_next(r"Prop == \A q \in ({IF FALSE THEN x ELSE 1} \ {1}) : FALSE");
    let err = model(&body).err().expect("empty domain must be a tautology");
    assert_eq!(err.config, Some(ConfigErrorKind::Tautology));
    assert_eq!(err.message, TAUTOLOGY);

    let body = init_next(r"Prop == \A q \in {IF FALSE THEN x ELSE 1} : FALSE");
    let err = model(&body).err().expect("constant false body must be trivial");
    assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial));
    assert_eq!(err.message, "The spec is trivially false because FALSE is false.");

    let body = init_next(r"Prop == [](x >= 0) /\ (\A q \in {FALSE} : q)");
    let err = model(&body).err().expect("bound false element must be trivial");
    assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial));
    assert_eq!(err.message, "The spec is trivially false because q is false.");

    let body = init_next(r"Prop == [](x >= 0) /\ (\A q \in {TRUE} : q)");
    let m = model(&body).expect("true bound element is dropped");
    assert!(m.init_props.is_empty());
    assert_eq!(m.invariants.len(), 1);
    assert!(m.live.props.is_empty());
}

#[test]
fn parameterized_operator_splits_runtime_parts_and_inlines_let_bindings() {
    let body = init_next("Wrap(v) == TRUE /\\ [](v >= 0) /\\ <>(v = 1)\nProp == Wrap(x)");
    let m = model(&body).expect("mixed property classifies");
    assert_eq!(m.invariants.len(), 1, "[] conjunct becomes one invariant");
    assert_eq!(m.live.props.len(), 1, "<> conjunct stays one liveness property");
    assert!(m.init_props.is_empty());

    // A LET definition capturing the lazy argument is inlined into the
    // standalone part, not left referring to the unbound parameter.
    let body = init_next("Never(v) == LET y == v IN y >= 0\nProp == Never(x)");
    let m = model(&body).expect("LET leaf classifies");
    assert_eq!(m.init_props.len(), 1);
    assert_eq!(m.init_props[0].0, "Never");
    assert!(!matches!(&*m.init_props[0].1.kind, ExprKind::Apply { op: OpRef::Def(_), .. }));

    // Mixed invariant/liveness body through a capturing LET keeps both
    // parts (no collapsed liveness fallback).
    let body = init_next("Wrap(v) == LET Y == v IN [](Y >= 0) /\\ <>(v = 1)\nProp == Wrap(x)");
    let m = model(&body).expect("mixed LET property classifies");
    assert_eq!(m.invariants.len(), 1);
    assert_eq!(m.live.props.len(), 1);
    assert!(m.init_props.is_empty());

    // A captured LET operator argument is closed over the caller's
    // argument, including the callee's arguments.
    let body = init_next("Wrap(v) == LET Y == v\n  K(z) == z\nIN [](K(Y) = 0)\nProp == Wrap(x)");
    let m = model(&body).expect("captured LET operator argument classifies");
    assert_eq!(m.invariants.len(), 1);
    assert!(m.init_props.is_empty());
    assert!(m.live.props.is_empty());

    // Re-entering the same nonrecursive helper through a lazy argument
    // restores the caller's expansion context and still finds FALSE.
    let body = init_next("Pick(a, b) == b\nProp == Pick(x, Pick(x, FALSE))");
    let err = model(&body).err().expect("nested helper application is trivially false");
    assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial));
    assert_eq!(err.message, "The spec is trivially false because FALSE is false.");

    // A callee parameter captured by a nested LET survives inlining.
    let body = init_next("Wrap(v) == LET K(z) == LET Y == z IN Y + v IN [](K(1) = 1)\nProp == Wrap(x)");
    let m = model(&body).expect("nested LET capture classifies");
    assert_eq!(m.invariants.len(), 1);
    assert!(m.init_props.is_empty());
    assert!(m.live.props.is_empty());

    // A LET-defined function capturing the lazy argument lowers to a
    // closed function constructor and keeps its invariant part.
    let body = init_next("Wrap(v) == LET F[i \\in {0}] == v + i IN [](F[0] = 0)\nProp == Wrap(x)");
    let m = model(&body).expect("LET function capture classifies");
    assert_eq!(m.invariants.len(), 1);
    assert!(m.init_props.is_empty());
    assert!(m.live.props.is_empty());

    // Dependent quantifier bounds keep the nested invariant split.
    let body = init_next(r"Prop == \A S \in {{0}, {1}} : \A y \in S : [](x = y)");
    let m = model(&body).expect("dependent quantifier classifies");
    assert_eq!(m.invariants.len(), 1);
    assert!(m.init_props.is_empty());
    assert!(m.live.props.is_empty());

    // The same dependency through an operator parameter (`Check(group)`
    // called as `Check(S)`) resolves the lazy binding to the outer binder.
    let body = init_next("Check(group) == \\A y \\in group : [](x = y)\nProp == \\A S \\in {{0}, {1}} : Check(S)");
    let m = model(&body).expect("dependent quantifier through helper classifies");
    assert_eq!(m.invariants.len(), 1);
    assert!(m.init_props.is_empty());
    assert!(m.live.props.is_empty());

    // A bound that still depends on state after binding the outer element
    // stays a runtime quantifier and is not rejected as trivially false.
    let body = init_next("Prop == \\A S \\in {{1}} : \\A y \\in (S \\cap x) : FALSE");
    let m = model(&body).expect("state-dependent dependent quantifier classifies");
    assert_eq!(m.init_props.len(), 1);
    assert!(m.invariants.is_empty());
    assert!(m.live.props.is_empty());

    // Passing a LET operator as an argument carries its parameters through
    // nested LET definitions.
    let body = init_next("Check(F(_), v) == [](F(v) = 0)\nProp == LET K(z) == LET Y == z IN Y IN Check(K, x)");
    let m = model(&body).expect("passed LET operator argument classifies");
    assert_eq!(m.invariants.len(), 1);
    assert!(m.init_props.is_empty());
    assert!(m.live.props.is_empty());
}
#[test]
fn opaque_constant_quantifier_probes_scale_in_constant_time() {
    let t = Instant::now();
    let m = model(&init_next(r"Prop == \A i \in 1..40000 : [](x # i)")).expect("large opaque forall classifies");
    assert!(t.elapsed() < Duration::from_secs(2), "40,000-binder classification took {:?}", t.elapsed());
    assert_eq!(m.invariants.len(), 1);
    assert!(m.init_props.is_empty());
    assert!(m.live.props.is_empty());

    // A 4.5M-element independent product still yields one quantified part.
    let t = Instant::now();
    let m = model(&init_next(r"Prop == \A i \in 1..300 : \A j \in 1..300 : \A k \in 1..50 : [](x # i + j + k)"))
        .expect("large nested forall classifies");
    assert!(t.elapsed() < Duration::from_secs(2), "4.5M-binder classification took {:?}", t.elapsed());
    assert_eq!(m.invariants.len(), 1);
    assert!(m.live.props.is_empty());

    // A helper's bound arguments and an independent liveness conjunct:
    // the liveness quantifier layers are unused and omitted.
    let t = Instant::now();
    let m = model(&init_next("Helper(a, b) == [](x # a) /\\ []<>(x >= 0)\nProp == \\A i \\in 1..300, j \\in 1..300 : Helper(i, j)"))
        .expect("helper property classifies");
    assert!(t.elapsed() < Duration::from_secs(2), "helper classification took {:?}", t.elapsed());
    assert_eq!(m.invariants.len(), 1);
    assert_eq!(m.live.props.len(), 1);
    assert_eq!(m.live.state_atoms.len(), 1, "unused quantifier layers must not duplicate liveness atoms");
}

#[test]
fn probe_budget_bounds_deep_dependent_quantifier_startup() {
    let t = Instant::now();
    let m = model(&init_next(r"Prop == \A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : [](x >= 0)"))
        .expect("deep dependent forall classifies");
    assert!(t.elapsed() < Duration::from_secs(2), "deep dependent quantifier classification took {:?}", t.elapsed());
    assert_eq!(m.invariants.len(), 1);
    assert!(m.init_props.is_empty());
    assert!(m.live.props.is_empty());
}

#[test]
fn spine_observes_bound_values_through_lazy_and_operator_parameters() {
    let m = model(&init_next(
        "Wrap(v) == v\nPick(a, b) == b\nProp == [](x >= 0) /\\ (\\A b \\in {TRUE, FALSE} : Wrap(b)) /\\ (\\A c \\in {1} : Pick(c, TRUE))",
    ));
    let err = m.err().expect("nested constant false must be rejected");
    assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial));
    assert_eq!(err.message, "The spec is trivially false because b is false.");
}
#[test]
fn captured_let_binders_and_deferred_domains_are_preserved() {
    let body = init_next(r"Prop == \A i \in 1..3 : LET K == i IN [](x # K)");
    let m = model(&body).expect("LET captured binder classifies");
    assert_eq!(m.invariants.len(), 1);
    assert!(m.init_props.is_empty());
    assert!(m.live.props.is_empty());

    let body = init_next("Check(F(_)) == \\A j \\in F(0) : [](x = j)\nProp == \\A S \\in {{1}, {}} : Check(LAMBDA a : S)");
    let err = model(&body).err().expect("captured operator domain must be a tautology");
    assert_eq!(err.config, Some(ConfigErrorKind::Tautology));

    let body = init_next(r"Prop == \A i \in 1..200000 : \A j \in 1..(IF i = 200000 THEN 0 ELSE 1) : [](x >= 0)");
    let t = Instant::now();
    let err = model(&body).err().expect("unprobed empty tail must be a tautology");
    assert_eq!(err.config, Some(ConfigErrorKind::Tautology));
    assert!(t.elapsed() < Duration::from_secs(10), "deferred domain validation took {:?}", t.elapsed());

    // A captured LAMBDA closure reached through a lazy argument still
    // exposes its dependent empty domain.
    let body =
        init_next("Over(D) == \\A j \\in D : [](x = j)\nCheck(F(_)) == Over(F(0))\nProp == \\A S \\in {{1}, {}} : Check(LAMBDA a : S)");
    let err = model(&body).err().expect("lazy operator capture must be a tautology");
    assert_eq!(err.config, Some(ConfigErrorKind::Tautology));

    // Deferred validation also checks concrete false Boolean binders in an
    // exhausted tail and in a later independent conjunct.
    let body = init_next(r"Prop == \A i \in 1..10000 : [](x >= 0) /\ (\A b \in (IF i = 10000 THEN {FALSE} ELSE {TRUE}) : b)");
    let err = model(&body).err().expect("false tail binder must be SpecTrivial");
    assert_eq!(err.message, "The spec is trivially false because b is false.");

    let prefix = r"\A i \in 1..10000 : \A j \in {i} : [](x >= 0)";
    let body = init_next(&format!("Prop == ({prefix}) /\\ (\\A b \\in {{FALSE}} : b)"));
    let err = model(&body).err().expect("false sibling binder must be SpecTrivial");
    assert_eq!(err.message, "The spec is trivially false because b is false.");

    let body = init_next(&format!("Prop == ({prefix}) /\\ (\\A S \\in {{{{0}}, {{1}}}} : \\A y \\in S : [](x = y))"));
    let m = model(&body).expect("dependent sibling invariant classifies");
    assert_eq!(m.invariants.len(), 2);
    assert!(m.live.props.is_empty());
}
#[test]
fn domain_fuel_incomplete_is_resolved_before_splitting() {
    for n in [20usize, 200_000] {
        let body = init_next(&format!(r"Prop == [](x >= 0) /\ (\A j \in {{k \in 1..{n} : k + 1 < 1}} : FALSE)"));
        let err = model(&body).err().expect("empty set-comprehension domain must be a tautology");
        assert_eq!(err.config, Some(ConfigErrorKind::Tautology), "n={n}");

        let body = init_next(&format!(r"Prop == \A j \in {{k \in 1..{n} : k + 1 = 2}} : [](x = j)"));
        let m = model(&body).unwrap_or_else(|e| panic!("n={n}: {e}"));
        assert_eq!(m.invariants.len(), 1, "n={n}");
        assert!(m.live.props.is_empty(), "n={n}");
    }
}

#[test]
fn deferred_validation_memoizes_dependent_five_level_chain() {
    let variants = [
        ("opaque", "", r"\A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : \A m \in 1..k : \A n \in 1..m : [](x > 0)", 1),
        (
            "binder-predicate",
            "",
            r"\A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : \A m \in 1..k : \A n \in 1..m : [](x > i + j + k + m + n)",
            1,
        ),
        (
            "opaque-helper",
            "Safe(v) == [](x > v)\n",
            r"\A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : \A m \in 1..k : \A n \in 1..m : Safe(n)",
            1,
        ),
        (
            "after-prefix",
            "",
            r"(\A a \in 1..10000 : \A b \in {a} : [](x >= 0)) /\ (\A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : \A m \in 1..k : \A n \in 1..m : [](x > i + j + k + m + n))",
            2,
        ),
    ];
    for (label, extra, prop, invariants) in variants {
        let t = Instant::now();
        let body = init_next(&format!("{extra}Prop == {prop}"));
        let m = model(&body).unwrap_or_else(|e| panic!("{label}: {e}"));
        assert!(t.elapsed() < Duration::from_secs(2), "{label} classifier took {:?}", t.elapsed());
        assert_eq!(m.invariants.len(), invariants, "{label}");
        assert!(m.live.props.is_empty(), "{label}");
    }
}
#[test]
fn dynamic_operator_arguments_do_not_share_cached_validation() {
    for n in [20usize, 2000] {
        for order in 0..2 {
            let first = r"All(LAMBDA v : \A j \in {i} : [](x # j + v))";
            let second = r"All(LAMBDA v : \A j \in (IF i = {n} THEN {} ELSE {i}) : [](x # j + v))".replace("{n}", &n.to_string());
            let body_parts = if order == 0 { (first, second.as_str()) } else { (second.as_str(), first) };
            let prop = format!("All(F(_)) == \\A t \\in 1..2 : F(t)\nProp == \\A i \\in 1..{n} : {} /\\ {}", body_parts.0, body_parts.1);
            let body = init_next(&prop);
            let err = model(&body).err().unwrap_or_else(|| panic!("n={n} order={order}: expected empty domain"));
            assert_eq!(err.config, Some(ConfigErrorKind::Tautology), "n={n} order={order}");
        }
    }
}

#[test]
fn post_cap_spec_trivial_const_domain_errors_and_all_true_drop() {
    // Post-cap SpecTrivial inside a mixed constant/state inner quantifier.
    for (extra, atom, expected) in [("", "FALSE", "FALSE"), ("F == FALSE\n", "F", "F")] {
        let prop = format!(
            r"(\A i \in 1..20000 : \A j \in {{i}} : [](x >= 0)) /\ (\A a \in {{1, 2}} : \A b \in (IF a = 1 THEN {{1}} ELSE {{x}}) : {atom})"
        );
        let err = model(&format!("Init == x \\in {{}}\nNext == x' = x\n{extra}Prop == {prop}")).err().expect("post-cap SpecTrivial");
        assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial), "{atom}");
        assert_eq!(err.message, format!("The spec is trivially false because {expected} is false."), "{atom}");
    }

    // Direct and post-cap state-level constant domain errors defer to a
    // runtime Init leaf, matching SpecProcessor.processConfigProps falling
    // back to leaf classification when contexts(...) fails.
    for prop in [
        r"\A q \in {<<1>>[2]} : q = 0",
        r"\A j \in {1 \div 0} : x # j",
        r"\A j \in Nat : x # j",
        r"\A j \in 42 : x # j",
        r"\A j \in {CHOOSE y \in {} : TRUE} : x # j",
        r"\A q \in Head(<<>>) : q = 0",
        r"\A a \in {}, j \in {<<1>>[2]} : x # j",
        r"\A j \in {<<1>>[2]}, a \in {} : x # j",
        r"\A j \in {k \in 1..2 : LET G == k IN (<<1>>[2]) = G} : x # j",
        r"\A i \in 1..20000 : \A j \in (IF i = 19999 THEN {<<1>>[2]} ELSE {1}) : x # j",
        r"\A i \in 0..20000 : \A j \in (IF i = 19999 THEN {1 \div 0} ELSE {1}) : x # j",
    ] {
        let m = model(&format!("Init == x \\in {{}}\nNext == x' = x\nProp == {prop}"))
            .unwrap_or_else(|e| panic!("state-level domain error must defer: {prop}: {e}"));
        assert_eq!(m.init_props.len(), 1, "{prop}");
        assert!(m.invariants.is_empty() && m.live.is_empty(), "{prop}");
    }

    // Temporal bodies keep failing at startup via liveness translation even
    // when Init has no states.
    for prop in [
        r"\A j \in {1 \div 0} : <>(x = j)",
        r"\A j \in Nat : <>(x = j)",
        r"\A j \in 42 : <>(x = j)",
        r"\A i \in 0..20000 : \A j \in (IF i = 19999 THEN {<<1>>[2]} ELSE {1}) : <>(x = j)",
    ] {
        let err = model(&format!("Init == x \\in {{}}\nNext == x' = x\nProp == {prop}"))
            .err()
            .unwrap_or_else(|| panic!("temporal domain error must fail at startup: {prop}"));
        assert_eq!(err.config, Some(ConfigErrorKind::Eval), "{prop}: {}", err.message);
    }

    // Non-empty closed constant tuple-binder mismatches still fail at startup,
    // while an empty sibling bound reports the tautology first.
    for prop in [
        r"\A <<a, b>> \in {1} : x # a",
        r"\A <<a, b>> \in SUBSET {1} : x # a",
        r"\A i \in 1..20000 : \A <<a, b>> \in (IF i = 19999 THEN {1} ELSE {<<1, 2>>}) : x # a",
    ] {
        let err = model(&format!("Init == x \\in {{}}\nNext == x' = x\nProp == {prop}"))
            .err()
            .unwrap_or_else(|| panic!("expected tuple mismatch error: {prop}"));
        assert_eq!(err.config, Some(ConfigErrorKind::Eval), "{prop}: {}", err.message);
    }
    for prop in [r"\A <<a, b>> \in {1}, c \in {} : x # a", r"\A c \in {}, <<a, b>> \in {1} : x # a"] {
        let err = model(&format!("Init == x \\in {{}}\nNext == x' = x\nProp == {prop}"))
            .err()
            .unwrap_or_else(|| panic!("expected tautology: {prop}"));
        assert_eq!(err.config, Some(ConfigErrorKind::Tautology), "{prop}: {}", err.message);
    }
    let state_m = model("Init == x \\in {}\nNext == x' = x\nProp == \\A j \\in {1 \\div x} : x # j").expect("state-dependent bound");
    assert_eq!(state_m.init_props.len(), 1);

    // Post-cap all-TRUE quantifier (with a state-level sibling so
    // `tlc_has_value` is false and `handle_forall` actually runs) drops
    // cleanly without emitting a spurious Init part, while a late
    // non-Boolean element retains its Init part.
    let all_true = model(&init_next(r"Prop == [](x >= 0) /\ (\A i \in 1..20000 : \A b \in (IF i > 0 THEN {TRUE} ELSE {FALSE}) : b)"))
        .expect("all-TRUE");
    assert!(all_true.init_props.is_empty() && all_true.invariants.len() == 1 && all_true.live.is_empty());
    let late_nonbool = model(&init_next(r"Prop == [](x >= 0) /\ (\A i \in 1..20000 : \A b \in (IF i = 20000 THEN {1} ELSE {TRUE}) : b)"))
        .expect("late non-bool");
    assert_eq!(late_nonbool.init_props.len(), 1);
    assert_eq!(late_nonbool.invariants.len(), 1);
}

#[test]
fn streamed_validation_detects_empty_domain_above_growth_limit() {
    let t = Instant::now();
    let body = init_next(r"Prop == \A a, b \in 1..1001 : \A k \in (IF a = 1001 /\ b = 1001 THEN {} ELSE {1}) : [](x # k)");
    let err = model(&body).err().expect("1001x1001 late empty domain must be a tautology");
    assert_eq!(err.config, Some(ConfigErrorKind::Tautology));
    assert!(t.elapsed() < Duration::from_secs(15), "1001x1001 validation took {:?}", t.elapsed());

    // Repeated dependent triangle ranges (`2,001,000` raw bindings, `2,000`
    // unique `j` values) reuse validated interval prefixes and complete.
    let tri_taut = "Init == x \\in {}\nNext == x' = x\nProp == \\A i \\in 1..2000 : \\A j \\in 1..i : \\A k \\in (IF j = 2000 THEN {} ELSE {j}) : x # k";
    let err = model(tri_taut).err().expect("triangle late empty domain must be a tautology");
    assert_eq!(err.config, Some(ConfigErrorKind::Tautology));

    let tri_inv = init_next(r"Prop == \A i \in 1..2000 : \A j \in 1..i : \A k \in {j} : [](x # k)");
    let m = model(&tri_inv).expect("triangle invariant classifies cleanly");
    assert_eq!(m.invariants.len(), 1);
    assert!(m.live.is_empty());

    // Outer-dependent triangle ranges (`2,001,000` unique `(i, j)` pairs
    // across small per-quantifier domains `<= 2000`) complete fully.
    let od_taut = "Init == x \\in {}\nNext == x' = x\nProp == \\A i \\in 1..2000 : \\A j \\in 1..i : \\A k \\in (IF i = 2000 /\\ j = 1 THEN {} ELSE {j}) : x # k";
    assert_eq!(model(od_taut).err().expect("outer-dep tautology").config, Some(ConfigErrorKind::Tautology));
    let od_inv = model(&init_next(r"Prop == \A i \in 1..2000 : \A j \in 1..i : \A k \in {i + j} : [](x # k)")).expect("outer-dep inv");
    assert!(od_inv.invariants.len() == 1 && od_inv.live.is_empty());
}

#[test]
fn labelled_boxed_action_properties_classify_as_actions_only() {
    // Labelled `[][A]_v` variants (plain, renamed, nested parenthesized/bare,
    // LET inside/outside, parameterized helper, quantified, dependent/post-cap
    // quantified) route through `handle_always` to `PropPart::Action` with no
    // liveness obligation.
    let action_cases = [
        ("plain", "", "lbl :: [][x' >= x]_x", "Prop"),
        ("renamed", "", "mono_check :: [][x' >= x]_x", "Prop"),
        ("nested_parens", "", "l1 :: (l2 :: [][x' >= x]_x)", "Prop"),
        ("nested_bare", "", "l1 :: l2 :: [][x' >= x]_x", "Prop"),
        ("let_inside_action", "", "lbl :: [][LET d == x' - x IN d >= 0]_x", "Prop"),
        ("let_outside_label", "", "LET A == x' >= x IN lbl :: [][A]_x", "Prop"),
        ("param_helper", "Check(v) == lbl :: [][LET d == v' - v IN d >= 0]_v\n", "Check(x)", "Check"),
        ("const_action_sub", "", "lbl :: [][FALSE]_FALSE", "Prop"),
        ("quant_wrapped", "", r"\A i \in {0, 1} : lbl(i) :: [][x' >= x - i]_x", "line 6, col 27"),
        ("dependent_quant", "", r"\A S \in {{0}, {1}} : \A i \in S : lbl(S, i) :: [][x' >= x - i]_x", "line 6, col 44"),
        ("post_cap_dependent_quant", "", r"\A i \in 1..20000 : \A j \in {i} : lbl(i, j) :: [][x' >= x - j]_x", "line 6, col 44"),
    ];
    for (label, extra, prop, expected_name_prefix) in action_cases {
        let m = model(&init_next(&format!("{extra}Prop == {prop}"))).unwrap_or_else(|e| panic!("{label}: {e}"));
        assert_eq!(m.action_props.len(), 1, "{label}: expected one action property");
        assert!(m.invariants.is_empty(), "{label}: unexpected invariant");
        assert!(m.init_props.is_empty(), "{label}: unexpected init property");
        assert!(m.live.is_empty(), "{label}: labelled boxed action must not enter liveness");
        assert!(
            m.action_prop_names[0].starts_with(expected_name_prefix),
            "{label}: unexpected action property name {:?}",
            m.action_prop_names[0]
        );
    }

    // Tuple subscript over multiple variables classifies identically.
    let tuple_tla = "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x' = x /\\ y' = y\nProp == lbl :: [][x' >= x /\\ y' = y]_<<x, y>>\n====\n";
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let dir = tlx_testkit::TempDir::with_spec("spec-classify-tuple-sub", tuple_tla, cfg);
    let prog = tlx_sema::Program::load(&dir.join("M.tla"), &[]).unwrap_or_else(|e| panic!("load: {e:?}"));
    let parsed_cfg = tlx_front::cfg::parse_cfg(cfg).expect("cfg");
    let tuple_m = InterpModel::new(Interp::new(prog, parsed_cfg).unwrap()).expect("tuple subscript action property");
    assert_eq!(tuple_m.action_props.len(), 1);
    assert_eq!(tuple_m.action_prop_names, vec!["Prop"]);
    assert!(tuple_m.live.is_empty());

    // Negative controls: labelled state `[]P` stays temporal, and labelled
    // non-boxed temporal actions remain rejected by liveness validation.
    let state_m = model(&init_next("Prop == lbl :: [](x = 1)")).expect("labelled state always stays temporal");
    assert!(state_m.action_props.is_empty());
    assert!(state_m.invariants.is_empty());
    assert_eq!(state_m.live.props.len(), 1);

    for (label, extra, prop) in [
        ("ev_angle", "", "lbl :: <><<x' = x>>_x"),
        ("nested_always_box", "", "lbl :: [][][x' >= x]_x"),
        ("param_box_arg", "Wrap(A) == lbl :: []A\n", "Wrap([x' >= x]_x)"),
    ] {
        let err = model(&init_next(&format!("{extra}Prop == {prop}"))).err().unwrap_or_else(|| panic!("{label}: expected rejection"));
        assert_eq!(err.config, Some(ConfigErrorKind::Eval), "{label}: {err}");
        assert!(
            err.message.contains("Temporal formulas containing actions must be of forms <>[]A or []<>A."),
            "{label}: unexpected error: {err}"
        );
    }
}
