//! End-to-end all-backend (`ir`, `c`, `jit`) and `TLX_PARANOID=1` regression
//! tests for higher-order `LET` operator captures (`OpArg(OpRef::Def)` and
//! `LAMBDA`) inside action quantifiers and deferred-error conditional calls.

use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_compile::ir::{Expr, ExprKind};
use tlx_layout::Layout;
use tlx_runtime::explore::{explore, Options};
use tlx_runtime::Outcome;
use tlx_testkit::diff::Harness;
use tlx_testkit::{module, spec};

use crate::support::{assert_all_tiers_agree, assert_explore_all_backends_and_paranoid, backends, observe_shapes};

fn verify_spec(name: &str, body: &str, cfg: &str, want_distinct: u64) {
    let src = module(name, body);
    let base = spec::load(&src, cfg);
    let layout = Arc::new(Layout::new(observe_shapes(&base)));
    let interp = assert_explore_all_backends_and_paranoid(&src, cfg, &layout, name);
    assert_eq!(interp.stats.distinct, want_distinct, "{name}: unexpected distinct state count");
    let h = Harness::new(&src, cfg);
    assert_all_tiers_agree(&h, name, 256, false);
}

#[test]
fn higher_order_let_capture_in_action_quantifier_and_perturbations() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Single-binder action quantifier passing LET operator F capturing x via OpArg(Def).
    verify_spec(
        "HoLetAction1",
        r#"EXTENDS Naturals
VARIABLE v
ApplyHO(Op(_)) == Op(10) + Op(20)
Init == v = 0
Next ==
    \E x \in 1..3 :
        LET F(y) == y + x
            H == ApplyHO(F)
        IN v' = (v + H) % 17
Inv == v < 17
"#,
        cfg,
        17,
    );

    // 2. 2-binder vs 3-binder action quantifier perturbations.
    verify_spec(
        "HoLetAction2",
        r#"EXTENDS Naturals
VARIABLE v
ApplyHO(Op(_)) == Op(3) + Op(5)
Init == v = 0
Next ==
    \E x \in 1..2, z \in 1..3 :
        LET F(y) == y + x * 4 + z
            H == ApplyHO(F)
        IN v' = (v + H) % 19
Inv == v < 19
"#,
        cfg,
        19,
    );

    verify_spec(
        "HoLetAction3",
        r#"EXTENDS Naturals
VARIABLE v
ApplyHO(Op(_)) == Op(2) + Op(4)
Init == v = 0
Next ==
    \E x \in 1..2, z \in 1..2, w \in 1..2 :
        LET F(y) == y + x * 5 + z * 3 + w
            H == ApplyHO(F)
        IN v' = (v + H) % 13
Inv == v < 13
"#,
        cfg,
        13,
    );

    // 3. Nested LET chain forwarding a capturing LET operator via OpArg(Def).
    verify_spec(
        "HoLetNested",
        r#"EXTENDS Naturals
VARIABLE v
ApplyHO(Op(_)) == Op(1) + Op(6)
Init == v = 0
Next ==
    \E x \in 1..3 :
        LET F(y) == y + x
        IN LET G(z) == F(z) * 2
               H == ApplyHO(G)
           IN v' = (v + H) % 11
Inv == v < 11
"#,
        cfg,
        11,
    );

    // 4. LAMBDA vs named LET operator in the exact same higher-order position.
    verify_spec(
        "HoLambdaAction",
        r#"EXTENDS Naturals
VARIABLE v
ApplyHO(Op(_)) == Op(10) + Op(20)
Init == v = 0
Next ==
    \E x \in 1..3 :
        LET H == ApplyHO(LAMBDA y : y + x)
        IN v' = (v + H) % 17
Inv == v < 17
"#,
        cfg,
        17,
    );
}

#[test]
fn higher_order_let_in_conditional_strictness_preserves_deferred_errors() {
    // Exercises `expr_locals_subset` inside `TotalOracle::is_total` and
    // `refine_callee_strict`: `F(y) == y + b` captures non-strict `b` via
    // `OpArg(OpRef::Def(F))` inside `ApplyHO(F, a)`. When `a = 0`, `ApplyHO`
    // does not invoke `F`, so `b = 1 \div 0` must NOT be evaluated eagerly.
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    verify_spec(
        "HoLetDeferIf",
        r#"EXTENDS Naturals
VARIABLE v
ApplyHO(Op(_), a) == IF a = 0 THEN 0 ELSE Op(a)
Decide(a, b) ==
    IF (LET F(y) == y + b
            H == ApplyHO(F, a)
        IN H > 2)
    THEN b + 1
    ELSE IF a = 0 THEN 7 ELSE b + 2
Init == v = 0
Next ==
    \E x \in 0..2 :
        v' = (v + Decide(x, IF x = 0 THEN 1 \div 0 ELSE x + 1)) % 13
Inv == v < 13
"#,
        cfg,
        13,
    );
}

#[test]
fn quantified_shared_let_chain_stays_linear_and_agrees() {
    // Regression for exponential blowup in `tlx_eval::check_let_scoped` when a
    // shared 3-use LET chain inside a quantifier references the quantifier's
    // bound variable: at N = 22, unmemoized expansion would do > 3^22 (> 3e10)
    // visits; scoped memoization keeps lowering instant and linear.
    let mut chain = String::from("LET a0 == k IN\n");
    for i in 1..=22 {
        chain.push_str(&format!("        LET a{i} == IF a{} > 5 THEN a{} ELSE a{} + 1 IN\n", i - 1, i - 1, i - 1));
    }
    chain.push_str("        a22 <= 6");
    let body = format!(
        r#"EXTENDS Integers
VARIABLE v
Step(p) ==
    LET ok == \A k \in 1..2 :
        {chain}
    IN /\ p = p
       /\ ok
       /\ v' = (v + 1) % 2
Init == v = 0
Next == (v >= 0) /\ Step(v + 1)
Inv == v \in {{0, 1}}
"#
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    verify_spec("QuantLetChain", &body, cfg, 2);
}

fn expr_has_let(e: &Expr) -> bool {
    let mut found = matches!(&*e.kind, ExprKind::Let { .. });
    if !found {
        e.for_each_child(&mut |c| found |= expr_has_let(c));
    }
    found
}

#[test]
fn multi_use_let_hoisting_respects_short_circuit_and_string_order() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Guarded IF with fallible multi-use 0-ary LET (`10 \div x`) must NOT
    //    hoist past `IF x = 0`.
    verify_spec(
        "LetGuardIf",
        r#"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv ==
    LET L == 10 \div x
    IN (IF x = 0 THEN 0 ELSE L + L) >= 0
"#,
        cfg,
        4,
    );

    // 2. Short-circuiting `\/` and `=>` with fallible multi-use 0-ary LET.
    verify_spec(
        "LetGuardOr",
        r#"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv ==
    LET L == 10 \div x
    IN ((x = 0) \/ (L + L > 0)) /\ ((x # 0) => (L + L > 0))
"#,
        cfg,
        4,
    );

    // 3. Action-statement LET guarded by leading conjunct (`x # 0`).
    verify_spec(
        "LetGuardAction",
        r#"EXTENDS Integers
VARIABLE x
Init == x = 0
Next ==
    \/ (x = 0 /\ x' = 1)
    \/ (LET L == 10 \div x
        IN /\ x # 0
           /\ x < 3
           /\ x' = ((L + L) % 3) + 1)
Inv == x \in 0..3
"#,
        cfg,
        3,
    );

    // 4. String-creating multi-use 0-ary LET must NOT hoist past `IF FALSE`,
    //    preserving runtime string creation order.
    let str_src = module(
        "LetStringOrder",
        r#"EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv ==
    LET S == "a" \o "b"
    IN IF FALSE THEN S = S ELSE ("c" \o "d") = "cd"
"#,
    );
    let str_base = spec::load(&str_src, cfg);
    let str_layout = Arc::new(Layout::new(observe_shapes(&str_base)));
    let str_interp = assert_explore_all_backends_and_paranoid(&str_src, cfg, &str_layout, "LetStringOrder");
    assert_eq!(str_interp.outcome, Outcome::Ok);
    let str_h = Harness::new(&str_src, cfg);
    assert!(!expr_has_let(&str_h.invariants[0].body), "string-creating LET must not hoist into ExprKind::Let");
    assert_all_tiers_agree(&str_h, "LetStringOrder", 16, false);

    // 5. Positive control: total multi-use 0-ary `LET T == x + 1` still hoists
    //    and shares a single temp.
    let total_src = module(
        "LetTotalHoist",
        r#"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv ==
    LET T == x + 1
    IN (IF x = 0 THEN 0 ELSE T + T) >= 0
"#,
    );
    let total_h = Harness::new(&total_src, cfg);
    assert!(expr_has_let(&total_h.invariants[0].body), "total multi-use LET `x + 1` should still share a single Let temp");
    assert_all_tiers_agree(&total_h, "LetTotalHoist", 16, false);

    // 6. Strict-first fallible multi-use `LET L == 10 \div x` in `(L = 10) \/ (L = 5)`
    //    still shares a single temp while matching error behavior when `x = 0`.
    let strict_ok_src = module(
        "LetStrictFirstOk",
        r#"EXTENDS Integers
VARIABLE x
Init == x = 1
Next == x = 1 /\ x' = 2
Inv ==
    LET L == 10 \div x
    IN (L = 10) \/ (L = 5)
"#,
    );
    let strict_ok_h = Harness::new(&strict_ok_src, cfg);
    assert!(expr_has_let(&strict_ok_h.invariants[0].body), "strict-first multi-use LET should still share a single Let temp");
    assert_all_tiers_agree(&strict_ok_h, "LetStrictFirstOk", 16, false);
}

#[test]
fn image_total_does_not_leak_guarded_materialization() {
    // Regression for `binder_narrow::image_total`: lowering `{Bad[1] \div y : y \in s}`
    // speculatively during `Cardinality(...) >= 1` narrowing must NOT hoist
    // fallible 0-ary `def_sid` `Bad == <<1 \div x>>` into `self.mat` when
    // `image_total` declines.
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let src = module(
        "ImageTotalMatLeak",
        r#"EXTENDS Integers, FiniteSets
VARIABLE x
Bad == <<1 \div x>>
Init == x = 0
Next ==
    IF x = 0 THEN x' = 1
    ELSE \E s \in SUBSET {1, 2} :
        /\ Cardinality({Bad[1] \div y : y \in s}) >= 1
        /\ x' = 1
Inv == x \in {0, 1}
"#,
    );
    let base = Arc::new(spec::load(&src, cfg));
    base.ip.set_compatibility(true);
    let layout = Arc::new(Layout::new(observe_shapes(&base)));
    let bad_def =
        base.ip.prog.defs.iter().enumerate().find(|(_, d)| &*d.name == "Bad").map(|(i, _)| tlx_sema::hir::DefId(i as u32)).unwrap();
    let bad_shape = tlx_layout::Shape::Tuple(vec![tlx_layout::Shape::Int { lo: 0, hi: 2 }].into());
    let def_shapes = vec![(bad_def, bad_shape)];

    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let interp = explore(base.as_ref(), &opts);
    assert_eq!(interp.outcome, Outcome::Ok);
    assert_eq!(interp.stats.distinct, 2);

    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let model = EncModel::new(base.clone(), layout.clone(), def_shapes.clone(), &settings);
            let compiled = explore(&model, &opts);
            assert_eq!(compiled.outcome, interp.outcome, "ImageTotalMatLeak {backend} paranoid={paranoid}");
            assert_eq!(compiled.stats.distinct, interp.stats.distinct, "ImageTotalMatLeak {backend} paranoid={paranoid}");
            assert_eq!(compiled.stats.generated, interp.stats.generated, "ImageTotalMatLeak {backend} paranoid={paranoid}");
        }
    }

    // Also verify predicate-position `\A s \in SUBSET {1, 2} : s = {} \/ ...`
    // with `{Bad[1] \div y : y \in {}}` doesn't leak `Bad` into `mat`.
    let pred_src = module(
        "ImageTotalPredLeak",
        r#"EXTENDS Integers, FiniteSets
VARIABLE x
Bad == <<1 \div x>>
Init == x = 0
Next == x = 0 /\ x' = 1
Inv == \A s \in SUBSET {1, 2} : x = 0 \/ s = {} \/ Cardinality({Bad[1] \div y : y \in s}) >= 1
"#,
    );
    let pbase = Arc::new(spec::load(&pred_src, cfg));
    pbase.ip.set_compatibility(true);
    let playout = Arc::new(Layout::new(observe_shapes(&pbase)));
    let pbad = pbase.ip.prog.defs.iter().enumerate().find(|(_, d)| &*d.name == "Bad").map(|(i, _)| tlx_sema::hir::DefId(i as u32)).unwrap();
    let pdef_shapes = vec![(pbad, tlx_layout::Shape::Tuple(vec![tlx_layout::Shape::Int { lo: 0, hi: 2 }].into()))];
    let pinterp = explore(pbase.as_ref(), &opts);
    assert_eq!(pinterp.outcome, Outcome::Ok);
    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let model = EncModel::new(pbase.clone(), playout.clone(), pdef_shapes.clone(), &settings);
            let compiled = explore(&model, &opts);
            assert_eq!(compiled.outcome, pinterp.outcome, "ImageTotalPredLeak {backend} paranoid={paranoid}");
            assert_eq!(compiled.stats.distinct, pinterp.stats.distinct, "ImageTotalPredLeak {backend} paranoid={paranoid}");
        }
    }
}
