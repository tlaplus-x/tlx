//! End-to-end all-backend (`ir`, `c`, `jit`) and `TLX_PARANOID=1` regression
//! tests for higher-order `LET` operator captures (`OpArg(OpRef::Def)` and
//! `LAMBDA`) inside action quantifiers and deferred-error conditional calls.

use std::sync::Arc;

use tlx_layout::Layout;
use tlx_testkit::diff::Harness;
use tlx_testkit::{module, spec};

use crate::support::{assert_all_tiers_agree, assert_explore_all_backends_and_paranoid, observe_shapes};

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
    // Regression for exponential blowup in `binding::check_let_scoped` when a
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
