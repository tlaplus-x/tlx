//! Lowerings that keep a fold, a clamped sum, an equality of disjoint kinds
//! and a cartesian product with a constant operand native: before them each
//! was a host region (or an interpreter call) in every action that used it.
//! Each test checks IR eligibility, native lowering on positive fixtures, and
//! agreement with the interpreter across closure IR, generated C, and Cranelift
//! JIT (including `TLX_PARANOID=1` exploration).
use std::collections::BTreeSet;
use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_layout::store::StoreRef;
use tlx_layout::Shape;
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::diff::{expr_kinds, stmt_kinds, Harness};
use tlx_testkit::module;

use crate::support;

/// The IR kinds of every lowered action and invariant of `h`.
fn all_kinds(h: &Harness) -> BTreeSet<&'static str> {
    let mut kinds = BTreeSet::new();
    for f in h.actions.iter().flatten() {
        stmt_kinds(&f.body, &mut kinds);
    }
    for p in &h.invariants {
        expr_kinds(&p.body, &mut kinds);
    }
    kinds
}

/// Native, without boxed nodes, and equal to the interpreter across closure IR,
/// generated C, and Cranelift JIT.
fn assert_native_and_agree(h: &Harness, what: &str, seed: u64) {
    assert!(h.not_native().is_empty(), "{what}: not native: {:?}", h.not_native());
    let k = all_kinds(h);
    assert!(!k.contains("ValOp") && !k.contains("Interp"), "{what}: boxed IR {k:?}");
    let mut report = h.run_reachable(2_000);
    h.run_random(&mut tlx_testkit::Rng::new(seed), 200, &mut report);
    report.assert_ok(what);
    let (ir, native) = report.totals();
    assert_eq!(native.unsupported, 0, "{what}: {}", report.render());
    assert!(ir.agree > 0 && native.agree > 0, "{what}: {}", report.render());
    support::assert_all_tiers_agree(h, what, 2_000, false);
}

/// Run `src`/`cfg` through the interpreter (`-tlc`, 1 worker) and through every
/// compiled backend (`ir`, `c`, and `jit` when enabled) under `TLX_PARANOID=1`,
/// asserting identical outcome kind, distinct/generated state counts, and depth.
fn assert_paranoid_agree(src: &str, cfg: &str, h: &Harness, what: &str) {
    let base = Arc::new(tlx_testkit::spec::load(src, cfg));
    base.ip.set_compatibility(true);
    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
    let interp = explore(&*base, &opts);

    for (backend, settings) in support::backends(true) {
        let model = EncModel::new(base.clone(), h.layout.clone(), vec![], &settings);
        let rep = explore(&model, &opts);
        match (&interp.outcome, &rep.outcome) {
            (Outcome::Error(a), Outcome::Error(b)) => {
                assert_eq!(a.kind, b.kind, "{what} on {backend}: error kind mismatch: interp={a:?} compiled={b:?}");
            }
            _ => assert_eq!(rep.outcome, interp.outcome, "{what} on {backend}: outcome mismatch"),
        }
        assert_eq!(rep.stats.distinct, interp.stats.distinct, "{what} distinct on {backend}");
        assert_eq!(rep.stats.generated, interp.stats.generated, "{what} generated on {backend}");
        assert_eq!(rep.stats.depth, interp.stats.depth, "{what} depth on {backend}");
    }
}

/// `Sum(S, f)` written as a `RECURSIVE` operator that takes one element with
/// `CHOOSE` and recurses on the rest (the idiom of specs that do not use the
/// Folds module) is lowered to a fold over the encoded set.
#[test]
fn recursive_set_sum_is_a_native_fold() {
    let src = module(
        "SetSumFold",
        r#"EXTENDS Naturals, FiniteSets
CONSTANTS P, Cap
VARIABLE on
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)
W == [p \in P |-> 2]
Init == on = {}
Next == \/ \E p \in P : p \notin on /\ Sum(on, W) + W[p] <= Cap /\ on' = on \cup {p}
        \/ \E p \in on : on' = on \ {p}
Inv == Sum(on, W) <= Cap
"#,
    );
    let cfg = "CONSTANTS P = {a, b, c, d} Cap = 6\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let h = Harness::new(&src, cfg);
    assert!(all_kinds(&h).contains("Fold"), "the sum is not a fold");
    assert_native_and_agree(&h, "set sum", 5101);
    assert_paranoid_agree(&src, cfg, &h, "set sum");
}

/// Swapped empty tests (`{} = T`, `T # {}`, `{} # T`), swapped operand order
/// (`S2(T \ {x}) + f[x]`), alpha-renamed/shadowed binders, empty/singleton
/// inputs, and non-positive same-sign sums all fold natively and match the
/// interpreter across IR, C, and JIT under `TLX_PARANOID=1`.
#[test]
fn recursive_set_sum_syntactic_variants_and_empty_singleton_fold() {
    let cfg = "CONSTANTS P = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let cases: &[(&str, &str)] = &[
        (
            "empty_lhs",
            r#"Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF {} = T THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)"#,
        ),
        (
            "neq_rhs",
            r#"Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T # {} THEN (LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})) ELSE 0
    IN S2(S)"#,
        ),
        (
            "neq_lhs_rec_first",
            r#"Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF {} # T THEN (LET x == CHOOSE y \in T : TRUE IN S2(T \ {x}) + f[x]) ELSE 0
    IN S2(S)"#,
        ),
        (
            "rec_first",
            r#"Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN S2(T \ {x}) + f[x]
    IN S2(S)"#,
        ),
        (
            "alpha_renamed",
            r#"Sum(S, f) ==
    LET RECURSIVE Acc(_)
        Acc(U) == IF U = {} THEN 0 ELSE LET elt == CHOOSE z \in U : TRUE IN f[elt] + Acc(U \ {elt})
    IN Acc(S)"#,
        ),
        (
            "reused_chooser_var_in_nested_let",
            r#"Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET y == 0 IN y + f[x]) + S2(T \ {x})
    IN S2(S)"#,
        ),
        (
            "reused_chooser_binder_in_quant_and_fn",
            r#"Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (IF \E y \in {x} : y = x THEN [y \in P |-> f[y]][x] ELSE 0) + S2(T \ {x})
    IN S2(S)"#,
        ),
        (
            "nested_let_using_x_twice",
            r#"Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET v == f[x] \div 2 IN v + v) + S2(T \ {x})
    IN S2(S)"#,
        ),
    ];

    let mut folded = 0usize;
    for (idx, (label, sum_def)) in cases.iter().enumerate() {
        let src = module(
            &format!("SetSumVar{idx}"),
            &format!(
                r#"EXTENDS Integers, FiniteSets
CONSTANT P
VARIABLE on
{sum_def}
W == [p \in P |-> 2]
Init == on = {{}}
Next == \/ \E p \in P : p \notin on /\ on' = on \cup {{p}}
        \/ \E p \in on : on' = on \ {{p}}
Inv == /\ (on = {{}} => Sum(on, W) = 0)
       /\ (Cardinality(on) = 1 => Sum(on, W) = 2)
       /\ Sum(on, W) = 2 * Cardinality(on)
"#
            ),
        );
        let h = Harness::new(&src, cfg);
        assert!(all_kinds(&h).contains("Fold"), "{label}: expected Fold in {:?}", all_kinds(&h));
        folded += 1;
        assert_native_and_agree(&h, label, 5110 + idx as u64);
        assert_paranoid_agree(&src, cfg, &h, label);
    }
    assert_eq!(folded, cases.len());

    // Non-positive same-sign weights (`hi <= 0`) also fold natively.
    let neg_src = module(
        "SetSumNeg",
        r#"EXTENDS Integers, FiniteSets
CONSTANT P
VARIABLE on
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN S2(T \ {x}) + f[x]
    IN S2(S)
W == [p \in P |-> -2]
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p}
Inv == Sum(on, W) = -2 * Cardinality(on)
"#,
    );
    let h = Harness::new(&neg_src, cfg);
    assert!(all_kinds(&h).contains("Fold"), "negative same-sign sum did not fold");
    assert_native_and_agree(&h, "negative same-sign sum", 5120);
    assert_paranoid_agree(&neg_src, cfg, &h, "negative same-sign sum");
}

/// Addends that capture the remaining set `T` or the recursive operator `S2`
/// through nested `LET` definitions or local function bounds must NOT fold,
/// and must produce the exact recursive result across IR, C, and JIT.
#[test]
fn recursive_set_sum_nested_let_captures_and_local_fn_bounds_stay_recursive() {
    let cfg = "CONSTANT P = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Direct nested LET reading Cardinality(T): for |S| = n, sum is n*(n+1)/2.
    let direct_card = module(
        "SetSumNestedCard",
        r#"EXTENDS Naturals, FiniteSets
CONSTANT P
VARIABLE on
SumCard(S) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET k == Cardinality(T) IN k) + S2(T \ {x})
    IN S2(S)
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p}
Inv == 2 * SumCard(on) = Cardinality(on) * (Cardinality(on) + 1)
"#,
    );
    let h = Harness::new(&direct_card, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "nested LET Cardinality(T) must not fold");
    assert_paranoid_agree(&direct_card, cfg, &h, "nested LET Cardinality(T)");

    // 2. Bounded-range nested LET reading Cardinality(T) in a branch condition:
    //    `If(..., 10, 1)` has static range [1, 10], so skipping LET definitions
    //    in `mentions` would emit a broken Fold with unbound `T`.
    let bounded_card = module(
        "SetSumNestedCardBounded",
        r#"EXTENDS Naturals, FiniteSets
CONSTANT P
VARIABLE on
SumStep(S) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET k == IF Cardinality(T) > 1 THEN 10 ELSE 1 IN k) + S2(T \ {x})
    IN S2(S)
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p}
Inv == SumStep(on) = IF on = {} THEN 0 ELSE 1 + 10 * (Cardinality(on) - 1)
"#,
    );
    let h = Harness::new(&bounded_card, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "bounded nested LET Cardinality(T) must not fold");
    assert_paranoid_agree(&bounded_card, cfg, &h, "bounded nested LET Cardinality(T)");

    // 3. Local function definition whose bound domain captures `T`.
    let fn_bound = module(
        "SetSumNestedFnBound",
        r#"EXTENDS Naturals, FiniteSets
CONSTANT P
VARIABLE on
SumFnBound(S) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET g[y \in T] == 1
                          IN IF Cardinality(DOMAIN g) > 1 THEN 10 ELSE 1) + S2(T \ {x})
    IN S2(S)
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p}
Inv == SumFnBound(on) = IF on = {} THEN 0 ELSE 1 + 10 * (Cardinality(on) - 1)
"#,
    );
    let h = Harness::new(&fn_bound, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "local fn bound capturing T must not fold");
    assert_paranoid_agree(&fn_bound, cfg, &h, "local fn bound capturing T");

    // 4. Nested LET referencing the recursive operator `S2` itself.
    let nested_rec = module(
        "SetSumNestedRecRef",
        r#"EXTENDS Naturals, FiniteSets
CONSTANT P
VARIABLE on
SumNestedRec(S) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET r == IF S2(T \ {x}) >= 0 THEN 1 ELSE 0 IN r) + S2(T \ {x})
    IN S2(S)
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p}
Inv == SumNestedRec(on) = Cardinality(on)
"#,
    );
    let h = Harness::new(&nested_rec, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "nested LET calling S2 must not fold");
    assert_paranoid_agree(&nested_rec, cfg, &h, "nested LET calling S2");
}

/// A 30-level flat `LET` diamond inside the addend (`v1 == IF v0 > 0 THEN v0
/// ELSE 0`, ..., `v30`) must check eligibility linearly (not exponentially),
/// fold cleanly when `v0` is independent (even on a singleton input), and stay
/// recursive when `v0` reads `Cardinality(T)`.
#[test]
fn recursive_set_sum_shared_flat_let_diamond_is_bounded_and_folds() {
    let build_diamond = |leaf: &str| {
        let mut defs = format!("v0 == {leaf}");
        for i in 1..=30 {
            let prev = i - 1;
            defs.push_str(&format!("\n                         v{i} == IF v{prev} > 0 THEN v{prev} ELSE 0"));
        }
        defs
    };

    let single_cfg = "CONSTANT P = {a}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let ok_src = module(
        "SetSumFlatLetDiamond",
        &format!(
            r#"EXTENDS Integers, FiniteSets
CONSTANT P
VARIABLE on
W == [p \in P |-> 2]
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {{}} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET {}
                          IN v30) + S2(T \ {{x}})
    IN S2(S)
Init == on = {{}}
Next == \E p \in P : p \notin on /\ on' = on \cup {{p}}
Inv == Sum(on, W) = 2 * Cardinality(on)
"#,
            build_diamond("f[x]")
        ),
    );
    let h = Harness::new(&ok_src, single_cfg);
    assert!(all_kinds(&h).contains("Fold"), "30-level flat LET diamond should fold");
    assert_native_and_agree(&h, "30-level flat LET diamond", 5140);
    assert_paranoid_agree(&ok_src, single_cfg, &h, "30-level flat LET diamond");

    let cfg = "CONSTANT P = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let cap_src = module(
        "SetSumFlatLetDiamondCap",
        &format!(
            r#"EXTENDS Integers, FiniteSets
CONSTANT P
VARIABLE on
SumCard(S) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {{}} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET {}
                          IN v30) + S2(T \ {{x}})
    IN S2(S)
Init == on = {{}}
Next == \E p \in P : p \notin on /\ on' = on \cup {{p}}
Inv == 2 * SumCard(on) = Cardinality(on) * (Cardinality(on) + 1)
"#,
            build_diamond("Cardinality(T)")
        ),
    );
    let h = Harness::new(&cap_src, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "30-level flat LET diamond reading Cardinality(T) must not fold");
    assert_paranoid_agree(&cap_src, cfg, &h, "30-level flat LET diamond reading Cardinality(T)");
}

/// Context-changing thunks/operator arguments (primed operator param or lambda,
/// volatile lambda/thunk), string-creating addends when the recursive call runs
/// before the addend, and erroring addends preserve exact interpreter behavior.
#[test]
fn recursive_set_sum_thunk_context_volatile_string_and_error_behavior() {
    let cfg = "CONSTANT P = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Operator argument priming `x` changes context (`self.primed = true`),
    //    which would bypass `let_cache_key(x_def)` if folded.
    let int_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let primed_op_arg = module(
        "SetSumPrimedOpArg",
        r#"EXTENDS Naturals, FiniteSets
VARIABLE on
PrimedVal(u) == IF u' = 1 THEN 1 ELSE 2
SumOp(S, F(_)) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN F(x) + S2(T \ {x})
    IN S2(S)
Init == on = {1}
Next == /\ \E p \in 1..3 : on' = on \cup {p}
        /\ SumOp(on, PrimedVal) <= 6
Inv == on \subseteq 1..3
"#,
    );
    let h = Harness::new(&primed_op_arg, int_cfg);
    assert!(!all_kinds(&h).contains("Fold"), "primed operator arg must not fold");
    assert_paranoid_agree(&primed_op_arg, int_cfg, &h, "primed operator arg");

    // 1b. Primed lambda passed as operator argument.
    let primed_lambda = module(
        "SetSumPrimedLambda",
        r#"EXTENDS Naturals, FiniteSets
VARIABLE on
SumOp(S, F(_)) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN F(x) + S2(T \ {x})
    IN S2(S)
Init == on = {1}
Next == /\ \E p \in 1..3 : on' = on \cup {p}
        /\ SumOp(on, LAMBDA u : IF u' = 1 THEN 1 ELSE 2) <= 6
Inv == on \subseteq 1..3
"#,
    );
    let h = Harness::new(&primed_lambda, int_cfg);
    assert!(!all_kinds(&h).contains("Fold"), "primed lambda must not fold");
    assert_paranoid_agree(&primed_lambda, int_cfg, &h, "primed lambda");

    // 2. Volatile lambda passed as operator argument (hidden from shallow
    //    `expr_volatile` checks), and volatile nested-LET thunk.
    let volatile_lambda = module(
        "SetSumVolatileLambda",
        r#"EXTENDS Naturals, FiniteSets, TLC
CONSTANT P
VARIABLE on
SumOp(S, F(_)) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN S2(T \ {x}) + F(x)
    IN S2(S)
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p}
Inv == SumOp(on, LAMBDA u : IF TLCGet("level") >= 0 THEN 1 ELSE 0) = Cardinality(on)
"#,
    );
    let h = Harness::new(&volatile_lambda, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "volatile lambda must not fold");
    assert_paranoid_agree(&volatile_lambda, cfg, &h, "volatile lambda");

    let volatile_thunk = module(
        "SetSumVolatileThunk",
        r#"EXTENDS Naturals, FiniteSets, TLC
CONSTANT P
VARIABLE on
SumVal(S, v) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN S2(T \ {x}) + v
    IN S2(S)
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p}
Inv == SumVal(on, LET k == TLCGet("level") IN IF k >= 0 THEN 1 ELSE 0) = Cardinality(on)
"#,
    );
    let h = Harness::new(&volatile_thunk, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "volatile nested-LET thunk must not fold");
    assert_paranoid_agree(&volatile_thunk, cfg, &h, "volatile nested-LET thunk");

    // 3. Recursive call before a string-creating addend (`S2(T \ {x}) + G`):
    //    must not fold because ascending Fold would reverse string creation order.
    let string_rec_first = module(
        "SetSumStringRecFirst",
        r#"EXTENDS Naturals, FiniteSets, TLC
CONSTANT P
VARIABLE on
SumStr(S) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN S2(T \ {x}) + (IF ToString(x) = "a" THEN 1 ELSE 2)
    IN S2(S)
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p}
Inv == SumStr(on) >= 0
"#,
    );
    let h = Harness::new(&string_rec_first, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "rec-first string-creating addend must not fold");
    assert_paranoid_agree(&string_rec_first, cfg, &h, "rec-first string-creating addend");

    // 4. Recursive call before an erroring addend (`S2(T \ {x}) + G`) where
    //    `x = 1` triggers Assert and `x = 3` triggers out-of-domain lookup:
    //    `G` has static range [1, 1] (folds to Fold), yet compiled bailout
    //    delegates to the interpreter and preserves TLC's exact reverse-order
    //    error kind (Eval out-of-domain, not Assert).
    let error_rec_first = module(
        "SetSumErrorRecFirst",
        r#"EXTENDS Naturals, FiniteSets, TLC
VARIABLE on
F == [k \in {1, 2} |-> 1]
SumErr(S) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN S2(T \ {x}) + (IF x = 1 THEN (IF Assert(FALSE, "first") THEN 1 ELSE 1) ELSE F[x])
    IN S2(S)
Init == on = {1, 3}
Next == on' = on
Inv == SumErr(on) >= 0
"#,
    );
    let h = Harness::new(&error_rec_first, int_cfg);
    assert!(all_kinds(&h).contains("Fold"), "bounded rec-first erroring addend expected to fold");
    assert_paranoid_agree(&error_rec_first, int_cfg, &h, "rec-first erroring addend");
}

/// Non-TRUE chooser, overridden `+`, mixed-sign overflow in both operand orders,
/// primed context fallback, and `Shape::Ref` set fallback stay off `Fold` and
/// match the interpreter across IR, C, and JIT.
#[test]
fn recursive_set_sum_eligibility_boundaries_and_fallbacks() {
    let cfg = "CONSTANT P = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Non-TRUE chooser (`y = y` instead of literal `TRUE`).
    let non_true_chooser = module(
        "SetSumNonTrueChooser",
        r#"EXTENDS Naturals, FiniteSets
CONSTANT P
VARIABLE on
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : y = y IN f[x] + S2(T \ {x})
    IN S2(S)
W == [p \in P |-> 2]
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p}
Inv == Sum(on, W) = 2 * Cardinality(on)
"#,
    );
    let h = Harness::new(&non_true_chooser, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "non-TRUE chooser must not fold");
    assert_paranoid_agree(&non_true_chooser, cfg, &h, "non-TRUE chooser");

    // 2. Overridden `+` builtin via `.cfg` (`+ <- PlusOv`).
    let overridden_plus = module(
        "SetSumOverriddenPlus",
        r#"EXTENDS Integers, FiniteSets
CONSTANT P
VARIABLE on
PlusOv(u, v) == (u - (0 - v)) - (0 - 1)
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)
W == [p \in P |-> 2]
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p}
Inv == Sum(on, W) = 3 * Cardinality(on)
"#,
    );
    let ov_cfg = "CONSTANTS\n    P = {a, b, c}\n    + <- PlusOv\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&overridden_plus, ov_cfg);
    assert!(!all_kinds(&h).contains("Fold"), "overridden + must not fold");
    assert_paranoid_agree(&overridden_plus, ov_cfg, &h, "overridden +");

    // 3. Mixed-sign overflow:
    //    (a) [1 |-> 1, 2 |-> 2147483647, 3 |-> -1]: succeeds in recursive order
    //        (1 + (2147483647 + -1) = 2147483647), would overflow in ascending Fold.
    //    (b) [1 |-> -1, 2 |-> 1, 3 |-> 2147483647]: overflows in recursive order.
    let int_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (idx, (label, step_expr, w_def, expect_err)) in [
        ("mixed_ok_addend_left", "f[x] + S2(T \\ {x})", "[i \\in 1..3 |-> IF i = 1 THEN 1 ELSE IF i = 2 THEN 2147483647 ELSE -1]", false),
        ("mixed_ok_rec_first", "S2(T \\ {x}) + f[x]", "[i \\in 1..3 |-> IF i = 1 THEN 1 ELSE IF i = 2 THEN 2147483647 ELSE -1]", false),
        ("mixed_ovf_addend_left", "f[x] + S2(T \\ {x})", "[i \\in 1..3 |-> IF i = 1 THEN -1 ELSE IF i = 2 THEN 1 ELSE 2147483647]", true),
        ("mixed_ovf_rec_first", "S2(T \\ {x}) + f[x]", "[i \\in 1..3 |-> IF i = 1 THEN -1 ELSE IF i = 2 THEN 1 ELSE 2147483647]", true),
    ]
    .iter()
    .enumerate()
    {
        let src = module(
            &format!("SetSumMixedOvf{idx}"),
            &format!(
                r#"EXTENDS Integers
VARIABLE on
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {{}} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN {step_expr}
    IN S2(S)
W == {w_def}
Init == on = {{1, 2, 3}}
Next == on' = on
Inv == Sum(on, W) = 2147483647
"#
            ),
        );
        let h = Harness::new(&src, int_cfg);
        assert!(!all_kinds(&h).contains("Fold"), "{label}: mixed-sign sum must not fold");
        let base = Arc::new(tlx_testkit::spec::load(&src, int_cfg));
        let interp = explore(&*base, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(matches!(interp.outcome, Outcome::Error(_)), *expect_err, "{label}: unexpected interp outcome {:?}", interp.outcome);
        assert_paranoid_agree(&src, int_cfg, &h, label);
    }

    // 4. Primed context fallback (`Sum(on, W)'`).
    let primed_fallback = module(
        "SetSumPrimedFallback",
        r#"EXTENDS Naturals, FiniteSets
CONSTANT P
VARIABLE on
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)
W == [p \in P |-> 2]
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p} /\ Sum(on, W)' <= 6
Inv == on \subseteq P
"#,
    );
    let h = Harness::new(&primed_fallback, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "primed call must not fold");
    assert_paranoid_agree(&primed_fallback, cfg, &h, "primed fallback");

    // 5. `Shape::Ref` set fallback.
    let ref_fallback = module(
        "SetSumRefFallback",
        r#"EXTENDS Naturals, FiniteSets
CONSTANT P
VARIABLE on
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)
W == [p \in P |-> 2]
Init == on = {}
Next == \E p \in P : p \notin on /\ on' = on \cup {p}
Inv == Sum(on, W) = 2 * Cardinality(on)
"#,
    );
    let h = Harness::with_shapes(&ref_fallback, cfg, vec![Shape::Ref(StoreRef::new(1024 * 1024))]);
    assert!(!all_kinds(&h).contains("Fold"), "Shape::Ref set must not fold");
    assert_paranoid_agree(&ref_fallback, cfg, &h, "Shape::Ref fallback");
}

/// `IF t < k THEN 0 ELSE t` is bounded below by `k`: a sum of such clamped
/// terms over a variable set has addends of one sign, so it folds too (over
/// a constant set the sum is unrolled instead).
#[test]
fn clamped_terms_fold() {
    let src = module(
        "ClampSum",
        r#"EXTENDS Integers
CONSTANT P
VARIABLES d, on
Max0(n) == IF n < 0 THEN 0 ELSE n
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)
Init == d = [p \in P |-> 0] /\ on = {}
Next == \/ \E p \in P : \E v \in -2..2 : d' = [d EXCEPT ![p] = v] /\ UNCHANGED on
        \/ \E p \in P : on' = on \cup {p} /\ UNCHANGED d
Over == Sum(on, [p \in P |-> Max0(d[p] - 1)])
Inv == Over <= 3
"#,
    );
    let cfg = "CONSTANT P = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let h = Harness::new(&src, cfg);
    assert!(all_kinds(&h).contains("Fold"), "the clamped sum is not a fold");
    assert_native_and_agree(&h, "clamped sum", 5102);
    assert_paranoid_agree(&src, cfg, &h, "clamped sum");
}

/// Reversed comparisons (`0 > n`, `0 >= n`, `-1 >= n`), inclusive thresholds
/// (`n <= 0`, `n <= -1`), then-branch clamps (`n >= 0`, `0 <= n`, `n > -1`,
/// `-1 < n`), and direct encoded-int clamps (`Max0(d[p])`) fold natively; a
/// negative control testing a different temp and an unproved/out-of-limit range
/// delegate without folding and match the interpreter across IR, C, and JIT.
#[test]
fn clamped_terms_reversed_inclusive_negative_control_and_unproved_range() {
    let cfg = "CONSTANT P = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let positive_clamps: &[(&str, &str, &str)] = &[
        ("rev_gt_else", "Clamp(n) == IF 0 > n THEN 0 ELSE n", "Clamp(d[p] - 1)"),
        ("le_neg1_else", "Clamp(n) == IF n <= -1 THEN 0 ELSE n", "Clamp(d[p] - 1)"),
        ("le_zero_else", "Clamp(n) == IF n <= 0 THEN 0 ELSE n", "Clamp(d[p] - 1)"),
        ("rev_ge_neg1_else", "Clamp(n) == IF -1 >= n THEN 0 ELSE n", "Clamp(d[p] - 1)"),
        ("rev_ge_zero_else", "Clamp(n) == IF 0 >= n THEN 0 ELSE n", "Clamp(d[p] - 1)"),
        ("ge_zero_then", "Clamp(n) == IF n >= 0 THEN n ELSE 0", "Clamp(d[p] - 1)"),
        ("rev_le_zero_then", "Clamp(n) == IF 0 <= n THEN n ELSE 0", "Clamp(d[p] - 1)"),
        ("gt_neg1_then", "Clamp(n) == IF n > -1 THEN n ELSE 0", "Clamp(d[p] - 1)"),
        ("rev_lt_neg1_then", "Clamp(n) == IF -1 < n THEN n ELSE 0", "Clamp(d[p] - 1)"),
        ("encoded_temp_direct", "Clamp(n) == IF n < 0 THEN 0 ELSE n", "Clamp(d[p])"),
    ];

    let mut folded = 0usize;
    for (idx, (label, clamp_def, term)) in positive_clamps.iter().enumerate() {
        let src = module(
            &format!("ClampPos{idx}"),
            &format!(
                r#"EXTENDS Integers
CONSTANT P
VARIABLES d, on
{clamp_def}
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {{}} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {{x}})
    IN S2(S)
Init == d = [p \in P |-> 0] /\ on = {{}}
Next == \/ \E p \in P : \E v \in -2..2 : d' = [d EXCEPT ![p] = v] /\ UNCHANGED on
        \/ \E p \in P : on' = on \cup {{p}} /\ UNCHANGED d
Inv == Sum(on, [p \in P |-> {term}]) >= 0
"#
            ),
        );
        let h = Harness::new(&src, cfg);
        assert!(all_kinds(&h).contains("Fold"), "{label}: expected Fold in {:?}", all_kinds(&h));
        folded += 1;
        assert_native_and_agree(&h, label, 5130 + idx as u64);
        assert_paranoid_agree(&src, cfg, &h, label);
    }
    assert_eq!(folded, positive_clamps.len());

    // Negative control: condition compares a different temp `u` than returned `v`.
    let diff_temp = module(
        "ClampDiffTemp",
        r#"EXTENDS Integers
CONSTANT P
VARIABLES d, on
ClampOther(u, v) == IF u < 0 THEN 0 ELSE v
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)
Init == d = [p \in P |-> 0] /\ on = {}
Next == \/ \E p \in P : \E v \in -2..2 : d' = [d EXCEPT ![p] = v] /\ UNCHANGED on
        \/ \E p \in P : on' = on \cup {p} /\ UNCHANGED d
Inv == Sum(on, [p \in P |-> ClampOther(d[p] + 2, d[p] - 1)]) <= 4
"#,
    );
    let h = Harness::new(&diff_temp, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "clamp with different temp must not fold");
    assert_paranoid_agree(&diff_temp, cfg, &h, "clamp different temp");

    // Unproved range delegation: values exceed `int_range`'s static `LIMIT` (1 << 20),
    // so `int_range` returns `None` and the sum delegates to the general path.
    let unproved_range = module(
        "ClampUnprovedRange",
        r#"EXTENDS Integers
CONSTANT P
VARIABLES d, on
Max0(n) == IF n < 0 THEN 0 ELSE n
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)
Init == d = [p \in P |-> 2000000] /\ on = {}
Next == \/ \E p \in P : \E v \in {2000000, 2000001} : d' = [d EXCEPT ![p] = v] /\ UNCHANGED on
        \/ \E p \in P : on' = on \cup {p} /\ UNCHANGED d
Inv == Sum(on, [p \in P |-> Max0(d[p] - 1)]) >= 0
"#,
    );
    let h = Harness::new(&unproved_range, cfg);
    assert!(!all_kinds(&h).contains("Fold"), "out-of-limit range must not fold");
    assert_paranoid_agree(&unproved_range, cfg, &h, "unproved out-of-limit range");
}

/// A model value is never equal to a tuple: comparing a variable whose range
/// is model values with a tuple is `FALSE` without a host comparison.
#[test]
fn model_value_against_tuple_is_native() {
    let src = module(
        "AtomTupleEq",
        r#"CONSTANTS G, Nodes, Idx
VARIABLE rsv
Cards == Nodes \X Idx
Init == rsv = [g \in G |-> CHOOSE n \in G : TRUE]
Next == \E g \in G, h \in G : rsv' = [rsv EXCEPT ![g] = h]
Taken(c) == \E g \in G : rsv[g] = c
Inv == \A c \in Cards : ~Taken(c)
"#,
    );
    let h = Harness::new(&src, "CONSTANTS G = {g1, g2} Nodes = {n1, n2} Idx = {k1, k2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_native_and_agree(&h, "model value against tuple", 5103);
}

/// `{x} \X Idx` with a constant `Idx`: the constant is encoded as a bitset
/// so the product is an encoded set, not a host value.
#[test]
fn product_with_a_constant_operand_is_native() {
    let src = module(
        "ConstProduct",
        r#"CONSTANTS Pods, Nodes, Idx
VARIABLE assign
NodeOf(c) == c[1]
Init == assign = [p \in Pods |-> {}]
Put(p) == assign[p] = {} /\ \E n \in Nodes, i \in Idx : assign' = [assign EXCEPT ![p] = {<<n, i>>}]
Move(p) == assign[p] # {} /\ \E c \in assign[p], c2 \in {NodeOf(CHOOSE x \in assign[p] : TRUE)} \X Idx :
              c2 # c /\ assign' = [assign EXCEPT ![p] = {c2}]
Next == \E p \in Pods : Put(p) \/ Move(p)
Inv == \A p \in Pods : assign[p] \subseteq Nodes \X Idx
"#,
    );
    let h = Harness::new(&src, "CONSTANTS Pods = {q1, q2} Nodes = {n1, n2} Idx = {k1, k2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_native_and_agree(&h, "product with a constant", 5104);
}

fn backend_configs() -> Vec<(&'static str, &'static [(&'static str, &'static str)])> {
    let mut configs: Vec<(&str, &[(&str, &str)])> = vec![
        ("closure", &[("TLX_NO_NATIVE", "1"), ("TLX_JIT", "0"), ("TLX_PARANOID", "1")]),
        ("c", &[("TLX_JIT", "0"), ("TLX_CC_DELAY_MS", "0"), ("TLX_PARANOID", "1")]),
    ];
    #[cfg(feature = "jit")]
    configs.push(("jit", &[("TLX_JIT", "1"), ("TLX_PARANOID", "1")]));
    configs
}

fn disjoint_rsv_shapes() -> (tlx_layout::Shape, tlx_layout::Shape, tlx_layout::Shape) {
    use std::sync::Arc;
    use tlx_layout::{FcnWitness, Shape};
    use tlx_value::{Sym, Value};

    let mut g_vals = vec![Value::ModelValue(Sym::new("a")), Value::ModelValue(Sym::new("b"))];
    g_vals.sort();
    let g_dom: Arc<[Value]> = Arc::from(g_vals);
    let none_atom = Shape::Atom(Arc::from(vec![Value::ModelValue(Sym::new("None"))]));
    let narrow_rsv =
        Shape::Fcn { dom: g_dom.clone(), range: Box::new(none_atom.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let wide_rsv = Shape::Fcn {
        dom: g_dom.clone(),
        range: Box::new(Shape::Union(Arc::from(vec![
            none_atom,
            Shape::Tuple(Arc::from(vec![Shape::Atom(g_dom), Shape::Int { lo: 1, hi: 1 }])),
        ]))),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    (narrow_rsv, wide_rsv, Shape::Int { lo: 0, hi: 4 })
}

/// Representation disjointness stays available to `coerce_enc`:
/// a guarded dead disjoint coercion (`IF step = 2 THEN tuple ELSE mv` while
/// `step < 2`) lowers natively to `Fail` with zero boxed nodes and completes
/// across closure, C, and JIT with no layout miss, while an error while
/// computing its source (`<<g, f[3]>>`) reports a real evaluation error.
#[test]
fn disjoint_coercion_dead_branch_and_source_error() {
    use std::sync::Arc;

    use tlx_compile::enc::EncModel;
    use tlx_compile::settings::Settings;
    use tlx_runtime::{explore, Options, Outcome};

    let (narrow_rsv, _, step_shape) = disjoint_rsv_shapes();
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let configs = backend_configs();

    // 1. Guarded dead coercion: `step < 2` so `step = 2` is never taken.
    let dead_src = module(
        "DeadDisjointCoercion",
        r#"EXTENDS Naturals
CONSTANTS G, None
VARIABLES rsv, step
Init == rsv = [g \in G |-> None] /\ step = 0
Next == /\ step < 2
        /\ step' = step + 1
        /\ \E g \in G : IF step = 2 THEN rsv' = [rsv EXCEPT ![g] = <<g, 1>>] ELSE UNCHANGED rsv
Inv == \A g \in G : rsv[g] = None
"#,
    );
    let dead_cfg = "CONSTANTS G = {a, b} None = None\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h_dead = Harness::with_shapes(&dead_src, dead_cfg, vec![narrow_rsv.clone(), step_shape.clone()]);
    assert!(h_dead.not_native().is_empty(), "dead coercion not native: {:?}", h_dead.not_native());
    let k_dead = all_kinds(&h_dead);
    assert!(!k_dead.contains("ValOp") && !k_dead.contains("Interp"), "dead coercion boxed: {k_dead:?}");
    assert!(k_dead.contains("Fail"), "dead coercion should lower to Fail: {k_dead:?}");
    let want_dead = explore(&h_dead.base, &opts);
    assert!(matches!(want_dead.outcome, Outcome::Ok), "{:?}", want_dead.outcome);
    for (label, env) in &configs {
        let settings = Settings::from_lookup(|k| env.iter().find(|(n, _)| *n == k).map(|(_, v)| v.to_string())).expect("settings");
        let base = Arc::new(tlx_testkit::spec::load(&dead_src, dead_cfg));
        let model = EncModel::new(base, h_dead.layout.clone(), Vec::new(), &settings);
        let got = explore(&model, &opts);
        assert!(matches!(got.outcome, Outcome::Ok), "dead coercion [{label}]: {:?}", got.outcome);
        assert_eq!(
            (got.stats.generated, got.stats.distinct, got.stats.depth),
            (want_dead.stats.generated, want_dead.stats.distinct, want_dead.stats.depth),
            "dead coercion [{label}] stats mismatch"
        );
    }

    // 2. Source error while computing the disjoint coercion's value (`f[step + 1]`).
    let err_src = module(
        "SourceErrorDisjointCoercion",
        r#"EXTENDS Naturals
CONSTANTS G, None
VARIABLES rsv, step, f
Init == rsv = [g \in G |-> None] /\ step = 0 /\ f = <<1, 2>>
Next == /\ step < 3
        /\ step' = step + 1
        /\ UNCHANGED f
        /\ \E g \in G : IF step = 2 THEN rsv' = [rsv EXCEPT ![g] = <<g, f[step + 1]>>] ELSE UNCHANGED rsv
Inv == \A g \in G : rsv[g] = None
"#,
    );
    let err_cfg = "CONSTANTS G = {a, b} None = None\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let f_shape =
        tlx_layout::Shape::Tuple(Arc::from(vec![tlx_layout::Shape::Int { lo: 1, hi: 2 }, tlx_layout::Shape::Int { lo: 1, hi: 2 }]));
    let h_err = Harness::with_shapes(&err_src, err_cfg, vec![narrow_rsv, step_shape, f_shape]);
    assert!(h_err.not_native().is_empty(), "source-error coercion not native: {:?}", h_err.not_native());
    let k_err = all_kinds(&h_err);
    assert!(!k_err.contains("ValOp") && !k_err.contains("Interp"), "source-error coercion boxed: {k_err:?}");
    assert!(k_err.contains("Fail"), "source-error coercion should still lower to Fail: {k_err:?}");
    let want_err = explore(&h_err.base, &opts);
    assert!(matches!(want_err.outcome, Outcome::Error(_)), "expected interp error: {:?}", want_err.outcome);
    for (label, env) in &configs {
        let settings = Settings::from_lookup(|k| env.iter().find(|(n, _)| *n == k).map(|(_, v)| v.to_string())).expect("settings");
        let base = Arc::new(tlx_testkit::spec::load(&err_src, err_cfg));
        let model = EncModel::new(base, h_err.layout.clone(), Vec::new(), &settings);
        let got = explore(&model, &opts);
        assert!(
            matches!(&got.outcome, Outcome::Error(e) if !e.is_layout_miss()),
            "source-error coercion [{label}]: expected evaluation error (not layout miss), got {:?}",
            got.outcome
        );
    }
}

/// Reaching the disjoint coercion (`LayoutMissDisjoint` from a narrow
/// atom-only slot) reports a layout miss across closure, C, and JIT, and the
/// widened union layout reproduces the exact oracle (11 generated, 7 distinct,
/// depth 5).
#[test]
fn disjoint_coercion_reached_layout_miss_and_widened_oracle() {
    use std::sync::Arc;

    use tlx_compile::enc::EncModel;
    use tlx_compile::settings::Settings;
    use tlx_runtime::{explore, Options, Outcome};

    let (narrow_rsv, wide_rsv, step_shape) = disjoint_rsv_shapes();
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let configs = backend_configs();

    let miss_src = module(
        "LayoutMissDisjointInline",
        r#"EXTENDS Naturals
CONSTANTS G, None
VARIABLES rsv, step
Init == rsv = [g \in G |-> None] /\ step = 0
Next == /\ step < 4
        /\ step' = step + 1
        /\ \E g \in G : IF step = 2 THEN rsv' = [rsv EXCEPT ![g] = <<g, 1>>] ELSE UNCHANGED rsv
Inv == \A g \in G : rsv[g] = None \/ rsv[g][2] = 1
"#,
    );
    let miss_cfg = "CONSTANTS G = {a, b} None = None\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h_narrow = Harness::with_shapes(&miss_src, miss_cfg, vec![narrow_rsv, step_shape.clone()]);
    assert!(h_narrow.native.actions.iter().all(|&n| n), "narrow miss action not native: {:?}", h_narrow.not_native());
    let mut act_kinds = BTreeSet::new();
    for f in h_narrow.actions.iter().flatten() {
        stmt_kinds(&f.body, &mut act_kinds);
    }
    assert!(!act_kinds.contains("ValOp") && !act_kinds.contains("Interp"), "narrow miss action boxed: {act_kinds:?}");
    assert!(act_kinds.contains("Fail"), "narrow miss action should lower to Fail: {act_kinds:?}");

    let want_miss = explore(&h_narrow.base, &opts);
    assert!(matches!(want_miss.outcome, Outcome::Ok), "{:?}", want_miss.outcome);
    assert_eq!((want_miss.stats.generated, want_miss.stats.distinct, want_miss.stats.depth), (11, 7, 5));

    let h_wide = Harness::with_shapes(&miss_src, miss_cfg, vec![wide_rsv, step_shape]);
    assert!(h_wide.not_native().is_empty(), "widened layout not native: {:?}", h_wide.not_native());

    for (label, env) in &configs {
        let settings = Settings::from_lookup(|k| env.iter().find(|(n, _)| *n == k).map(|(_, v)| v.to_string())).expect("settings");

        let base_narrow = Arc::new(tlx_testkit::spec::load(&miss_src, miss_cfg));
        let model_narrow = EncModel::new(base_narrow, h_narrow.layout.clone(), Vec::new(), &settings);
        let got_narrow = explore(&model_narrow, &opts);
        assert!(
            matches!(&got_narrow.outcome, Outcome::Error(e) if e.is_layout_miss()),
            "narrow miss [{label}]: expected layout miss, got {:?}",
            got_narrow.outcome
        );

        let base_wide = Arc::new(tlx_testkit::spec::load(&miss_src, miss_cfg));
        let model_wide = EncModel::new(base_wide, h_wide.layout.clone(), Vec::new(), &settings);
        let got_wide = explore(&model_wide, &opts);
        assert!(matches!(got_wide.outcome, Outcome::Ok), "wide [{label}]: {:?}", got_wide.outcome);
        assert_eq!((got_wide.stats.generated, got_wide.stats.distinct, got_wide.stats.depth), (11, 7, 5), "wide [{label}] stats mismatch");
    }
}
