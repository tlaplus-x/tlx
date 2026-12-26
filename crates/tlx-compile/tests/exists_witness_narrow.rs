//! End-to-end IR, backend-parity, syntactic-perturbation, and negative
//! soundness tests for:
//! 1. Wiring `Lowerer::narrow_exists` into boolean expression quantifiers
//!    (`quant_loops`, covering invariants, action constraints, and transition
//!    predicates `lower_trans_pred` / `lower_live_action_in`).
//! 2. Unique witness pinning of single-bound `SUBSET` existentials (`x = E`,
//!    `E = x`, `T = B \ x`, `B \ x = T`, including filtered powerset bases
//!    `SUBSET {e \in B_0 : P(e)}` and helper-operator wrapping).
//! 3. Relaxed boundness (already-assigned primed variables and outer locals)
//!    and non-`order_safe` bitset support in `push_lead_element_guard`.

use std::sync::Arc;

use tlx_compile::enc;
use tlx_compile::ir::{Expr, ExprKind, Stmt};
use tlx_compile::lower::Lowerer;
use tlx_compile::types::Typing;
use tlx_layout::{Layout, SetWitness, Shape};
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_testkit::diff::Harness;
use tlx_testkit::{module, seed, spec, Rng};
use tlx_value::{Sym, Value};

fn has_subsets_expr(e: &Expr) -> bool {
    let mut found = matches!(&*e.kind, ExprKind::Subsets { .. });
    if !found {
        e.for_each_child(&mut |c| {
            if !found && has_subsets_expr(c) {
                found = true;
            }
        });
    }
    found
}

fn has_powerset_exists(e: &Expr) -> bool {
    let mut found = matches!(&*e.kind, ExprKind::Exists { set, .. } if matches!(&*set.kind, ExprKind::Subsets { .. }));
    if !found {
        e.for_each_child(&mut |c| {
            if !found && has_powerset_exists(c) {
                found = true;
            }
        });
    }
    found
}

fn collect_subsets(e: &Expr, out: &mut Vec<(u32, u32, bool)>) {
    if let ExprKind::Subsets { set, min_card, max_card } = &*e.kind {
        out.push((*min_card, *max_card, matches!(&*set.kind, ExprKind::Filter { .. })));
    }
    e.for_each_child(&mut |c| collect_subsets(c, out));
}

fn check_compiled_matches_interp(name: &str, src: &str, cfg: &str) {
    let tla = module(name, src);
    for compatibility in [false, true] {
        let interp = Arc::new(spec::load(&tla, cfg));
        interp.ip.set_compatibility(compatibility);
        let opts = Options { check_deadlock: false, ..Options::default() };
        let irep = explore(&*interp, &opts);
        let (_enc, crep) = enc::check(interp, &opts, 4).expect("compiled driver");
        assert_eq!(
            std::mem::discriminant(&irep.outcome),
            std::mem::discriminant(&crep.outcome),
            "{name} (compat={compatibility}): outcome mismatch interp={:?} comp={:?}",
            irep.outcome,
            crep.outcome
        );
        assert_eq!(irep.stats.distinct, crep.stats.distinct, "{name} (compat={compatibility}): distinct state count mismatch");
    }
}

fn check_both_error_both_modes(name: &str, src: &str, cfg: &str) {
    let tla = module(name, src);
    for compatibility in [false, true] {
        let interp = Arc::new(spec::load(&tla, cfg));
        interp.ip.set_compatibility(compatibility);
        let opts = Options { check_deadlock: false, ..Options::default() };
        let irep = explore(&*interp, &opts);
        assert!(
            matches!(irep.outcome, Outcome::Error(_)),
            "{name} (compat={compatibility}): expected interpreter error, got {:?}",
            irep.outcome
        );
        let (_enc, crep) = enc::check(interp, &opts, 4).expect("compiled driver");
        assert!(
            matches!(crep.outcome, Outcome::Error(_)),
            "{name} (compat={compatibility}): expected compiled error matching interpreter, got {:?}",
            crep.outcome
        );
    }
}

fn assert_harness_ok(name: &str, h: &Harness) {
    let mut rep = h.run_reachable(256);
    let mut rng = Rng::new(seed(0x411));
    h.run_random(&mut rng, 128, &mut rep);
    rep.assert_ok(name);
    assert!(h.not_native().is_empty(), "{name}: expected full native compilation, got {:?}", h.not_native());
}

// ---------------------------------------------------------------------------
// 1. Transition predicate Deliver(r) with non-alphabetical Shape::Atom
// ---------------------------------------------------------------------------

#[test]
fn deliver_transition_pred_eliminates_subsets_loop_with_non_alpha_atom() {
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES inTransit, inDelivery

Proc == {"zeta", "alpha", "mid"}
Msg == [to : Proc, v : 1..2]
Box == [id : 1..2, content : Msg]

Unpack(boxes) == {b.content : b \in boxes}

Deliver(r) ==
    \E boxes \in SUBSET inTransit :
        /\ (\A box \in boxes : box.content.to = r)
        /\ inDelivery' = Unpack(boxes)
        /\ inTransit' = inTransit \ boxes

Init ==
    /\ inTransit = {[id |-> 1, content |-> [to |-> "zeta", v |-> 1]],
                    [id |-> 2, content |-> [to |-> "alpha", v |-> 2]]}
    /\ inDelivery = {}

Next ==
    \/ \E r \in Proc : Deliver(r)
    \/ (inTransit' = inTransit /\ inDelivery' = {})

DeliverActionProp == \E r \in Proc : Deliver(r)
Prop == [][DeliverActionProp]_<<inTransit, inDelivery>>
"#;
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let tla = module("DeliverTransPred", src);

    // Explicit non-alphabetical Shape::Atom ordering inside a nested Record.
    let proc_shape = Shape::Atom(Arc::from([Value::str("zeta"), Value::str("alpha"), Value::str("mid")]));
    let msg_shape = Shape::Record(Arc::from([(Sym::new("to"), proc_shape), (Sym::new("v"), Shape::Int { lo: 1, hi: 2 })]));
    let box_shape = Shape::Record(Arc::from([(Sym::new("content"), msg_shape.clone()), (Sym::new("id"), Shape::Int { lo: 1, hi: 2 })]));
    let shapes = vec![
        Shape::Set { elem: Box::new(box_shape), max_card: 12, witness: SetWitness::Enumerated },
        Shape::Set { elem: Box::new(msg_shape), max_card: 6, witness: SetWitness::Enumerated },
    ];

    let h = Harness::with_shapes(&tla, cfg, shapes.clone());
    assert!(!h.aprops.is_empty(), "expected action property to be lowered");
    for ap in &h.aprops {
        assert!(!has_subsets_expr(&ap.body), "Deliver transition predicate must emit zero Subsets loops: {:?}", ap.body);
        assert!(!has_powerset_exists(&ap.body), "Deliver transition predicate must emit zero powerset Exists loops: {:?}", ap.body);
    }
    assert_harness_ok("deliver_trans_pred", &h);

    // Also verify `lower_live_action_in` directly on `<<DeliverActionProp>>_vars`.
    let base = spec::load(&tla, cfg);
    let layout = Arc::new(Layout::new(shapes));
    let mut lw = Lowerer::with_typing(&base.ip, Typing::new(layout));
    for (expr, name) in base.action_property_exprs().iter().zip(base.action_property_names()) {
        let (pred, _) = lw.lower_live_action_in(name, expr, &tlx_eval::env::Env::default());
        assert!(!has_subsets_expr(&pred.body), "live action predicate must emit zero Subsets loops: {:?}", pred.body);
    }

    check_compiled_matches_interp("DeliverTransPred", src, cfg);
}

// ---------------------------------------------------------------------------
// 2. Syntactic-perturbation invariance (direct, complement, regrouped, trailing)
// ---------------------------------------------------------------------------

#[test]
fn syntactic_perturbation_invariance_witness_pinning() {
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES b, t, e, flag

IsCompl(target, base, x) == target = base \ x
AllPos(x) == \A a \in x : a > 0
DeliverWrap(x, target, base) ==
    /\ AllPos(x)
    /\ target = base \ x

Init == b = {1, 2, 3} /\ t = {1, 3} /\ e = {2} /\ flag = TRUE

Next ==
    /\ b' \in SUBSET {1, 2, 3}
    /\ t' \in SUBSET {1, 2, 3}
    /\ e' \in SUBSET {1, 2, 3}
    /\ flag' = ~flag

\* Direct equality: `x = E` and `E = x`.
InvDirectLhs == (\E x \in SUBSET b : x = e) <=> (e \subseteq b)
InvDirectRhs == (\E x \in SUBSET b : e = x) <=> (e \subseteq b)

\* Set-complement equality: `T = B \ x` and `B \ x = T`.
InvComplLhs == (\E x \in SUBSET b : t = b \ x) <=> (t \subseteq b)
InvComplRhs == (\E x \in SUBSET b : b \ x = t) <=> (t \subseteq b)

\* Complement against filtered powerset base `SUBSET {a \in b : a > 1}`.
InvFilteredBaseCompl ==
    (\E x \in SUBSET {a \in b : a > 1} : t = b \ x)
    <=> (t \subseteq b /\ \A a \in b \ t : a > 1)

\* Associative / regrouped conjuncts `(G1(x) /\ G2(x)) /\ (T = B \ x)`.
InvRegrouped ==
    (\E x \in SUBSET b : ((\A a \in x : a > 0) /\ (Cardinality(x) <= 3)) /\ (t = b \ x))
    <=> (t \subseteq b)

\* Helper-operator wrapping of both the body and the pinning equality.
InvHelperWrap ==
    (\E x \in SUBSET b : DeliverWrap(x, t, b)) <=> (t \subseteq b)
InvHelperEq ==
    (\E x \in SUBSET b : IsCompl(t, b, x)) <=> (t \subseteq b)

\* Trailing partial conjunct after `T = B \ x`: divides by `Cardinality(x)`
\* when `T # B`, short-circuiting safely on `x = W` when `T = B` or `T \not\subseteq B`.
InvTrailingPartial ==
    (t # b) => ((\E x \in SUBSET b : (t = b \ x) /\ ((1 \div Cardinality(x)) >= 0)) <=> (t \subseteq b))

\* Transition predicate using primed variables on both sides.
TransDirectAndCompl ==
    /\ (\E x \in SUBSET b : x = e') <=> (e' \subseteq b)
    /\ (\E x \in SUBSET b : t' = b \ x) <=> (t' \subseteq b)
    /\ (\E x \in SUBSET b : (b \ x = t') /\ (x # {} => (1 \div Cardinality(x)) >= 0)) <=> (t' \subseteq b)

Prop == [][TransDirectAndCompl]_<<b, t, e, flag>>
"#;
    let cfg = r#"INIT Init
NEXT Next
INVARIANT InvDirectLhs
INVARIANT InvDirectRhs
INVARIANT InvComplLhs
INVARIANT InvComplRhs
INVARIANT InvFilteredBaseCompl
INVARIANT InvRegrouped
INVARIANT InvHelperWrap
INVARIANT InvHelperEq
INVARIANT InvTrailingPartial
PROPERTY Prop
"#;
    let tla = module("SyntacticPerturb", src);
    let h = Harness::new(&tla, cfg);
    for inv in &h.invariants {
        assert!(!has_subsets_expr(&inv.body), "invariant {} must emit zero Subsets loops: {:?}", inv.name, inv.body);
    }
    for ap in &h.aprops {
        assert!(!has_subsets_expr(&ap.body), "action property {} must emit zero Subsets loops: {:?}", ap.name, ap.body);
    }
    assert_harness_ok("syntactic_perturbation", &h);
    check_compiled_matches_interp("SyntacticPerturb", src, cfg);
}

// ---------------------------------------------------------------------------
// 3. Expression quantifier element-guard pushdown & card bounds (non-pinned)
// ---------------------------------------------------------------------------

#[test]
fn expr_quant_narrows_element_guard_and_card_with_primed_and_non_alpha_atom() {
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES inTransit, target

Proc == {"zeta", "alpha", "mid"}
Box == [to : Proc, v : 1..2]

Init ==
    /\ inTransit = {[to |-> "zeta", v |-> 1], [to |-> "zeta", v |-> 2], [to |-> "alpha", v |-> 1]}
    /\ target = "zeta"

Next ==
    /\ inTransit' \in SUBSET {[to |-> "zeta", v |-> 1], [to |-> "zeta", v |-> 2], [to |-> "alpha", v |-> 1]}
    /\ target' \in Proc

\* Not witness-pinned: narrows via element-guard pushdown (referencing primed
\* `target'`) + cardinality lower bound in `quant_loops`.
TransNarrow ==
    \E boxes \in SUBSET inTransit :
        /\ Cardinality(boxes) >= 2
        /\ (\A box \in boxes : box.to = target')
        /\ (\E b \in boxes : b.v = 1)

Prop == [][TransNarrow \/ ~TransNarrow]_<<inTransit, target>>
"#;
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let tla = module("ExprQuantNarrow", src);
    let proc_shape = Shape::Atom(Arc::from([Value::str("zeta"), Value::str("alpha"), Value::str("mid")]));
    let box_shape = Shape::Record(Arc::from([(Sym::new("to"), proc_shape.clone()), (Sym::new("v"), Shape::Int { lo: 1, hi: 2 })]));
    let shapes = vec![Shape::Set { elem: Box::new(box_shape), max_card: 6, witness: SetWitness::Enumerated }, proc_shape];
    let h = Harness::with_shapes(&tla, cfg, shapes);
    assert!(!h.aprops.is_empty());
    let mut subs = Vec::new();
    collect_subsets(&h.aprops[0].body, &mut subs);
    assert!(
        !subs.is_empty() && subs.iter().all(|&(lo, hi, filtered)| lo == 2 && hi == u32::MAX && filtered),
        "expected element-guard Filter + min_card=2 in expression quantifier Subsets: {subs:?}"
    );
    assert_harness_ok("expr_quant_narrow", &h);
    check_compiled_matches_interp("ExprQuantNarrow", src, cfg);
}

#[test]
fn expr_quant_non_order_safe_bitset_pushes_guard_only_when_body_total() {
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES s

Init == s = {[tags |-> {1}, to |-> 1], [tags |-> {2}, to |-> 2]}
Next == s' \in SUBSET {[tags |-> {1}, to |-> 1], [tags |-> {2}, to |-> 2]}

\* Total remaining body over a non-order_safe Record-with-Bitset element: pushes guard.
InvTotal ==
    \E boxes \in SUBSET s :
        /\ (\A b \in boxes : b.to = 1)
        /\ Cardinality(boxes) >= 1

\* Partial remaining body over the same non-order_safe bitset: must NOT push guard
\* because bitset rank order differs from TLC order and could change error observability.
InvPartial ==
    \E boxes \in SUBSET s :
        /\ (\A b \in boxes : b.to = 1)
        /\ ((1 \div Cardinality(boxes)) >= 0)
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT InvTotal\nINVARIANT InvPartial\n";
    let tla = module("NonOrderSafeFilter", src);
    // A Record containing a small bitset field is rankable (`word_ranked_set`)
    // and TLC-comparable, while `order_safe` is false (bitset word order != TLC order).
    let tags = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2, witness: SetWitness::Enumerated };
    let rec_elem = Shape::Record(Arc::from([(Sym::new("tags"), tags), (Sym::new("to"), Shape::Int { lo: 1, hi: 2 })]));
    let shapes = vec![Shape::Set { elem: Box::new(rec_elem), max_card: 8, witness: SetWitness::Enumerated }];
    let h = Harness::with_shapes(&tla, cfg, shapes);
    assert_eq!(h.invariants.len(), 2);

    let mut total_subs = Vec::new();
    collect_subsets(&h.invariants[0].body, &mut total_subs);
    assert_eq!(total_subs, vec![(1, u32::MAX, true)], "total body over non-order_safe bitset must push Filter + min_card: {total_subs:?}");

    let mut partial_subs = Vec::new();
    collect_subsets(&h.invariants[1].body, &mut partial_subs);
    assert!(
        partial_subs.is_empty(),
        "partial body over non-order_safe bitset must refuse raw-order Subsets lowering and Filter pushdown: {partial_subs:?}"
    );
}

// ---------------------------------------------------------------------------
// 4. Negative soundness: non-subset T/E and failed element guard must be FALSE
// ---------------------------------------------------------------------------

#[test]
fn negative_soundness_non_subset_and_element_guard_evaluate_false() {
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES b, t, e

Init == b = {1, 2} /\ t = {1, 3} /\ e = {1, 3}

Next ==
    \/ (b' = {1, 2} /\ t' = {1, 3} /\ e' = {1, 3})
    \/ (b' = {1, 2} /\ t' = {1} /\ e' = {1})
    \/ (b' = {1, 2} /\ t' = {1, 2} /\ e' = {2})

\* Negative 1: `T = {1, 3}` is NOT a subset of `B = {1, 2}`; `B \ (B \ T) = {1} # T`.
InvNotSubsetCompl ==
    (t = {1, 3}) => ~(\E x \in SUBSET b : t = b \ x)

\* Negative 2a: `E = {1, 3}` is NOT a subset of `B = {1, 2}`.
InvNotSubsetDirect ==
    (e = {1, 3}) => ~(\E x \in SUBSET b : (\A a \in x : a > 0) /\ x = e)

\* Negative 2b: `E = {1}` IS a subset of `B = {1, 2}`, but fails `\A a \in x : a > 1`.
InvGuardFailsDirect ==
    (e = {1}) => ~(\E x \in SUBSET b : (\A a \in x : a > 1) /\ x = e)

\* Positive control: `E = {2}` passes both `E \subseteq B` and `\A a \in x : a > 1`.
InvGuardPassesDirect ==
    (e = {2}) => (\E x \in SUBSET b : (\A a \in x : a > 1) /\ x = e)
"#;
    let cfg = r#"INIT Init
NEXT Next
INVARIANT InvNotSubsetCompl
INVARIANT InvNotSubsetDirect
INVARIANT InvGuardFailsDirect
INVARIANT InvGuardPassesDirect
"#;
    let tla = module("NegNonSubset", src);
    // Explicitly test when `b` has narrower element shape `1..2` while `t`/`e` have `1..3`.
    let shapes = vec![
        Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2, witness: SetWitness::Enumerated },
        Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: SetWitness::Enumerated },
        Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: SetWitness::Enumerated },
    ];
    let h = Harness::with_shapes(&tla, cfg, shapes);
    for inv in &h.invariants {
        assert!(!has_subsets_expr(&inv.body), "invariant {} must still pin without Subsets loops: {:?}", inv.name, inv.body);
    }
    assert_harness_ok("neg_non_subset", &h);
    check_compiled_matches_interp("NegNonSubset", src, cfg);
}

// ---------------------------------------------------------------------------
// 5. Negative soundness: partial preceding conjunct & fallible witness refused
// ---------------------------------------------------------------------------

#[test]
fn negative_soundness_partial_preceding_conjunct_refuses_witness_pinning() {
    // 5a: Preceding partial conjunct BEFORE `T = B \ x` (`B = {1}`, `T = {}`,
    // so `W = {1}` has `Cardinality(W) = 1`, while `x = {}` raises div-by-zero).
    let src_compl = r#"EXTENDS Integers, FiniteSets
VARIABLES b, t
Init == b = {1} /\ t = {}
Next == b' = b /\ t' = t
InvPartialBeforeCompl ==
    \E x \in SUBSET b : ((1 \div Cardinality(x)) >= 0) /\ (t = b \ x)
"#;
    let cfg_compl = "INIT Init\nNEXT Next\nINVARIANT InvPartialBeforeCompl\n";
    let tla_compl = module("PartialBeforeCompl", src_compl);
    let h = Harness::new(&tla_compl, cfg_compl);
    assert!(
        has_subsets_expr(&h.invariants[0].body),
        "partial prefix before `T = B \\ x` must refuse witness pinning: {:?}",
        h.invariants[0].body
    );
    check_both_error_both_modes("PartialBeforeCompl", src_compl, cfg_compl);

    // 5b: Preceding partial conjunct BEFORE `x = E` (`B = {1}`, `E = {1}`).
    let src_direct = r#"EXTENDS Integers, FiniteSets
VARIABLES b, e
Init == b = {1} /\ e = {1}
Next == b' = b /\ e' = e
InvPartialBeforeDirect ==
    \E x \in SUBSET b : ((1 \div Cardinality(x)) >= 0) /\ (x = e)
"#;
    let cfg_direct = "INIT Init\nNEXT Next\nINVARIANT InvPartialBeforeDirect\n";
    let tla_direct = module("PartialBeforeDirect", src_direct);
    let h2 = Harness::new(&tla_direct, cfg_direct);
    assert!(
        has_subsets_expr(&h2.invariants[0].body),
        "partial prefix before `x = E` must refuse witness pinning: {:?}",
        h2.invariants[0].body
    );
    check_both_error_both_modes("PartialBeforeDirect", src_direct, cfg_direct);

    // 5c: Fallible witness `E = badFn[99]` guarded by an unsatisfiable total
    // preceding conjunct `Cardinality(x) > 5` on `B = {1, 2}`: must NOT hoist
    // `badFn[99]` and raise a spurious domain error.
    let src_fallible = r#"EXTENDS Integers, FiniteSets
VARIABLES b, f
Init == b = {1, 2} /\ f = [i \in {1} |-> {1}]
Next == b' = b /\ f' = f
InvFallibleWitnessGuarded ==
    ~(\E x \in SUBSET b : (Cardinality(x) > 5) /\ (x = f[99]))
"#;
    let cfg_fallible = "INIT Init\nNEXT Next\nINVARIANT InvFallibleWitnessGuarded\n";
    let tla_fallible = module("FallibleWitnessGuarded", src_fallible);
    let h3 = Harness::new(&tla_fallible, cfg_fallible);
    assert!(
        has_subsets_expr(&h3.invariants[0].body),
        "fallible witness expression must refuse witness pinning: {:?}",
        h3.invariants[0].body
    );
    let rep = h3.run_reachable(64);
    rep.assert_ok("fallible_witness_guarded");
    check_compiled_matches_interp("FallibleWitnessGuarded", src_fallible, cfg_fallible);
}

// ---------------------------------------------------------------------------
// 6. Action-level (`stmt/mod.rs`) witness pinning for direct & complement
// ---------------------------------------------------------------------------

fn stmt_has_subsets(s: &Stmt) -> bool {
    match s {
        Stmt::Branches(bs) => bs.iter().any(stmt_has_subsets),
        Stmt::Guard { cond, then } => has_subsets_expr(cond) || stmt_has_subsets(then),
        Stmt::If { cond, then, els } => has_subsets_expr(cond) || stmt_has_subsets(then) || stmt_has_subsets(els),
        Stmt::Then { first, paths } => stmt_has_subsets(first) || paths.iter().any(|p| stmt_has_subsets(&p.rest)),
        Stmt::Let { value, body, .. } | Stmt::Assign { value, body, .. } => has_subsets_expr(value) || stmt_has_subsets(body),
        Stmt::ForEach { set, body, .. } => has_subsets_expr(set) || stmt_has_subsets(body),
        Stmt::Repeat { set, body, rest, .. } => has_subsets_expr(set) || stmt_has_subsets(body) || stmt_has_subsets(rest),
        Stmt::Compose { first, second, paths, .. } => {
            stmt_has_subsets(first) || stmt_has_subsets(second) || paths.iter().any(|p| stmt_has_subsets(&p.rest))
        }
        Stmt::Stop | Stmt::Emit | Stmt::Error(_) | Stmt::Count(_) => false,
    }
}

#[test]
fn action_stmt_witness_pinning_eliminates_subsets_loop() {
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES b, rem, picked

Init == b = {1, 2, 3} /\ rem = {1, 2, 3} /\ picked = {}

\* Direct pinning in action: `x = rem` after `b` is available.
ActDirect ==
    \E x \in SUBSET b :
        /\ (\A a \in x : a >= 2)
        /\ x = rem
        /\ picked' = x
        /\ rem' = rem
        /\ b' = b

\* Complement pinning in action after `rem'` is already assigned.
ActComplAfterAssign ==
    /\ rem' \in {{}, {1}, {1, 2}, {2, 3}}
    /\ \E x \in SUBSET b :
        /\ (\A a \in x : a > 0)
        /\ rem' = b \ x
        /\ picked' = x
        /\ b' = b

Next == ActDirect \/ ActComplAfterAssign
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let tla = module("ActWitnessPin", src);
    let h = Harness::new(&tla, cfg);
    assert!(!h.actions.is_empty());
    for (i, a) in h.actions.iter().enumerate() {
        let a = a.as_ref().expect("action lowered");
        assert!(!stmt_has_subsets(&a.body), "action {} must witness-pin without Subsets loop: {:?}", h.base.actions()[i].name, a.body);
    }
    assert_harness_ok("act_witness_pin", &h);
    check_compiled_matches_interp("ActWitnessPin", src, cfg);
}

#[test]
fn overridden_comparison_skips_card_bounds_in_expr_and_action() {
    let src = r#"EXTENDS Naturals, FiniteSets
VARIABLE b
AtLeast(i, j) == i >= j
Init == b = {1, 2}
Next ==
    \/ (\E x \in SUBSET b : Cardinality(x) > 2 /\ b' = x)
    \/ b' = b
Inv == \E x \in SUBSET b : Cardinality(x) > 2
"#;
    let cfg = "CONSTANT > <- AtLeast\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let tla = module("OverriddenGtCard", src);
    let h = Harness::new(&tla, cfg);
    let mut subs = Vec::new();
    collect_subsets(&h.invariants[0].body, &mut subs);
    assert_eq!(subs, vec![(0, u32::MAX, false)], "overridden `>` must not narrow expr `Subsets` cardinality bounds: {subs:?}");
    let rep = h.run_reachable(4);
    rep.assert_ok("overridden_gt_card");
    check_compiled_matches_interp("OverriddenGtCard", src, cfg);
}
