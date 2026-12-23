//! Boxed regions (docs/mixed-mode.md §4): R3 folds an all-boxed
//! subtree into one interpreter fallback, R9 widens a binding construct
//! whose body depends on the element through a fallback into one fallback,
//! and hoists loop-invariant regions out of binding constructs (guarded by
//! a non-empty source). The transformed IR must evaluate exactly as before;
//! the region table lists the regions with their context.

use std::sync::Arc;

use tlx_compile::enc::mixed::{Reads, RegionCtx, RegionTable};
use tlx_compile::exec::fast;
use tlx_compile::ir::{Expr, ExprKind, PredFn, Ty};
use tlx_compile::lower::Lowerer;
use tlx_compile::types::Typing;
use tlx_eval::InterpModel;
use tlx_layout::{Layout, Shape};
use tlx_runtime::Model;
use tlx_value::Value;

const SPEC: &str = r#"---- MODULE Regions ----
EXTENDS Naturals, FiniteSets
VARIABLES x, p
S == 1..3
TC(R) == LET N == Cardinality(S)
             trcl[n \in Nat] == [a, b \in S |-> IF n = 0 THEN R[a, b]
                                               ELSE \/ trcl[n-1][a, b]
                                                    \/ \E c \in S : trcl[n-1][a, c] /\ trcl[n-1][c, b]]
         IN trcl[N]
Par == [a, b \in S |-> b = p[a]]
Init == x = 0 /\ p = <<1, 1, 2>>
Next == x < 3 /\ x' = x + 1 /\ p' = [p EXCEPT ![x + 1] = 1] /\ TC(Par)[1, 1] \in BOOLEAN
Fold == TC(Par)[1, 1] \in BOOLEAN
Reach == \A a \in S : TC(Par)[a, 1]
Hoist == \A a \in S : TC(Par)[1, 1] \in BOOLEAN /\ a + 5 > x
Guard == \A a \in {v \in S : v > x + 10} : TC(Par)[1, x + 4] /\ a > 0
====
"#;

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Fold\nINVARIANT Reach\nINVARIANT Hoist\nINVARIANT Guard\n";

fn setup() -> (InterpModel, Typing) {
    let model = tlx_testkit::spec::load(SPEC, CFG);
    let x = Shape::Int { lo: 0, hi: 3 };
    let p = Shape::Tuple(vec![Shape::Int { lo: 1, hi: 3 }; 3].into());
    (model, Typing::new(Arc::new(Layout::new(vec![x, p]))))
}

/// The invariant `name` lowered with typing, with or without regions, and
/// the typing extended with the shapes the lowering interned.
fn lower(model: &InterpModel, typing: &Typing, name: &str, regions: bool) -> (PredFn, Typing) {
    let i = model.invariant_names().iter().position(|n| n == name).expect("invariant");
    let mut lw = Lowerer::with_typing(&model.ip, typing.clone());
    lw.regions = regions;
    let p = lw.lower_pred(name, &model.invariant_exprs()[i]);
    (p, lw.into_typing())
}

/// The IR executor's verdict of `p` on the state (x, p).
fn eval(model: &InterpModel, typing: &Typing, p: &PredFn, x: i64, par: [i64; 3]) -> Result<bool, String> {
    let vals = vec![Value::Int(x), Value::Tuple(par.iter().map(|v| Value::Int(*v)).collect::<Vec<_>>().into())];
    let mut words = vec![0u64; typing.layout.words];
    typing.layout.encode_state(&vals, &mut words).expect("state fits the layout");
    let program = fast::Program::new(typing);
    let predicate = program.predicate(typing, p).expect("closure compilation");

    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
    unsafe { fast::eval_pred_words(&fast::Run::words(&model.ip, typing, &program, 1), &predicate, &words) }
        .map_err(|error| error.into_message())
}

fn count(e: &Expr, pred: &dyn Fn(&Expr) -> bool) -> usize {
    let mut n = pred(e) as usize;
    if !matches!(&*e.kind, ExprKind::Interp { .. }) {
        e.for_each_child(&mut |c| n += count(c, pred));
    }
    n
}

fn is_interp(e: &Expr) -> bool {
    matches!(&*e.kind, ExprKind::Interp { .. })
}

/// Both lowerings agree with the expected verdicts on two states.
fn check_same(model: &InterpModel, typing: &Typing, name: &str, want: [bool; 2]) -> (PredFn, PredFn) {
    let (on, ton) = lower(model, typing, name, true);
    let (off, toff) = lower(model, typing, name, false);
    for (k, par) in [[1, 1, 2], [2, 3, 3]].into_iter().enumerate() {
        for x in 0..=3 {
            assert_eq!(eval(model, &ton, &on, x, par), Ok(want[k]), "{name} with regions at x={x}, p={par:?}");
            assert_eq!(eval(model, &toff, &off, x, par), Ok(want[k]), "{name} without regions at x={x}, p={par:?}");
        }
    }
    (on, off)
}

#[test]
fn r3_folds_an_all_boxed_subtree() {
    let (model, typing) = setup();
    let (on, off) = check_same(&model, &typing, "Fold", [true, true]);
    // Without regions: `\in` of an application of a fallback.
    assert!(count(&off.body, &|e| matches!(&*e.kind, ExprKind::ValOp { .. } | ExprKind::Apply(..))) > 0);
    // With: one fallback for the whole expression.
    assert_eq!(count(&on.body, &is_interp), 1);
    assert_eq!(count(&on.body, &|e| matches!(&*e.kind, ExprKind::ValOp { .. } | ExprKind::Apply(..))), 0);
    match &*on.body.kind {
        ExprKind::Convert(x) => assert!(is_interp(x)),
        k => panic!("unexpected root {k:?}"),
    }
}

#[test]
fn r9_widens_a_quantifier_over_a_dependent_fallback() {
    let (model, typing) = setup();
    let (on, off) = check_same(&model, &typing, "Reach", [true, false]);
    let forall = |e: &Expr| matches!(&*e.kind, ExprKind::Forall { .. });
    assert_eq!(count(&off.body, &forall), 1);
    assert_eq!(count(&on.body, &forall), 0);
    assert_eq!(count(&on.body, &is_interp), 1);
}

#[test]
fn r9_hoists_an_invariant_region() {
    let (model, typing) = setup();
    let (on, off) = check_same(&model, &typing, "Hoist", [true, true]);
    assert!(matches!(&*off.body.kind, ExprKind::Forall { .. }));
    // `let t = <fallback> in \A a \in S : t /\ ...` (a constant source:
    // no emptiness guard).
    let ExprKind::Let { value, body, .. } = &*on.body.kind else { panic!("not hoisted: {:?}", on.body) };
    assert!(count(value, &is_interp) == 1 && !matches!(&*value.kind, ExprKind::If(..)));
    let ExprKind::Forall { body: inner, .. } = &*body.kind else { panic!("loop expected") };
    assert_eq!(count(inner, &is_interp), 0);
}

#[test]
fn r9_hoisting_is_guarded_by_a_non_empty_source() {
    let (model, typing) = setup();
    // The hoisted region fails (`4 + x` is outside the domain), but the
    // source is always empty: the quantifier holds, as without hoisting.
    let (on, _) = check_same(&model, &typing, "Guard", [true, true]);
    let mut lets = 0;
    let mut e = &on.body;
    while let ExprKind::Let { value, body, .. } = &*e.kind {
        if let ExprKind::If(c, ..) = &*value.kind {
            assert!(matches!(&*c.kind, ExprKind::Exists { .. }), "guard {c:?}");
        }
        lets += 1;
        e = body;
    }
    assert!(lets >= 2, "source and region bound before the loop: {:?}", on.body);
    assert!(matches!(&*e.kind, ExprKind::Forall { .. }));
}

#[test]
fn region_table_lists_regions_with_context() {
    let (model, typing) = setup();
    let mut lw = Lowerer::with_typing(&model.ip, typing);
    let mut regions = Vec::new();
    let hoist = lw.lower_pred("Hoist", &model.invariant_exprs()[2]);
    lw.pred_regions(&hoist, false, &mut regions);
    assert_eq!(regions.len(), 1, "{regions:?}");
    let r = &regions[0];
    assert_eq!((r.ctx, r.expr.ty, r.info.pure, r.info.enabled), (RegionCtx::StatePred, Ty::Bool, true, false));
    assert_eq!(&*r.info.func, "Hoist");
    assert!(r.inputs.is_empty());
    // The fallback reads `p` (through `Par`).
    assert_eq!(r.info.reads, Some(Reads { cur: vec![1], next: vec![] }));

    let next = lw.lower_action(&model.actions()[0]).expect("lowered");
    lw.action_regions(&next, false, &mut regions);
    assert!(regions.len() >= 2, "{regions:?}");
    let r = regions.last().unwrap();
    assert_eq!(r.ctx, RegionCtx::Action);
    // Evaluated after both assignments.
    assert_eq!(&r.assigned[..], &[true, true]);
    let typing = lw.into_typing();
    let table = RegionTable::new(&typing, regions.clone());
    assert!(table.canonical().starts_with("region 0 StatePred result Bool inputs [] assigned  temps"), "{}", table.canonical());
    assert!(table.canonical().contains("in \"Hoist\" pure reads [1]/[]"), "{}", table.canonical());
    assert_eq!(RegionTable::new(&typing, regions.clone()).hash(), table.hash());
    let mut fewer = regions;
    fewer.pop();
    assert_ne!(RegionTable::new(&typing, fewer).hash(), table.hash());
}

const PARAM_SPEC: &str = r#"---- MODULE ParamReads ----
EXTENDS Naturals, TLC
VARIABLES x, y
Ev(F(_)) == <>(ToString(F(1)) = "a")
Twice(G(_)) == Ev(G)
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ y' = y
Live == Ev(LAMBDA a : y + a)
Pass == Twice(LAMBDA a : y + a)
====
"#;

/// A fallback applying an operator parameter reads what the
/// argument bound to it reads: here a LAMBDA bound in the base environment
/// of a liveness atom (also when passed on through another operator).
#[test]
fn region_reads_follow_operator_parameters() {
    let model = tlx_testkit::spec::load(PARAM_SPEC, "INIT Init\nNEXT Next\nPROPERTY Live\nPROPERTY Pass\n");
    let typing = Typing::new(Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 0, hi: 0 }])));
    let mut n = 0;
    for a in &model.live.state_atoms {
        let tlx_eval::model::liveness::StateAtom::Pred(a) = a else { continue };
        let mut lw = Lowerer::with_typing(&model.ip, typing.clone());
        let p = lw.lower_pred_in("atom", &a.expr, &a.env, false);
        let mut regions = Vec::new();
        lw.pred_regions(&p, false, &mut regions);
        assert_eq!(regions.len(), 1, "{:?}", p.body);
        assert_eq!(regions[0].info.reads, Some(Reads { cur: vec![1], next: vec![] }), "{:?}", p.body);
        n += 1;
    }
    assert!(n >= 1);
}

const CALL_SPEC: &str = r#"---- MODULE CallReads ----
EXTENDS Integers, FiniteSets
VARIABLES y, x
Step(S) == S \cup {i \in 1..3 : i \notin S /\ x[i] < Cardinality(SUBSET S)}
RECURSIVE Grow(_)
Grow(S) == LET nxt == Step(S) IN IF nxt = S THEN S ELSE Grow(nxt)
Init == y = 0 /\ x \in [1..3 -> 0..2]
Next == UNCHANGED <<y, x>>
Inv == Grow({}) # {}
====
"#;

/// The first `Call` node of `e`.
fn find_call(e: &Expr) -> Option<Expr> {
    if matches!(&*e.kind, ExprKind::Call { .. }) {
        return Some(e.clone());
    }
    let mut found = None;
    e.for_each_child(&mut |c| {
        if found.is_none() {
            found = find_call(c);
        }
    });
    found
}

/// A region that calls a compiled function (a RECURSIVE operator) reads
/// what the function's body reads: the call `Grow({})` has no state
/// variable among its arguments, but its memo key must include `x`
/// (Cassandra Accord's NoStuck was memoized across states without it).
#[test]
fn region_reads_follow_compiled_functions() {
    let model = tlx_testkit::spec::load(CALL_SPEC, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let x = Shape::Tuple(vec![Shape::Int { lo: 0, hi: 2 }; 3].into());
    let typing = Typing::new(Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 0 }, x])));
    let mut lw = Lowerer::with_typing(&model.ip, typing);
    let p = lw.lower_pred("Inv", &model.invariant_exprs()[0]);
    let call = find_call(&p.body).unwrap_or_else(|| panic!("Grow compiled to a function: {:?}", p.body));
    assert_eq!(lw.region_reads(&call), Some(Reads { cur: vec![1], next: vec![] }), "{call:?}");
}

#[test]
fn pred_regions_inside_enabled_use_action_context() {
    let spec = r#"---- MODULE PredEnabledRegion ----
EXTENDS Integers
VARIABLE x
Inc == x < 2 /\ x' = x + 1
Init == x = 0
Next == UNCHANGED x
Inv == ENABLED (Inc /\ (ENABLED Inc)')
====
"#;
    let model = tlx_testkit::spec::load(spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let typing = Typing::new(Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }])));
    let mut lw = Lowerer::with_typing(&model.ip, typing);
    let p = lw.lower_pred("Inv", &model.invariant_exprs()[0]);
    let mut regions = Vec::new();
    lw.pred_regions(&p, false, &mut regions);
    assert_eq!(regions.len(), 1, "expected one host region for inner primed ENABLED: {:?}", p.body);
    assert!(regions[0].info.enabled);
    assert_eq!(regions[0].ctx, tlx_compile::enc::mixed::RegionCtx::Action);
    assert_eq!(&*regions[0].assigned, &[true]);
}

/// Evaluate `p` via the IR closure executor on an arbitrary encoded state.
fn eval_state(model: &InterpModel, typing: &Typing, p: &PredFn, vals: &[Value]) -> Result<bool, String> {
    let mut words = vec![0u64; typing.layout.words];
    typing.layout.encode_state(vals, &mut words).expect("state fits the layout");
    let program = fast::Program::new(typing);
    let predicate = program.predicate(typing, p).expect("closure compilation");
    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
    unsafe { fast::eval_pred_words(&fast::Run::words(&model.ip, typing, &program, 1), &predicate, &words) }
        .map_err(|error| error.into_message())
}

/// Explore `src`/`cfg` across `-interp`, closure IR, C, and Cranelift JIT in
/// both `-tlc` compatibility mode and default mode, under both normal and
/// `TLX_PARANOID=1` settings. Returns the compatibility-mode interpreter report.
fn assert_all_modes_and_backends(src: &str, cfg: &str, layout: &Arc<Layout>, label: &str) -> tlx_runtime::Report<tlx_eval::model::State> {
    let compat_rep = crate::support::assert_explore_all_backends_and_paranoid(src, cfg, layout, label);
    // Also verify default mode (`set_compatibility(false)`) verdict soundness
    // across every compiled backend and `TLX_PARANOID=1`.
    let base = Arc::new(tlx_testkit::spec::load(src, cfg));
    base.ip.set_compatibility(false);
    let opts = tlx_runtime::Options { workers: 1, check_deadlock: false, ..Default::default() };
    let interp = tlx_runtime::explore(base.as_ref(), &opts);
    for paranoid in [false, true] {
        for (backend, settings) in crate::support::backends(paranoid) {
            let model = tlx_compile::enc::EncModel::new(base.clone(), layout.clone(), vec![], &settings);
            let compiled = tlx_runtime::explore(&model, &opts);
            assert_eq!(compiled.outcome, interp.outcome, "{label} default: {backend} (paranoid={paranoid}) outcome mismatch");
        }
    }
    compat_rep
}

/// Negative regressions: a fallible host region (`"a" = 1`) in sibling `k > 0`
/// of a strict binary node or `ExprKind::Let` body must NOT hoist ahead of an
/// earlier fallible sibling (`10 \div x`). Reversing the operand order puts
/// `"a" = 1` in child `0`, where hoisting preserves TLC's error order.
#[test]
fn sibling_hoisting_preserves_left_to_right_error_order() {
    let spec = r#"---- MODULE SiblingErrorOrder ----
EXTENDS Integers
VARIABLE z
Init == z = 0
Next == UNCHANGED z
DivThenCmp == \E x \in {0} : (10 \div x) + (IF "a" = 1 THEN 1 ELSE 0) = 0
LetDivThenCmp == \E x \in {0} : LET y == 10 \div x IN y + (IF "a" = 1 THEN y ELSE 0) = 0
LetShareDivThenCmp == \E x \in {0} : (10 \div x) \in {IF "a" = 1 THEN 1 ELSE 2}
LetLazyCmpFirst == \E x \in {0} : LET y == 10 \div x IN (IF "a" = 1 THEN y ELSE 0) = 0
CmpThenDiv == \E x \in {0} : (IF "a" = 1 THEN 1 ELSE 0) + (10 \div x) = 0
ExceptOutOfDom == \E x \in {0} : LET f == <<1, 2>> IN [f EXCEPT ![x] = (IF "a" = 1 THEN 1 ELSE 0)] = f
====
"#;
    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }]));
    let typing = Typing::new(layout.clone());

    for (inv, expect_hoisted, expect_err_substr, forbid_err_substr) in [
        ("DivThenCmp", false, "\\div is 0", "equality of string"),
        ("LetDivThenCmp", false, "\\div is 0", "equality of string"),
        ("LetShareDivThenCmp", false, "\\div is 0", "equality of string"),
        // In TLA+, `LET y == 10 \div x IN IF "a" = 1 THEN y ELSE 0` is lazy in `y`,
        // so `"a" = 1` legitimately runs first and matches `-interp`.
        ("LetLazyCmpFirst", true, "equality of string", "\\div is 0"),
        ("CmpThenDiv", true, "equality of string", "\\div is 0"),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\n");
        let model = tlx_testkit::spec::load(spec, &cfg);
        let (p, tp) = lower(&model, &typing, inv, true);
        let hoisted_outside = matches!(&*p.body.kind, ExprKind::Let { .. });
        assert_eq!(hoisted_outside, expect_hoisted, "{inv}: unexpected IR hoisting shape: {:?}", p.body);

        // Closure IR executor must produce the exact first error without reversing order.
        let ir_err = eval_state(&model, &tp, &p, &[Value::Int(0)]).expect_err(inv);
        let ir_lower = ir_err.to_ascii_lowercase();
        assert!(ir_lower.contains(expect_err_substr), "{inv}: expected {expect_err_substr:?} in IR error, got: {ir_err}");
        assert!(!ir_lower.contains(forbid_err_substr), "{inv}: unexpected {forbid_err_substr:?} in IR error, got: {ir_err}");

        // Interpreter, IR, C, and JIT must all agree under both normal and `TLX_PARANOID=1`.
        let rep = assert_all_modes_and_backends(spec, &cfg, &layout, inv);
        let tlx_runtime::Outcome::Error(msg) = rep.outcome else {
            panic!("{inv}: expected runtime error, got {:?}", rep.outcome);
        };
        assert!(msg.to_ascii_lowercase().contains(expect_err_substr), "{inv}: unexpected outcome error: {msg}");
    }

    // `ExceptIndex`: out-of-domain update must not evaluate or hoist its conditional RHS.
    let cfg = "INIT Init\nNEXT Next\nINVARIANT ExceptOutOfDom\n";
    let model = tlx_testkit::spec::load(spec, cfg);
    let (p, tp) = lower(&model, &typing, "ExceptOutOfDom", true);
    assert!(!matches!(&*p.body.kind, ExprKind::Let { .. }), "ExceptOutOfDom must not hoist conditional EXCEPT RHS: {:?}", p.body);
    assert_eq!(eval_state(&model, &tp, &p, &[Value::Int(0)]), Ok(true));
    let rep = assert_all_modes_and_backends(spec, cfg, &layout, "ExceptOutOfDom");
    assert_eq!(rep.outcome, tlx_runtime::Outcome::Ok);
}

/// Negative regressions for `CHOOSE` multi-conjunct hoisting: fallible
/// loop-invariant typed subexpressions in conjuncts `i >= 1` must NOT hoist
/// past short-circuiting or earlier-failing conjuncts.
#[test]
fn choose_conjunct_hoisting_blocks_fallible_tail_conjuncts() {
    let spec = r#"---- MODULE ChooseFallibleTail ----
EXTENDS Integers, Sequences
VARIABLE z, n
Init == z = 0 /\ n = 3
Next == UNCHANGED <<z, n>>
NoWitnessConst == (CHOOSE x \in {1, 2} : (x = 3) /\ (\E y \in {1} : 10 \div z = y)) = 0
NoWitnessVar == (CHOOSE x \in {1, 2} : (x = n) /\ (\E y \in {1} : 10 \div z = y)) = 0
NoWitnessZeroBased == (CHOOSE x \in 0..(n - 1) : (x = n) /\ (\E y \in {1} : 10 \div z = y)) = 0
OutOfDomFirst == (CHOOSE x \in {0, 1} : (<<>>[x + 1] = 0) /\ (\E y \in {1} : 10 \div z = y)) = 0
ThreeConjuncts == (CHOOSE x \in {1, 2} : (x = n) /\ (\A y \in 1..3 : y <= z + 3) /\ (\E y \in {1} : 10 \div z = y)) = 0
====
"#;
    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 1, hi: 3 }]));
    let typing = Typing::new(layout.clone());

    // `NoWitnessConst`: `x = 3` folds to `FALSE`, short-circuiting `And` before `10 \div z`.
    {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT NoWitnessConst\n";
        let model = tlx_testkit::spec::load(spec, cfg);
        let (p, tp) = lower(&model, &typing, "NoWitnessConst", true);
        let ir_err = eval_state(&model, &tp, &p, &[Value::Int(0), Value::Int(3)]).expect_err("NoWitnessConst");
        assert!(ir_err.to_ascii_lowercase().contains("choose"), "NoWitnessConst IR error: {ir_err}");
        assert!(!ir_err.to_ascii_lowercase().contains("\\div is 0"), "NoWitnessConst IR error: {ir_err}");
        let rep = assert_all_modes_and_backends(spec, cfg, &layout, "NoWitnessConst");
        let tlx_runtime::Outcome::Error(msg) = rep.outcome else {
            panic!("NoWitnessConst: expected error outcome, got {:?}", rep.outcome);
        };
        assert!(msg.to_ascii_lowercase().contains("choose"), "NoWitnessConst outcome: {msg}");
    }

    for (inv, expect_ir_substr, forbid_ir_substr, expect_foralls_hoisted) in [
        ("NoWitnessVar", "choose", "\\div is 0", 0usize),
        ("NoWitnessZeroBased", "choose", "\\div is 0", 0usize),
        ("OutOfDomFirst", "out of bounds", "\\div is 0", 0usize),
        // In `ThreeConjuncts`, the total middle conjunct `\A y \in 1..3 : y <= z + 3`
        // STILL hoists outside `CHOOSE`, while the fallible 3rd conjunct stays inside.
        ("ThreeConjuncts", "choose", "\\div is 0", 1usize),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\n");
        let model = tlx_testkit::spec::load(spec, &cfg);
        let (p, tp) = lower(&model, &typing, inv, true);

        // Locate the `Choose` node and verify no fallible `Exists` was hoisted ahead of it.
        let choose_exists = count_inside_choose(&p.body, &|e| matches!(&*e.kind, ExprKind::Exists { .. }));
        let total_exists = count(&p.body, &|e| matches!(&*e.kind, ExprKind::Exists { .. }));
        assert!(choose_exists >= 1 && choose_exists == total_exists, "{inv}: fallible Exists hoisted out of CHOOSE: {:?}", p.body);

        let total_foralls = count(&p.body, &|e| matches!(&*e.kind, ExprKind::Forall { .. }));
        let choose_foralls = count_inside_choose(&p.body, &|e| matches!(&*e.kind, ExprKind::Forall { .. }));
        assert_eq!(
            total_foralls - choose_foralls,
            expect_foralls_hoisted,
            "{inv}: expected {expect_foralls_hoisted} hoisted total Forall(s) outside CHOOSE: {:?}",
            p.body
        );

        let ir_err = eval_state(&model, &tp, &p, &[Value::Int(0), Value::Int(3)]).expect_err(inv);
        let ir_lower = ir_err.to_ascii_lowercase();
        assert!(ir_lower.contains(expect_ir_substr), "{inv}: expected {expect_ir_substr:?} in IR error, got: {ir_err}");
        assert!(!ir_lower.contains(forbid_ir_substr), "{inv}: unexpected {forbid_ir_substr:?} in IR error, got: {ir_err}");

        let rep = assert_all_modes_and_backends(spec, &cfg, &layout, inv);
        let tlx_runtime::Outcome::Error(msg) = rep.outcome else {
            panic!("{inv}: expected error outcome, got {:?}", rep.outcome);
        };
        assert!(msg.to_ascii_lowercase().contains(expect_ir_substr), "{inv}: unexpected outcome error: {msg}");
    }
}

/// Count nodes matching `pred` inside any `ExprKind::Choose` subtree of `e`.
fn count_inside_choose(e: &Expr, pred: &dyn Fn(&Expr) -> bool) -> usize {
    if matches!(&*e.kind, ExprKind::Choose { .. }) {
        return count(e, pred);
    }
    let mut n = 0;
    if !matches!(&*e.kind, ExprKind::Interp { .. }) {
        e.for_each_child(&mut |c| n += count_inside_choose(c, pred));
    }
    n
}

/// Positive preservation & syntactic perturbations:
/// 1. Total second/middle conjuncts in `CHOOSE` (over both `1..n` and `0..n-1`)
///    still hoist outside `CHOOSE`.
/// 2. `x \in BoxedSetExpr` where child `0` is `Convert(Temp(x))` to `Ty::Val`
///    and `LET` with a `Tuple` of `Convert(Temp(x))` still hoist loop-invariant
///    expressions from subsequent siblings via `expr_infallible_for_order`.
#[test]
fn total_and_infallible_hoisting_is_preserved() {
    let spec = r#"---- MODULE HoistPositive ----
EXTENDS Integers, FiniteSets, TLC
VARIABLE z, n
Step(S) == S \cup {i \in 1..3 : i \notin S /\ i <= z - 3}
RECURSIVE Grow(_)
Grow(S) == LET nxt == Step(S) IN IF nxt = S THEN S ELSE Grow(nxt)
Init == z = 3 /\ n = 4
Next == UNCHANGED <<z, n>>
ChooseTotal == (CHOOSE x \in 1..4 : (x > 1) /\ (\A y \in 1..3 : y <= z)) = 2
ChooseTotalThree == (CHOOSE x \in 1..4 : (x > 1) /\ (\A y \in 1..3 : y <= z) /\ (x < 4)) = 2
ChooseTotalZeroBased == (CHOOSE x \in 0..(n - 1) : (x > 0) /\ (\A y \in 0..(n - 1) : y < n)) = 1
BoxedMemberHoist == ~(\E x \in {"a", "b"} : x \in Grow({}))
LetTupleHoist == \E x \in 1..3 : LET pair == <<x, 1>> IN (ToString(z) = "3") /\ pair[1] = x
====
"#;
    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 5 }, Shape::Int { lo: 1, hi: 5 }]));
    let typing = Typing::new(layout.clone());

    for inv in ["ChooseTotal", "ChooseTotalThree", "ChooseTotalZeroBased"] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\n");
        let model = tlx_testkit::spec::load(spec, &cfg);
        let (p, tp) = lower(&model, &typing, inv, true);
        let total_foralls = count(&p.body, &|e| matches!(&*e.kind, ExprKind::Forall { .. }));
        let inside_choose = count_inside_choose(&p.body, &|e| matches!(&*e.kind, ExprKind::Forall { .. }));
        assert_eq!(total_foralls, 1, "{inv}: expected one Forall: {:?}", p.body);
        assert_eq!(inside_choose, 0, "{inv}: expected total Forall hoisted outside CHOOSE: {:?}", p.body);
        assert_eq!(eval_state(&model, &tp, &p, &[Value::Int(3), Value::Int(4)]), Ok(true));
        let rep = assert_all_modes_and_backends(spec, &cfg, &layout, inv);
        assert_eq!(rep.outcome, tlx_runtime::Outcome::Ok);
    }

    // `\E x \in {"a", "b"} : x \in Grow({})` lowers to
    // `Convert(Bool, ValOp(In, [Convert(Val, Temp(x)), Convert(Val, Call(Grow))]))`.
    // Because `Grow` is recursive, `total_filter_predicate` does NOT prove `Call(Grow)` total,
    // so hoisting it out of `\E` directly proves `expr_infallible_for_order` accepted `Convert(Val, Temp(x))`.
    let cfg = "INIT Init\nNEXT Next\nINVARIANT BoxedMemberHoist\n";
    let model = tlx_testkit::spec::load(spec, cfg);
    let (p, tp) = lower(&model, &typing, "BoxedMemberHoist", true);
    let inner = match &*p.body.kind {
        ExprKind::Not(x) => x,
        _ => &p.body,
    };
    let ExprKind::Let { value, body, .. } = &*inner.kind else {
        panic!("BoxedMemberHoist: expected Call(Grow) hoisted outside Exists, got: {:?}", p.body);
    };
    assert_eq!(count(value, &|e| matches!(&*e.kind, ExprKind::Call { .. })), 1, "hoisted Call: {:?}", p.body);
    assert_eq!(count(body, &|e| matches!(&*e.kind, ExprKind::Call { .. })), 0, "Call must leave Exists body: {:?}", p.body);
    assert_eq!(eval_state(&model, &tp, &p, &[Value::Int(3), Value::Int(4)]), Ok(true));
    let rep = assert_all_modes_and_backends(spec, cfg, &layout, "BoxedMemberHoist");
    assert_eq!(rep.outcome, tlx_runtime::Outcome::Ok);

    // `LetTupleHoist`: child 0 of `Let` is `<<x, 1>>` (infallible), so the loop-invariant
    // boxed `ToString(z) = "3"` host region in `Let.body` still hoists outside `\E`.
    let cfg = "INIT Init\nNEXT Next\nINVARIANT LetTupleHoist\n";
    let model = tlx_testkit::spec::load(spec, cfg);
    let (p, tp) = lower(&model, &typing, "LetTupleHoist", true);
    let ExprKind::Let { value, body, .. } = &*p.body.kind else {
        panic!("LetTupleHoist: expected ToString host region hoisted outside Exists, got: {:?}", p.body);
    };
    assert!(count(value, &|e| matches!(&*e.kind, ExprKind::ValOp { .. })) >= 1, "hoisted region: {:?}", p.body);
    assert_eq!(count(body, &|e| matches!(&*e.kind, ExprKind::ValOp { .. })), 0, "region must leave Exists body: {:?}", p.body);
    assert_eq!(eval_state(&model, &tp, &p, &[Value::Int(3), Value::Int(4)]), Ok(true));
    let rep = assert_all_modes_and_backends(spec, cfg, &layout, "LetTupleHoist");
    assert_eq!(rep.outcome, tlx_runtime::Outcome::Ok);
}

/// `IterFold` (`FoldSet`) evaluates `init` before `set` and `body`; hoisting
/// must bind `init` first so a fallible `init` (`10 \div z`) is never overtaken
/// by a fallible expression in `body`.
#[test]
fn iter_fold_hoisting_preserves_init_before_body_error_order() {
    let spec = r#"---- MODULE FoldInitOrder ----
EXTENDS Integers, FiniteSetsExt
VARIABLE z
Init == z = 0
Next == UNCHANGED z
Op(a, b) == a + b + (IF "a" = 1 THEN 1 ELSE 0)
Inv == FoldSet(Op, 10 \div z, {1, 2}) = 0
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }]));
    let typing = Typing::new(layout.clone());
    let model = tlx_testkit::spec::load(spec, cfg);
    let (p, tp) = lower(&model, &typing, "Inv", true);
    let ir_err = eval_state(&model, &tp, &p, &[Value::Int(0)]).expect_err("expected division by zero");
    assert!(ir_err.to_ascii_lowercase().contains("\\div is 0"), "expected division by zero in IR, got: {ir_err}");
    assert!(!ir_err.to_ascii_lowercase().contains("compare"), "must not evaluate body ahead of init: {ir_err}");
    let rep = assert_all_modes_and_backends(spec, cfg, &layout, "FoldInitOrder");
    let tlx_runtime::Outcome::Error(msg) = rep.outcome else {
        panic!("expected error outcome, got {:?}", rep.outcome);
    };
    assert!(msg.to_ascii_lowercase().contains("\\div is 0"), "unexpected error: {msg}");
}
