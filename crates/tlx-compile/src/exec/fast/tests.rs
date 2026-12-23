//! Unit tests for `exec::fast` admission, rejection fixpoint, streaming caps,
//! frame `Value` release, and `cache_mem` eviction.

use super::*;
use tlx_layout::{Layout, Shape};

/// The rejection the closure compiler reports for the fixture below:
/// `Filter` compiles through the encoded path, which requires an encoded
/// set type, and a boxed `Val` is not one.
const REJECTED: &str = "expected an encoded type, got Val";

/// A typing with one state variable, enough for the `Val`-typed `Var` the
/// fixture reads (the verifier does not shape-check a `Val` state read).
fn typing() -> Typing {
    Typing::new(Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 10 }])))
}

/// A `FnDef` the common verifier accepts — a `Filter` over a `Val` set
/// binds its element as `Val` (`verify::source`) — but the closure
/// compiler rejects. This is the cause a `.ok()` at the lowering boundary
/// used to erase.
fn rejected_fn(name: &str) -> FnDef {
    FnDef {
        name: name.into(),
        params: Vec::new(),
        temps: vec![Ty::Val],
        ret: Ty::Val,
        body: Expr::new(
            Ty::Val,
            ExprKind::Filter {
                bind: 0,
                set: Expr::new(Ty::Val, ExprKind::Var(0)),
                pred: Expr::new(Ty::Bool, ExprKind::Const(Value::TRUE)),
            },
        ),
        budgeted: false,
    }
}

fn with_funcs(mut t: Typing, funcs: Vec<FnDef>) -> Typing {
    t.funcs = funcs;
    t.funcs_changed();
    t
}

/// A function the closure compiler rejects keeps its cause: a `.ok()` at
/// the lowering boundary must not erase why it is not covered.
#[test]
fn direct_rejection_keeps_the_cause() {
    let t = with_funcs(typing(), vec![rejected_fn("rejected")]);
    let p = Program::new(&t);
    assert!(p.funcs[0].is_none(), "the rejected function is not compiled");
    assert_eq!(p.reason(0), Some(&NotCoveredReason::Body(REJECTED.into())));
    assert_eq!(p.uncovered(&t, 8), vec![format!("rejected: {REJECTED}")]);
}

/// A function rejected only because it calls an uncompiled one records the
/// callee and its cause, transitively, not just "not compiled".
#[test]
fn transitive_rejection_names_the_callee_and_its_cause() {
    let caller = FnDef {
        name: "caller".into(),
        params: Vec::new(),
        temps: Vec::new(),
        ret: Ty::Val,
        body: Expr::new(Ty::Val, ExprKind::Call { func: 1, args: Vec::new() }),
        budgeted: false,
    };
    let t = with_funcs(typing(), vec![caller, rejected_fn("rejected")]);
    let p = Program::new(&t);
    assert!(p.funcs[0].is_none(), "a caller of an uncompiled function is not compiled");
    assert_eq!(p.reason(0), Some(&NotCoveredReason::Callee { func: 1, cause: Box::new(NotCoveredReason::Body(REJECTED.into())) }));
    assert_eq!(
        p.uncovered(&t, 8),
        vec![format!("caller: calls uncompiled function rejected: {REJECTED}"), format!("rejected: {REJECTED}"),]
    );
}

/// The diagnostic boundary appends the cause of a callee the compiler
/// could only name (a host region, a lowered expression).
#[test]
fn call_of_an_uncompiled_function_gains_its_cause() {
    let t = with_funcs(typing(), vec![rejected_fn("rejected")]);
    let p = Program::new(&t);
    let e = Expr::new(Ty::Val, ExprKind::Call { func: 0, args: Vec::new() });
    assert_eq!(p.expr(&t, &[], &[], &e).err().unwrap(), format!("call of uncompiled function rejected ({REJECTED})"));
}

/// Nothing about a fully compiled typing changes: no reason, no note, so
/// the hot path is untouched.
#[test]
fn compiled_functions_carry_no_reason_and_emit_no_note() {
    let t = Typing::new(Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 10 }])));
    let id = FnDef {
        name: "id".into(),
        params: vec![0],
        temps: vec![Ty::Int],
        ret: Ty::Int,
        body: Expr::new(Ty::Int, ExprKind::Temp(0)),
        budgeted: false,
    };
    let t = with_funcs(t, vec![id]);
    let p = Program::new(&t);
    assert!(p.funcs[0].is_some());
    assert_eq!(p.reason(0), None);
    assert!(p.uncovered(&t, 8).is_empty());
    let v = crate::verify::Program::new(&t, None, &[], &[], &[]).unwrap();
    let mut notes = Vec::new();
    let c = Compiled::from_verified(&v, &mut notes);
    assert!(c.prog.funcs[0].is_some());
    assert!(notes.is_empty(), "{notes:?}");
}

/// The note keeps the coverage counts and names the causes (bounded).
#[test]
fn note_reports_counts_and_names_the_causes() {
    let funcs: Vec<FnDef> = (0..10).map(|i| rejected_fn(&format!("f{i}"))).collect();
    let t = with_funcs(typing(), funcs);
    let v = crate::verify::Program::new(&t, None, &[], &[], &[]).unwrap();
    let mut notes = Vec::new();
    assert_eq!(Compiled::from_verified(&v, &mut notes).prog.uncovered(&t, 8).len(), 9);
    let note = notes.join("\n");
    assert!(note.contains("0/10 functions compiled"), "{note}");
    assert!(note.contains(&format!("f0: {REJECTED}")), "{note}");
    assert!(note.contains("(+2 more)"), "{note}");
}

/// A `Val`-returning function whose body is calls (`Compile` records
/// the callees); it is rejected only when a callee is.
fn caller(name: &str, params: Vec<u32>, temps: Vec<Ty>, body: Expr) -> FnDef {
    FnDef { name: name.into(), params, temps, ret: Ty::Val, body, budgeted: false }
}

/// `func(args)` at `Ty::Val` (the fixture functions return `Val`).
fn call(func: u32, args: Vec<Expr>) -> Expr {
    Expr::new(Ty::Val, ExprKind::Call { func, args })
}

/// The shared fixpoint repeats a round until one rejects nothing: the
/// first round rejects a direct callee, the next its caller, and the
/// stable round stops the driver.
#[test]
fn rejection_fixpoint_repeats_until_a_round_rejects_nothing() {
    let mut native = [true, true, false, true]; // 2 is rejected directly
    let mut rounds = 0;
    rejection_fixpoint(|| {
        rounds += 1;
        let before = native;
        let mut changed = false;
        // 1 calls 2, 3 calls 1: the rejection has to reach 3 through 1.
        for (i, callee) in [(1usize, 2usize), (3, 1)] {
            if native[i] && !before[callee] {
                native[i] = false;
                changed = true;
            }
        }
        changed
    });
    assert_eq!(rounds, 3, "reject 1, reject 3, then a stable round");
    assert_eq!(native, [true, false, false, false]);
}

/// A cycle of callers does not keep a member native: the rejection
/// reaches the caller, and the round that would re-reject the (already
/// rejected) origin is stable.
#[test]
fn rejection_fixpoint_closes_a_call_cycle() {
    let mut native = [true, false]; // 1 is rejected directly
    rejection_fixpoint(|| {
        let before = native;
        let mut changed = false;
        for (i, callee) in [(0usize, 1usize), (1, 0)] {
            if native[i] && !before[callee] {
                native[i] = false;
                changed = true;
            }
        }
        changed
    });
    assert_eq!(native, [false, false]);
}

/// A cycle of compiled functions is left alone: no member is rejected,
/// so the fixpoint terminates after one stable round.
#[test]
fn a_call_cycle_without_a_rejection_stays_compiled() {
    let t = with_funcs(typing(), vec![caller("a", vec![], vec![], call(1, vec![])), caller("b", vec![], vec![], call(0, vec![]))]);
    let p = Program::new(&t);
    assert!(p.funcs[0].is_some() && p.funcs[1].is_some(), "mutual recursion is native");
    assert_eq!(p.reason(0), None);
    assert_eq!(p.reason(1), None);
}

/// A rejection inside a call cycle reaches every member: `a` calls `b`,
/// `b` calls `a` and the rejected `r`, so both callers are rejected.
#[test]
fn a_rejection_inside_a_call_cycle_reaches_every_member() {
    let a = caller("a", vec![0], vec![Ty::Val], call(1, vec![]));
    let b = caller("b", vec![], vec![], call(0, vec![call(2, vec![])]));
    let t = with_funcs(typing(), vec![a, b, rejected_fn("r")]);
    let p = Program::new(&t);
    assert!(p.funcs[0].is_none() && p.funcs[1].is_none());
    assert_eq!(
        p.reason(0),
        Some(&NotCoveredReason::Callee {
            func: 1,
            cause: Box::new(NotCoveredReason::Callee { func: 2, cause: Box::new(NotCoveredReason::Body(REJECTED.into())) }),
        })
    );
}

/// A longer call chain names each callee on the way to the cause: the
/// reason nests once per hop and ends at the rejected function.
#[test]
fn a_transitive_rejection_chain_names_every_callee() {
    let funcs = vec![
        caller("c0", vec![], vec![], call(1, vec![])),
        caller("c1", vec![], vec![], call(2, vec![])),
        caller("c2", vec![], vec![], call(3, vec![])),
        rejected_fn("r3"),
    ];
    let t = with_funcs(typing(), funcs);
    let p = Program::new(&t);
    assert_eq!(
        p.reason(0),
        Some(&NotCoveredReason::Callee {
            func: 1,
            cause: Box::new(NotCoveredReason::Callee {
                func: 2,
                cause: Box::new(NotCoveredReason::Callee { func: 3, cause: Box::new(NotCoveredReason::Body(REJECTED.into())) }),
            }),
        })
    );
    let names = p.uncovered(&t, 8);
    assert_eq!(names.len(), 4, "the three callers and the rejected leaf are named: {names:?}");
    assert!(names[0].starts_with("c0: "), "{names:?}");
    assert!(names[0].contains(&format!("r3: {REJECTED}")), "{names:?}");
}

/// The callee a transitive rejection names is the one that was already
/// not compiled when the round began, not one rejected earlier in the
/// same round (the closure snapshots its candidates). Here `i` calls
/// `c` (rejected in this round) and `r` (rejected before it): the
/// reason is `r`, and `c` is not silently preferred.
#[test]
fn reason_names_the_callee_that_was_not_compiled_at_round_start() {
    let c = caller("c", vec![0], vec![Ty::Val], call(0, vec![]));
    let i = caller("i", vec![], vec![], call(1, vec![call(2, vec![])]));
    let t = with_funcs(typing(), vec![rejected_fn("r0"), c, rejected_fn("r2"), i]);
    let p = Program::new(&t);
    assert!(p.funcs[3].is_none(), "the caller of two rejected functions is rejected");
    assert_eq!(p.reason(3), Some(&NotCoveredReason::Callee { func: 2, cause: Box::new(NotCoveredReason::Body(REJECTED.into())) }));
    assert_eq!(p.reason(1), Some(&NotCoveredReason::Callee { func: 0, cause: Box::new(NotCoveredReason::Body(REJECTED.into())) }));
}

/// Action batch execution (`run_action_words`) must bail out immediately
/// on large boxed streaming domains (`SUBSET (IF x THEN 1..27 ELSE {})`),
/// while single-witness `ENABLED` probes inside both invariants
/// (`eval_pred_words`) and actions (`run_action_words`) keep streaming in
/// O(1) memory without bailing out.
#[test]
fn batch_action_bails_out_on_large_stream_while_enabled_streams() {
    let src = tlx_testkit::module(
        "FastBatchStreamBailout",
        r#"
EXTENDS Naturals
VARIABLE x
Init == x = TRUE
BatchAction == \E s \in SUBSET (IF x THEN 1..27 ELSE {}) : s = {} /\ x' = FALSE
EnabledInAction == ENABLED (\E s \in SUBSET (IF x THEN 1..27 ELSE {}) : x' = FALSE) /\ x' = FALSE
Next == BatchAction \/ EnabledInAction
Inv == ENABLED (\E s \in SUBSET (IF x THEN 1..27 ELSE {}) : x' = FALSE)
"#,
    );
    let base = tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
    let layout = Arc::new(tlx_layout::Layout::new(vec![tlx_layout::Shape::Bool]));
    let mut lowerer = crate::lower::Lowerer::with_typing(&base.ip, crate::types::Typing::new(layout));
    let a0_ir = lowerer.lower_action(&base.actions()[0]).expect("BatchAction lowered");
    let a1_ir = lowerer.lower_action(&base.actions()[1]).expect("EnabledInAction lowered");
    let inv_ir = lowerer.lower_pred("Inv", &base.invariant_exprs()[0]);
    let runner = CheckedRunner::new(base.ip.clone(), lowerer.into_typing());

    let mut emitted = 0usize;
    let r_big = runner.run_action(&a0_ir, &[Value::Bool(true)], &mut |_| {
        emitted += 1;
        Ok(true)
    });
    assert!(r_big.is_err(), "large streaming domain in batch action must bail out");
    assert_eq!(emitted, 0, "bailout must happen before emitting states");

    let r_small = runner.run_action(&a0_ir, &[Value::Bool(false)], &mut |_| {
        emitted += 1;
        Ok(true)
    });
    assert!(r_small.is_ok(), "SUBSET {{}} must run inline: {r_small:?}");
    assert_eq!(emitted, 1);

    let mut enabled_emitted = 0usize;
    let r_enabled_act = runner.run_action(&a1_ir, &[Value::Bool(true)], &mut |_| {
        enabled_emitted += 1;
        Ok(true)
    });
    assert!(r_enabled_act.is_ok(), "ENABLED inside action must stream: {r_enabled_act:?}");
    assert_eq!(enabled_emitted, 1);

    let r_pred = runner.eval_pred(&inv_ir, &[Value::Bool(true)]);
    assert!(r_pred.expect("Inv must stream"));
}

/// Typed `ExprKind::Subsets` over a 9-element encoded bitset (`2^9 = 512 > 256`)
/// must bail out before emitting in batch action mode (`run_action_words`),
/// while narrowed ranges (`s = {}` -> 1 subset), short-circuiting
/// `Stmt::Repeat` path-counting loops (both typed and boxed `2^27`), and
/// first-witness `ENABLED` probes succeed without bailing out.
#[test]
fn typed_subsets_batch_cap_refuses_above_256_and_preserves_narrowed_and_enabled() {
    let src = tlx_testkit::module(
        "FastTypedSubsetsCap",
        r#"
EXTENDS Naturals
VARIABLES base, chosen
Init == base = 1..9 /\ chosen = base
Wide == \E s \in SUBSET base : chosen' = s /\ UNCHANGED base
Narrow == \E s \in SUBSET base : s = {} /\ chosen' = s /\ UNCHANGED base
RepeatTyped == (\A s \in SUBSET base : 1 \in s \/ 2 \in s) /\ UNCHANGED <<base, chosen>>
RepeatBoxed == (\A s \in SUBSET (IF chosen = base THEN 1..27 ELSE {}) : 1 \in s \/ 2 \in s) /\ UNCHANGED <<base, chosen>>
Next == Wide \/ Narrow \/ RepeatTyped \/ RepeatBoxed
Inv == ENABLED (\E s \in SUBSET base : chosen' = s /\ UNCHANGED base)
"#,
    );
    let base_model = tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
    let set9 = tlx_layout::Shape::Set {
        elem: Box::new(tlx_layout::Shape::Int { lo: 1, hi: 9 }),
        max_card: 9,
        witness: tlx_layout::SetWitness::Enumerated,
    };
    let layout = Arc::new(tlx_layout::Layout::new(vec![set9.clone(), set9]));
    let mut lowerer = crate::lower::Lowerer::with_typing(&base_model.ip, crate::types::Typing::new(layout));
    let wide_ir = lowerer.lower_action(&base_model.actions()[0]).expect("Wide lowered");
    let narrow_ir = lowerer.lower_action(&base_model.actions()[1]).expect("Narrow lowered");
    let repeat_typed_ir = lowerer.lower_action(&base_model.actions()[2]).expect("RepeatTyped lowered");
    let repeat_boxed_ir = lowerer.lower_action(&base_model.actions()[3]).expect("RepeatBoxed lowered");
    let inv_ir = lowerer.lower_pred("Inv", &base_model.invariant_exprs()[0]);
    assert!(matches!(repeat_typed_ir.body, Stmt::Repeat { .. }), "expected Stmt::Repeat: {:?}", repeat_typed_ir.body);
    assert!(matches!(repeat_boxed_ir.body, Stmt::Repeat { .. }), "expected Stmt::Repeat: {:?}", repeat_boxed_ir.body);
    let runner = CheckedRunner::new(base_model.ip.clone(), lowerer.into_typing());

    let full9 = Value::Set((1..=9).map(Value::Int).collect());
    let s_full = [full9.clone(), full9];

    let mut wide_emitted = 0usize;
    let r_wide = runner.run_action(&wide_ir, &s_full, &mut |_| {
        wide_emitted += 1;
        Ok(true)
    });
    assert!(r_wide.is_err(), "9-element unnarrowed typed SUBSET must bail out in batch mode");
    assert_eq!(wide_emitted, 0, "typed SUBSET bailout must happen before buffering any successor");

    let mut narrow_emitted = 0usize;
    let r_narrow = runner.run_action(&narrow_ir, &s_full, &mut |_| {
        narrow_emitted += 1;
        Ok(true)
    });
    assert!(r_narrow.is_ok(), "narrowed s = {{}} (1 subset) must stay inline: {r_narrow:?}");
    assert_eq!(narrow_emitted, 1);

    // Short-circuiting path-counting `Stmt::Repeat` loops (both typed 9-element
    // and boxed 2^27) must succeed with 0 emissions and no bailout.
    for (label, ir) in [("RepeatTyped", &repeat_typed_ir), ("RepeatBoxed", &repeat_boxed_ir)] {
        let mut emitted = 0usize;
        let res = runner.run_action(ir, &s_full, &mut |_| {
            emitted += 1;
            Ok(true)
        });
        assert!(res.is_ok(), "{label} must stream and short-circuit without bailout: {res:?}");
        assert_eq!(emitted, 0, "{label} must emit 0 successors");
    }

    assert!(runner.eval_pred(&inv_ir, &s_full).expect("ENABLED over typed SUBSET must stream"));
}

/// Build a tiny 1-variable `Int 0..10` model + typing with two `Ty::Val`-taking
/// compiled `FnDef`s:
/// - func 0 (`consume_val`): stores its `Ty::Val` parameter into a local `Ty::Val`
///   temp and returns `1` (exercises callee-frame `vv` pooling in `fx.pool`);
/// - func 1 (`fail_with_val`): stores its `Ty::Val` parameter into a local `Ty::Val`
///   temp and divides `1 \div 0` to trigger a mid-frame `EvalError`.
fn val_release_runner() -> (Arc<Interp>, CheckedRunner) {
    let src = tlx_testkit::module("FastValRelease", "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\n");
    let base = tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\n");
    let consume_val = FnDef {
        name: "consume_val".into(),
        params: vec![0],
        temps: vec![Ty::Val, Ty::Val],
        ret: Ty::Int,
        body: Expr::new(
            Ty::Int,
            ExprKind::Let {
                temp: 1,
                value: Expr::new(Ty::Val, ExprKind::Temp(0)),
                body: Expr::new(Ty::Int, ExprKind::Const(Value::Int(1))),
            },
        ),
        budgeted: false,
    };
    let fail_with_val = FnDef {
        name: "fail_with_val".into(),
        params: vec![0],
        temps: vec![Ty::Val, Ty::Val],
        ret: Ty::Int,
        body: Expr::new(
            Ty::Int,
            ExprKind::Let {
                temp: 1,
                value: Expr::new(Ty::Val, ExprKind::Temp(0)),
                body: Expr::new(
                    Ty::Int,
                    ExprKind::IntBin(
                        IntOp::DivFloor,
                        Expr::new(Ty::Int, ExprKind::Const(Value::Int(1))),
                        Expr::new(Ty::Int, ExprKind::Const(Value::Int(0))),
                    ),
                ),
            },
        ),
        budgeted: false,
    };
    let t = with_funcs(typing(), vec![consume_val, fail_with_val]);
    let runner = CheckedRunner::new(base.ip.clone(), t);
    (base.ip, runner)
}

/// Boxed `Ty::Val` values materialized in `Frame::vv` and callee frames
/// (`fx.pool`) during `run_action_words` must be released immediately on normal
/// return, evaluation error, and panic unwinding (and recycled `BUFS` must keep
/// clean `assigned` flags after unwind).
#[test]
fn boxed_values_released_on_action_normal_error_and_unwind() {
    use std::panic::{catch_unwind, AssertUnwindSafe};

    let (_ip, runner) = val_release_runner();
    let payload: Arc<[Value]> = Arc::from([Value::Int(11), Value::Int(22), Value::Int(33)]);
    let mk_tracked = || Value::Set(Arc::clone(&payload));
    let s0_vals = [Value::Int(3)];

    let make_action = |name: &str, func: u32, next_val: i64| ActionFn {
        name: name.into(),
        params: Vec::new(),
        temps: vec![Ty::Val],
        body: Stmt::Let {
            temp: 0,
            value: Expr::new(Ty::Val, ExprKind::Const(mk_tracked())),
            body: Box::new(Stmt::Guard {
                cond: Expr::new(
                    Ty::Bool,
                    ExprKind::Eq(
                        Expr::new(Ty::Int, ExprKind::Call { func, args: vec![Expr::new(Ty::Val, ExprKind::Temp(0))] }),
                        Expr::new(Ty::Int, ExprKind::Const(Value::Int(1))),
                    ),
                ),
                then: Box::new(Stmt::Assign {
                    var: 0,
                    value: Expr::new(Ty::Int, ExprKind::Const(Value::Int(next_val))),
                    body: Box::new(Stmt::Emit),
                }),
            }),
        },
    };

    // Normal completion: outer `fr.vv` + callee `fx.pool` + `Assign`.
    {
        let action = make_action("normal_val", 0, 4);
        let mut emitted = 0usize;
        runner
            .run_action(&action, &s0_vals, &mut |_| {
                emitted += 1;
                Ok(true)
            })
            .expect("normal action must succeed");
        assert_eq!(emitted, 1);
    }
    assert_eq!(Arc::strong_count(&payload), 1, "run_action_words must drop all boxed Values on normal return");

    // Evaluation error mid-frame (after binding `fr.vv` & callee `fx.pool`).
    {
        let err_action = make_action("err_val", 1, 4);
        assert!(runner.run_action(&err_action, &s0_vals, &mut |_| Ok(true)).is_err());
    }
    assert_eq!(Arc::strong_count(&payload), 1, "run_action_words must drop all boxed Values on EvalError");

    // Panic unwind mid-frame (while `assigned[0] == true` & `fr.vv[0]` live).
    {
        let panic_action = make_action("panic_val", 0, 5);
        let unwound = catch_unwind(AssertUnwindSafe(|| {
            let _ = runner.run_action(&panic_action, &s0_vals, &mut |_| panic!("mid-frame unwind"));
        }));
        assert!(unwound.is_err(), "emit panic must unwind");
        // Subsequent run on the same thread must see clean `assigned` flags in recycled `BUFS`.
        let mut emitted = 0usize;
        runner
            .run_action(&panic_action, &s0_vals, &mut |_| {
                emitted += 1;
                Ok(true)
            })
            .expect("recycled BUFS after panic unwind must stay clean");
        assert_eq!(emitted, 1);
    }
    assert_eq!(Arc::strong_count(&payload), 1, "run_action_words must drop all boxed Values on panic unwind");
}

/// Boxed `Ty::Val` values materialized during `eval_words` and `eval_pred_words`
/// must be released immediately on both normal and error exits.
#[test]
fn boxed_values_released_on_eval_words_and_eval_pred() {
    let (_ip, runner) = val_release_runner();
    let payload: Arc<[Value]> = Arc::from([Value::Int(11), Value::Int(22), Value::Int(33)]);
    let mk_tracked = || Value::Set(Arc::clone(&payload));
    let s0_vals = [Value::Int(3)];
    let var0_ty = Ty::Enc(runner.typing.var_sid[0]);

    let make_expr = |func: u32| {
        Expr::new(
            var0_ty,
            ExprKind::Let {
                temp: 0,
                value: Expr::new(Ty::Val, ExprKind::Const(mk_tracked())),
                body: Expr::new(
                    var0_ty,
                    ExprKind::If(
                        Expr::new(
                            Ty::Bool,
                            ExprKind::Eq(
                                Expr::new(Ty::Int, ExprKind::Call { func, args: vec![Expr::new(Ty::Val, ExprKind::Temp(0))] }),
                                Expr::new(Ty::Int, ExprKind::Const(Value::Int(1))),
                            ),
                        ),
                        Expr::new(var0_ty, ExprKind::Var(0)),
                        Expr::new(var0_ty, ExprKind::Var(0)),
                    ),
                ),
            },
        )
    };

    {
        let ok_expr = make_expr(0);
        let mut out = Vec::new();
        runner.eval_words(&[Ty::Val], &ok_expr, &s0_vals, &mut out).expect("eval_words ok");
        assert_eq!(out.len(), runner.typing.layout.words);

        let err_expr = make_expr(1);
        out.clear();
        assert!(runner.eval_words(&[Ty::Val], &err_expr, &s0_vals, &mut out).is_err());
    }
    assert_eq!(Arc::strong_count(&payload), 1, "eval_words must drop all boxed Values on normal & error return");

    {
        let ok_pred = PredFn {
            name: "pred_ok".into(),
            temps: vec![Ty::Val],
            body: Expr::new(
                Ty::Bool,
                ExprKind::Let {
                    temp: 0,
                    value: Expr::new(Ty::Val, ExprKind::Const(mk_tracked())),
                    body: Expr::new(
                        Ty::Bool,
                        ExprKind::Eq(
                            Expr::new(Ty::Int, ExprKind::Call { func: 0, args: vec![Expr::new(Ty::Val, ExprKind::Temp(0))] }),
                            Expr::new(Ty::Int, ExprKind::Const(Value::Int(1))),
                        ),
                    ),
                },
            ),
        };
        assert!(runner.eval_pred(&ok_pred, &s0_vals).expect("eval_pred ok"));
    }
    assert_eq!(Arc::strong_count(&payload), 1, "eval_pred_words must drop all boxed Values on normal return");
}

/// Boxed `Ty::Val` values held in `composition_frame` (`COMPOSITION_BUFS`),
/// `Stmt::Compose` errors, and `spare_s1` (`ENABLED`) must be released
/// immediately on normal return, error, and panic unwinding.
#[test]
fn boxed_values_released_on_composition_and_spare_s1() {
    use std::panic::{catch_unwind, AssertUnwindSafe};

    let (_ip, runner) = val_release_runner();
    let payload: Arc<[Value]> = Arc::from([Value::Int(11), Value::Int(22), Value::Int(33)]);
    let mk_tracked = || Value::Set(Arc::clone(&payload));
    let s0_vals = [Value::Int(3)];
    let s0_words = runner.encode_state(&s0_vals);
    let run = Run::words(&runner.ip, &runner.typing, &runner.prog, 1);

    // Normal `composition_frame` + `finish_composition`.
    {
        let mut parent = Fx::new(&run, FrameSize { words: 1, ints: 0, vals: 2 }, &[], true);
        parent.s0 = &s0_words;
        parent.fr.vv[0] = Some(mk_tracked());
        parent.s1_dec[0] = Some(mk_tracked());
        let mut inner = parent.composition_frame(&s0_words, true);
        inner.fr.vv[1] = Some(mk_tracked());
        inner.s1_dec[0] = Some(mk_tracked());
        parent.fr = inner.finish_composition();
        // `COMPOSITION_BUFS` must already have dropped `inner.s1_dec[0]`.
        // Parent still holds `fr.vv[0]`, `fr.vv[1]`, and `s1_dec[0]`.
        assert_eq!(Arc::strong_count(&payload), 4);
    }
    assert_eq!(Arc::strong_count(&payload), 1, "composition_frame normal exit must drop all boxed Values");

    // Panic unwind inside `composition_frame` before `finish_composition`.
    let unwound_comp = catch_unwind(AssertUnwindSafe(|| {
        let mut parent = Fx::new(&run, FrameSize { words: 1, ints: 0, vals: 2 }, &[], true);
        parent.s0 = &s0_words;
        parent.fr.vv[0] = Some(mk_tracked());
        parent.s1_dec[0] = Some(mk_tracked());
        let mut inner = parent.composition_frame(&s0_words, true);
        inner.fr.vv[1] = Some(mk_tracked());
        inner.s1_dec[0] = Some(mk_tracked());
        panic!("mid-composition unwind");
    }));
    assert!(unwound_comp.is_err());
    assert_eq!(Arc::strong_count(&payload), 1, "composition_frame panic unwind must drop all boxed Values");

    // `Stmt::Compose` returning an evaluation error inside `first` and inside `second`.
    let assign_x = |v: i64| Stmt::Assign { var: 0, value: Expr::new(Ty::Int, ExprKind::Const(Value::Int(v))), body: Box::new(Stmt::Emit) };
    {
        let compose_err_first = ActionFn {
            name: "compose_err_first".into(),
            params: Vec::new(),
            temps: vec![Ty::Val],
            body: Stmt::Let {
                temp: 0,
                value: Expr::new(Ty::Val, ExprKind::Const(mk_tracked())),
                body: Box::new(Stmt::Compose {
                    first: Box::new(Stmt::Error("first failed".into())),
                    second: Box::new(assign_x(5)),
                    paths: vec![ComposePath { assigned: vec![true], rest: Stmt::Emit }],
                    count: false,
                }),
            },
        };
        assert!(runner.run_action(&compose_err_first, &s0_vals, &mut |_| Ok(true)).is_err());

        let compose_err_second = ActionFn {
            name: "compose_err_second".into(),
            params: Vec::new(),
            temps: vec![Ty::Val],
            body: Stmt::Let {
                temp: 0,
                value: Expr::new(Ty::Val, ExprKind::Const(mk_tracked())),
                body: Box::new(Stmt::Compose {
                    first: Box::new(assign_x(4)),
                    second: Box::new(Stmt::Error("second failed".into())),
                    paths: vec![],
                    count: false,
                }),
            },
        };
        assert!(runner.run_action(&compose_err_second, &s0_vals, &mut |_| Ok(true)).is_err());
    }
    assert_eq!(Arc::strong_count(&payload), 1, "Stmt::Compose error must drop all boxed Values");

    // `spare_s1` (`ENABLED` next-state pool) scrubs decoded values immediately.
    {
        let mut fx = Fx::new(&run, FrameSize::default(), &[], true);
        fx.recycle_spare_s1((vec![0u64; 1], vec![true], vec![Some(mk_tracked())]));
        assert_eq!(Arc::strong_count(&payload), 1, "recycle_spare_s1 must drop boxed Values immediately");
    }
}

/// `tlx_runtime::cache_mem::shrink()` must evict `exec::DEF_MEMOS`,
/// `exec::fast` `BUFS`, and `exec::fast` `COMPOSITION_BUFS` on the worker thread.
#[test]
fn cache_mem_shrink_evicts_fast_bufs_and_def_memos() {
    use std::rc::Rc;

    let _guard = crate::exec::PressureGuard::lock();
    let (ip, runner) = val_release_runner();
    let layout = runner.typing.layout.clone();
    let s0_vals = [Value::Int(2)];
    let s0_words = runner.encode_state(&s0_vals);

    // Populate `DEF_MEMOS`.
    let m1 = crate::exec::def_memo(&ip, &layout, &s0_words, false);
    assert!(Rc::ptr_eq(&m1, &crate::exec::def_memo(&ip, &layout, &s0_words, false)), "DEF_MEMOS must hit before shrink");
    assert_eq!(Rc::strong_count(&m1), 2, "DEF_MEMOS must hold one reference");

    // Populate `BUFS` and `COMPOSITION_BUFS`.
    let run = Run::words(&runner.ip, &runner.typing, &runner.prog, 1);
    {
        let mut parent = Fx::new(&run, FrameSize { words: 4, ints: 2, vals: 1 }, &[], true);
        parent.s0 = &s0_words;
        let inner = parent.composition_frame(&s0_words, true);
        parent.fr = inner.finish_composition();
    }
    assert!(frame::pool_stats(BufKind::Main).0 > 0, "BUFS must be populated");
    assert!(frame::pool_stats(BufKind::Composition).0 > 0, "COMPOSITION_BUFS must be populated");
    assert!(tlx_runtime::cache_mem::has_populated(), "populating caches must signal cache_mem");

    // Stage 1 pressure relief advances `cache_mem::epoch()`.
    assert!(tlx_runtime::cache_mem::shrink(), "cache_mem::shrink must advance epoch");

    // Worker-thread access evicts `DEF_MEMOS`.
    let m2 = crate::exec::def_memo(&ip, &layout, &s0_words, false);
    assert!(!Rc::ptr_eq(&m1, &m2), "DEF_MEMOS must miss and allocate a fresh StateMemo after shrink");
    assert_eq!(Rc::strong_count(&m1), 1, "prior DEF_MEMOS entry must be dropped after shrink");

    // Worker-thread access evicts `BUFS` and `COMPOSITION_BUFS`.
    let fresh_main = frame::acquire_bufs(BufKind::Main);
    assert_eq!(fresh_main.retained_bytes(), 0, "BUFS must evict pooled buffers after cache_mem::shrink");
    assert_eq!(frame::pool_stats(BufKind::Main), (0, 0));

    let fresh_comp = frame::acquire_bufs(BufKind::Composition);
    assert_eq!(fresh_comp.retained_bytes(), 0, "COMPOSITION_BUFS must evict pooled buffers after cache_mem::shrink");
    assert_eq!(frame::pool_stats(BufKind::Composition), (0, 0));
}

/// Oversized outlier frames / buffers (`> 256 KiB`) must not stay pinned in
/// `exec::fast` TLS pools (`BUFS` / `COMPOSITION_BUFS`).
#[test]
fn fast_pool_caps_outlier_frame_and_bufs_capacity() {
    let _guard = crate::exec::PressureGuard::lock();
    let (_ip, runner) = val_release_runner();
    let run = Run::words(&runner.ip, &runner.typing, &runner.prog, 1);
    let outlier_words = (frame::MAX_TLS_POOL_BYTES / std::mem::size_of::<u64>()) + 512;

    {
        let mut fx = Fx::new(&run, FrameSize { words: outlier_words, ints: 0, vals: 4 }, &[], true);
        fx.s1.resize(outlier_words, 0);
    }
    let (_, retained) = frame::pool_stats(BufKind::Main);
    assert!(retained <= frame::MAX_TLS_POOL_BYTES, "BUFS retained {retained} > {} bytes", frame::MAX_TLS_POOL_BYTES);
}
