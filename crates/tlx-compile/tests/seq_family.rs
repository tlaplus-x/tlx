//! The value (sequence) operation family (`Slice`, `Index`, `ExceptIndex`,
//! `SeqLen`, `SeqIndex`, `SeqTail`, `SeqSub`, `SeqFilter`, `SeqConcat`,
//! `SeqAppend`, ...) after it moved out of the per-backend `encoded.rs`
//! dispatchers into `expr/sequences.rs` (cleanup batch A16).
//!
//! - `seq_family_agrees_across_tiers` drives one spec that lowers the whole
//!   family through the differential harness: the closure executor and the
//!   native tier (generated C, or the Cranelift library under `TLX_JIT=1`)
//!   must agree with the interpreter on every reachable state and on random
//!   states of the layout, including the empty-sequence, out-of-bounds and
//!   sub-sequence errors the family guards against;
//! - `seq_family_c_keeps_the_guards` inspects the generated C and pins the
//!   family's contracts: the empty-`Tail` guard, the 1-based `SeqIndex`
//!   bound, the `SubSeq` range check, the `max_len` capacity guards of
//!   `SeqConcat` / `SeqAppend`, whole-word `memmove` shifting and no
//!   per-operation FFI helper or host delegation.

use tlx_compile::cgen::CGen;
use tlx_runtime::Model;
use tlx_testkit::diff::{DiffReport, Harness};
use tlx_testkit::{module, seed, Rng};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n";

/// The action names mark the family member and the failure mode they lower
/// to:
///
/// - `Push`/`Pop` are `Append`/`Tail` (`SeqAppend` / `SeqTail`);
/// - `PopEmpty` is `Tail` of the empty sequence (`SeqTail`'s guard);
/// - `Cat` is `\o` (`SeqConcat`), `Sub` is `SubSeq` (`SeqSub`);
/// - `SubErr` asks for a sub-sequence past the end (`SeqSub`'s guard);
/// - `Flt` is `SelectSeq` (`SeqFilter`);
/// - `Write` is an in-place `EXCEPT` on a sequence (`Slice` + `ExceptIndex`
///   + `Pack`);
/// - `Pair` builds a word-aligned tuple of sequences (`Concat`);
/// - `Idxt` indexes a tuple (`Index`) and the sequence (`SeqIndex`);
/// - `IdxErr` indexes one past the end (`SeqIndex`'s bound);
/// - `Clear` empties the sequence.
const SEQ: &str = r#"EXTENDS Naturals, Sequences
VARIABLES q, t, p
Init == q = <<>> /\ t = <<0, 0, 0>> /\ p = << <<>>, <<>> >>
Push == Len(q) < 3 /\ \E v \in 1..2 : q' = Append(q, v) /\ UNCHANGED <<t, p>>
Pop == Len(q) > 0 /\ q' = Tail(q) /\ UNCHANGED <<t, p>>
PopEmpty == Len(q) = 0 /\ q' = Tail(q) /\ UNCHANGED <<t, p>>
Cat == Len(q) <= 1 /\ q' = q \o q /\ UNCHANGED <<t, p>>
Sub == Len(q) >= 2 /\ q' = SubSeq(q, 2, Len(q)) /\ UNCHANGED <<t, p>>
SubErr == q' = SubSeq(q, 2, Len(q) + 1) /\ UNCHANGED <<t, p>>
Flt == q' = SelectSeq(q, LAMBDA e : e = 1) /\ UNCHANGED <<t, p>>
Write == \E i \in 1..Len(q) : q' = [q EXCEPT ![i] = IF @ = 1 THEN 2 ELSE 1] /\ UNCHANGED <<t, p>>
Pair == p' = <<q, q>> /\ UNCHANGED <<q, t>>
Idxt == \E i \in 1..Len(q) : t' = <<q[i], t[2], t[3]>> /\ UNCHANGED <<q, p>>
IdxErr == \E i \in 1..Len(q) + 1 : t' = <<q[i], t[2], t[3]>> /\ UNCHANGED <<q, p>>
Clear == q' = <<>> /\ t' = t /\ p' = p
Next == Push \/ Pop \/ PopEmpty \/ Cat \/ Sub \/ SubErr \/ Flt \/ Write \/ Pair \/ Idxt \/ IdxErr \/ Clear
Inv1 == \A i \in 1..Len(q) : q[i] \in 1..2
Inv2 == \A i \in 1..Len(t) : t[i] \in 0..2
"#;

/// The whole family is lowered (so the differential run below really covers
/// it), the three tiers agree on every reachable state and on random states,
/// and the error paths (empty `Tail`, out-of-bounds index, `SubSeq` past the
/// end) are compared too.
#[test]
fn seq_family_agrees_across_tiers() {
    let h = Harness::new(&module("SeqFamily", SEQ), CFG);
    let kinds = h.node_kinds();
    for k in ["Slice", "Index", "ExceptIndex", "Concat", "SeqLen", "SeqIndex", "SeqTail", "SeqSub", "SeqFilter", "SeqConcat", "SeqAppend"] {
        assert!(kinds.contains(k), "the case does not lower {k}: {kinds:?}");
    }
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "not native: {:?} (notes: {:?})", h.not_native(), h.notes);
    let mut rep: DiffReport = h.run_reachable(400);
    h.run_random(&mut Rng::new(seed(0xa16)), 300, &mut rep);
    rep.assert_ok("sequence family");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    // The empty-`Tail` / out-of-bounds index / `SubSeq` errors are reached
    // and both the interpreter and the compiled tiers report them.
    assert!(native.both_fail > 0 && exec.both_fail > 0, "no error path compared\n{}", rep.render());
    assert!(native.wrong == 0 && exec.wrong == 0, "{}", rep.render());
}

/// The generated C keeps the family's contracts and stays inline.
#[test]
fn seq_family_c_keeps_the_guards() {
    let src = module("SeqFamilyC", SEQ);
    let h = Harness::new(&src, CFG);
    let verified =
        tlx_compile::verify::Program::new(&h.typing, h.init.as_ref(), &h.actions, &h.invariants, &h.aprops).expect("valid lowered IR");
    let refops = tlx_compile::exec::refops::RefOpTable::of(&verified);
    let plan = tlx_compile::native_plan::build_plan(&verified, refops.as_deref(), None);
    let c = CGen::new(&verified).with_refops(refops).library(&plan, h.base.action_names(), h.base.invariant_names()).expect("C library");

    // `SeqTail` of the empty sequence is an error, and the shift is a
    // whole-block `memmove`, not a per-element loop.
    assert!(c.contains("if (s_[0] == 0) return TLX_ERR;"), "no empty-Tail guard");
    assert!(c.contains("memmove("), "Tail does not shift the elements wordwise");
    // `SeqIndex` is 1-based and bounded by the length word.
    assert!(c.contains("(uint64_t)i_ > s_[0]) return TLX_ERR;"), "no SeqIndex bound");
    // `SubSeq` rejects a range past the end of the sequence.
    assert!(c.contains("n_ > (int64_t)s_[0]) return TLX_ERR;"), "no SubSeq range check");
    // `SeqConcat` / `SeqAppend` reject a result past the layout `max_len`.
    assert!(c.contains("a_[0] + b_[0] > "), "no SeqConcat capacity guard");
    assert!(c.contains("s_[0] >= "), "no SeqAppend capacity guard");
    // The 1-based `EXCEPT` on a sequence copies the block whole and only
    // rewrites an in-range slot (an out-of-range key leaves it unchanged,
    // as in TLC).
    assert!(c.contains("a_ = -1;"), "no in-place sequence EXCEPT slot mapping");
    // No per-operation FFI helper and no host delegation on the family's path.
    assert!(!c.contains("tlx_seq"), "a per-operation sequence FFI helper appeared");
    assert!(!c.contains("tlx_tail"), "a per-operation sequence FFI helper appeared");
    assert!(!c.contains("host->"), "the sequence family was sent to the host");
}

// ---------------------------------------------------------------------------
// `TLC!SortSeq` (a comparator that compiles)

/// A sort whose comparator is a lambda, a named operator or a *non-strict*
/// one, over a sequence the state builds, plus the `SetToSeq` of a set
/// state variable:
///
/// - `Push` sorts `Append(q, v)` with `LAMBDA a, b : a < b` (the usual
///   strict order);
/// - `Named` sorts `q` with the named operator `Lt`;
/// - `Tie` sorts pairs with `a[1] <= b[1]`: the comparator does not
///   distinguish the second component, so the result is *not* stable and
///   pinning it is what the interpreter's algorithm decides;
/// - `Div` uses a comparator that errors on two equal elements
///   (`a \div (a - b)`, division by zero);
/// - `Grow`/`FromSet` sort `SetToSeq(c)` of a set state variable;
/// - `Recs` sorts records with a *named* comparator reading a field
///   (`x.v < y.v`), the shape the CCF consistency specs use.
const SORT: &str = r#"EXTENDS Naturals, Sequences, SequencesExt, TLC
VARIABLES q, s, t, c, r, u
Lt(a, b) == a < b
RecLt(x, y) == x.v < y.v
Init == q = <<>> /\ s = <<>> /\ t = <<>> /\ c = {} /\ r = <<>> /\ u = <<>>
Push == \E v \in 1..3 : Len(q) < 3 /\ q' = SortSeq(Append(q, v), LAMBDA a, b : a < b) /\ UNCHANGED <<s, t, c, r, u>>
Named == s' = SortSeq(q, Lt) /\ UNCHANGED <<q, t, c, r, u>>
Tie == \E v \in 1..2 : Len(r) < 3 /\ r' = SortSeq(Append(r, <<v, 1>>), LAMBDA a, b : a[1] <= b[1]) /\ UNCHANGED <<q, s, t, c, u>>
Recs == \E v \in 1..2 : Len(u) < 3 /\ u' = SortSeq(Append(u, [v |-> v, w |-> 1]), RecLt) /\ UNCHANGED <<q, s, t, c, r>>
Grow == \E v \in 1..3 : v \notin c /\ c' = c \cup {v} /\ UNCHANGED <<q, s, t, r, u>>
FromSet == t' = SortSeq(SetToSeq(c), LAMBDA a, b : a < b) /\ UNCHANGED <<q, s, c, r, u>>
Div == t' = SortSeq(q, LAMBDA a, b : a \div (a - b) < 1) /\ UNCHANGED <<s, c, r, u>>
Next == Push \/ Named \/ Tie \/ Recs \/ Grow \/ FromSet \/ Div
Inv1 == Len(s) = Len(q)
Inv2 == \A i \in 1..Len(q) - 1 : q[i] <= q[i + 1]
"#;

const SORT_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n";

/// The sorts are lowered to the two compiled functions and every tier
/// agrees with the interpreter on the reachable states and on random states
/// of the layout — including the comparator's division error and the
/// non-stable tie order above.
#[test]
fn sort_seq_agrees_across_tiers() {
    let h = Harness::new(&module("SortSeq", SORT), SORT_CFG);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "not native: {:?} (notes: {:?})", h.not_native(), h.notes);
    let names: Vec<&str> = h.typing.funcs.iter().map(|f| &*f.name).collect();
    for n in ["SortSeq.insert", "SortSeq.sort"] {
        assert!(names.contains(&n), "the sort's compiled function {n} is missing: {names:?}");
    }
    // No part of the spec goes back to the host: every sort (and the
    // `SetToSeq` whose result it sorts) is entirely compiled.
    assert!(h.node_kinds().contains("Collect"), "SetToSeq was not lowered to Collect: {:?}", h.node_kinds());
    assert!(!h.native.mixed_init, "Init has host regions");
    assert!(h.native.mixed_actions.iter().all(|m| !m), "an action has host regions: {:?}", h.native.mixed_actions);
    assert!(h.native.mixed_invariants.iter().all(|m| !m), "an invariant has host regions: {:?}", h.native.mixed_invariants);
    let mut rep: DiffReport = h.run_reachable(400);
    h.run_random(&mut Rng::new(seed(0xa16)), 300, &mut rep);
    rep.assert_ok("sort family");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    // The comparator's error is reached (equal neighbours) and both the
    // interpreter and the compiled tiers report a failure for it.
    assert!(native.both_fail > 0 && exec.both_fail > 0, "no comparator error compared\n{}", rep.render());
    assert!(native.wrong == 0 && exec.wrong == 0, "{}", rep.render());
}

/// The generated C sorts in place: the two functions call themselves and
/// each other, and nothing on the sort's path goes back to the host.
#[test]
fn sort_seq_c_recurses_without_host() {
    let src = module("SortSeqC", SORT);
    let h = Harness::new(&src, SORT_CFG);
    let verified =
        tlx_compile::verify::Program::new(&h.typing, h.init.as_ref(), &h.actions, &h.invariants, &h.aprops).expect("valid lowered IR");
    let refops = tlx_compile::exec::refops::RefOpTable::of(&verified);
    let plan = tlx_compile::native_plan::build_plan(&verified, refops.as_deref(), None);
    let c = CGen::new(&verified).with_refops(refops).library(&plan, h.base.action_names(), h.base.invariant_names()).expect("C library");

    let insert = h.typing.funcs.iter().position(|f| &*f.name == "SortSeq.insert").expect("SortSeq.insert");
    let sort = h.typing.funcs.iter().position(|f| &*f.name == "SortSeq.sort").expect("SortSeq.sort");
    // Both compiled functions exist and are native C functions (a rejected
    // function is emitted as a stub returning TLX_UNSUPPORTED).
    for (i, n) in [(insert, "SortSeq.insert"), (sort, "SortSeq.sort")] {
        assert!(c.contains(&format!("fn_{i}(")), "the C library has no {n}");
    }
    // `sort` calls itself and `insert`; both are definitions, not stubs.
    let body = fn_body(&c, sort);
    assert!(body.contains(&format!("fn_{sort}(")), "sort does not recurse: {body}");
    assert!(body.contains(&format!("fn_{insert}(")), "sort does not call insert: {body}");
    // No host delegation and no per-operation FFI helper on the sort.
    assert!(!body.contains("host->"), "the sort was sent to the host");
    assert!(!c.contains("tlx_sort("), "a per-operation sort FFI helper appeared");
    assert!(!c.contains("tlx_sort_seq"), "a per-operation sort FFI helper appeared");
}

/// The C definition of compiled function `i` (the last occurrence: the
/// prototypes come first).
fn fn_body(c: &str, i: usize) -> String {
    let sig = format!("static int fn_{i}(");
    let start = c.rfind(&sig).expect("the function is defined");
    let rest = &c[start..];
    let end = rest[1..].find("\nstatic int fn_").map_or(rest.len(), |p| p + 1);
    rest[..end].to_string()
}

/// `RefOp::Concat` and `RefOp::SubSeq` lower without boxing on `Shape::Ref`
/// sequences and match the interpreter across closure IR, C, and JIT,
/// including empty-range `SubSeq(s, 1, -1)` / `SubSeq(s, 1, 0)`, out-of-bounds
/// `SubSeq` errors, non-sequence `\o` errors, and `1..n` function aliases.
#[test]
fn ref_seq_concat_and_subseq_agree_across_tiers() {
    use std::collections::BTreeSet;
    use tlx_compile::ir::{Expr, ExprKind, RefOp, Stmt};
    use tlx_layout::store::StoreRef;
    use tlx_layout::Shape;

    const REF_SEQ: &str = r#"EXTENDS Naturals, Integers, Sequences
VARIABLES s, tag
Init == s = <<1, 2>> /\ tag = 0
Cat == Len(s) <= 3 /\ s' = s \o <<tag>> /\ tag' = (tag + 1) % 3
CatAlias == Len(s) <= 2 /\ s' = [i \in {1, 2} |-> i] \o s /\ tag' = tag
SubOk == Len(s) >= 2 /\ s' = SubSeq(s, 1, 2) /\ tag' = tag
SubEmptyNeg == s' = SubSeq(s, 1, -1) /\ tag' = tag
SubEmptyZero == s' = SubSeq(s, 2, 1) /\ tag' = tag
SubErrHi == s' = SubSeq(s, 1, Len(s) + 1) /\ tag' = tag
SubErrLo == s' = SubSeq(s, -1, 1) /\ tag' = tag
CatErr == s' = s \o 42 /\ tag' = tag
CatStrErr == s' = s \o "abc" /\ tag' = tag
Next == Cat \/ CatAlias \/ SubOk \/ SubEmptyNeg \/ SubEmptyZero \/ SubErrHi \/ SubErrLo \/ CatErr \/ CatStrErr
Inv == Len(s) <= 5
"#;
    const REF_SEQ_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    let store = StoreRef::new(16 * 1024 * 1024);
    let h = Harness::with_shapes(&module("RefSeqFamily", REF_SEQ), REF_SEQ_CFG, vec![Shape::Ref(store), Shape::Int { lo: 0, hi: 4 }]);

    fn collect_ref_ops(e: &Expr, out: &mut BTreeSet<&'static str>) {
        if let ExprKind::RefOp { op, .. } = &*e.kind {
            match op {
                RefOp::Concat => {
                    out.insert("Concat");
                }
                RefOp::SubSeq => {
                    out.insert("SubSeq");
                }
                _ => {}
            }
        }
        e.for_each_child(&mut |c| collect_ref_ops(c, out));
    }
    fn collect_stmt(s: &Stmt, out: &mut BTreeSet<&'static str>) {
        if let Some(e) = s.expr() {
            collect_ref_ops(e, out);
        }
        s.for_each_sub_stmt(&mut |b| collect_stmt(b, out));
    }
    let mut ops = BTreeSet::new();
    for a in h.actions.iter().flatten() {
        collect_stmt(&a.body, &mut ops);
    }
    assert!(ops.contains("Concat"), "expected RefOp::Concat in lowered IR: {ops:?}");
    assert!(ops.contains("SubSeq"), "expected RefOp::SubSeq in lowered IR: {ops:?}");

    let rep = h.run_reachable(200);
    rep.assert_ok("RefOp::Concat and RefOp::SubSeq");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert!(exec.both_fail > 0 && native.both_fail > 0, "expected error paths compared\n{}", rep.render());
    assert_eq!((exec.wrong, native.wrong), (0, 0), "{}", rep.render());
}

/// Both CGen and Cranelift JIT enforce the hard `MAX_NATIVE_STACK_BYTES`
/// ceiling (rejecting oversized state layouts or temporary buffers cleanly so
/// execution falls back to the closure IR executor without `u32`/`i32`
/// truncation or stack overflow), and CGen caps cumulative `static inline`
/// stack bytes across many actions so `cc -O2` cannot sum their frames inside
/// `tlx_next_all`.
#[test]
fn native_stack_frame_budgets_guard_cgen_and_jit() {
    use std::sync::Arc;
    use tlx_compile::ir::*;
    use tlx_compile::types::Typing;
    use tlx_layout::{Layout, Shape};
    use tlx_value::Value;

    // 1. Synthetic huge-state Program (`words = 10_000` -> 80 KiB > 64 KiB budget):
    //    both CGen and JIT must reject `Init` and `act_0` cleanly (no panic, no
    //    truncation) while keeping `inv_0` (which allocates no `s1`) native.
    let full_word_int = Shape::Int { lo: i64::MIN, hi: i64::MAX };
    let huge_seq = Shape::Seq { elem: Box::new(full_word_int.clone()), max_len: 10_000 };
    let layout = Arc::new(Layout::new(vec![huge_seq.clone()]));
    assert!(layout.words * 8 > tlx_compile::MAX_NATIVE_STACK_BYTES);
    let typing = Typing::new(layout);
    let init = ActionFn {
        name: Arc::from("Init"),
        params: vec![],
        temps: vec![],
        body: Stmt::Assign { var: 0, value: Expr::new(Ty::Enc(0), ExprKind::Const(Value::tuple(vec![]))), body: Box::new(Stmt::Emit) },
    };
    let act = ActionFn {
        name: Arc::from("Next"),
        params: vec![],
        temps: vec![],
        body: Stmt::Assign { var: 0, value: Expr::new(Ty::Enc(0), ExprKind::Var(0)), body: Box::new(Stmt::Emit) },
    };
    let inv = PredFn { name: Arc::from("Inv"), temps: vec![], body: Expr::new(Ty::Bool, ExprKind::Const(Value::TRUE)) };
    let acts = vec![Some(act)];
    let invs = vec![inv];
    let verified = tlx_compile::verify::Program::new(&typing, Some(&init), &acts, &invs, &[]).expect("valid synthetic IR");

    let plan = tlx_compile::native_plan::build_plan(&verified, None, None);
    let _csrc = CGen::new(&verified).library(&plan, &["Next".into()], &["Inv".into()]).expect("C library");
    assert!(!plan.native.init, "CGen must reject Init exceeding MAX_NATIVE_STACK_BYTES");
    assert!(!plan.native.actions[0], "CGen must reject action exceeding MAX_NATIVE_STACK_BYTES");
    assert!(plan.native.invariants[0], "CGen invariant without stack buffers stays native");

    #[cfg(feature = "jit")]
    {
        let jlib = tlx_compile::jit::library(&verified, None, None, &["Next".into()], &["Inv".into()])
            .expect("JIT library compilation must succeed with stubs for oversized frames");
        assert!(!jlib.native.init, "JIT must reject Init exceeding MAX_NATIVE_STACK_BYTES");
        assert!(!jlib.native.actions[0], "JIT must reject action exceeding MAX_NATIVE_STACK_BYTES");
        assert!(jlib.native.invariants[0], "JIT invariant without stack buffers stays native");
    }

    // 1b. Extreme `u32` wraparound boundary (`(u32::MAX / 8) + 100` words):
    //     unchecked `(words * 8) as u32` would wrap to ~800 bytes! Both CGen
    //     and JIT must reject cleanly without wrapping or panicking.
    let wrap_seq = Shape::Seq { elem: Box::new(full_word_int.clone()), max_len: (u32::MAX as usize / 8) + 100 };
    let wrap_layout = Arc::new(Layout::new(vec![wrap_seq]));
    assert!(wrap_layout.words.checked_mul(8).is_some_and(|b| u32::try_from(b).is_err()));
    let wrap_typing = Typing::new(wrap_layout);
    let wrap_init = ActionFn {
        name: Arc::from("Init"),
        params: vec![],
        temps: vec![],
        body: Stmt::Assign { var: 0, value: Expr::new(Ty::Enc(0), ExprKind::Const(Value::tuple(vec![]))), body: Box::new(Stmt::Emit) },
    };
    let wrap_act = ActionFn {
        name: Arc::from("Next"),
        params: vec![],
        temps: vec![],
        body: Stmt::Assign { var: 0, value: Expr::new(Ty::Enc(0), ExprKind::Var(0)), body: Box::new(Stmt::Emit) },
    };
    let wrap_acts = vec![Some(wrap_act)];
    let wrap_verified =
        tlx_compile::verify::Program::new(&wrap_typing, Some(&wrap_init), &wrap_acts, &[], &[]).expect("valid wraparound IR");
    let wrap_plan = tlx_compile::native_plan::build_plan(&wrap_verified, None, None);
    let _wrap_src = CGen::new(&wrap_verified).library(&wrap_plan, &["Next".into()], &[]).expect("C library");
    assert!(!wrap_plan.native.init, "CGen must reject u32-wraparound Init");
    assert!(!wrap_plan.native.actions[0], "CGen must reject u32-wraparound action");
    #[cfg(feature = "jit")]
    {
        let wrap_jlib =
            tlx_compile::jit::library(&wrap_verified, None, None, &["Next".into()], &[]).expect("JIT must reject wraparound cleanly");
        assert!(!wrap_jlib.native.init, "JIT must reject u32-wraparound Init");
        assert!(!wrap_jlib.native.actions[0], "JIT must reject u32-wraparound action");
    }

    // 2. Intermediate non-state huge temporary buffer (state is tiny: 1 word Int,
    //    but action allocates a 10,000-word temporary `SeqConcat` > 64 KiB):
    //    both CGen and JIT reject the action cleanly without stack overflow.
    let tiny_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 10 }]));
    let mut typing2 = Typing::new(tiny_layout);
    let big_sid = typing2.id(&huge_seq);
    let big_const = Expr::new(Ty::Enc(big_sid), ExprKind::Const(Value::tuple(vec![Value::Int(1)])));
    let big_cat = Expr::new(
        Ty::Enc(big_sid),
        ExprKind::SeqConcat { a: big_const.clone(), b: big_const, slot: SlotLayout::of(&full_word_int), max_len: 10_000 },
    );
    let big_len = Expr::new(Ty::Int, ExprKind::SeqLen(big_cat));
    let guard_ok = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, big_len, Expr::new(Ty::Int, ExprKind::Const(Value::Int(0)))));
    let act2 = ActionFn {
        name: Arc::from("BigTemp"),
        params: vec![],
        temps: vec![],
        body: Stmt::Guard {
            cond: guard_ok,
            then: Box::new(Stmt::Assign { var: 0, value: Expr::new(Ty::Enc(0), ExprKind::Var(0)), body: Box::new(Stmt::Emit) }),
        },
    };
    let acts2 = vec![Some(act2)];
    let verified2 = tlx_compile::verify::Program::new(&typing2, None, &acts2, &[], &[]).expect("valid temp-buffer IR");

    let plan2 = tlx_compile::native_plan::build_plan(&verified2, None, None);
    let _csrc2 = CGen::new(&verified2).library(&plan2, &["BigTemp".into()], &[]).expect("C library");
    assert!(!plan2.native.actions[0], "CGen must reject intermediate buffer exceeding MAX_NATIVE_STACK_BYTES");

    #[cfg(feature = "jit")]
    {
        let jlib2 =
            tlx_compile::jit::library(&verified2, None, None, &["BigTemp".into()], &[]).expect("JIT handles oversized temp cleanly");
        assert!(!jlib2.native.actions[0], "JIT must reject intermediate buffer exceeding MAX_NATIVE_STACK_BYTES");
    }

    // 3. 20 actions with moderate ~4 KiB stack frames (total ~80 KiB > 16 KiB
    //    MAX_INLINE_STACK_BYTES): CGen must NOT inline all 20 into `tlx_next_all`
    //    and must mark non-inlined large-frame actions `__attribute__((noinline))`.
    let mod_seq = Shape::Seq { elem: Box::new(full_word_int), max_len: 500 }; // 501 words = 4008 bytes
    let mod_layout = Arc::new(Layout::new(vec![mod_seq]));
    let mod_typing = Typing::new(mod_layout);
    let mut mod_acts = Vec::new();
    let mut mod_names = Vec::new();
    for i in 0..20 {
        let name = format!("Act{i}");
        mod_acts.push(Some(ActionFn {
            name: Arc::from(name.as_str()),
            params: vec![],
            temps: vec![],
            body: Stmt::Assign { var: 0, value: Expr::new(Ty::Enc(0), ExprKind::Var(0)), body: Box::new(Stmt::Emit) },
        }));
        mod_names.push(name);
    }
    let verified3 = tlx_compile::verify::Program::new(&mod_typing, None, &mod_acts, &[], &[]).expect("valid 20-action IR");
    let plan3 = tlx_compile::native_plan::build_plan(&verified3, None, None);
    let csrc3 = CGen::new(&verified3).library(&plan3, &mod_names, &[]).expect("C library");
    assert!(plan3.native.actions.iter().all(|&ok| ok), "all 20 moderate actions remain native");
    let inlined_count = (0..20).filter(|i| csrc3.contains(&format!("static inline int act_{i}("))).count();
    let noinline_count = (0..20).filter(|i| csrc3.contains(&format!("static __attribute__((noinline)) int act_{i}("))).count();
    assert!(
        inlined_count * 4008 <= tlx_compile::MAX_INLINE_STACK_BYTES,
        "inlined {inlined_count} actions (~{} B) exceeded MAX_INLINE_STACK_BYTES ({})",
        inlined_count * 4008,
        tlx_compile::MAX_INLINE_STACK_BYTES
    );
    assert_eq!(inlined_count + noinline_count, 20, "every non-inlined large-stack action must be noinline:\n{csrc3}");
    assert!(noinline_count >= 16, "expected >= 16 actions prevented from inline-summing, got {noinline_count}");
}
