//! Structural sequence recursion lowered to iterative IR loops.
//!
//! A `RECURSIVE` operator that walks one sequence from its head
//! (`F(s) == IF s = <<>> THEN <<>> ELSE ... F(Tail(s)) ...`) is a filter,
//! map or fold over the elements. Compiling it as a general recursive
//! function makes every application a host call (the sequence builders in
//! `construct` refuse a self-application), so specs that filter a queue on
//! each transition (e.g. ZooKeeper's `RemoveNone`) run the whole action in
//! the interpreter.
//!
//! This module recognizes the three single-sequence tail-recursive shapes
//! and lowers them to the iterative loops the rest of the lowerer already
//! emits: `SelectSeq`'s `SeqFilter` for a filter, a `Collect` over
//! `1..Len(s)` for a map, and the integer `Fold` used by `SumSet` for an
//! additive fold. The native backends and the closure executor already run
//! those nodes, so no new IR opcodes or backend code are needed (`CODE-08`,
//! `CODE-19`).
//!
//! The step may use the sequence only through `Head(s)` (or `s[1]`) and the
//! recursive application `F(Tail(s))`; a bare `s`, a `Tail(s)` outside that
//! application, a second self-application, or a branch that keeps a
//! transformed element (a filter must keep the element itself) keeps the
//! operator on the general path, which falls back to the interpreter.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, ExprKind as H, LocalId, OpRef};

use super::*;

/// The loop a structural sequence recursion reduces to.
enum Step {
    /// `IF P(Head(s)) THEN F(Tail(s)) ELSE <<Head(s)>> \o F(Tail(s))` (or the
    /// branches swapped): keep the elements for which `keep` holds.
    Filter { keep: hir::Expr, negate: bool },
    /// `<<G(Head(s))>> \o F(Tail(s))`: map every element.
    Map { elem: hir::Expr },
    /// `G(Head(s)) + F(Tail(s))` over the empty sum: add up the elements.
    Sum { elem: hir::Expr },
}

impl Lowerer<'_> {
    /// The application `d(arg)` of a structural single-sequence recursion,
    /// lowered to an iterative loop (`into` is the destination encoding of
    /// the call, like `recursive_call`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn seq_rec_call(
        &mut self,
        d: hir::DefId,
        params: &[LocalId],
        body: &hir::Expr,
        base: &LEnv,
        args: &[hir::Expr],
        env: &LEnv,
        st: &St,
        into: Option<ShapeId>,
    ) -> Option<Expr> {
        // (`recursive_call` already checked that `d` is a module-level
        // recursive operator.)
        // One sequence parameter, no operator parameters.
        let [p] = params else { return None };
        let [arg] = args else { return None };
        if self.ip.prog.locals[p.idx()].arity > 0 {
            return None;
        }
        // A recursive application inside the compilation of `d` itself is the
        // general path's (this hook already declined the outer one).
        if self.calls.compiling(d) {
            return None;
        }
        // Constant applications are unrolled and folded by the general path.
        if self.const_driven_call(args, env) {
            return None;
        }
        // Only the standard operators: the lowerer never specializes an
        // overridden builtin (`lower/typed.rs`).
        if [B::Head, B::Tail, B::SubSeq, B::Len, B::Concat, B::Eq, B::Neq, B::Plus].into_iter().any(|op| self.ip.is_builtin_overridden(op))
        {
            return None;
        }
        let (empty, step) = split_recursion(body, *p)?;
        self.lower_seq_loop(arg, base, env, st, into, *p, d, empty, step)
    }

    /// Emit the loop for a recognized structural recursion over `arg`.
    #[allow(clippy::too_many_arguments)]
    fn lower_seq_loop(
        &mut self,
        arg: &hir::Expr,
        base: &LEnv,
        env: &LEnv,
        st: &St,
        into: Option<ShapeId>,
        p: LocalId,
        d: hir::DefId,
        empty: &hir::Expr,
        step_expr: &hir::Expr,
    ) -> Option<Expr> {
        let step = classify(step_expr, d, p)?;
        let src = self.expr(arg, env, st);
        if self.is_ref(src.ty) {
            return None;
        }
        let Some(Shape::Seq { elem, max_len }) = self.shape_of(src.ty).cloned() else { return None };
        let Ty::Enc(src_sid) = src.ty else { return None };
        let esid = self.sid(&elem);
        let slot = SlotLayout::of(&elem);
        match step {
            Step::Filter { keep, negate } => {
                // The base case is the empty sequence.
                if !is_empty_seq(empty) {
                    return None;
                }
                // `SeqFilter` reads and writes one sequence encoding, so a
                // destination of another shape (even one with more room)
                // stays on the general path.
                if into.is_some_and(|sid| sid != src_sid) {
                    return None;
                }
                let mut keep = keep;
                strip_heads(&mut keep, p, d)?;
                let t = self.temp(Ty::Enc(esid));
                let env2 = base.clone().bind(p, LBind::Ir(temp_ref(Ty::Enc(esid), t)));
                let pred = to_bool(self.expr(&keep, &env2, st));
                let pred = if negate { not(pred) } else { pred };
                Some(Expr::new(src.ty, ExprKind::SeqFilter { bind: t, seq: src, pred, slot }))
            }
            Step::Map { elem: g } => {
                if !is_empty_seq(empty) {
                    return None;
                }
                let (src, bind) = self.share(src);
                let mut g = g;
                strip_heads(&mut g, p, d)?;
                let idx = self.temp(Ty::Int);
                let slice = Expr::new(Ty::Enc(esid), ExprKind::SeqIndex { base: src.clone(), arg: temp_ref(Ty::Int, idx), slot });
                let env2 = base.clone().bind(p, LBind::Ir(slice));
                let g = self.expr(&g, &env2, st);
                let (elem_sid, g) = self.encode_element(g)?;
                let gshape = self.typing.shape(elem_sid).clone();
                let computed = self.sid(&Shape::Seq { elem: Box::new(gshape.clone()), max_len });
                let out_ty = self.destination(into, computed, &gshape, max_len)?;
                let set = Expr::new(Ty::Val, ExprKind::IntRange(int_lit(1), Expr::new(Ty::Int, ExprKind::SeqLen(src.clone()))));
                let collect = Expr::new(out_ty, ExprKind::Collect { bind: idx, set, elem: g });
                Some(let_in(bind, collect))
            }
            Step::Sum { elem: g } => {
                // The base case is the empty sum, 0, and the result is an
                // unboxed integer (a destination encoding would box it).
                if !matches!(&*empty.kind, H::Num(0)) || into.is_some() || self.ip.is_builtin_overridden(B::Plus) {
                    return None;
                }
                let (src, bind) = self.share(src);
                let mut g = g;
                strip_heads(&mut g, p, d)?;
                let idx = self.temp(Ty::Int);
                let slice = Expr::new(Ty::Enc(esid), ExprKind::SeqIndex { base: src.clone(), arg: temp_ref(Ty::Int, idx), slot });
                let env2 = base.clone().bind(p, LBind::Ir(slice));
                let g = self.expr(&g, &env2, st);
                let g = self.as_int(g).ok()?;
                // A fold over `1..Len(s)` evaluates the element expressions
                // in the recursion's order. The accumulation order differs,
                // so only addends of one sign are folded (no partial sum can
                // overflow before the total does).
                let (lo, hi) = self.int_range(&g)?;
                if !(lo >= 0 || hi <= 0) {
                    return None;
                }
                let set = Expr::new(Ty::Val, ExprKind::IntRange(int_lit(1), Expr::new(Ty::Int, ExprKind::SeqLen(src.clone()))));
                Some(let_in(bind, Expr::new(Ty::Int, ExprKind::Fold { product: false, bind: idx, set, body: g })))
            }
        }
    }

    /// The result type of a map loop: the computed encoding when the call
    /// has no destination, else the destination's when it is a sequence of
    /// the same element shape with room for every element (a mapped
    /// sequence is never longer than its source).
    fn destination(&self, into: Option<ShapeId>, computed: ShapeId, elem: &Shape, max_len: usize) -> Option<Ty> {
        let Some(sid) = into else { return Some(Ty::Enc(computed)) };
        let Shape::Seq { elem: de, max_len: dm } = self.typing.shape(sid) else { return None };
        (de.as_ref() == elem && *dm >= max_len).then_some(Ty::Enc(sid))
    }

    /// `x` in an encoded element shape: a `Collect` element is a value
    /// pointer in every backend, so a scalar is encoded in its shape.
    fn encode_element(&mut self, x: Expr) -> Option<(ShapeId, Expr)> {
        match x.ty {
            Ty::Enc(id) => Some((id, x)),
            Ty::Bool => {
                let id = self.sid(&Shape::Bool);
                Some((id, self.coerce_enc(x, id)))
            }
            Ty::Int => {
                let (lo, hi) = self.int_range(&x)?;
                let id = self.sid(&Shape::Int { lo, hi });
                Some((id, self.coerce_enc(x, id)))
            }
            Ty::Val => None,
        }
    }
}

/// Whether `e` is the empty sequence literal `<<>>`.
fn is_empty_seq(e: &hir::Expr) -> bool {
    matches!(&*e.kind, H::Tuple(es) if es.is_empty())
}

/// The empty-sequence base and the recursive step of a structural recursion
/// over the sequence parameter `p`.
fn split_recursion(body: &hir::Expr, p: LocalId) -> Option<(&hir::Expr, &hir::Expr)> {
    match &*body.kind {
        H::If { cond, then, els } => match empty_test(cond, p)? {
            true => Some((then, els)),
            false => Some((els, then)),
        },
        H::Case { arms, other } => match other {
            Some(o) => {
                let [(g, v)] = arms.as_slice() else { return None };
                match empty_test(g, p)? {
                    true => Some((v, o)),
                    false => Some((o, v)),
                }
            }
            None => {
                let [a, b] = arms.as_slice() else { return None };
                let (ta, tb) = (empty_test(&a.0, p)?, empty_test(&b.0, p)?);
                (ta != tb).then_some(if ta { (&a.1, &b.1) } else { (&b.1, &a.1) })
            }
        },
        _ => None,
    }
}

/// Classify the recursive step, if it is a filter, map or additive fold.
fn classify(step: &hir::Expr, d: hir::DefId, p: LocalId) -> Option<Step> {
    if let H::If { cond, then, els } = &*step.kind {
        // `IF P THEN <<Head(s)>> \o F(Tail(s)) ELSE F(Tail(s))` keeps where P
        // holds; the swapped branches keep where it does not.
        if is_id_cons(then, d, p) && is_self(els, d, p) {
            return Some(Step::Filter { keep: cond.clone(), negate: false });
        }
        if is_id_cons(els, d, p) && is_self(then, d, p) {
            return Some(Step::Filter { keep: cond.clone(), negate: true });
        }
        return None;
    }
    if let Some(elem) = cons(step, d, p) {
        return Some(Step::Map { elem });
    }
    if let H::Builtin { op: B::Plus, args } = &*step.kind {
        if let [a, b] = args.as_slice() {
            if is_self(b, d, p) {
                return Some(Step::Sum { elem: a.clone() });
            }
        }
    }
    None
}

/// The element expression of `<<H>> \o F(Tail(s))`.
fn cons(e: &hir::Expr, d: hir::DefId, p: LocalId) -> Option<hir::Expr> {
    let H::Builtin { op: B::Concat, args } = &*e.kind else { return None };
    let [head, tail] = args.as_slice() else { return None };
    let H::Tuple(es) = &*head.kind else { return None };
    let [x] = es.as_slice() else { return None };
    is_self(tail, d, p).then(|| x.clone())
}

/// Whether `e` is `<<Head(s)>> \o F(Tail(s))`: the kept element is the
/// element itself, as `SelectSeq` keeps it.
fn is_id_cons(e: &hir::Expr, d: hir::DefId, p: LocalId) -> bool {
    cons(e, d, p).is_some_and(|x| is_head(&x, p))
}

/// Whether `e` is the recursive application `F(Tail(s))`.
fn is_self(e: &hir::Expr, d: hir::DefId, p: LocalId) -> bool {
    let H::Apply { op: OpRef::Def(x), args } = &*e.kind else { return false };
    let [arg] = args.as_slice() else { return false };
    *x == d && is_tail(arg, p)
}

/// Whether `e` is `Head(s)` or `s[1]`.
fn is_head(e: &hir::Expr, p: LocalId) -> bool {
    match &*e.kind {
        H::Builtin { op: B::Head, args } if args.len() == 1 => is_param(&args[0], p),
        H::FnApp { func, args } if args.len() == 1 => is_param(func, p) && matches!(&*args[0].kind, H::Num(1)),
        _ => false,
    }
}

/// Whether `e` is `Tail(s)` or `SubSeq(s, 2, Len(s))`.
fn is_tail(e: &hir::Expr, p: LocalId) -> bool {
    match &*e.kind {
        H::Builtin { op: B::Tail, args } if args.len() == 1 => is_param(&args[0], p),
        H::Builtin { op: B::SubSeq, args } if args.len() == 3 => {
            is_param(&args[0], p)
                && matches!(&*args[1].kind, H::Num(2))
                && matches!(&*args[2].kind, H::Builtin { op: B::Len, args } if args.len() == 1 && is_param(&args[0], p))
        }
        _ => false,
    }
}

/// Whether `e` is the sequence parameter.
fn is_param(e: &hir::Expr, p: LocalId) -> bool {
    matches!(&*e.kind, H::Local(l) if *l == p)
}

/// `Some(true)` if condition `e` holds exactly for the empty sequence,
/// `Some(false)` if exactly for the non-empty ones.
fn empty_test(e: &hir::Expr, p: LocalId) -> Option<bool> {
    let H::Builtin { op, args } = &*e.kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    let neg = match op {
        B::Eq => false,
        B::Neq => true,
        _ => return None,
    };
    let len_of = |x: &hir::Expr| matches!(&*x.kind, H::Builtin { op: B::Len, args } if args.len() == 1 && is_param(&args[0], p));
    let zero = |x: &hir::Expr| matches!(&*x.kind, H::Num(0));
    let holds =
        (is_param(a, p) && is_empty_seq(b)) || (is_param(b, p) && is_empty_seq(a)) || (len_of(a) && zero(b)) || (len_of(b) && zero(a));
    holds.then_some(!neg)
}

/// Replace `Head(p)` / `p[1]` by `p` (bound to the current element) in the
/// kept part of a recursion; `None` if a bare `p`, a tail of `p` or another
/// recursive application remains.
fn strip_heads(e: &mut hir::Expr, p: LocalId, d: hir::DefId) -> Option<()> {
    if is_head(e, p) {
        *e = hir::Expr::new(H::Local(p), e.span);
        return Some(());
    }
    match &*e.kind {
        H::Local(l) if *l == p => return None,
        // A LET's definition bodies are separate `Def`s that `children_mut`
        // does not visit; one of them may use the sequence parameter.
        H::Let { .. } => return None,
        H::Builtin { op: B::Tail, args } if !args.is_empty() && is_param(&args[0], p) => return None,
        H::Builtin { op: B::SubSeq, args } if !args.is_empty() && is_param(&args[0], p) => return None,
        H::Apply { op: OpRef::Def(x), .. } if *x == d => return None,
        _ => {}
    }
    let mut ok = true;
    tlx_sema::visit::children_mut(e, &mut |c| ok = ok && strip_heads(c, p, d).is_some());
    ok.then_some(())
}
