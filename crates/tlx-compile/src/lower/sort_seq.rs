//! Native `SortSeq` and `SetToSeq` lowering over encoded sequences and sets.
//!
//! `SortSeq(seq, Op)` lowers to two compiled functions in `Typing::funcs`
//! (`SortSeq.insert` and `SortSeq.sort`) implementing the exact stable
//! insertion sort of `tlx-eval`'s `sort_seq` so comparator errors and
//! evaluation order match the interpreter.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefKind, ExprKind as H};

use super::*;

/// Longest sequence a native `SortSeq` sorts: the compiled insertion sort
/// recurses once per element (each level of the C call holds one frame of
/// buffers).
const SORT_MAX_LEN: usize = 256;

/// Largest set a native `SetToSeq` materializes (`lower::choose` bounds the
/// same construction the same way).
const SET_TO_SEQ_MAX_CARD: usize = 64;

/// Callee placeholders of the sort functions being built; `patch_sort_calls`
/// replaces them with the indices the functions actually get.
const PENDING_INSERT: u32 = u32::MAX - 1;
const PENDING_SORT: u32 = u32::MAX - 2;

impl Lowerer<'_> {
    /// `SortSeq(seq, Op)` over an encoded sequence with a comparator that
    /// lowers to native code, as two compiled functions of `Typing::funcs`:
    /// the insertion sort of `tlx-eval`'s `sort_seq` — the prefix is built
    /// left to right and each element bubbles left while `Op(elem, left)`
    /// holds, so the result is stable and the comparator's errors and the
    /// order it is applied in are the interpreter's. None when the source is
    /// not an encoded sequence or the comparator cannot be compiled (the
    /// caller then falls back to the interpreter).
    pub(super) fn typed_sort_seq(&mut self, seq: &hir::Expr, cmp: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        if self.ip.is_builtin_overridden(B::SortSeq) {
            return None;
        }
        // Deciding needs the source lowered, which has effects (it may
        // materialize definitions of the enclosing predicate); a decline
        // must leave the frame exactly as it was, or the caller's fallback
        // would keep a half-lowered subexpression nobody reads.
        self.try_speculative(|this| this.sort_seq_attempt(seq, cmp, env, st))
    }

    fn sort_seq_attempt(&mut self, seq: &hir::Expr, cmp: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let src = self.sort_source(seq, env, st)?;
        let Ty::Enc(seq_sid) = src.ty else { return None };
        let Shape::Seq { elem, max_len } = self.shape_of(Ty::Enc(seq_sid))?.clone() else { return None };
        if max_len == 0 || max_len > SORT_MAX_LEN {
            return None;
        }
        let esid = self.sid(&elem);
        let slot = SlotLayout::of(&elem);
        let (params, body, lenv) = self.sort_comparator(cmp, env)?;
        if !self.sort_no_captures(&body, &params, &lenv) {
            return None;
        }
        let sort_idx = self.build_sort_fns(seq_sid, esid, slot, max_len as u32, &params, &body, &lenv, st)?;
        let (src, bind) = self.share(src);
        let n = Expr::new(Ty::Int, ExprKind::SeqLen(src.clone()));
        let out = Expr::new(Ty::Enc(seq_sid), ExprKind::Call { func: sort_idx, args: vec![src, n] });
        Some(let_in(bind, out))
    }

    /// The sequence `SortSeq` sorts: an encoded sequence, or the `SetToSeq`
    /// of an encoded set (the interpreter builtin `enumerate_normalized`
    /// spells out).
    fn sort_source(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        if let H::Builtin { op: B::SetToSeq, args } = &*e.kind {
            if !self.ip.is_builtin_overridden(B::SetToSeq) {
                if let Some(x) = self.set_to_seq(&args[0], env, st) {
                    return Some(x);
                }
            }
        }
        let x = self.expr(e, env, st);
        matches!(self.shape_of(x.ty), Some(Shape::Seq { .. })).then_some(x)
    }

    /// `SetToSeq(S)` for a set that iterates as encoded elements in TLC
    /// order: `Collect` over the set's iteration source, the sequence the
    /// interpreter's builtin returns.
    fn set_to_seq(&mut self, s: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let x = self.expr(s, env, st);
        let (src, ety) = self.typed_iter_in(x, false);
        let Ty::Enc(esid) = ety else { return None };
        if !src.is_typed_source() {
            return None;
        }
        let cap = self.iter_bound(&src)?;
        if cap == 0 || cap > SET_TO_SEQ_MAX_CARD {
            return None;
        }
        let elem = self.shape_of(ety)?.clone();
        if select::has_dyn_or_ref(&elem) {
            return None;
        }
        let sid = self.sid(&Shape::Seq { elem: Box::new(elem), max_len: cap });
        let t = self.temp(Ty::Enc(esid));
        Some(Expr::new(Ty::Enc(sid), ExprKind::Collect { bind: t, set: src, elem: temp_ref(Ty::Enc(esid), t) }))
    }

    /// The comparator of a `SortSeq`: its two parameters, its body and the
    /// environment it is lowered in. A lambda, or an operator whose body is
    /// inlined (not recursive, not action-level: those are not expressions
    /// of a compiled function).
    fn sort_comparator(&self, cmp: &hir::Expr, env: &LEnv) -> Option<(Arc<[LocalId]>, hir::Expr, LEnv)> {
        let (params, body, lenv) = if let H::Lambda { params, body } = &*cmp.kind {
            let [p0, p1] = params[..] else { return None };
            (vec![p0, p1].into(), body.clone(), env.clone())
        } else {
            let H::OpArg(r) = &*cmp.kind else { return None };
            let r = match r {
                OpRef::Param(l) => match env.lookup(*l, &self.ip.prog)? {
                    LBind::Op(LOp::Lambda(ps, b, lenv)) => {
                        let [_, _] = &ps[..] else { return None };
                        if matches!(&*b.kind, H::Num(_) | H::Str(_)) {
                            return None;
                        }
                        return Some((ps, b, lenv));
                    }
                    LBind::Op(LOp::Ref(r)) => r,
                    // A call-by-name argument would be evaluated in the frame of
                    // the caller's function.
                    _ => return None,
                },
                r => *r,
            };
            if self.ip.fixed_op_value(r).is_some() {
                return None;
            }
            let OpRef::Def(d) = r else { return None };
            if self.ip.is_action_level(d) || self.is_recursive_def(d) {
                return None;
            }
            let d = self.ip.redirect_def(d);
            let def = &self.ip.prog.defs[d.idx()];
            if def.builtin.is_some() || self.ip.has_def_value(d) {
                return None;
            }
            let DefKind::Op(body) = &def.kind else { return None };
            let [p0, p1] = def.params[..] else { return None };
            (vec![p0, p1].into(), body.clone(), self.def_env(d, env))
        };
        if matches!(&*body.kind, H::Num(_) | H::Str(_)) {
            return None;
        }
        Some((params, body, lenv))
    }

    /// The comparator captures nothing: its free locals are its own
    /// parameters (or constants). A captured local's value lives in the
    /// caller's frame, whose temps a compiled function cannot read, and a
    /// captured operator would have to be inlined into it.
    fn sort_no_captures(&self, body: &hir::Expr, params: &[LocalId], lenv: &LEnv) -> bool {
        let mut used = Vec::new();
        self.free_locals(body, &mut used, &mut Vec::new());
        used.iter().all(|l| {
            if params.contains(l) {
                return true;
            }
            match lenv.lookup(*l, &self.ip.prog) {
                // Bound inside the body.
                None => true,
                // A constant: it reads no frame.
                Some(LBind::Ir(x)) => free_temps(&x).is_empty(),
                _ => false,
            }
        })
    }

    /// `<<v>>` in the sequence encoding `sid`.
    fn sort_singleton(&self, sid: ShapeId, slot: SlotLayout, cap: u32, v: Expr) -> Expr {
        Expr::new(Ty::Enc(sid), ExprKind::SeqAppend { base: self.zero_enc(sid), value: v, slot, max_len: cap })
    }

    /// Register the two functions a native `SortSeq` runs — `SortSeq.insert`
    /// (`insert(p, e)`: `p` with `e` inserted, both in the sequence encoding
    /// `seq_sid`) and `SortSeq.sort` (`sort(s, n)`: s[1..n] sorted) — and
    /// return the index of the second.
    #[allow(clippy::too_many_arguments)]
    fn build_sort_fns(
        &mut self,
        seq_sid: ShapeId,
        esid: ShapeId,
        slot: SlotLayout,
        cap: u32,
        params: &[LocalId],
        body: &hir::Expr,
        lenv: &LEnv,
        st: &St,
    ) -> Option<u32> {
        let (s_ty, e_ty) = (Ty::Enc(seq_sid), Ty::Enc(esid));
        let primed = self.primed;
        let keep_lazy = self.keep_lazy;
        let outer = self.frame.swap();
        // The comparator is evaluated in the calling context (its arguments
        // are the sequence's elements, read from the encoded source; TLC's
        // `sort_seq` propagates `KeepLazy` into `apply_opval_values`).
        self.primed = primed;
        self.keep_lazy = keep_lazy;

        // insert(p, e): IF len(p) = 0 THEN <<e>>
        //               ELSE IF Op(e, p[len]) THEN insert(p[1..len-1], e) \o <<p[len]>>
        //                    ELSE p \o <<e>>
        let p_t = self.temp(s_ty);
        let e_t = self.temp(e_ty);
        let p_ref = temp_ref(s_ty, p_t);
        let e_ref = temp_ref(e_ty, e_t);
        let len = Expr::new(Ty::Int, ExprKind::SeqLen(p_ref.clone()));
        let last = Expr::new(e_ty, ExprKind::SeqIndex { base: p_ref.clone(), arg: len.clone(), slot });
        let cenv = lenv.bind(params[0], LBind::Ir(e_ref.clone())).bind(params[1], LBind::Ir(last.clone()));
        let cond = self.bool_expr(body, &cenv, st);
        let ins_unwound = self.frame.expr_unwind;
        let typed_cond = cond.ty == Ty::Bool;
        let empty = Expr::new(Ty::Bool, ExprKind::Eq(len.clone(), int_lit(0)));
        let tail = Expr::new(
            s_ty,
            ExprKind::SeqSub {
                base: p_ref.clone(),
                lo: int_lit(1),
                hi: Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, len, int_lit(1))),
                slot,
            },
        );
        let rec = Expr::new(s_ty, ExprKind::Call { func: PENDING_INSERT, args: vec![tail, e_ref.clone()] });
        let recurse = Expr::new(s_ty, ExprKind::SeqConcat { a: rec, b: self.sort_singleton(seq_sid, slot, cap, last), slot, max_len: cap });
        let stop = Expr::new(
            s_ty,
            ExprKind::SeqConcat { a: p_ref, b: self.sort_singleton(seq_sid, slot, cap, e_ref.clone()), slot, max_len: cap },
        );
        let ins_body = Expr::new(
            s_ty,
            ExprKind::If(empty, self.sort_singleton(seq_sid, slot, cap, e_ref), Expr::new(s_ty, ExprKind::If(cond, recurse, stop))),
        );
        let ins_temps = std::mem::take(&mut self.frame.temps);
        let ins_ptemps = vec![p_t, e_t];

        // sort(s, n): IF n = 0 THEN <<>> ELSE insert(sort(s, n - 1), s[n])
        self.frame.swap();
        self.primed = primed;
        self.keep_lazy = keep_lazy;
        let s_t = self.temp(s_ty);
        let k_t = self.temp(Ty::Int);
        let s_ref = temp_ref(s_ty, s_t);
        let k_ref = temp_ref(Ty::Int, k_t);
        let done = Expr::new(Ty::Bool, ExprKind::Eq(k_ref.clone(), int_lit(0)));
        let prev = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, k_ref.clone(), int_lit(1)));
        let sorted = Expr::new(s_ty, ExprKind::Call { func: PENDING_SORT, args: vec![s_ref.clone(), prev] });
        let kth = Expr::new(e_ty, ExprKind::SeqIndex { base: s_ref, arg: k_ref, slot });
        let step = Expr::new(s_ty, ExprKind::Call { func: PENDING_INSERT, args: vec![sorted, kth] });
        let sort_body = Expr::new(s_ty, ExprKind::If(done, self.zero_enc(seq_sid), step));
        let sort_unwound = self.frame.expr_unwind;
        let sort_temps = std::mem::take(&mut self.frame.temps);
        let sort_ptemps = vec![s_t, k_t];
        self.frame = outer;

        // Both bodies must be fully typed: a boxed node (a comparator the
        // typed lowering could not reach) or an interpreter fallback would
        // make the call a host region, slower than the interpreter alone.
        if ins_unwound || sort_unwound || !typed_cond || !sort_typed(&ins_body) || !sort_typed(&sort_body) {
            return None;
        }
        let ins_idx = self.typing.funcs.len() as u32;
        let sort_idx = ins_idx + 1;
        let (mut ins_body, mut sort_body) = (ins_body, sort_body);
        patch_sort_calls(&mut ins_body, ins_idx, sort_idx);
        patch_sort_calls(&mut sort_body, ins_idx, sort_idx);
        self.typing.funcs.push(FnDef {
            name: "SortSeq.insert".into(),
            params: ins_ptemps,
            temps: ins_temps,
            ret: s_ty,
            body: ins_body,
            budgeted: false,
        });
        self.typing.funcs.push(FnDef {
            name: "SortSeq.sort".into(),
            params: sort_ptemps,
            temps: sort_temps,
            ret: s_ty,
            body: sort_body,
            budgeted: false,
        });
        self.typing.funcs_changed();
        Some(sort_idx)
    }
}

/// Whether a built sort function runs entirely in native code.
fn sort_typed(e: &Expr) -> bool {
    let mut c = Coverage::default();
    c.expr(e);
    c.fully_typed()
}

/// Replace the pending callee placeholders of a sort function body.
fn patch_sort_calls(e: &mut Expr, insert: u32, sort: u32) {
    if let ExprKind::Call { func, .. } = &mut *e.kind {
        *func = match *func {
            PENDING_INSERT => insert,
            PENDING_SORT => sort,
            f => f,
        };
    }
    e.for_each_child_mut(&mut |c| patch_sort_calls(c, insert, sort));
}
