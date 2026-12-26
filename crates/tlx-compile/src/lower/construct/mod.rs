//! Destination-driven construction, representation coercion, and targetless
//! shape inference:
//! - `mod`: `expr_into` / `expr_into_mode` dispatch and destination-driven
//!   aggregate `_into` builders (records, unions of records, tuples,
//!   sequences, bitsets, constant-domain functions, set maps/filters);
//! - `coerce`: representation coercion (`coerce_enc`) and union, struct,
//!   sequence, and set recoding;
//! - `infer`: targetless bottom-up shape inference (`common_shape`) and typed
//!   function/product construction.
//!
//! Anything `expr_into` cannot build directly is lowered normally and
//! converted (`coerce_enc`); a value that does not fit the target shape is a
//! layout miss at run time.

mod coerce;
mod infer;

pub(super) use coerce::is_scalarish;

use std::ops::ControlFlow;

use tlx_layout::layout::bitset_universe;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars, ExprKind as H, OpRef};
use tlx_value::{Sym, Value};

use super::*;

/// Shared destination context threaded through `expr_into_mode` dispatch helpers.
#[derive(Clone, Copy)]
struct IntoCtx<'a> {
    env: &'a LEnv,
    st: &'a St,
    sid: ShapeId,
    mode: expr::SetMode,
}

impl Lowerer<'_> {
    /// Lower `e` directly into the encoding of shape `sid`.
    pub(super) fn expr_into(&mut self, e: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Expr {
        self.expr_into_mode(e, env, st, sid, expr::SetMode::Exact)
    }

    /// Lower `e` directly into the encoding of shape `sid`, preserving `mode`
    /// across control flow, `LET` bindings, and operator calls.
    pub(super) fn expr_into_mode(&mut self, e: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId, mode: expr::SetMode) -> Expr {
        self.with_root_expr_guard(e, env, Some(sid), |this| {
            if this.step_expr_work() {
                return Expr::new(Ty::Enc(sid), ExprKind::Fail("expression lowering unwind".into()));
            }
            let shape = this.typing.shape(sid).clone();
            if let Some(v) = this.const_value(e, env) {
                if mode.is_extensional() && matches!(shape, Shape::Set { .. }) {
                    if let Some(c) = this.const_set_words_exact_elems(&v, sid) {
                        return c;
                    }
                }
                return this.coerce_enc(const_expr(v), sid);
            }
            if let Shape::Ref(_) = shape {
                return this.ref_expr(e, env, st);
            }
            let ctx = IntoCtx { env, st, sid, mode };
            let built = match (&*e.kind, &shape) {
                (H::Record(fields), Shape::Record(fs)) => this.record_into(fields, fs, env, st, sid),
                (H::Record(fields), Shape::Union(arms)) => this.union_record_into(e, fields, arms, env, st, sid),
                (H::Tuple(es), Shape::Tuple(shapes)) => this.tuple_into(es, shapes, env, st, sid),
                (H::Tuple(es), Shape::Seq { elem, max_len }) => this.seq_into(es, elem, *max_len, env, st, sid),
                (H::SetEnum(es), Shape::Set { elem, max_card, witness }) => {
                    this.wrap_enum_set(sid, elem, *max_card, *witness, Some(es.len() as u64), |this, esid| {
                        this.set_enum_into(es, elem, env, st, esid)
                    })
                }
                (H::FnConstruct { .. }, _) if this.keep_lazy => None,
                (H::FnConstruct { bounds, body }, Shape::Fcn { .. } | Shape::Tuple(_)) => {
                    this.with_guarded_branch(true, |this| this.fcn_into(bounds, body, env, st, sid))
                }
                (H::FnConstruct { bounds, body }, Shape::Map { .. }) => {
                    this.with_guarded_branch(true, |this| this.map_build_into(bounds, body, env, st, sid))
                }
                (H::FnConstruct { bounds, body }, Shape::Seq { elem, max_len }) => {
                    this.with_guarded_branch(true, |this| this.seq_fcn_into(bounds, body, elem, *max_len, env, st, sid))
                }
                (H::Builtin { op, args }, _) => this.builtin_into(*op, args, &shape, ctx),
                (H::SetMap { expr: f, bounds }, Shape::Set { elem, max_card, witness }) => {
                    this.wrap_enum_set(sid, elem, *max_card, *witness, None, |this, esid| {
                        this.with_guarded_branch(true, |this| this.set_map_into(f, bounds, elem, env, st, esid))
                    })
                }
                (H::SetFilter { bound, pred }, Shape::Set { elem, max_card, witness }) => {
                    this.wrap_enum_set(sid, elem, *max_card, *witness, None, |this, esid| {
                        this.with_guarded_branch(true, |this| {
                            let x = this.extensional_set_expr(e, env, st);
                            if x.ty == Ty::Enc(esid) {
                                Some(x)
                            } else {
                                this.set_filter_into(bound, pred, elem, env, st, esid).map(|m| this.within_set_bound(m))
                            }
                        })
                    })
                }
                (H::Apply { op: OpRef::Def(d), args }, _) if args.is_empty() => this.def_into(e, *d, env, st, sid, mode),
                (H::Apply { op, args }, _) if !args.is_empty() && !matches!(op, OpRef::Builtin(_)) => {
                    this.inline_with_mode(*op, args, e.span, env, st, Some(sid), mode)
                }
                (H::If { cond, then, els }, _) => match this.if_into(cond, then, els, ctx) {
                    ControlFlow::Break(x) => return x,
                    ControlFlow::Continue(x) => Some(x),
                },
                (H::Except { base, updates }, _) => this.except_into(base, updates, env, st, sid),
                (H::Case { arms, other }, _) => this.case_into(arms, other.as_ref(), ctx),
                (H::Let { defs, body }, _) => this.let_into(defs, body, ctx),
                (H::Local(l), _) => match env.lookup(*l, &this.ip.prog) {
                    Some(LBind::Thunk(te, tenv)) => Some(this.expr_into_mode(&te, &tenv, st, sid, mode)),
                    _ => None,
                },
                (H::Field { record, field }, _) => this.field_into(record, field, env, st, sid),
                // A (recursive) function definition applied.
                (H::FnApp { func, args }, _) => this.inline_fn_def_into(func, args, env, st, Some(sid)).map(|x| this.coerce_enc(x, sid)),
                _ => None,
            };
            if this.expr_unwind {
                return Expr::new(Ty::Enc(sid), ExprKind::Fail("expression lowering unwind".into()));
            }
            match built {
                Some(x) => this.regions_post(e, env, x),
                None => {
                    let x = this.expr_with_mode(e, env, st, mode);
                    if this.expr_unwind {
                        Expr::new(Ty::Enc(sid), ExprKind::Fail("expression lowering unwind".into()))
                    } else {
                        this.coerce_enc(x, sid)
                    }
                }
            }
        })
    }

    /// Lower an enumerated-set constructor into `sid`'s payload shape and wrap
    /// it with an `Enumerated` set witness.
    fn wrap_enum_set(
        &mut self,
        sid: ShapeId,
        elem: &Shape,
        max_card: usize,
        witness: tlx_layout::SetWitness,
        card: Option<u64>,
        build: impl FnOnce(&mut Self, ShapeId) -> Option<Expr>,
    ) -> Option<Expr> {
        let esid = self.enum_set_target(sid, elem, max_card, witness)?;
        let built = build(self, esid)?;
        Some(self.wrap_set_witness(built, sid, tlx_layout::SetWitness::Enumerated, card))
    }

    /// Destination-driven lowering for `H::Builtin` applications.
    fn builtin_into(&mut self, op: B, args: &[hir::Expr], shape: &Shape, ctx: IntoCtx<'_>) -> Option<Expr> {
        if self.ip.is_builtin_overridden(op) {
            return None;
        }
        let IntoCtx { env, st, sid, mode } = ctx;
        match (op, shape) {
            (B::ColonGt, Shape::Map { .. }) => self.map_single_into(&args[0], &args[1], env, st, sid),
            (B::AtAt, Shape::Map { .. }) => self.map_merge_into(&args[0], &args[1], env, st, sid),
            (B::AtAt, Shape::Fcn { .. }) => self.fcn_merge_into(&args[0], &args[1], env, st, sid),
            (op @ (B::SetToBag | B::BagCup | B::BagDiff), Shape::Map { .. }) => self.bag_into(op, args, env, st, sid),
            (B::BagToSet, Shape::Set { elem, max_card, witness }) => {
                self.wrap_enum_set(sid, elem, *max_card, *witness, None, |this, esid| this.bag_to_set_into(&args[0], env, st, esid, mode))
            }
            (B::FoldBag, _) => self.typed_fold_bag(args, env, st, Some(sid)),
            (B::Union, Shape::Set { elem, max_card, witness }) => {
                self.wrap_enum_set(sid, elem, *max_card, *witness, None, |this, esid| this.big_union_into(&args[0], esid, env, st, mode))
            }
            (B::DotDot, Shape::Set { elem, max_card, witness })
                if (mode.is_extensional() || *witness != tlx_layout::SetWitness::Enumerated)
                    && args.len() == 2
                    && matches!(&**elem, Shape::Never | Shape::Int { .. }) =>
            {
                self.dotdot_into_set(&args[0], &args[1], elem, *max_card, env, st, sid)
            }
            (B::Times, Shape::Set { witness, .. }) if *witness != tlx_layout::SetWitness::Interval => {
                self.typed_times(args, env, st, expr::SetMode::SetExt).map(|x| self.coerce_enc(x, sid))
            }
            (B::Concat, Shape::Seq { elem, max_len }) if args.len() == 2 => {
                self.concat_into_seq(&args[0], &args[1], elem, *max_len, env, st, sid)
            }
            (B::Append, Shape::Seq { elem, max_len }) if args.len() == 2 => {
                self.append_into_seq(&args[0], env, &args[1], env, elem, *max_len, st, sid)
            }
            (B::Cup, Shape::Set { elem, max_card, witness })
                if typed::shapes_comparable(elem, elem)
                    && self.domain_witness(&args[1], env, st) == Some(tlx_layout::FcnWitness::Enumerated)
                    && self.domain_witness(&args[0], env, st) != Some(tlx_layout::FcnWitness::Interval) =>
            {
                self.wrap_enum_set(sid, elem, *max_card, *witness, None, |this, esid| this.cup_into_set(&args[0], &args[1], env, st, esid))
            }
            _ => None,
        }
    }

    /// Lower `a \o b` directly into the destination sequence shape `sid`
    /// (`Shape::Seq { elem, max_len }`), avoiding oversized `ma + mb`
    /// intermediate buffers and lowering `a \o <<x>>` directly to `SeqAppend`.
    #[allow(clippy::too_many_arguments)]
    fn concat_into_seq(
        &mut self,
        a: &hir::Expr,
        b: &hir::Expr,
        elem: &Shape,
        max_len: usize,
        env: &LEnv,
        st: &St,
        sid: ShapeId,
    ) -> Option<Expr> {
        if matches!(elem, Shape::Dyn | Shape::Never | Shape::Ref(_)) || select::has_dyn_or_ref(elem) {
            return None;
        }
        if let Some((pb, penv)) = self.peel(b, env) {
            if let H::Tuple(es) = &*pb.kind {
                if let [x] = &es[..] {
                    if let Some(appended) = self.append_into_seq(a, env, x, &penv, elem, max_len, st, sid) {
                        return Some(appended);
                    }
                }
            }
        }
        let target = self.typing.shape(sid).clone();
        if !self.preserves_lazy_into(a, env, &target, st) || !self.preserves_lazy_into(b, env, &target, st) {
            return None;
        }
        self.try_speculative(|this| {
            let la = this.expr_into(a, env, st, sid);
            if this.expr_unwind
                || la.ty != Ty::Enc(sid)
                || matches!(&*la.kind, ExprKind::Convert(z) if matches!(z.ty, Ty::Enc(_) | Ty::Val))
            {
                return None;
            }
            let lb = this.expr_into(b, env, st, sid);
            if this.expr_unwind
                || lb.ty != Ty::Enc(sid)
                || matches!(&*lb.kind, ExprKind::Convert(z) if matches!(z.ty, Ty::Enc(_) | Ty::Val))
            {
                return None;
            }
            this.sid(elem);
            let slot = SlotLayout::of(elem);
            Some(Expr::new(Ty::Enc(sid), ExprKind::SeqConcat { a: la, b: lb, slot, max_len: max_len as u32 }))
        })
    }

    /// Lower `Append(s, x)` (and `s \o <<x>>`) directly into the destination
    /// sequence shape `sid`.
    #[allow(clippy::too_many_arguments)]
    fn append_into_seq(
        &mut self,
        s: &hir::Expr,
        senv: &LEnv,
        x: &hir::Expr,
        xenv: &LEnv,
        elem: &Shape,
        max_len: usize,
        st: &St,
        sid: ShapeId,
    ) -> Option<Expr> {
        if matches!(elem, Shape::Dyn | Shape::Never | Shape::Ref(_)) || select::has_dyn_or_ref(elem) {
            return None;
        }
        let target = self.typing.shape(sid).clone();
        if !self.preserves_lazy_into(s, senv, &target, st) || !self.preserves_lazy_into(x, xenv, elem, st) {
            return None;
        }
        self.try_speculative(|this| {
            let ls = this.expr_into(s, senv, st, sid);
            if this.expr_unwind
                || ls.ty != Ty::Enc(sid)
                || matches!(&*ls.kind, ExprKind::Convert(z) if matches!(z.ty, Ty::Enc(_) | Ty::Val))
            {
                return None;
            }
            let esid = this.sid(elem);
            let lx = this.expr_into(x, xenv, st, esid);
            if this.expr_unwind
                || lx.ty != Ty::Enc(esid)
                || matches!(&*lx.kind, ExprKind::Convert(z) if matches!(z.ty, Ty::Enc(_) | Ty::Val))
            {
                return None;
            }
            let slot = SlotLayout::of(elem);
            Some(Expr::new(Ty::Enc(sid), ExprKind::SeqAppend { base: ls, value: lx, slot, max_len: max_len as u32 }))
        })
    }

    /// Lower `a \cup b` directly into the witness-free enumerated set `esid`.
    fn cup_into_set(&mut self, a: &hir::Expr, b: &hir::Expr, env: &LEnv, st: &St, esid: ShapeId) -> Option<Expr> {
        if self.is_bitset(Ty::Enc(esid)) {
            // The destination consumes a normalized set, so lazy
            // operands may be constructed directly into its bitset.
            // General union expressions still retain their lazy
            // enumeration (including duplicates) in typed_union.
            let a = self.expr_into(a, env, st, esid);
            let b = self.expr_into(b, env, st, esid);
            let bound = self.bitset_bound(a.ty).zip(self.bitset_bound(b.ty)).map(|(a, b)| a + b);
            let union = Expr::new(Ty::Enc(esid), ExprKind::BitSetOp(SetOp::Union, a, b));
            let union = self.card_checked(union, bound);
            // (TLC's cup copies into a fresh growing vector: the
            // materialization bound applies to the union's size.)
            Some(self.within_set_bound(union))
        } else {
            self.sorted_union_into(a, b, env, st, esid)
        }
    }

    /// Destination-propagating `IF cond THEN then ELSE els`.
    /// Returns `ControlFlow::Break` when constant folding or unwind bypasses
    /// `regions_post` on the enclosing `H::If`.
    fn if_into(&mut self, cond: &hir::Expr, then: &hir::Expr, els: &hir::Expr, ctx: IntoCtx<'_>) -> ControlFlow<Expr, Expr> {
        let IntoCtx { env, st, sid, mode } = ctx;
        if let Some(b) = self.const_bool(cond, env) {
            return ControlFlow::Break(self.expr_into_mode(if b { then } else { els }, env, st, sid, mode));
        }
        let cond_mark = self.frame.snapshot();
        let c = self.bool_expr(cond, env, st);
        if self.expr_unwind {
            return ControlFlow::Break(Expr::new(Ty::Enc(sid), ExprKind::Fail("expression lowering unwind".into())));
        }
        if let Some(b) = typed::const_bool_of(&c) {
            self.frame.restore(cond_mark);
            return ControlFlow::Break(self.expr_into_mode(if b { then } else { els }, env, st, sid, mode));
        }
        let plan = self.share_if_thunks(c, then, els, env, st);
        if self.expr_unwind {
            return ControlFlow::Break(Expr::new(Ty::Enc(sid), ExprKind::Fail("expression lowering unwind".into())));
        }
        let (t, f) = self.with_guarded_branch(true, |this| {
            let t = let_in(plan.then_lets.into_iter().rev(), this.expr_into_mode(then, &plan.then_env, st, sid, mode));
            let f = let_in(plan.else_lets.into_iter().rev(), this.expr_into_mode(els, &plan.else_env, st, sid, mode));
            (t, f)
        });
        ControlFlow::Continue(let_in(plan.outer_lets.into_iter().rev(), Expr::new(Ty::Enc(sid), ExprKind::If(plan.cond, t, f))))
    }

    /// Build an `EXCEPT` base directly in the target encoding, then apply its
    /// updates in place.
    fn except_into(
        &mut self,
        base: &hir::Expr,
        updates: &[(Vec<hir::ExceptKey>, hir::Expr)],
        env: &LEnv,
        st: &St,
        sid: ShapeId,
    ) -> Option<Expr> {
        self.try_speculative(|this| {
            // Build the base in the target encoding, then update it.
            let b = this.expr_into(base, env, st, sid);
            if this.expr_unwind || b.ty != Ty::Enc(sid) {
                return None;
            }
            let mut cur = b;
            for (i, (keys, val)) in updates.iter().enumerate() {
                cur = this.with_guarded_branch(i > 0, |this| this.except_update(cur, keys, val, env, st))?;
            }
            Some(cur)
        })
    }

    /// Destination-propagating `CASE`.
    fn case_into(&mut self, arms: &[(hir::Expr, hir::Expr)], other: Option<&hir::Expr>, ctx: IntoCtx<'_>) -> Option<Expr> {
        let IntoCtx { env, st, sid, mode } = ctx;
        let (arms, other) = self.lower_live_case_arms(arms, other, env, st);
        if self.expr_unwind {
            return None;
        }
        let guarded = !arms.is_empty();
        let mut acc = match other {
            Some(o) => self.with_guarded_branch(guarded, |this| this.expr_into_mode(o, env, st, sid, mode)),
            None => Expr::new(Ty::Enc(sid), ExprKind::Fail("No CASE arm is true.".into())),
        };
        for (c, v) in arms.into_iter().rev() {
            let t = self.with_guarded_branch(true, |this| this.expr_into_mode(v, env, st, sid, mode));
            acc = Expr::new(Ty::Enc(sid), ExprKind::If(c, t, acc));
        }
        Some(acc)
    }

    /// Destination-propagating `LET`.
    fn let_into(&mut self, defs: &[hir::DefId], body: &hir::Expr, ctx: IntoCtx<'_>) -> Option<Expr> {
        let IntoCtx { env, st, sid, mode } = ctx;
        let let_mode = (mode == expr::SetMode::SetExt).then_some(mode);
        let (env2, lets) = self.let_temps(defs, body, env, st, let_mode);
        if self.expr_unwind {
            return None;
        }
        let out = self.expr_into_mode(body, &env2, st, sid, mode);
        Some(let_in(lets.into_iter().rev(), out))
    }

    /// A field of a record literal (e.g. behind an operator call).
    fn field_into(&mut self, record: &hir::Expr, field: &Arc<str>, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        let (r, renv) = self.peel_call(record, env)?;
        let H::Record(fs) = &*r.kind else { return None };
        let es: Vec<&hir::Expr> = fs.iter().map(|(_, e)| e).collect();
        let i = fs.iter().position(|(n, _)| **n == **field).filter(|&i| self.others_infallible(&es, i, &renv, st))?;
        let fe = es[i].clone();
        Some(self.expr_into(&fe, &renv, st, sid))
    }

    /// The all-zero encoding of shape `sid` (e.g. the empty bitset).
    pub(super) fn zero_enc(&self, sid: ShapeId) -> Expr {
        Expr::new(Ty::Enc(sid), ExprKind::ConstWords(vec![0u64; self.words(sid) as usize].into()))
    }

    /// One raw word (a union arm index or a sequence length) as a part of
    /// a `Concat`.
    pub(super) fn raw_word(&mut self, w: u64) -> Expr {
        let sid = self.sid(&Shape::Int { lo: i64::MIN, hi: i64::MAX });
        Expr::new(Ty::Enc(sid), ExprKind::ConstWords(vec![w].into()))
    }

    /// `n` zero words padding a `Concat` (none if `n` is 0).
    pub(super) fn zero_pad(&mut self, n: usize) -> Option<Expr> {
        if n == 0 {
            return None;
        }
        let sid = self.sid(&Shape::Tuple(vec![Shape::Int { lo: i64::MIN, hi: i64::MAX }; n].into()));
        Some(Expr::new(Ty::Enc(sid), ExprKind::ConstWords(vec![0u64; n].into())))
    }

    /// A record literal with exactly the fields of the record shape.
    fn record_into(&mut self, fields: &[(Arc<str>, hir::Expr)], fs: &[(Sym, Shape)], env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        if fields.len() != fs.len() {
            return None;
        }
        let mut parts = Vec::new();
        for (name, fshape) in fs {
            let (_, fe) = fields.iter().find(|(n, _)| Sym::new(n) == *name)?;
            let fsid = self.sid(fshape);
            parts.push(self.expr_into(fe, env, st, fsid));
        }
        Some(self.pack_shape(sid, parts))
    }

    /// A record literal into a union: the arm with exactly its field names,
    /// after the arm index, padded to the width of the union.
    fn union_record_into(
        &mut self,
        e: &hir::Expr,
        fields: &[(Arc<str>, hir::Expr)],
        arms: &[Shape],
        env: &LEnv,
        st: &St,
        sid: ShapeId,
    ) -> Option<Expr> {
        let mut names: Vec<Sym> = fields.iter().map(|(n, _)| Sym::new(n)).collect();
        names.sort();
        let (i, arm) = arms
            .iter()
            .enumerate()
            .find(|(_, a)| matches!(a, Shape::Record(fs) if fs.len() == names.len() && fs.iter().map(|f| f.0).eq(names.iter().copied())))?;
        let asid = self.sid(arm);
        let rec = self.expr_into(e, env, st, asid);
        let pad = self.words(sid) as usize - 1 - self.words(asid) as usize;
        let mut parts = vec![self.raw_word(i as u64), rec];
        parts.extend(self.zero_pad(pad));
        Some(Expr::new(Ty::Enc(sid), ExprKind::Concat(parts)))
    }

    /// A tuple literal into a tuple shape of the same length.
    fn tuple_into(&mut self, es: &[hir::Expr], shapes: &[Shape], env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        if es.len() != shapes.len() {
            return None;
        }
        let parts = es
            .iter()
            .zip(shapes)
            .map(|(x, xs)| {
                let xsid = self.sid(xs);
                self.expr_into(x, env, st, xsid)
            })
            .collect();
        Some(self.pack_shape(sid, parts))
    }

    /// A tuple literal into a sequence shape: length, elements, padding.
    fn seq_into(&mut self, es: &[hir::Expr], elem: &Shape, max_len: usize, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        if es.len() > max_len {
            return None;
        }
        let esid = self.sid(elem);
        match SlotLayout::of(elem) {
            SlotLayout::Words(ew) => {
                let mut parts = vec![self.raw_word(es.len() as u64)];
                for x in es {
                    parts.push(self.expr_into(x, env, st, esid));
                }
                parts.extend(self.zero_pad((max_len - es.len()) * ew));
                Some(Expr::new(Ty::Enc(sid), ExprKind::Concat(parts)))
            }
            slot @ SlotLayout::Bits { .. } => {
                let mut locs = Vec::with_capacity(1 + es.len());
                let mut parts = Vec::with_capacity(1 + es.len());
                locs.push(FieldLoc::Words(0));
                parts.push(self.raw_word(es.len() as u64));
                for (i, x) in es.iter().enumerate() {
                    locs.push(slot.loc(1, i));
                    parts.push(self.expr_into(x, env, st, esid));
                }
                Some(Expr::new(Ty::Enc(sid), ExprKind::Pack { locs: locs.into(), parts }))
            }
        }
    }

    /// A set enumeration into a bitset: the ranks of its elements.
    fn set_enum_into(&mut self, es: &[hir::Expr], elem: &Shape, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        if !typed::shapes_comparable(elem, elem) {
            return None;
        }
        if !self.is_bitset(Ty::Enc(sid)) {
            // A sorted array: insert each element into the empty set.
            let (esid, ew, max_card) = self.sorted_elem(Ty::Enc(sid))?;
            let mut out = self.zero_enc(sid);
            for x in es {
                let lx = self.expr_into(x, env, st, esid);
                let lx = self.coerce_enc(lx, esid);
                out = Expr::new(Ty::Enc(sid), ExprKind::SortedInsert { set: out, elem: lx, elem_words: ew, max_card });
            }
            return Some(out);
        }
        let set_e = self.zero_enc(sid);
        let esid = self.sid(elem);
        let mut ranks = Vec::new();
        for x in es {
            let lx = if self.constructs(x, env)
                || matches!(elem, Shape::Set { witness: tlx_layout::SetWitness::Interval | tlx_layout::SetWitness::Dynamic, .. })
            {
                self.expr_into(x, env, st, esid)
            } else {
                self.expr(x, env, st)
            };
            ranks.push(self.bit_rank(&set_e, &lx, false)?);
        }
        let bound = ranks.len() as u64;
        Some(self.card_checked(Expr::new(Ty::Enc(sid), ExprKind::BitSet(ranks)), Some(bound)))
    }

    /// Static function-domain witness produced by `[x \in set |-> body]`
    /// (`Interval` for `lo..hi` / `DOMAIN tuple_or_seq` / constant intervals;
    /// `Enumerated` for set enumerations, filters, maps, non-interval set ops,
    /// and `DOMAIN` of non-tuple functions; `None` when unknown at compile time).
    pub(super) fn domain_witness(&mut self, set: &hir::Expr, env: &LEnv, st: &St) -> Option<tlx_layout::FcnWitness> {
        use tlx_layout::FcnWitness as W;
        // Prefer the evaluated constant domain: e.g. `{} \cup (0..1)` evaluates
        // to `Value::Interval(0, 1)`, not an enumerated set.
        if let Some(v) = self.const_value(set, env) {
            return match v {
                Value::Interval(..) => Some(W::Interval),
                Value::Set(_) | Value::LazySet(_) => Some(W::Enumerated),
                _ => None,
            };
        }
        let (p, penv) = self.peel(set, env)?;
        match &*p.kind {
            H::Builtin { op: B::DotDot, .. } if !self.ip.is_builtin_overridden(B::DotDot) => Some(W::Interval),
            H::SetEnum(_) | H::SetFilter { .. } | H::SetMap { .. } => Some(W::Enumerated),
            H::Builtin { op: op @ (B::Cap | B::SetMinus | B::Subset | B::Union), .. } if !self.ip.is_builtin_overridden(*op) => {
                Some(W::Enumerated)
            }
            H::Builtin { op: B::Cup, args } if args.len() == 2 && !self.ip.is_builtin_overridden(B::Cup) => {
                // `{} \cup (0..1)` returns the interval right operand unchanged;
                // only classify a runtime union as enumerated when both operands
                // are provably enumerated.
                if self.domain_witness(&args[0], &penv, st) == Some(W::Enumerated)
                    && self.domain_witness(&args[1], &penv, st) == Some(W::Enumerated)
                {
                    Some(W::Enumerated)
                } else {
                    None
                }
            }
            H::Builtin { op: B::Domain, args } if args.len() == 1 && !self.ip.is_builtin_overridden(B::Domain) => {
                let mark = self.frame.snapshot();
                let fx = self.expr(&args[0], &penv, st);
                let shape = self.shape_of(fx.ty).cloned();
                self.frame.restore(mark);
                match shape {
                    Some(Shape::Tuple(_) | Shape::Seq { .. } | Shape::Fcn { witness: W::Interval, .. }) => Some(W::Interval),
                    Some(Shape::Record(_) | Shape::Fcn { witness: W::Enumerated, .. } | Shape::Map { witness: W::Enumerated, .. }) => {
                        Some(W::Enumerated)
                    }
                    Some(Shape::Fcn { dom, witness: W::Dynamic, .. }) => {
                        (!tlx_value::plan::Witness::canonical_of_sorted_keys(dom.iter()).domain_is_interval()).then_some(W::Enumerated)
                    }
                    _ => None,
                }
            }
            _ => {
                let mark = self.frame.snapshot();
                let x = self.expr(&p, &penv, st);
                let w = match self.shape_of(x.ty) {
                    Some(Shape::Set { witness: tlx_layout::SetWitness::Enumerated, .. }) => Some(W::Enumerated),
                    Some(Shape::Set { witness: tlx_layout::SetWitness::Interval, .. }) => Some(W::Interval),
                    _ => None,
                };
                self.frame.restore(mark);
                w
            }
        }
    }

    /// `[x \in D |-> body]` for a constant domain equal to the domain of the
    /// function (or tuple) shape: the body for each key.
    fn fcn_into(&mut self, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        use tlx_layout::FcnWitness as W;
        if bounds.len() > 1 || matches!(&bounds.first()?.vars, BoundVars::Many(ls) if ls.len() > 1) {
            return self.fcn_product_into(bounds, body, env, st, sid);
        }
        let [b] = bounds else { return None };
        let dw = self.domain_witness(&b.set, env, st)?;
        if self.const_domain(&b.set, env, st).is_none() {
            let BoundVars::Many(ls) = &b.vars else { return None };
            let [l] = &ls[..] else { return None };
            // A computed domain `1..n` into a tuple: n must be its length.
            if dw != W::Interval {
                return None;
            }
            let Some(Shape::Tuple(es)) = self.shape_of(Ty::Enc(sid)).cloned() else { return None };
            let n = self.seq_domain_len(&b.set, env, st)?;
            let k = es.len() as i64;
            let (n, bind) = self.share(n);
            let mut parts = Vec::new();
            for (i, xs) in es.iter().enumerate() {
                let env2 = env.bind(*l, LBind::Ir(int_lit(i as i64 + 1)));
                let xsid = self.sid(xs);
                let x = self.expr_into(body, &env2, st, xsid);
                parts.push(self.coerce_enc(x, xsid));
            }
            let built = self.pack_shape(sid, parts);
            let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("function of another length than the layout's tuple".into()));
            return Some(let_in(bind, Expr::new(Ty::Enc(sid), ExprKind::If(eq(n, int_lit(k)), built, fail))));
        }
        let dom_val = self.const_domain(&b.set, env, st)?;
        let dom = consts::with_const_fuel(|| tlx_value::ops::enumerate_normalized(&dom_val)).ok()?;
        if dom.len() > 64 {
            return None;
        }
        let (slot_shapes, trail_words): (Vec<Shape>, Vec<u64>) = match self.shape_of(Ty::Enc(sid))?.clone() {
            Shape::Fcn { dom: d, range, witness, key_variants } => {
                let witness_word = match (witness, dw) {
                    (W::Enumerated, W::Enumerated) | (W::Interval, W::Interval) => None,
                    (W::Dynamic, _) => Some(u64::from(dw == W::Enumerated)),
                    _ => return None,
                };
                let mut trail = Vec::with_capacity(usize::from(witness_word.is_some()) + key_variants.len());
                if let Some(w) = witness_word {
                    trail.push(w);
                }
                let kv_start = trail.len();
                trail.resize(kv_start + key_variants.len(), 0);
                if !tlx_layout::shape::match_fcn_keys_exact(dom.iter(), &d, &key_variants, |slot, idx| {
                    trail[kv_start + slot] = idx as u64;
                }) {
                    return None;
                }
                (vec![(*range).clone(); d.len()], trail)
            }
            Shape::Tuple(es) if dw == W::Interval => {
                if !tlx_layout::shape::fcn_dom_matches_tuple(&dom, es.len()) {
                    return None;
                }
                (es.to_vec(), Vec::new())
            }
            _ => return None,
        };
        let mut parts = Vec::new();
        for (k, ks) in dom.into_iter().zip(slot_shapes) {
            let env2 = binders::bind_const(&b.vars, &k, env)?;
            let ksid = self.sid(&ks);
            parts.push(self.expr_into(body, &env2, st, ksid));
        }
        for w in trail_words {
            parts.push(self.raw_word(w));
        }
        Some(self.pack_shape(sid, parts))
    }

    /// `[i \in 1..n |-> body]` into a sequence shape: the length, then the
    /// body for each index up to `n` (zero slots after it). A length beyond
    /// the capacity does not fit the layout (a runtime layout miss).
    #[allow(clippy::too_many_arguments)] // internal lowering helper taking HIR bounds/body + seq shape fields + lowering context
    fn seq_fcn_into(
        &mut self,
        bounds: &[hir::Bound],
        body: &hir::Expr,
        elem: &Shape,
        max_len: usize,
        env: &LEnv,
        st: &St,
        sid: ShapeId,
    ) -> Option<Expr> {
        let [b] = bounds else { return None };
        let BoundVars::Many(ls) = &b.vars else { return None };
        let [l] = &ls[..] else { return None };
        if max_len > 64 {
            return None;
        }
        let n = self.seq_domain_len(&b.set, env, st)?;
        if let ExprKind::Const(Value::Int(k)) = &*n.kind {
            if *k as usize > max_len {
                return None;
            }
        }
        let (n, bind) = self.share(n);
        let lsid = self.sid(&Shape::Int { lo: 0, hi: max_len as i64 });
        let slot_layout = SlotLayout::of(elem);
        let mut locs = Vec::with_capacity(1 + max_len);
        let mut parts = Vec::with_capacity(1 + max_len);
        locs.push(FieldLoc::Words(0));
        parts.push(self.coerce_enc(n.clone(), lsid));
        let esid = self.sid(elem);
        for i in 1..=max_len as i64 {
            locs.push(slot_layout.loc(1, (i - 1) as usize));
            let env2 = env.bind(*l, LBind::Ir(int_lit(i)));
            let x = self.expr_into(body, &env2, st, esid);
            let x = self.coerce_enc(x, esid);
            let slot = match &*n.kind {
                ExprKind::Const(Value::Int(k)) if i <= *k => x,
                ExprKind::Const(Value::Int(_)) => self.zero_enc(esid),
                _ => {
                    let inside = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, int_lit(i), n.clone()));
                    Expr::new(Ty::Enc(esid), ExprKind::If(inside, x, self.zero_enc(esid)))
                }
            };
            parts.push(slot);
        }
        Some(let_in(bind, self.pack_locs(sid, locs, parts)))
    }

    /// The value of a set that is constant, or the fixed domain of an
    /// encoded function-like value (`DOMAIN f`).
    pub(super) fn const_domain(&mut self, set: &hir::Expr, env: &LEnv, st: &St) -> Option<Value> {
        if let Some(v) = self.const_value(set, env) {
            return Some(v);
        }
        let (p, penv) = self.peel(set, env)?;
        let H::Builtin { op: B::Domain, args } = &*p.kind else { return None };
        let d = self.typed_domain(&args[0], &penv, st, expr::SetMode::Exact)?;
        typed::const_of(&d)
    }

    /// The length `n` of a domain `1..n` (constant, or `1..hi` computed;
    /// an empty interval has length 0). Only interval domains produce a
    /// `Tuple`/`Seq` in TLC; `[x \in {} |-> e]` is an enumerated `Fcn`.
    pub(super) fn seq_domain_len(&mut self, set: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        Some(match self.const_domain(set, env, st) {
            Some(Value::Interval(1, k)) => int_lit(k.max(0)),
            Some(Value::Interval(lo, hi)) if hi < lo => int_lit(0),
            Some(_) => return None,
            None => {
                // `DOMAIN s` over a sequence: its index range `1..Len(s)`.
                if let Some(n) = self.seq_domain_len_of_seq(set, env, st) {
                    return Some(n);
                }
                let (set, senv) = self.peel(set, env)?;
                let H::Builtin { op: B::DotDot, args } = &*set.kind else { return None };
                if self.ip.is_builtin_overridden(B::DotDot) || self.const_value(&args[0], &senv) != Some(Value::Int(1)) {
                    return None;
                }
                let hi = self.expr(&args[1], &senv, st);
                let hi = self.as_int(hi).ok()?;
                // 1..hi with hi < 1 is empty.
                let (hi, bind) = self.share(hi);
                let neg = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Lt, hi.clone(), int_lit(0)));
                let_in(bind, Expr::new(Ty::Int, ExprKind::If(neg, int_lit(0), hi)))
            }
        })
    }

    /// `[x \in S, y \in T |-> e]`: one slot per tuple of the (constant)
    /// product domain, each built with the binders bound to its components.
    fn fcn_product_into(&mut self, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        if self.keep_lazy {
            return None;
        }
        let Some(Shape::Fcn { dom, range, witness, key_variants }) = self.shape_of(Ty::Enc(sid)).cloned() else { return None };
        if witness == tlx_layout::FcnWitness::Interval || !key_variants.is_empty() || dom.len() > 256 {
            return None;
        }
        let mut vars: Vec<(LocalId, Vec<Value>)> = Vec::new();
        for b in bounds {
            let BoundVars::Many(ls) = &b.vars else { return None };
            let set_val = self.const_domain(&b.set, env, st)?;
            let set = consts::with_const_fuel(|| tlx_value::ops::enumerate_normalized(&set_val)).ok()?;
            for l in ls {
                vars.push((*l, set.clone()));
            }
        }
        // The product in lexicographic order must be the shape's domain.
        let total = if vars.iter().any(|(_, set)| set.is_empty()) {
            0
        } else {
            let mut total = 1usize;
            for (_, set) in &vars {
                total = total.checked_mul(set.len())?;
                if total > dom.len() {
                    return None;
                }
            }
            total
        };
        if total != dom.len() {
            return None;
        }
        let mut keys: Vec<Vec<Value>> = vec![Vec::new()];
        for (_, set) in &vars {
            keys = keys.into_iter().flat_map(|k| set.iter().map(move |x| [k.clone(), vec![x.clone()]].concat())).collect();
        }
        if keys.len() != dom.len() || keys.iter().zip(dom.iter()).any(|(k, d)| !d.exact_eq(&Value::Tuple(k.clone().into()))) {
            return None;
        }
        let rsid = self.sid(&range);
        let mut parts = Vec::new();
        for k in keys {
            let mut env2 = env.clone();
            for ((l, _), x) in vars.iter().zip(k) {
                env2 = env2.bind(*l, LBind::Ir(const_expr(x)));
            }
            parts.push(self.expr_into(body, &env2, st, rsid));
        }
        if witness == tlx_layout::FcnWitness::Dynamic {
            parts.push(self.raw_word(1));
        }
        Some(self.pack_shape(sid, parts))
    }

    /// `{f(x) : x \in S}` over an encoded or iterable `S`, each `f(x)` built
    /// in the element encoding (a rank, for bitsets).
    fn set_map_into(&mut self, f: &hir::Expr, bounds: &[hir::Bound], elem: &Shape, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        if !typed::shapes_comparable(elem, elem) || elem.has_dynamic_witness() {
            return None;
        }
        let [b] = bounds else { return None };
        if !binders::single_binder(b) {
            return None;
        }
        let bits = bitset_universe(elem).is_some();
        if bits && !rankable(elem) {
            return None;
        }
        let s = self.extensional_set_expr(&b.set, env, st);
        let raw_s = s.clone();
        let hir_pure = self.hir_order_insensitive_pure(f, env);
        let init_policy = if hir_pure { sets::OrderPolicy::OrderInsensitive } else { sets::OrderPolicy::TlcOrder };
        let mut src = self.typed_iter_policy(s, init_policy);
        if !src.expr.is_typed_source() {
            return None;
        }
        let t = self.iter_temp(src.ty, &src.expr);
        let (env2, check) = self.bind_elem(&b.vars, &temp_ref(src.ty, t), env)?;
        let esid = self.sid(elem);
        let x = self.expr_into(f, &env2, st, esid);
        if self.expr_unwind {
            return None;
        }
        let x = binders::checked(check, self.coerce_enc(x, esid));
        let x = if bits {
            let probe = self.zero_enc(sid);
            self.bit_rank(&probe, &x, false)?
        } else {
            x
        };
        if hir_pure && !src.in_tlc_order && !self.total_filter_predicate(&x) {
            let ord = self.typed_iter_policy(raw_s, sets::OrderPolicy::TlcOrder);
            if !ord.expr.is_typed_source() || ord.ty != src.ty {
                return None;
            }
            src = ord;
        }
        let bound = self.iter_bound(&src.expr).map(|n| n as u64);
        // A set former appends once per iteration (TLC's `OPCODE_soa`), before
        // deduplication: only a domain that cannot exceed `-maxSetSize` is
        // lowered, the interpreter counts the appends otherwise.
        if bound.is_none_or(|n| n as i64 > tlx_value::limits::growth_limit()) {
            return None;
        }
        Some(self.card_checked(Expr::new(Ty::Enc(sid), ExprKind::MapSet { bind: t, set: src.expr, elem: x, cond: None }), bound))
    }

    /// `{x \in S : p}` built into the encoded set shape `sid` (S any typed
    /// iteration source, e.g. a constant set).
    pub(super) fn set_filter_into(
        &mut self,
        bound: &hir::Bound,
        pred: &hir::Expr,
        elem: &Shape,
        env: &LEnv,
        st: &St,
        sid: ShapeId,
    ) -> Option<Expr> {
        if elem.has_dynamic_witness() || !binders::single_binder(bound) {
            return None;
        }
        let bits = bitset_universe(elem).is_some();
        if bits && !rankable(elem) {
            return None;
        }
        let s = self.extensional_set_expr(&bound.set, env, st);
        let raw_s = s.clone();
        let hir_pure = self.hir_order_insensitive_pure(pred, env);
        let init_policy = if hir_pure { sets::OrderPolicy::OrderInsensitive } else { sets::OrderPolicy::TlcOrder };
        let mut src = self.typed_iter_policy(s, init_policy);
        if !src.expr.is_typed_source() {
            return None;
        }
        let t = self.temp(src.ty);
        let x = temp_ref(src.ty, t);
        let (env2, check) = self.bind_elem(&bound.vars, &x, env)?;
        let cond = binders::checked(check, self.bool_expr(pred, &env2, st));
        if self.expr_unwind {
            return None;
        }
        let esid = self.sid(elem);
        let x = self.coerce_enc(x, esid);
        let x = if bits {
            let probe = self.zero_enc(sid);
            self.bit_rank(&probe, &x, false)?
        } else {
            x
        };
        if hir_pure && !src.in_tlc_order && !(self.total_filter_predicate(&cond) && self.total_filter_predicate(&x)) {
            let ord = self.typed_iter_policy(raw_s, sets::OrderPolicy::TlcOrder);
            if !ord.expr.is_typed_source() || ord.ty != src.ty {
                return None;
            }
            src = ord;
        }
        let bound = self.iter_bound(&src.expr).map(|n| n as u64);
        Some(self.card_checked(Expr::new(Ty::Enc(sid), ExprKind::MapSet { bind: t, set: src.expr, elem: x, cond: Some(cond) }), bound))
    }

    /// Through a 0-ary definition (materialized ones are already encoded).
    fn def_into(&mut self, e: &hir::Expr, d: hir::DefId, env: &LEnv, st: &St, sid: ShapeId, mode: expr::SetMode) -> Option<Expr> {
        if let Some(x) = self.materialized(d, st) {
            return Some(self.coerce_enc(x, sid));
        }
        let (b, benv) = self.peel(e, env)?;
        let def = self.ip.redirect_def(d);
        self.with_expr_call_guard(e, env, Some(sid), |this| {
            if let H::Apply { op, args } = &*b.kind {
                // A 0-ary definition standing for an operator call (`IncX ==
                // Inc("x")`): the call is built into the target too.
                if args.is_empty() || matches!(op, OpRef::Builtin(_)) {
                    return None;
                }
                this.inline_stack.push(def);
                let x = this.inline_with_mode(*op, args, b.span, &benv, st, Some(sid), mode);
                this.inline_stack.pop();
                return x;
            }
            this.inline_stack.push(def);
            let x = this.expr_into_mode(&b, &benv, st, sid, mode);
            this.inline_stack.pop();
            Some(x)
        })
    }
}

/// Syntactic value constructors that `expr_into` can build directly.
pub(super) fn is_constructor(e: &hir::Expr) -> bool {
    match &*e.kind {
        H::Let { body, .. } => is_constructor(body),
        // `UNION {f(x) : x \in S}` builds the destination's set directly.
        H::Builtin { op: B::Union, args } => matches!(&*args[0].kind, H::SetMap { .. }),
        H::Builtin { op: B::SetToBag | B::BagCup | B::BagDiff | B::FoldBag, .. } => true,
        k => matches!(
            k,
            H::Record(_)
                | H::Tuple(_)
                | H::SetEnum(_)
                | H::FnConstruct { .. }
                | H::If { .. }
                | H::Case { .. }
                | H::SetMap { .. }
                | H::SetFilter { .. }
        ),
    }
}
