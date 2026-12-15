//! Extensional integer-interval (`a..b`) lowering into encoded `Shape::Set`
//! and equality between an encoded integer `Shape::Set` and `a..b`.
//!
//! Uses only existing IR ops (`IntRange` + `MapSet` + `BitCard`/word `Eq`),
//! preserving TLC's empty-interval (`b < a` -> `{}` even outside `lo..hi`),
//! 32-bit interval-size overflow (`b - a + 1 > i32::MAX`), and `-maxSetSize`
//! semantics.

use tlx_layout::layout::bitset_universe;
use tlx_sema::hir;

use super::super::*;

impl Lowerer<'_> {
    /// Build a non-empty, in-bounds integer interval `la..lb` (where the caller
    /// has already verified `lo <= la <= lb <= hi` and capacity) into
    /// `Shape::Set { elem: Shape::Int { lo, hi }, .. }` `sid` via `MapSet` over
    /// `IntRange(la, lb)`.
    fn build_int_range_set(&mut self, la: Expr, lb: Expr, lo: i64, hi: i64, sid: ShapeId) -> Option<Expr> {
        let elem = Shape::Int { lo, hi };
        let src = Expr::new(Ty::Val, ExprKind::IntRange(la, lb));
        let t = self.temp(Ty::Int);
        let item = if bitset_universe(&elem).is_some() {
            let probe = self.zero_enc(sid);
            self.bit_rank(&probe, &temp_ref(Ty::Int, t), false)?
        } else {
            let esid = self.sid(&elem);
            self.coerce_enc(temp_ref(Ty::Int, t), esid)
        };
        Some(Expr::new(Ty::Enc(sid), ExprKind::MapSet { bind: t, set: src, elem: item, cond: None }))
    }

    /// Lower `a..b` into `Shape::Set { elem, max_card, witness }` `sid`.
    ///
    /// - Under `SetWitness::Enumerated`, callers must only invoke this in an
    ///   extensional `SetMode` (`SetExt` or `ActionIter`).
    /// - Under `SetWitness::Interval`, builds directly into `sid`.
    /// - Under `SetWitness::Dynamic`, builds the `Interval` payload once and
    ///   wraps it into `sid` via `wrap_set_witness` (checking `sid`'s layout
    ///   cardinality bound consistently).
    /// - `b < a` yields the empty set even when `a` or `b` lies outside `lo..hi`.
    /// - `a <= b` with `a < lo || b > hi` or size exceeding `max_card` /
    ///   `-maxSetSize` emits `Fail` so the caller falls back cleanly.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::lower) fn dotdot_into_set(
        &mut self,
        a: &hir::Expr,
        b: &hir::Expr,
        elem: &Shape,
        max_card: usize,
        env: &LEnv,
        st: &St,
        sid: ShapeId,
    ) -> Option<Expr> {
        let Shape::Set { witness, .. } = self.typing.shape(sid).clone() else { return None };
        let payload_sid = match witness {
            tlx_layout::SetWitness::Dynamic => {
                self.sid(&Shape::Set { elem: Box::new(elem.clone()), max_card, witness: tlx_layout::SetWitness::Interval })
            }
            tlx_layout::SetWitness::Enumerated | tlx_layout::SetWitness::Interval => sid,
        };
        let built = self.dotdot_into_payload(a, b, elem, max_card, env, st, payload_sid, self.typing.in_layout(sid))?;
        Some(self.wrap_set_witness(built, sid, tlx_layout::SetWitness::Interval, Some(max_card as u64)))
    }

    #[allow(clippy::too_many_arguments)]
    fn dotdot_into_payload(
        &mut self,
        a: &hir::Expr,
        b: &hir::Expr,
        elem: &Shape,
        max_card: usize,
        env: &LEnv,
        st: &St,
        sid: ShapeId,
        in_layout: bool,
    ) -> Option<Expr> {
        let mark = self.frame.snapshot();
        let la_raw = self.expr(a, env, st);
        let Ok(la) = self.as_int(la_raw) else {
            self.frame.restore(mark);
            return None;
        };
        let lb_raw = self.expr(b, env, st);
        let Ok(lb) = self.as_int(lb_raw) else {
            self.frame.restore(mark);
            return None;
        };
        if *elem == Shape::Never {
            let is_empty = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Lt, lb, la));
            let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("interval outside set universe".into()));
            return Some(Expr::new(Ty::Enc(sid), ExprKind::If(is_empty, self.zero_enc(sid), fail)));
        }
        let Shape::Int { lo, hi } = *elem else {
            self.frame.restore(mark);
            return None;
        };
        let (la, bla) = self.share(la);
        let (lb, blb) = self.share(lb);
        let Some(built) = self.build_int_range_set(la.clone(), lb.clone(), lo, hi, sid) else {
            self.frame.restore(mark);
            return None;
        };
        let is_empty = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Lt, lb.clone(), la.clone()));
        let mut guards = vec![
            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, la.clone(), int_lit(lo))),
            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, lb.clone(), int_lit(hi))),
        ];
        let limit = tlx_value::limits::growth_limit().min(i32::MAX as i64);
        let cap: Option<i64> = match bitset_universe(elem) {
            Some(u) => {
                let layout_cap = if in_layout { (max_card as u64).min(u) } else { u };
                let bound = (layout_cap as i64).min(limit);
                (bound < u as i64).then_some(bound)
            }
            None => Some((max_card.min(i32::MAX as usize) as i64).min(limit)),
        };
        if let Some(cap) = cap {
            let diff = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, lb, la));
            guards.push(Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Lt, diff, int_lit(cap))));
        }
        let in_bounds = and(guards);
        let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("interval outside set universe".into()));
        let non_empty = Expr::new(Ty::Enc(sid), ExprKind::If(in_bounds, built, fail));
        let out = Expr::new(Ty::Enc(sid), ExprKind::If(is_empty, self.zero_enc(sid), non_empty));
        Some(let_in(blb.into_iter().chain(bla), out))
    }

    /// Compare an already-evaluated encoded integer set `enc` (`Shape::Set {
    /// elem: Shape::Int { lo, hi }, max_card }` with shape `sid`) against an
    /// already-shared integer interval `la..lb` (`Ty::Int` temps).
    ///
    /// - `lb < la` compares `enc` against `{}` (empty even outside `lo..hi`).
    /// - `la <= lb` with `lb - la >= i32::MAX` emits `Fail` so the interpreter
    ///   reports TLC's 32-bit interval size overflow error.
    /// - `la <= lb` with `la < lo || lb > hi` (or `lb - la >= max_card` on a
    ///   sorted-array set) returns `FALSE` without failing, since every element
    ///   of `enc` is an integer inside `lo..hi`.
    /// - Otherwise builds `la..lb` into `sid` and compares encodings directly.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::lower) fn int_set_eq_dotdot_parts(
        &mut self,
        enc: Expr,
        la: Expr,
        lb: Expr,
        sid: ShapeId,
        lo: i64,
        hi: i64,
        max_card: usize,
    ) -> Option<Expr> {
        let elem = Shape::Int { lo, hi };
        let built = self.build_int_range_set(la.clone(), lb.clone(), lo, hi, sid)?;
        let is_empty = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Lt, lb.clone(), la.clone()));
        let empty_eq = eq(enc.clone(), self.zero_enc(sid));
        let diff = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, lb.clone(), la.clone()));
        let (diff, bdiff) = self.share(diff);
        let size_ok = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Lt, diff.clone(), int_lit(i32::MAX as i64)));
        let mut fit_guards = vec![
            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, la, int_lit(lo))),
            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, lb, int_lit(hi))),
        ];
        if bitset_universe(&elem).is_none() {
            fit_guards.push(Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Lt, diff, int_lit(max_card.min(i32::MAX as usize) as i64))));
        }
        let in_universe = and(fit_guards);
        let match_in = eq(enc, built);
        let valid_cmp = Expr::new(Ty::Bool, ExprKind::If(in_universe, match_in, bool_lit(false)));
        let fail = Expr::new(Ty::Bool, ExprKind::Fail("interval size exceeds 32-bit limit".into()));
        let non_empty = let_in(bdiff, Expr::new(Ty::Bool, ExprKind::If(size_ok, valid_cmp, fail)));
        Some(Expr::new(Ty::Bool, ExprKind::If(is_empty, empty_eq, non_empty)))
    }

    /// Compare an encoded integer `Shape::Set` `enc` against a boxed
    /// `ValOp(B::DotDot, [raw_a, raw_b])`, preserving left-to-right operand
    /// evaluation order (`enc_first == true` evaluates `enc` before `raw_a, raw_b`).
    #[allow(clippy::too_many_arguments)]
    pub(in crate::lower) fn int_set_eq_dotdot_valop(
        &mut self,
        enc: Expr,
        raw_a: &Expr,
        raw_b: &Expr,
        _sid: ShapeId,
        lo: i64,
        hi: i64,
        max_card: usize,
        enc_first: bool,
    ) -> Option<Expr> {
        let mark = self.frame.snapshot();
        let Ok(la) = self.as_int(raw_a.clone()) else {
            self.frame.restore(mark);
            return None;
        };
        let Ok(lb) = self.as_int(raw_b.clone()) else {
            self.frame.restore(mark);
            return None;
        };
        let enc = self.strip_set_witness(enc);
        let Ty::Enc(sid) = enc.ty else {
            self.frame.restore(mark);
            return None;
        };
        let (enc, benc) = self.share(enc);
        let (la, bla) = self.share(la);
        let (lb, blb) = self.share(lb);
        let Some(body) = self.int_set_eq_dotdot_parts(enc, la, lb, sid, lo, hi, max_card) else {
            self.frame.restore(mark);
            return None;
        };
        // `let_in` wraps the last binding outermost.
        let binds: Vec<_> =
            if enc_first { blb.into_iter().chain(bla).chain(benc).collect() } else { benc.into_iter().chain(blb).chain(bla).collect() };
        Some(let_in(binds, body))
    }
}
