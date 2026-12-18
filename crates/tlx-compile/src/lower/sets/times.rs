//! Cartesian product (`A \X B`) bitset lowering.

use tlx_layout::layout::bitset_universe;
use tlx_sema::hir;

use super::super::*;

impl Lowerer<'_> {
    /// Prepare both operands of `typed_times` as witness-free bitsets.
    /// Non-constant operands are validated first so a constant partner is
    /// bounded by the remaining product universe budget
    /// (`MAX_BITSET_UNIVERSE / partner_u`) and raw product append budget
    /// (`growth_limit() / partner_u`), and never normalized or enumerated
    /// when the other operand is not a bitset.
    fn times_bitset_operands(&mut self, x: Expr, y: Expr, mode: expr::SetMode) -> Option<(Expr, Expr)> {
        let max_budget = |u: u64| {
            if u == 0 {
                tlx_layout::shape::MAX_BITSET_UNIVERSE
            } else {
                tlx_layout::shape::MAX_BITSET_UNIVERSE / u
            }
        };
        let growth_cap = usize::try_from(tlx_value::limits::growth_limit().max(0)).unwrap_or(usize::MAX);
        let max_raw_for = |partner_raw: usize| {
            if partner_raw == 0 {
                growth_cap
            } else {
                growth_cap / partner_raw
            }
        };
        let dynamic_bitset = |this: &mut Self, e: Expr| -> Option<(Expr, Shape, u64)> {
            let e = this.strip_set_witness(e);
            if !this.is_bitset(e.ty) {
                return None;
            }
            let Some(Shape::Set { elem, .. }) = this.shape_of(e.ty).cloned() else { return None };
            if elem.has_dynamic_witness() {
                return None;
            }
            let u = bitset_universe(&elem)?;
            Some((e, *elem, u))
        };
        match (matches!(&*x.kind, ExprKind::Const(_)), matches!(&*y.kind, ExprKind::Const(_))) {
            (false, false) => {
                let (x, _, _) = dynamic_bitset(self, x)?;
                let (y, _, _) = dynamic_bitset(self, y)?;
                Some((x, y))
            }
            (true, false) => {
                let (y, ye, yu) = dynamic_bitset(self, y)?;
                let ExprKind::Const(vx) = &*x.kind else { unreachable!() };
                let (x, _) = self.const_bitset_like(vx, Some(&ye), max_budget(yu), Some(max_raw_for(yu as usize)), mode, true)?;
                Some((x, y))
            }
            (false, true) => {
                let (x, xe, xu) = dynamic_bitset(self, x)?;
                let ExprKind::Const(vy) = &*y.kind else { unreachable!() };
                let (y, _) = self.const_bitset_like(vy, Some(&xe), max_budget(xu), Some(max_raw_for(xu as usize)), mode, true)?;
                Some((x, y))
            }
            (true, true) => {
                let (ExprKind::Const(vx), ExprKind::Const(vy)) = (&*x.kind, &*y.kind) else { unreachable!() };
                let (x, raw_x) = self.const_bitset_like(vx, None, tlx_layout::shape::MAX_BITSET_UNIVERSE, Some(growth_cap), mode, true)?;
                let (x, xe, xu) = dynamic_bitset(self, x)?;
                let (y, _) =
                    self.const_bitset_like(vy, Some(&xe), max_budget(xu), Some(max_raw_for(raw_x.max(xu as usize))), mode, true)?;
                Some((x, y))
            }
        }
    }

    /// `A \X B` of two encoded sets whose element universes multiply to a
    /// small one: the pairs as a bitset of the product universe, the element
    /// of the product whose components are in `A` and `B`. Both operands are
    /// evaluated under `mode` (preserving factor enumeration multiplicity
    /// under `ActionIter`), and neither can fail once it is an encoded set.
    /// Wider n-ary products (`A \X B \X C`) return `None` to take the general
    /// path with every factor intact.
    pub(in crate::lower) fn typed_times(&mut self, args: &[hir::Expr], env: &LEnv, st: &St, mode: expr::SetMode) -> Option<Expr> {
        let [a, b] = args else { return None };
        let mark = self.frame.snapshot();
        let x = self.expr_with_mode(a, env, st, mode);
        let y = self.expr_with_mode(b, env, st, mode);
        if self.expr_unwind {
            self.frame.restore(mark);
            return None;
        }
        // A constant operand (`{n} \X CardIdx`) is encoded as a bitset in the
        // element shape of the other operand when its elements fit there (with
        // exact witnesses and within the remaining product universe budget),
        // so the product's tuples share the encoding of that operand's elements.
        let Some((x, y)) = self.times_bitset_operands(x, y, mode) else {
            self.frame.restore(mark);
            return None;
        };
        let (Some(Shape::Set { elem: ea, .. }), Some(Shape::Set { elem: eb, .. })) =
            (self.shape_of(x.ty).cloned(), self.shape_of(y.ty).cloned())
        else {
            self.frame.restore(mark);
            return None;
        };
        let pair = Shape::Tuple(vec![(*ea).clone(), (*eb).clone()].into());
        // `bitset_universe` already refuses a product beyond the bitset limit.
        // A lazy product whose universe exceeds `-maxSetSize` stays boxed so
        // the surrounding consumer (`Cardinality` / `x' \in` streaming vs `\E`
        // materialization) decides whether `-maxSetSize` applies.
        let Some(n) = bitset_universe(&pair).filter(|&n| n as i64 <= tlx_value::limits::growth_limit()) else {
            self.frame.restore(mark);
            return None;
        };
        let (xs, bx) = self.share(x);
        let (ys, by) = self.share(y);
        if n == 0 {
            let rsid = self.sid(&Shape::Set { elem: Box::new(Shape::Never), max_card: 0, witness: tlx_layout::SetWitness::Enumerated });
            return Some(let_in(bx, let_in(by, self.zero_enc(rsid))));
        }
        let Some(fl) = FieldLayout::of_shape(&pair) else {
            self.frame.restore(mark);
            return None;
        };
        let psid = self.sid(&pair);
        let rsid = self.sid(&Shape::Set { elem: Box::new(pair), max_card: n as usize, witness: tlx_layout::SetWitness::Enumerated });
        let (esid, fsid) = (self.sid(&ea), self.sid(&eb));
        let nw = self.words(rsid);
        let t = self.temp(Ty::Enc(psid));
        let slot = |loc: FieldLoc, sid| Expr::new(Ty::Enc(sid), ExprKind::Slice { base: temp_ref(Ty::Enc(psid), t), loc });
        let (Some(r0), Some(r1)) = (self.bit_rank(&xs, &slot(fl.locs[0], esid), true), self.bit_rank(&ys, &slot(fl.locs[1], fsid), true))
        else {
            self.frame.restore(mark);
            return None;
        };
        let m0 = Expr::new(Ty::Bool, ExprKind::BitMember { set: xs, rank: r0 });
        let m1 = Expr::new(Ty::Bool, ExprKind::BitMember { set: ys, rank: r1 });
        let mut full = vec![0u64; nw as usize];
        for r in 0..n {
            full[(r / 64) as usize] |= 1 << (r % 64);
        }
        let full = Expr::new(Ty::Enc(rsid), ExprKind::ConstWords(full.into()));
        let pred = Expr::new(Ty::Bool, ExprKind::And(vec![m0, m1]));
        let pairs = Expr::new(Ty::Enc(rsid), ExprKind::Filter { bind: t, set: full, pred });
        Some(let_in(bx, let_in(by, pairs)))
    }
}
