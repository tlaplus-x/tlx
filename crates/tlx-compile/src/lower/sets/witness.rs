//! `SetWitness` lowering and coercion helpers (`Enumerated`, `Interval`,
//! `Dynamic`).
//!
//! All set-reading and set-producing IR ops (`BitMember`, `BitCard`, `BitSet`,
//! `BitSetOp`, `Filter`, `MapSet`, `UnionFold`, `Subsets`, `SortedMember`,
//! `SortedInsert`, `SortedOp`, `OrderedSet`, `ForEach`) operate on witness-free
//! payloads (`witness != SetWitness::Dynamic`). These helpers strip trailing
//! witness words before read/op nodes and wrap or validate witnesses on
//! construction and coercion boundaries.

use super::super::*;

impl Lowerer<'_> {
    /// Strip any `SetWitness::Interval` or `SetWitness::Dynamic` from an encoded
    /// `Shape::Set` to its witness-free `SetWitness::Enumerated` payload encoding
    /// (zero-cost `Slice { loc: FieldLoc::Words(0) }`).
    pub(in crate::lower) fn strip_set_witness(&mut self, x: Expr) -> Expr {
        let Some(Shape::Set { elem, max_card, witness }) = self.shape_of(x.ty).cloned() else {
            return x;
        };
        if witness == tlx_layout::SetWitness::Enumerated {
            return x;
        }
        let esid = self.sid(&Shape::Set { elem, max_card, witness: tlx_layout::SetWitness::Enumerated });
        Expr::new(Ty::Enc(esid), ExprKind::Slice { base: x, loc: FieldLoc::Words(0) })
    }

    /// Target `ShapeId` for an enumerated-set constructor (`SetEnum`, `SetMap`,
    /// `SetFilter`, `UNION`, `\cup`, `BagToSet`) lowering into a `Shape::Set`:
    /// returns `sid` directly for `Enumerated`, its `Enumerated` payload shape
    /// for `Dynamic`, and `None` for `Interval`.
    pub(in crate::lower) fn enum_set_target(
        &mut self,
        sid: ShapeId,
        elem: &Shape,
        max_card: usize,
        witness: tlx_layout::SetWitness,
    ) -> Option<ShapeId> {
        match witness {
            tlx_layout::SetWitness::Enumerated => Some(sid),
            tlx_layout::SetWitness::Dynamic => {
                Some(self.sid(&Shape::Set { elem: Box::new(elem.clone()), max_card, witness: tlx_layout::SetWitness::Enumerated }))
            }
            tlx_layout::SetWitness::Interval => None,
        }
    }

    /// Wrap a witness-free set payload `built` into `sid` (no-op if `built` is
    /// already `sid`, else appends the trailing dynamic tag for fixed `witness`
    /// and checks `sid`'s layout cardinality bound).
    pub(in crate::lower) fn wrap_set_witness(
        &mut self,
        built: Expr,
        sid: ShapeId,
        witness: tlx_layout::SetWitness,
        bound: Option<u64>,
    ) -> Expr {
        if built.ty == Ty::Enc(sid) {
            return built;
        }
        let Ty::Enc(psid) = built.ty else {
            return self.coerce_enc(built, sid);
        };
        let tag = witness.dynamic_tag().expect("wrap_set_witness requires fixed Enumerated or Interval witness");
        let wrapped = if self.words(psid) == 0 {
            self.after_eval(built, Expr::new(Ty::Enc(sid), ExprKind::ConstWords(std::sync::Arc::from([tag]))))
        } else {
            Expr::new(Ty::Enc(sid), ExprKind::Concat(vec![built, self.raw_word(tag)]))
        };
        self.card_checked(wrapped, bound)
    }

    /// Coerce between two `Shape::Set` encodings with differing or `Dynamic`
    /// witnesses, keeping all set IR ops witness-free.
    pub(in crate::lower) fn set_witness_coerce(&mut self, x: &Expr, sid: ShapeId) -> Option<Expr> {
        use tlx_layout::SetWitness as W;
        let Ty::Enc(from) = x.ty else { return None };
        let (Some(Shape::Set { elem: e1, max_card: m1, witness: w1 }), Some(Shape::Set { elem: e2, max_card: m2, witness: w2 })) =
            (self.shape_of(Ty::Enc(from)).cloned(), self.shape_of(Ty::Enc(sid)).cloned())
        else {
            return None;
        };
        if w1 == w2 && w1 != W::Dynamic {
            return None;
        }
        match (w1, w2) {
            (W::Enumerated, W::Interval) | (W::Interval, W::Enumerated) => {
                let (_, bind) = self.share(x.clone());
                let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("set witness mismatch".into()));
                Some(let_in(bind, fail))
            }
            (W::Enumerated | W::Interval, W::Dynamic) => {
                let psid = self.sid(&Shape::Set { elem: e2, max_card: m2, witness: w1 });
                let payload = self.coerce_enc(x.clone(), psid);
                let bound = self.bitset_bound(x.ty);
                Some(self.wrap_set_witness(payload, sid, w1, bound))
            }
            (W::Dynamic, W::Dynamic) => {
                let (xs, bind) = self.share(x.clone());
                let src_psid = self.sid(&Shape::Set { elem: e1, max_card: m1, witness: W::Enumerated });
                let dst_psid = self.sid(&Shape::Set { elem: e2, max_card: m2, witness: W::Enumerated });
                let w_off = self.words(from) as usize - 1;
                let w_sid = self.sid(&Shape::Int { lo: 0, hi: 1 });
                let w_word = Expr::new(Ty::Enc(w_sid), ExprKind::Slice { base: xs.clone(), loc: FieldLoc::Words(w_off) });
                let src_payload = Expr::new(Ty::Enc(src_psid), ExprKind::Slice { base: xs, loc: FieldLoc::Words(0) });
                let dst_payload = self.coerce_enc(src_payload, dst_psid);
                let combined = if self.words(dst_psid) == 0 {
                    self.after_eval(dst_payload, Expr::new(Ty::Enc(sid), ExprKind::Slice { base: w_word, loc: FieldLoc::Words(0) }))
                } else {
                    Expr::new(Ty::Enc(sid), ExprKind::Concat(vec![dst_payload, w_word]))
                };
                let bound = self.bitset_bound(x.ty);
                Some(let_in(bind, self.card_checked(combined, bound)))
            }
            (W::Dynamic, W::Enumerated | W::Interval) => {
                let (xs, bind) = self.share(x.clone());
                let w_off = self.words(from) as usize - 1;
                let w_val = self.int_word(xs.clone(), w_off, 1);
                let want = w2.dynamic_tag().expect("fixed target set witness") as i64;
                let src_psid = self.sid(&Shape::Set { elem: e1, max_card: m1, witness: w2 });
                let src_payload = Expr::new(Ty::Enc(src_psid), ExprKind::Slice { base: xs, loc: FieldLoc::Words(0) });
                let coerced = self.coerce_enc(src_payload, sid);
                let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("set witness mismatch".into()));
                Some(let_in(bind, Expr::new(Ty::Enc(sid), ExprKind::If(eq(w_val, int_lit(want)), coerced, fail))))
            }
            _ => None,
        }
    }
}
