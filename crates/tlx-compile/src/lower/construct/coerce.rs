//! Representation coercion (`coerce_enc`) and union, struct, sequence, and set
//! recoding between encoded shapes.

use tlx_value::Value;

use super::super::*;

/// Longest sequence capacity converted element by element.
const MAX_SEQ_COERCED: usize = 16;

impl Lowerer<'_> {
    /// `x` in the encoding of shape `sid`: constants are encoded at compile
    /// time; other representations are converted at run time.
    pub(in crate::lower) fn coerce_enc(&mut self, x: Expr, sid: ShapeId) -> Expr {
        if x.ty == Ty::Enc(sid) {
            return x;
        }
        if let ExprKind::Fail(m) = &*x.kind {
            return Expr::new(Ty::Enc(sid), ExprKind::Fail(m.clone()));
        }
        if self.is_ref(Ty::Enc(sid)) {
            return self.as_handle(x);
        }
        if self.is_ref(x.ty) {
            return self.handle_into(x, sid);
        }
        if let ExprKind::Const(v) = &*x.kind {
            if let Some(c) = self.const_words(v, sid) {
                return c;
            }
            // A constant outside the shape: converting it fails at run time
            // (e.g. the `<<>>` branch of an IF building a pair).
            if v.normalize().is_ok_and(|n| !self.typing.shape(sid).contains(&n)) {
                return Expr::new(Ty::Enc(sid), ExprKind::Fail("constant outside the layout".into()));
            }
        }
        if let Some(r) = self.recode(&x, sid) {
            return r;
        }
        if let Some(r) = self.set_witness_coerce(&x, sid) {
            return r;
        }
        if let Some(r) = self.bitset_retype(&x, sid) {
            let bound = self.bitset_bound(x.ty);
            return self.card_checked(r, bound);
        }
        if let Some(r) = self.sorted_set_coerce(&x, sid) {
            return r;
        }
        if let Some(r) = self.union_arm_coerce(&x, sid) {
            return r;
        }
        if let Some(r) = self.seq_tuple_coerce(&x, sid) {
            return r;
        }
        if let Some(r) = self.map_coerce(&x, sid) {
            return r;
        }
        if let Some(r) = self.struct_coerce(&x, sid) {
            return r;
        }
        if let Some(r) = self.union_to_union(&x, sid, true) {
            return r;
        }
        if let Some(r) = self.set_recode(&x, sid) {
            return r;
        }
        // No value of the source shape fits the target (a card tuple into a
        // slot the pre-run saw only as model values): a layout miss on every
        // path. `Fail` is TLX_ERR in C, and the interpreter path that reruns
        // the pair records the miss, as for a constant outside the layout.
        if let (Ty::Enc(_), Some(src), Some(dst)) = (x.ty, self.shape_of(x.ty).cloned(), self.shape_of(Ty::Enc(sid)).cloned()) {
            if typed::no_common_value(&src, &dst) {
                let (_, bind) = self.share(x);
                let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("value outside the layout".into()));
                return let_in(bind, fail);
            }
        }
        // Re-encode scalars through their unboxed form.
        let x = match self.shape_of(Ty::Enc(sid)) {
            Some(Shape::Int { .. }) => either(self.as_int(x)),
            Some(Shape::Bool) => either(self.as_bool(x)),
            _ => x,
        };
        Expr::new(Ty::Enc(sid), ExprKind::Convert(x))
    }

    /// `x` (a scalar or union of scalars) re-encoded into shape `sid` by a
    /// static table.
    pub(in crate::lower) fn recode(&self, x: &Expr, sid: ShapeId) -> Option<Expr> {
        let Ty::Enc(from) = x.ty else { return None };
        let t = &self.typing;
        let (src, dst) = (t.shape(from), t.shape(sid));
        if !is_scalarish(dst) || matches!(dst, Shape::Int { .. } | Shape::Bool) && !matches!(src, Shape::Union(_)) {
            return None;
        }
        let (codes, arm_base) = scalar_codes(src)?;
        let n = t.words(sid) as usize;
        let mut table = Vec::with_capacity(codes.len() * n);
        for v in &codes {
            let mut w = vec![0u64; n];
            match tlx_layout::layout::encode(dst, v, &mut w) {
                Ok(()) => table.extend(w),
                Err(_) => {
                    table.push(u64::MAX);
                    table.extend(std::iter::repeat_n(0, n - 1));
                }
            }
        }
        Some(Expr::new(Ty::Enc(sid), ExprKind::Recode { x: x.clone(), arm_base: arm_base.into(), table: table.into(), words: n as u32 }))
    }

    /// A union value narrowed to its arm of shape `sid` (other arms: runtime
    /// error), or an arm value wrapped into the union shape `sid`.
    pub(in crate::lower) fn union_arm_coerce(&mut self, x: &Expr, sid: ShapeId) -> Option<Expr> {
        let Ty::Enc(from) = x.ty else { return None };
        let (src, dst) = (self.shape_of(Ty::Enc(from))?.clone(), self.shape_of(Ty::Enc(sid))?.clone());
        if let Shape::Union(arms) = &src {
            let Some(i) = arms.iter().position(|a| *a == dst) else {
                // The arm of the target's kind, then converted (e.g. a
                // tuple arm into a tuple of narrower integer ranges).
                if matches!(dst, Shape::Union(_)) {
                    return None;
                }
                let arm = arms.iter().find(|a| a.kind_key().is_some() && a.kind_key() == dst.kind_key())?.clone();
                let asid = self.sid(&arm);
                let narrowed = self.union_arm_coerce(x, asid)?;
                let conv = self.coerce_enc(narrowed, sid);
                return (!matches!(&*conv.kind, ExprKind::Convert(_))).then_some(conv);
            };
            let (x, bind) = self.share(x.clone());
            let payload = Expr::new(Ty::Enc(sid), ExprKind::Slice { base: x.clone(), loc: FieldLoc::Words(1) });
            let tag = Expr::new(Ty::Int, ExprKind::Rank(x));
            let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("value of an unexpected kind".into()));
            return Some(let_in(bind, Expr::new(Ty::Enc(sid), ExprKind::If(eq(tag, int_lit(i as i64)), payload, fail))));
        }
        if let Shape::Union(arms) = &dst {
            let Some(i) = arms.iter().position(|a| *a == src) else {
                // A value of the kind of one arm (e.g. a tuple of a narrower
                // shape than the arm of its length): converted into that arm
                // first (a value not fitting it is a runtime layout miss).
                if matches!(src, Shape::Union(_)) {
                    return None;
                }
                let arm = arms.iter().find(|a| a.kind_key().is_some() && a.kind_key() == src.kind_key())?.clone();
                let asid = self.sid(&arm);
                let conv = self.coerce_enc(x.clone(), asid);
                if conv.ty != Ty::Enc(asid) || matches!(&*conv.kind, ExprKind::Convert(_)) {
                    return None;
                }
                return self.union_arm_coerce(&conv, sid);
            };
            let pad = self.words(sid) as usize - 1 - self.words(from) as usize;
            let mut parts = vec![self.raw_word(i as u64), x.clone()];
            parts.extend(self.zero_pad(pad));
            return Some(Expr::new(Ty::Enc(sid), ExprKind::Concat(parts)));
        }
        None
    }

    /// A union value re-encoded into another union shape `sid`: each arm
    /// goes to the target arm of its kind (converted if the arm shapes
    /// differ; a value not fitting it is a runtime layout miss). When
    /// `allow_missing_arms` is true (coercions, never equality), an arm whose
    /// kind cannot fit any arm of `dst` falls through to a runtime layout miss
    /// so partially overlapping unions (e.g. `messages` -> `messages_discard`)
    /// stay native. None if no arm matches or a matching arm cannot convert
    /// natively.
    pub(in crate::lower) fn union_to_union(&mut self, x: &Expr, sid: ShapeId, allow_missing_arms: bool) -> Option<Expr> {
        let (Some(Shape::Union(src)), Some(Shape::Union(dst))) = (self.shape_of(x.ty).cloned(), self.shape_of(Ty::Enc(sid)).cloned())
        else {
            return None;
        };
        if src.len() > 16 {
            return None;
        }
        let mark = self.frame.snapshot();
        let (xs, bind) = self.share(x.clone());
        let tag = self.int_word(xs.clone(), 0, src.len() as i64 - 1);
        let mut out = Expr::new(Ty::Enc(sid), ExprKind::Fail("value of an unexpected kind".into()));
        let mut matched = 0usize;
        for (i, arm) in src.iter().enumerate().rev() {
            let Some(target) = dst.iter().find(|d| d.kind_key() == arm.kind_key()) else {
                if allow_missing_arms && arm_cannot_fit_dst(arm, &dst) {
                    continue;
                }
                self.frame.restore(mark);
                return None;
            };
            let (asid, tsid) = (self.sid(arm), self.sid(target));
            let payload = Expr::new(Ty::Enc(asid), ExprKind::Slice { base: xs.clone(), loc: FieldLoc::Words(1) });
            let conv = self.coerce_enc(payload, tsid);
            if matches!(&*conv.kind, ExprKind::Convert(y) if matches!(y.ty, Ty::Val | Ty::Enc(_))) {
                self.frame.restore(mark);
                return None;
            }
            let Some(wrapped) = self.union_arm_coerce(&conv, sid) else {
                self.frame.restore(mark);
                return None;
            };
            matched += 1;
            out = Expr::new(Ty::Enc(sid), ExprKind::If(eq(tag.clone(), int_lit(i as i64)), wrapped, out));
        }
        if matched == 0 {
            self.frame.restore(mark);
            return None;
        }
        Some(let_in(bind, out))
    }

    /// `x` narrowed to its only union arm satisfying `want` (other arms:
    /// runtime error, as where TLC requires a value of that kind); `x`
    /// itself if it is not a union or no single arm qualifies.
    pub(in crate::lower) fn narrow_union(&mut self, x: Expr, want: impl Fn(&Shape) -> bool) -> Expr {
        let Some(Shape::Union(arms)) = self.shape_of(x.ty).cloned() else { return x };
        let found: Vec<&Shape> = arms.iter().filter(|a| want(a)).collect();
        let [arm] = found[..] else { return x };
        let asid = self.sid(arm);
        let (xs, bind) = self.share(x.clone());
        match self.union_arm_coerce(&xs, asid) {
            Some(n) => let_in(bind, n),
            None => x,
        }
    }

    /// `x` as a set operand: a union narrowed to its set arm.
    pub(in crate::lower) fn set_operand(&mut self, x: Expr) -> Expr {
        self.narrow_union(x, |a| matches!(a, Shape::Set { .. }))
    }

    /// Between a sequence and a fixed-length tuple of the same element
    /// encoding (a sequence of another length is a runtime error).
    fn seq_tuple_coerce(&mut self, x: &Expr, sid: ShapeId) -> Option<Expr> {
        let Ty::Enc(from) = x.ty else { return None };
        let (src, dst) = (self.shape_of(Ty::Enc(from))?.clone(), self.shape_of(Ty::Enc(sid))?.clone());
        match (&src, &dst) {
            (Shape::Seq { elem, max_len }, Shape::Tuple(es)) if es.iter().all(|e| e == &**elem) && es.len() <= *max_len => {
                let n = es.len() as i64;
                let (x, bind) = self.share(x.clone());
                let len = Expr::new(Ty::Int, ExprKind::SeqLen(x.clone()));
                let loc = match SlotLayout::of_fixed(elem, es.len()) {
                    SlotLayout::Bits { top, .. } if top < 64 => FieldLoc::Bits(BitPos::new(1, 64 - top, top)),
                    SlotLayout::Words(_) | SlotLayout::Bits { .. } => FieldLoc::Words(1),
                };
                let payload = Expr::new(Ty::Enc(sid), ExprKind::Slice { base: x, loc });
                let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("sequence of an unexpected length".into()));
                Some(let_in(bind, Expr::new(Ty::Enc(sid), ExprKind::If(eq(len, int_lit(n)), payload, fail))))
            }
            (Shape::Seq { elem: e1, max_len: m1 }, Shape::Seq { elem: e2, max_len: m2 }) if e1 == e2 => {
                if m2 >= m1 {
                    let pad = self.words(sid) as usize - self.words(from) as usize;
                    let mut parts = vec![x.clone()];
                    parts.extend(self.zero_pad(pad));
                    Some(Expr::new(Ty::Enc(sid), ExprKind::Concat(parts)))
                } else {
                    // A shorter capacity: the prefix of the words, if it fits.
                    let (x, bind) = self.share(x.clone());
                    let len = Expr::new(Ty::Int, ExprKind::SeqLen(x.clone()));
                    let fits = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, len, int_lit(*m2 as i64)));
                    let prefix = Expr::new(Ty::Enc(sid), ExprKind::Slice { base: x, loc: FieldLoc::Words(0) });
                    let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("sequence longer than the layout allows".into()));
                    Some(let_in(bind, Expr::new(Ty::Enc(sid), ExprKind::If(fits, prefix, fail))))
                }
            }
            (Shape::Tuple(es), Shape::Seq { elem, max_len }) if es.iter().all(|e| e == &**elem) && es.len() <= *max_len => {
                match SlotLayout::of_fixed(elem, es.len()) {
                    SlotLayout::Bits { top, .. } if top < 64 => Some(Expr::new(
                        Ty::Enc(sid),
                        ExprKind::Pack {
                            locs: vec![FieldLoc::Words(0), FieldLoc::Bits(BitPos::new(1, 64 - top, top))].into(),
                            parts: vec![self.raw_word(es.len() as u64), x.clone()],
                        },
                    )),
                    SlotLayout::Words(_) | SlotLayout::Bits { .. } => {
                        let pad = self.words(sid) as usize - 1 - self.words(from) as usize;
                        let mut parts = vec![self.raw_word(es.len() as u64), x.clone()];
                        parts.extend(self.zero_pad(pad));
                        Some(Expr::new(Ty::Enc(sid), ExprKind::Concat(parts)))
                    }
                }
            }
            // Other element shapes (e.g. a sequence of `0..6` into a tuple
            // of `1..4`): through the tuple of the source's (or
            // into the target's) element shape, component by component.
            (Shape::Seq { elem, max_len }, Shape::Tuple(es)) if es.len() <= *max_len => {
                let msid = self.sid(&Shape::Tuple(vec![(**elem).clone(); es.len()].into()));
                let t = self.seq_tuple_coerce(x, msid)?;
                let c = self.struct_coerce(&t, sid)?;
                Some(c)
            }
            (Shape::Tuple(es), Shape::Seq { elem, max_len }) if es.len() <= *max_len => {
                let msid = self.sid(&Shape::Tuple(vec![(**elem).clone(); es.len()].into()));
                let t = self.struct_coerce(x, msid)?;
                self.seq_tuple_coerce(&t, sid)
            }
            // Other element shapes (e.g. records whose integer fields have
            // other ranges): element by element across the active prefix
            // `min(m1, m2)` (a length beyond `m2` is a runtime layout miss).
            (Shape::Seq { elem: e1, max_len: m1 }, Shape::Seq { elem: e2, max_len: m2 }) if (*m1).min(*m2) <= MAX_SEQ_COERCED => {
                let active = (*m1).min(*m2);
                self.try_speculative(|this| {
                    let (e1sid, e2sid) = (this.sid(e1), this.sid(e2));
                    let s1 = SlotLayout::of(e1);
                    let s2 = SlotLayout::of(e2);
                    let (x, bind) = this.share(x.clone());
                    let (n, bn) = this.share(Expr::new(Ty::Int, ExprKind::SeqLen(x.clone())));
                    let lsid = this.sid(&Shape::Int { lo: 0, hi: active as i64 });
                    let mut locs = Vec::with_capacity(1 + active);
                    let mut parts = Vec::with_capacity(1 + active);
                    locs.push(FieldLoc::Words(0));
                    parts.push(this.coerce_enc(n.clone(), lsid));
                    for i in 1..=active {
                        locs.push(s2.loc(1, i - 1));
                        let slot = Expr::new(Ty::Enc(e1sid), ExprKind::Slice { base: x.clone(), loc: s1.loc(1, i - 1) });
                        let c = this.coerce_enc(slot, e2sid);
                        if matches!(&*c.kind, ExprKind::Convert(y) if matches!(y.ty, Ty::Enc(_) | Ty::Val)) {
                            return None;
                        }
                        let inside = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, int_lit(i as i64), n.clone()));
                        parts.push(Expr::new(Ty::Enc(e2sid), ExprKind::If(inside, c, this.zero_enc(e2sid))));
                    }
                    let mid_sid = if active == *m2 { sid } else { this.sid(&Shape::Seq { elem: e2.clone(), max_len: active }) };
                    let packed = this.pack_locs(mid_sid, locs, parts);
                    let packed = if mid_sid == sid {
                        packed
                    } else {
                        let pad = this.words(sid) as usize - this.words(mid_sid) as usize;
                        let mut cparts = vec![packed];
                        cparts.extend(this.zero_pad(pad));
                        Expr::new(Ty::Enc(sid), ExprKind::Concat(cparts))
                    };
                    let body = if *m1 > *m2 {
                        let fits = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, n, int_lit(*m2 as i64)));
                        let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("sequence longer than the layout allows".into()));
                        Expr::new(Ty::Enc(sid), ExprKind::If(fits, packed, fail))
                    } else {
                        packed
                    };
                    Some(let_in(bn.into_iter().chain(bind), body))
                })
            }
            _ => None,
        }
    }

    /// A record / tuple / function re-encoded component by component into
    /// a shape of the same structure (same field names, length or domain),
    /// if every component can be converted natively.
    fn struct_coerce(&mut self, x: &Expr, sid: ShapeId) -> Option<Expr> {
        use tlx_layout::FcnWitness as W;
        let Ty::Enc(from) = x.ty else { return None };
        let (src, dst) = (self.shape_of(Ty::Enc(from))?.clone(), self.shape_of(Ty::Enc(sid))?.clone());
        let src_fl = FieldLayout::of_shape(&src)?;
        #[derive(Clone, Copy)]
        enum TrailWord {
            Const(u64),
            Copy(usize),
        }
        let (pairs, trailing): (Vec<(Shape, Shape)>, Vec<TrailWord>) = match (&src, &dst) {
            (Shape::Record(a), Shape::Record(b)) if a.len() == b.len() && a.iter().zip(b.iter()).all(|(p, q)| p.0 == q.0) => {
                (a.iter().zip(b.iter()).map(|(p, q)| (p.1.clone(), q.1.clone())).collect(), Vec::new())
            }
            (Shape::Tuple(a), Shape::Tuple(b)) if a.len() == b.len() => (a.iter().cloned().zip(b.iter().cloned()).collect(), Vec::new()),
            (
                Shape::Fcn { dom: d1, range: r1, witness: w1, key_variants: kv1 },
                Shape::Fcn { dom: d2, range: r2, witness: w2, key_variants: kv2 },
            ) if d1 == d2 && (w1 == w2 || *w2 == W::Dynamic) => {
                let src_base = src_fl.words;
                let mut trail = Vec::new();
                if *w2 == W::Dynamic {
                    trail.push(match w1 {
                        W::Dynamic => TrailWord::Copy(src_base),
                        W::Enumerated => TrailWord::Const(1),
                        W::Interval => TrailWord::Const(0),
                    });
                }
                if kv1.is_empty() {
                    let kv_start = trail.len();
                    trail.resize(kv_start + kv2.len(), TrailWord::Const(0));
                    if !tlx_layout::shape::match_fcn_keys_exact(d1.iter(), d2, kv2, |slot, idx| {
                        trail[kv_start + slot] = TrailWord::Const(idx as u64);
                    }) {
                        return None;
                    }
                } else if tlx_layout::shape::fcn_dom_exact_eq(d1, kv1, d2, kv2) {
                    let kv_base = src_base + w1.extra_words();
                    for i in 0..kv1.len() {
                        trail.push(TrailWord::Copy(kv_base + i));
                    }
                } else {
                    return None;
                }
                (vec![((**r1).clone(), (**r2).clone()); d1.len()], trail)
            }
            (Shape::Tuple(a), Shape::Fcn { dom: d2, range: r2, witness: W::Dynamic, key_variants: kv2 })
                if kv2.is_empty() && tlx_layout::shape::fcn_dom_matches_tuple(d2, a.len()) =>
            {
                (a.iter().cloned().map(|s| (s, (**r2).clone())).collect(), vec![TrailWord::Const(0)])
            }
            (Shape::Record(a), Shape::Fcn { dom: d2, range: r2, witness: W::Dynamic, key_variants: kv2 })
                if kv2.is_empty() && tlx_layout::shape::fcn_dom_matches_record(d2, a) =>
            {
                (a.iter().map(|(_, s)| (s.clone(), (**r2).clone())).collect(), vec![TrailWord::Const(0)])
            }
            _ => return None,
        };
        let (xs, bind) = self.share(x.clone());
        let mut parts = Vec::with_capacity(pairs.len() + trailing.len());
        for (&loc, (a, b)) in src_fl.locs.iter().zip(pairs) {
            let asid = self.sid(&a);
            let bsid = self.sid(&b);
            let slot = Expr::new(Ty::Enc(asid), ExprKind::Slice { base: xs.clone(), loc });
            let c = self.coerce_enc(slot, bsid);
            if matches!(&*c.kind, ExprKind::Convert(y) if matches!(y.ty, Ty::Enc(_) | Ty::Val)) {
                return None;
            }
            parts.push(c);
        }
        for t in trailing {
            match t {
                TrailWord::Const(w) => parts.push(self.raw_word(w)),
                TrailWord::Copy(src_off) => {
                    let wsid = self.sid(&Shape::Int { lo: 0, hi: 0 });
                    parts.push(Expr::new(Ty::Enc(wsid), ExprKind::Slice { base: xs.clone(), loc: FieldLoc::Words(src_off) }));
                }
            }
        }
        Some(let_in(bind, self.pack_shape(sid, parts)))
    }

    /// A set of scalars re-encoded element by element into a bitset of
    /// other scalars (e.g. atoms of another universe, integers of a larger
    /// range), or of elements convertible to rankable products / unions
    /// (e.g. sequences into tuples) into a bitset of those; an
    /// element outside the target universe is a runtime layout miss.
    fn set_recode(&mut self, x: &Expr, sid: ShapeId) -> Option<Expr> {
        let Ty::Enc(from) = x.ty else { return None };
        let (Some(Shape::Set { elem: e1, witness: w1, .. }), Some(Shape::Set { elem: e2, witness: w2, .. })) =
            (self.shape_of(Ty::Enc(from)).cloned(), self.shape_of(Ty::Enc(sid)).cloned())
        else {
            return None;
        };
        if w1 != w2 || w2 == tlx_layout::SetWitness::Dynamic {
            return None;
        }
        if e1.cardinality() == Some(0) {
            return Some(self.after_eval(x.clone(), self.zero_enc(sid)));
        }
        let scalarish = is_scalarish(&e1) && is_scalarish(&e2);
        if !(scalarish || rankable(&e2)) || !self.is_bitset(Ty::Enc(sid)) {
            return None;
        }
        let (src, ety) = self.typed_iter_in(x.clone(), true);
        if !src.is_typed_source() {
            return None;
        }
        let t = self.temp(ety);
        let probe = self.zero_enc(sid);
        let rank = match (&*e1, &*e2) {
            // Integers into a range that contains all of them: their rank
            // there (e.g. integers with an exact range into one with headroom).
            (Shape::Int { lo: l1, hi: h1 }, Shape::Int { lo: l2, hi: h2 }) => {
                if l1 < l2 || h1 > h2 {
                    return None;
                }
                self.bit_rank(&probe, &temp_ref(ety, t), false)?
            }
            _ if scalarish => {
                let e2sid = self.sid(&e2);
                let y = self.recode_to(temp_ref(ety, t), e2sid)?;
                self.bit_rank(&probe, &y, false)?
            }
            // Products and unions: each element converted.
            _ => {
                let e2sid = self.sid(&e2);
                let y = self.coerce_enc(temp_ref(ety, t), e2sid);
                if matches!(&*y.kind, ExprKind::Convert(_)) {
                    return None;
                }
                self.bit_rank(&probe, &y, false)?
            }
        };
        let bound = self.iter_bound(&src).map(|n| n as u64);
        Some(self.card_checked(Expr::new(Ty::Enc(sid), ExprKind::MapSet { bind: t, set: src, elem: rank, cond: None }), bound))
    }
}

/// Conservative check that no value of `arm` can fit any arm in `dst`
/// (used when `dst` has no arm with `arm.kind_key()`).
fn arm_cannot_fit_dst(arm: &Shape, dst: &[Shape]) -> bool {
    match arm {
        Shape::Bool | Shape::Int { .. } | Shape::Atom(_) | Shape::Set { .. } => dst.iter().all(|d| d.kind_key() != arm.kind_key()),
        Shape::Record(fs) if !fs.is_empty() => {
            dst.iter().all(|d| !matches!(d, Shape::Fcn { .. } | Shape::Map { .. }) && d.kind_key() != arm.kind_key())
        }
        _ => false,
    }
}

/// A scalar, or a union whose arms are all scalars.
pub(in crate::lower) fn is_scalarish(s: &Shape) -> bool {
    match s {
        _ if s.is_scalar() => true,
        Shape::Union(arms) => arms.iter().all(Shape::is_scalar),
        _ => false,
    }
}

/// All values of a scalar(-ish) shape in code order (see `ExprKind::Recode`)
/// and, for a union, the first code of each arm.
fn scalar_codes(s: &Shape) -> Option<(Vec<Value>, Vec<u64>)> {
    fn arm(s: &Shape) -> Option<Vec<Value>> {
        match s {
            Shape::Int { lo, hi } if hi - lo < 1 << 16 => Some((*lo..=*hi).map(Value::Int).collect()),
            Shape::Atom(u) => Some(u.to_vec()),
            Shape::Bool => Some(vec![Value::FALSE, Value::TRUE]),
            _ => None,
        }
    }
    match s {
        Shape::Union(arms) => {
            let mut codes = Vec::new();
            let mut base = Vec::new();
            for a in arms.iter() {
                base.push(codes.len() as u64);
                codes.extend(arm(a)?);
            }
            Some((codes, base))
        }
        _ => Some((arm(s)?, Vec::new())),
    }
}
