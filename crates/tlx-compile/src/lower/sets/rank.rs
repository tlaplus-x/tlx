//! Bitset element ranking and rankability predicates.

use tlx_layout::layout::bitset_universe;

use super::super::*;

impl Lowerer<'_> {
    /// Rank of element `x` in bitset `set` (scalar, flat product, union, or
    /// compatible narrower/wider rankable composite).
    /// When `semantic` is true (lookups / membership), constant elements rank
    /// semantically ignoring construction witnesses; when false (constructing a
    /// set element or map key), exact witnesses are required so a mismatch
    /// ranks as `-1` and triggers a runtime layout miss.
    pub(in crate::lower) fn bit_rank(&mut self, set: &Expr, x: &Expr, semantic: bool) -> Option<Expr> {
        let Some(Shape::Set { elem, .. }) = self.shape_of(set.ty).cloned() else { return None };
        bitset_universe(&elem)?;
        if elem.cardinality() == Some(0) {
            // A set over an empty element universe is always the empty set
            // (its encoding has no bits): nothing is a member. The element is
            // still evaluated, as TLC evaluates it before the set, and the
            // constant negative rank never reads a bit.
            let (xs, bind) = self.share(x.clone());
            let _ = xs;
            return Some(let_in(bind, int_lit(-1)));
        }
        if let Shape::Int { lo, .. } = *elem {
            let xi = self.as_int(x.clone()).ok()?;
            return Some(Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, xi, int_lit(lo))));
        }
        if let ExprKind::Const(v) = &*x.kind {
            // Constant element: rank at compile time (absent => -1).
            let res = if semantic { tlx_layout::layout::rank_semantic(&elem, v) } else { tlx_layout::layout::rank(&elem, v) };
            return Some(int_lit(res.map_or(-1, |r| r as i64)));
        }
        if semantic {
            if let ExprKind::Convert(c) = &*x.kind {
                // A constant outside the element shape (converted at run time,
                // which fails): never a member, if comparable with all the
                // elements without a TLC error.
                if let ExprKind::Const(v) = &*c.kind {
                    if tlx_layout::layout::rank_semantic(&elem, v).is_err() && v.normalize().is_ok_and(|v| typed::comparable(&elem, &v)) {
                        return Some(int_lit(-1));
                    }
                }
            }
        }
        let esid = self.sid(&elem);
        if x.ty == Ty::Enc(esid) {
            return self.rank_exact(x.clone(), &elem);
        }
        if let Shape::Set { .. } = &*elem {
            if word_ranked_set(&elem) {
                let x = if semantic { self.strip_set_witness(x.clone()) } else { x.clone() };
                if matches!(self.shape_of(x.ty), Some(Shape::Set { witness: tlx_layout::SetWitness::Enumerated, .. })) {
                    let x = self.bitset_retype(&x, esid)?;
                    return Some(Expr::new(Ty::Int, ExprKind::Rank(x)));
                }
                return None;
            }
            if interval_ranked_set(&elem) {
                if matches!(self.shape_of(x.ty), Some(Shape::Set { witness: tlx_layout::SetWitness::Interval, .. })) {
                    let x = self.bitset_retype(x, esid)?;
                    return Some(Expr::new(Ty::Int, ExprKind::Lookup { x, table: interval_rank_table(&elem)? }));
                }
                return None;
            }
            return None;
        }
        if !rankable(&elem) {
            return None;
        }
        self.rank_compatible_into(x.clone(), &elem, semantic)
    }

    /// Rank of `x` whose type is already `Ty::Enc(self.sid(elem))`.
    fn rank_exact(&mut self, x: Expr, elem: &Shape) -> Option<Expr> {
        if let Shape::Set { elem: inner, witness, .. } = elem {
            if word_ranked_set(elem) {
                return Some(Expr::new(Ty::Int, ExprKind::Rank(x)));
            }
            if *witness == tlx_layout::SetWitness::Interval {
                if **inner == Shape::Never {
                    return Some(self.after_eval(x, int_lit(0)));
                }
                if interval_ranked_set(elem) {
                    return Some(Expr::new(Ty::Int, ExprKind::Lookup { x, table: interval_rank_table(elem)? }));
                }
            }
            return None;
        }
        if let Some(arms) = union_radices(elem) {
            let arms: Vec<Arc<[u64]>> = arms.into_iter().map(Arc::from).collect();
            return Some(Expr::new(Ty::Int, ExprKind::RankUnion { x, arms: arms.into() }));
        }
        if !elem.is_scalar() && flat_radices(elem).is_none() && rankable(elem) {
            let (xs, bind) = self.share(x);
            let r = self.nested_rank(xs, elem)?;
            return Some(let_in(bind, r));
        }
        if elem.is_scalar() {
            return Some(Expr::new(Ty::Int, ExprKind::Rank(x)));
        }
        let radices = flat_radices(elem)?;
        Some(Expr::new(Ty::Int, ExprKind::RankFlat { x, radices: radices.into() }))
    }

    /// Rank (as `layout::rank`) of `x`, an encoded value of the rankable
    /// shape `s` (see `rankable`): mixed radix over the parts of products,
    /// the cardinalities of the earlier arms plus the payload's rank for
    /// unions.
    fn nested_rank(&mut self, x: Expr, s: &Shape) -> Option<Expr> {
        let sid = self.sid(s);
        debug_assert_eq!(x.ty, Ty::Enc(sid));
        if s.is_scalar() || word_ranked_set(s) {
            return Some(Expr::new(Ty::Int, ExprKind::Rank(x)));
        }
        if let Shape::Set { elem: inner, witness: tlx_layout::SetWitness::Interval, .. } = s {
            if **inner == Shape::Never {
                return Some(self.after_eval(x, int_lit(0)));
            }
            if interval_ranked_set(s) {
                return Some(Expr::new(Ty::Int, ExprKind::Lookup { x, table: interval_rank_table(s)? }));
            }
        }
        if let Some(radices) = flat_radices(s) {
            return Some(Expr::new(Ty::Int, ExprKind::RankFlat { x, radices: radices.into() }));
        }
        if let Some(arms) = union_radices(s) {
            let arms: Vec<Arc<[u64]>> = arms.into_iter().map(Arc::from).collect();
            return Some(Expr::new(Ty::Int, ExprKind::RankUnion { x, arms: arms.into() }));
        }
        match s {
            Shape::Tuple(_) | Shape::Record(_) => {
                let fl = FieldLayout::of_shape(s)?;
                let parts: Vec<Shape> = match s {
                    Shape::Tuple(es) => es.to_vec(),
                    Shape::Record(fs) => fs.iter().map(|(_, f)| f.clone()).collect(),
                    _ => unreachable!(),
                };
                let mut acc: Option<Expr> = None;
                for (p, &loc) in parts.iter().zip(fl.locs.iter()) {
                    let psid = self.sid(p);
                    let slot = Expr::new(Ty::Enc(psid), ExprKind::Slice { base: x.clone(), loc });
                    let r = self.nested_rank(slot, p)?;
                    let c = p.cardinality()? as i64;
                    acc = Some(match acc {
                        None => r,
                        Some(a) => Expr::new(
                            Ty::Int,
                            ExprKind::IntBin(IntOp::Add, Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Mul, a, int_lit(c))), r),
                        ),
                    });
                }
                Some(acc.unwrap_or_else(|| int_lit(0)))
            }
            Shape::Union(arms) => {
                let tag = self.int_word(x.clone(), 0, arms.len() as i64 - 1);
                let mut out = Expr::new(Ty::Int, ExprKind::Fail("union arm out of range".into()));
                let mut base: i64 = arms.iter().map(|a| a.cardinality().map(|c| c as i64)).sum::<Option<i64>>()?;
                for (i, a) in arms.iter().enumerate().rev() {
                    base -= a.cardinality()? as i64;
                    let asid = self.sid(a);
                    let payload = Expr::new(Ty::Enc(asid), ExprKind::Slice { base: x.clone(), loc: FieldLoc::Words(1) });
                    let r = self.nested_rank(payload, a)?;
                    let r = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, int_lit(base), r));
                    out = Expr::new(Ty::Int, ExprKind::If(eq(tag.clone(), int_lit(i as i64)), r, out));
                }
                Some(out)
            }
            _ => None,
        }
    }

    /// Rank of `x` (whose shape differs from `target`) in `target`'s bitset
    /// universe: returns `0..|target|` when representable and `-1` when
    /// TLC-comparable with `target` but outside `target`'s range or arms,
    /// without failing or triggering a layout miss.
    fn rank_compatible_into(&mut self, x: Expr, target: &Shape, semantic: bool) -> Option<Expr> {
        let xs = match x.ty {
            Ty::Enc(_) => self.shape_of(x.ty)?.clone(),
            Ty::Int => match self.int_range(&x) {
                Some((lo, hi)) => Shape::Int { lo, hi },
                None => Shape::Int { lo: i64::MIN, hi: i64::MAX },
            },
            Ty::Bool => Shape::Bool,
            Ty::Val => return None,
        };
        if xs.has_dynamic_witness() || tlx_layout::layout::has_ref(&xs) || !typed::shapes_comparable(&xs, target) {
            return None;
        }
        let mark = self.frame.snapshot();
        match self.rank_into_shape(x, &xs, target, semantic) {
            Some((rank, _may_miss)) => Some(rank),
            None => {
                self.frame.restore(mark);
                None
            }
        }
    }

    /// Recursive rank of `x` (of shape `xs`) into rankable shape `target`.
    /// Returns `(rank_expr, may_be_neg)` where `rank_expr : Ty::Int` is in
    /// `0..|target|` or `-1` (only when `may_be_neg` is true).
    fn rank_into_shape(&mut self, x: Expr, xs: &Shape, target: &Shape, semantic: bool) -> Option<(Expr, bool)> {
        if target.cardinality() == Some(0) {
            return Some((self.after_eval(x, int_lit(-1)), true));
        }
        let tsid = self.sid(target);
        if x.ty == Ty::Enc(tsid) {
            return Some((self.rank_exact(x, target)?, false));
        }
        // Infallible widening: every value of `xs` fits `target` (including
        // witness compatibility), so coerce natively into `target` and rank.
        if target.accepts_shape(xs) && !matches!(xs, Shape::Dyn | Shape::Ref(_)) {
            let mark = self.frame.snapshot();
            let coerced = self.coerce_enc(x.clone(), tsid);
            if coerced.ty == Ty::Enc(tsid) && super::is_native_coercion(&coerced) {
                if let Some(r) = self.rank_exact(coerced, target) {
                    return Some((r, false));
                }
            }
            self.frame.restore(mark);
        }
        // Source is a union: dispatch on its arm tag, ranking each arm into
        // `target` (arms absent from `target` evaluate to `-1`).
        if let Shape::Union(src_arms) = xs {
            if src_arms.is_empty() {
                return None;
            }
            let (xs_ref, bind) = self.share(x);
            let tag = self.int_word(xs_ref.clone(), 0, src_arms.len() as i64 - 1);
            let mut out = int_lit(-1);
            let mut may_miss = false;
            for (i, arm) in src_arms.iter().enumerate().rev() {
                let asid = self.sid(arm);
                let payload = Expr::new(Ty::Enc(asid), ExprKind::Slice { base: xs_ref.clone(), loc: FieldLoc::Words(1) });
                let (r, miss) = self.rank_into_shape(payload, arm, target, semantic)?;
                may_miss |= miss;
                out = Expr::new(Ty::Int, ExprKind::If(eq(tag.clone(), int_lit(i as i64)), r, out));
            }
            return Some((let_in(bind, out), may_miss));
        }
        // Target is a union (and source is not): find the unique arm matching
        // `xs`'s kind, offset by earlier arms' cardinalities.
        if let Shape::Union(dst_arms) = target {
            return self.rank_into_union(x, xs, dst_arms, semantic);
        }
        match (xs, target) {
            (Shape::Bool, Shape::Bool) => {
                let b = self.as_bool(x).ok()?;
                let r = Expr::new(Ty::Int, ExprKind::If(b, int_lit(1), int_lit(0)));
                Some((r, false))
            }
            (Shape::Int { lo: l1, hi: h1 }, Shape::Int { lo: l2, hi: h2 }) => {
                if h1 < l2 || l1 > h2 {
                    return Some((self.after_eval(x, int_lit(-1)), true));
                }
                let xi = self.as_int(x).ok()?;
                if l1 >= l2 && h1 <= h2 {
                    let r = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, xi, int_lit(*l2)));
                    return Some((r, false));
                }
                let (xi, bind) = self.share(xi);
                let in_range = and(vec![
                    Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, xi.clone(), int_lit(*l2))),
                    Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, xi.clone(), int_lit(*h2))),
                ]);
                let shifted = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, xi, int_lit(*l2)));
                let r = Expr::new(Ty::Int, ExprKind::If(in_range, shifted, int_lit(-1)));
                Some((let_in(bind, r), true))
            }
            (Shape::Atom(u1), Shape::Atom(_)) => {
                let table: Vec<i32> = u1
                    .iter()
                    .map(|a| {
                        let res = if semantic { tlx_layout::layout::rank_semantic(target, a) } else { tlx_layout::layout::rank(target, a) };
                        res.map_or(-1, |r| r as i32)
                    })
                    .collect();
                if table.iter().all(|&r| r < 0) {
                    return Some((self.after_eval(x, int_lit(-1)), true));
                }
                let may_miss = table.contains(&-1);
                Some((Expr::new(Ty::Int, ExprKind::Lookup { x, table: table.into() }), may_miss))
            }
            (Shape::Record(f1), Shape::Record(f2)) => {
                if f1.len() != f2.len() || f1.iter().zip(f2.iter()).any(|(a, b)| a.0 != b.0) {
                    return Some((self.after_eval(x, int_lit(-1)), true));
                }
                let s1: Vec<Shape> = f1.iter().map(|(_, s)| s.clone()).collect();
                let s2: Vec<Shape> = f2.iter().map(|(_, s)| s.clone()).collect();
                self.rank_product_into(x, xs, &s1, &s2, semantic)
            }
            (Shape::Tuple(e1), Shape::Tuple(e2)) => {
                if e1.len() != e2.len() {
                    return Some((self.after_eval(x, int_lit(-1)), true));
                }
                self.rank_product_into(x, xs, e1, e2, semantic)
            }
            (Shape::Set { elem: e1, witness: w1, .. }, Shape::Set { elem: e2, .. })
                if word_ranked_set(target) && e1 == e2 && (semantic || *w1 == tlx_layout::SetWitness::Enumerated) =>
            {
                let x = if semantic { self.strip_set_witness(x) } else { x };
                let retyped = self.bitset_retype(&x, tsid)?;
                Some((Expr::new(Ty::Int, ExprKind::Rank(retyped)), false))
            }
            (Shape::Set { elem: e1, witness: w1, .. }, Shape::Set { elem: e2, .. })
                if interval_ranked_set(target) && e1 == e2 && *w1 == tlx_layout::SetWitness::Interval =>
            {
                let table = interval_rank_table(target)?;
                let may_miss = table.contains(&-1);
                let retyped = self.bitset_retype(&x, tsid)?;
                Some((Expr::new(Ty::Int, ExprKind::Lookup { x: retyped, table }), may_miss))
            }
            // Untyped model values are TLC-comparable with every non-atom kind
            // and never equal to any value of a different kind.
            (Shape::Atom(u), _) if u.iter().all(|v| matches!(v, Value::ModelValue(m) if m.model_value_type().is_none())) => {
                Some((self.after_eval(x, int_lit(-1)), true))
            }
            (_, Shape::Atom(u)) if u.iter().all(|v| matches!(v, Value::ModelValue(m) if m.model_value_type().is_none())) => {
                Some((self.after_eval(x, int_lit(-1)), true))
            }
            _ => None,
        }
    }

    /// Rank non-union `x` (shape `xs`) into a union target's arms.
    fn rank_into_union(&mut self, x: Expr, xs: &Shape, dst_arms: &[Shape], semantic: bool) -> Option<(Expr, bool)> {
        // Only match when a single arm can hold values of `xs` (e.g. `Seq`
        // could match multiple `Tuple` arms of different lengths, and empty
        // `Record([])` equals empty `Tuple([])` despite distinct `KindKey`s).
        if matches!(xs, Shape::Seq { .. } | Shape::Fcn { .. } | Shape::Map { .. } | Shape::Dyn | Shape::Ref(_))
            || matches!(xs, Shape::Record(fs) if fs.is_empty())
            || matches!(xs, Shape::Tuple(es) if es.is_empty())
        {
            return None;
        }
        let key = xs.kind_key()?;
        let mut base: i64 = 0;
        let mut found: Option<(i64, &Shape)> = None;
        for arm in dst_arms {
            if arm.kind_key() == Some(key.clone()) {
                if found.is_some() {
                    return None;
                }
                found = Some((base, arm));
            }
            base = base.checked_add(i64::try_from(arm.cardinality()?).ok()?)?;
        }
        let Some((arm_base, arm)) = found else {
            return Some((self.after_eval(x, int_lit(-1)), true));
        };
        let (r, may_miss) = self.rank_into_shape(x, xs, arm, semantic)?;
        if arm_base == 0 {
            return Some((r, may_miss));
        }
        if !may_miss {
            return Some((Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, int_lit(arm_base), r)), false));
        }
        let (r, bind) = self.share(r);
        let ok = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, r.clone(), int_lit(0)));
        let shifted = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, int_lit(arm_base), r));
        Some((let_in(bind, Expr::new(Ty::Int, ExprKind::If(ok, shifted, int_lit(-1)))), true))
    }

    /// Componentwise mixed-radix rank of product `x` (shape `xs`, component
    /// shapes `src_parts`) into a matching product with component shapes
    /// `dst_parts`, returning `-1` if any component falls outside its target.
    fn rank_product_into(&mut self, x: Expr, xs: &Shape, src_parts: &[Shape], dst_parts: &[Shape], semantic: bool) -> Option<(Expr, bool)> {
        if src_parts.is_empty() {
            return Some((self.after_eval(x, int_lit(0)), false));
        }
        let fl = FieldLayout::of_shape(xs)?;
        let (xs_ref, bind_x) = self.share(x);
        let mut binds: Vec<(Temp, Expr)> = Vec::new();
        let mut checks: Vec<Expr> = Vec::new();
        let mut ranks: Vec<(Expr, i64)> = Vec::with_capacity(src_parts.len());
        let mut any_miss = false;
        for ((sp, dp), &loc) in src_parts.iter().zip(dst_parts.iter()).zip(fl.locs.iter()) {
            let spsid = self.sid(sp);
            let slot = Expr::new(Ty::Enc(spsid), ExprKind::Slice { base: xs_ref.clone(), loc });
            let (r, miss) = self.rank_into_shape(slot, sp, dp, semantic)?;
            let c = i64::try_from(dp.cardinality()?).ok()?;
            if miss {
                any_miss = true;
                let (tr, br) = self.share(r);
                binds.extend(br);
                checks.push(Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, tr.clone(), int_lit(0))));
                ranks.push((tr, c));
            } else {
                ranks.push((r, c));
            }
        }
        let mut acc: Option<Expr> = None;
        for (r, c) in ranks {
            acc = Some(match acc {
                None => r,
                Some(a) => {
                    Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Mul, a, int_lit(c))), r))
                }
            });
        }
        let combined = acc.unwrap_or_else(|| int_lit(0));
        let body = if any_miss { Expr::new(Ty::Int, ExprKind::If(and(checks), combined, int_lit(-1))) } else { combined };
        binds.reverse();
        let out = let_in(binds.into_iter().chain(bind_x), body);
        Some((out, any_miss))
    }
}

/// Composite elements of a bitset-encoded set.
/// Bitset elements whose rank cannot be computed / inverted in compiled code
/// (neither scalars, flat products nor unions of those).
pub(in crate::lower) fn is_composite_bitset_elem(elem: &Shape) -> bool {
    bitset_universe(elem).is_some() && !rankable(elem)
}

/// Shapes whose rank compiled code computes and inverts: scalars, and
/// tuples, records and unions of rankable shapes.
pub(crate) fn rankable(s: &Shape) -> bool {
    match s {
        _ if s.is_scalar() || word_ranked_set(s) || interval_ranked_set(s) => true,
        Shape::Set { elem, witness: tlx_layout::SetWitness::Interval, .. } if **elem == Shape::Never => true,
        Shape::Tuple(es) | Shape::Union(es) => es.iter().all(rankable),
        Shape::Record(fs) => fs.iter().all(|(_, f)| rankable(f)),
        _ => false,
    }
}

/// Whether `s` is an enumerated set shape whose values are any subset of a
/// universe of at most 62 elements: its layout rank is its (one-word) bitset.
pub(crate) fn word_ranked_set(s: &Shape) -> bool {
    let Shape::Set { elem, max_card, witness } = s else { return false };
    *witness == tlx_layout::SetWitness::Enumerated
        && elem.cardinality().is_some_and(|n| n <= 62 && *max_card as u64 >= n)
        && bitset_universe(elem).is_some()
}

/// Whether `s` is a 1-word interval-witness integer set shape small enough
/// (`1 <= n <= 12`, so `2^n <= 4096`) to rank/unrank via a compact lookup table.
pub(crate) fn interval_ranked_set(s: &Shape) -> bool {
    let Shape::Set { elem, witness, .. } = s else { return false };
    if *witness != tlx_layout::SetWitness::Interval {
        return false;
    }
    match &**elem {
        Shape::Int { lo, hi } => {
            let n = hi.abs_diff(*lo).saturating_add(1);
            (1..=12).contains(&n) && s.cardinality().is_some()
        }
        _ => false,
    }
}

/// Dense `[0 .. 1 << n]` bitmask -> interval rank (`-1` for non-contiguous
/// or over-cardinality masks) for an `interval_ranked_set` shape `s`.
pub(crate) fn interval_rank_table(s: &Shape) -> Option<Arc<[i32]>> {
    if !interval_ranked_set(s) {
        return None;
    }
    let Shape::Set { elem, .. } = s else { return None };
    let n = elem.cardinality()? as u32;
    let card = s.cardinality()?;
    let node = tlx_layout::LayoutNode::new(s);
    let mut tbl = vec![-1i32; 1usize << n];
    let mut buf = [0u64; 1];
    for r in 0..card {
        let v = node.unrank(r);
        node.encode(&v, &mut buf).expect("unranked interval encodes");
        tbl[buf[0] as usize] = r as i32;
    }
    Some(tbl.into())
}

/// Dense `[0 .. card]` interval rank -> 1-word bitmask for an
/// `interval_ranked_set` shape `s`.
pub(crate) fn interval_unrank_table(s: &Shape) -> Option<Vec<u64>> {
    if !interval_ranked_set(s) {
        return None;
    }
    let card = s.cardinality()?;
    let node = tlx_layout::LayoutNode::new(s);
    let mut tbl = Vec::with_capacity(card as usize);
    let mut buf = [0u64; 1];
    for r in 0..card {
        let v = node.unrank(r);
        node.encode(&v, &mut buf).expect("unranked interval encodes");
        tbl.push(buf[0]);
    }
    Some(tbl)
}

/// Radices of each arm of a union whose arms are scalars (one radix) or
/// flat products (see `flat_radices`).
pub(crate) fn union_radices(s: &Shape) -> Option<Vec<Vec<u64>>> {
    let Shape::Union(arms) = s else { return None };
    arms.iter()
        .map(|a| match a {
            _ if a.is_scalar() => a.cardinality().map(|c| vec![c]),
            _ => flat_radices(a),
        })
        .collect()
}

pub(crate) fn flat_radices(s: &Shape) -> Option<Vec<u64>> {
    let parts: Vec<&Shape> = match s {
        Shape::Tuple(ps) => ps.iter().collect(),
        Shape::Record(fs) => fs.iter().map(|(_, f)| f).collect(),
        _ => return None,
    };
    parts.into_iter().map(|p| if p.is_scalar() { p.cardinality() } else { None }).collect()
}
