//! Conservative IR totality analysis for materializing lazy filters
//! (`SUBSET`, non-reducible constant sets such as `A \X B`, and lazy domains).
//!
//! A lazy set filter in TLC (`SetPredValue`) defers evaluating its predicate
//! until an element is queried or enumerated. Materializing it eagerly into an
//! encoded `Shape::Set` is only sound when every element of the domain is
//! guaranteed to evaluate the predicate purely and without runtime errors
//! (including division by zero, out-of-domain indexing, integer overflow, or
//! witness-less `CHOOSE`).

use tlx_layout::layout::bitset_universe;

use super::*;

/// Context carried across [`Lowerer::total_filter_predicate_in`].
#[derive(Default)]
struct TotalCtx {
    nonempty: Vec<Temp>,
    seen_funcs: Vec<u32>,
    /// Tight integer bounds known for `Temp(t)` (`loc == None`) or
    /// `Slice { base: Temp(t), loc }` (`loc == Some(l)`), derived from
    /// `ConstElems` domains, bounded set iterations, and `Let`/`Call` bindings.
    int_bounds: Vec<(Temp, Option<FieldLoc>, (i64, i64))>,
    /// Tight integer element bounds known for encoded bitset temps (`MapSet`
    /// over `ConstElems` or `Filter` over another bounded set).
    set_elem_bounds: Vec<(Temp, (i64, i64))>,
    in_callee: bool,
}

impl Lowerer<'_> {
    /// Whether `e` belongs to a conservative pure, total IR fragment guaranteed
    /// not to raise a runtime error on any element of the domain.
    pub(super) fn total_filter_predicate(&mut self, e: &Expr) -> bool {
        let mut ctx = TotalCtx::default();
        self.total_filter_predicate_in(e, &mut ctx)
    }

    /// Check totality of the filter condition of `mapped` (`ExprKind::MapSet`),
    /// seeding exact integer bounds from its `ConstElems` domain.
    pub(super) fn total_map_set_cond(&mut self, mapped: &Expr) -> bool {
        let ExprKind::MapSet { bind, set, cond: Some(cond), .. } = &*mapped.kind else { return false };
        let mut ctx = TotalCtx::default();
        self.push_iter_bounds(*bind, set, &mut ctx);
        self.total_filter_predicate_in(cond, &mut ctx)
    }

    fn total_filter_predicate_in(&mut self, e: &Expr, ctx: &mut TotalCtx) -> bool {
        match &*e.kind {
            ExprKind::Const(_) | ExprKind::ConstWords(_) | ExprKind::Temp(_) | ExprKind::Var(_) | ExprKind::NextVar(_) => true,
            ExprKind::Slice { base, .. }
            | ExprKind::BitCard(base)
            | ExprKind::Not(base)
            | ExprKind::Rank(base)
            | ExprKind::RankFlat { x: base, .. }
            | ExprKind::RankUnion { x: base, .. }
            | ExprKind::SeqLen(base) => self.total_filter_predicate_in(base, ctx),
            ExprKind::Concat(xs) | ExprKind::Pack { parts: xs, .. } | ExprKind::And(xs) | ExprKind::Or(xs) => {
                xs.iter().all(|x| self.total_filter_predicate_in(x, ctx))
            }
            ExprKind::BitMember { set, rank } => self.total_filter_predicate_in(set, ctx) && self.total_filter_predicate_in(rank, ctx),
            ExprKind::BitSetOp(_, a, b) | ExprKind::IntCmp(_, a, b) => {
                self.total_filter_predicate_in(a, ctx) && self.total_filter_predicate_in(b, ctx)
            }
            ExprKind::SortedMember { set, elem, .. } => {
                self.total_filter_predicate_in(set, ctx) && self.total_filter_predicate_in(elem, ctx)
            }
            ExprKind::SortedMapMember { base, key } => {
                self.total_filter_predicate_in(base, ctx) && self.total_filter_predicate_in(key, ctx)
            }
            ExprKind::BitSet(ranks) => {
                let Some(Shape::Set { elem, .. }) = self.shape_of(e.ty).cloned() else { return false };
                let Some(u) = bitset_universe(&elem) else { return false };
                ranks.iter().all(|r| self.total_filter_predicate_in(r, ctx) && self.rank_within_universe(r, u, ctx))
            }
            ExprKind::Convert(x) => {
                let safe = matches!((self.shape_of(x.ty), e.ty), (Some(Shape::Int { .. }), Ty::Int) | (Some(Shape::Bool), Ty::Bool))
                    || matches!((x.ty, self.shape_of(e.ty)), (Ty::Bool, Some(Shape::Bool)))
                    || match (x.ty, self.shape_of(e.ty).cloned()) {
                        (Ty::Int, Some(Shape::Int { lo, hi })) => self.total_int_range(x, ctx).is_some_and(|(a, b)| a >= lo && b <= hi),
                        _ => false,
                    };
                safe && self.total_filter_predicate_in(x, ctx)
            }
            ExprKind::Eq(a, b) if a.ty != Ty::Val && b.ty != Ty::Val => {
                self.total_filter_predicate_in(a, ctx) && self.total_filter_predicate_in(b, ctx)
            }
            ExprKind::Neg(a) => self.total_int_range(e, ctx).is_some() && self.total_filter_predicate_in(a, ctx),
            ExprKind::IntBin(IntOp::Add | IntOp::Sub | IntOp::Mul, a, b) => {
                self.total_int_range(e, ctx).is_some() && self.total_filter_predicate_in(a, ctx) && self.total_filter_predicate_in(b, ctx)
            }
            ExprKind::Index { base, arg, map, .. } => {
                let covered = match map {
                    IndexMap::Table(t) => match &*arg.kind {
                        ExprKind::Temp(a) if !ctx.in_callee && self.temp_words.contains_key(a) => {
                            self.temp_words[a].iter().all(|&w| t.get(w as usize).is_some_and(|&s| s >= 0))
                        }
                        _ => t.iter().all(|&s| s >= 0),
                    },
                    IndexMap::IntRange { lo, n } => self.total_int_range(arg, ctx).is_some_and(|(a, b)| a >= *lo && b < *lo + *n as i64),
                };
                covered && self.total_filter_predicate_in(base, ctx) && self.total_filter_predicate_in(arg, ctx)
            }
            ExprKind::Let { temp, value, body } => {
                if !self.total_filter_predicate_in(value, ctx) {
                    return false;
                }
                let ib_len = ctx.int_bounds.len();
                let sb_len = ctx.set_elem_bounds.len();
                if let Some(r) = self.set_int_elem_bound(value, ctx) {
                    ctx.set_elem_bounds.push((*temp, r));
                }
                if let Some(r) = self.bound_int_value(value, ctx) {
                    ctx.int_bounds.push((*temp, None, r));
                }
                let ok = self.total_filter_predicate_in(body, ctx);
                ctx.int_bounds.truncate(ib_len);
                ctx.set_elem_bounds.truncate(sb_len);
                ok
            }
            ExprKind::If(c, t, f) => {
                if !self.total_filter_predicate_in(c, ctx) {
                    return false;
                }
                match self.nonempty_set_cond(c) {
                    Some((s, true)) => {
                        ctx.nonempty.push(s);
                        let ok_t = self.total_filter_predicate_in(t, ctx);
                        ctx.nonempty.pop();
                        ok_t && self.total_filter_predicate_in(f, ctx)
                    }
                    Some((s, false)) => {
                        let ok_t = self.total_filter_predicate_in(t, ctx);
                        ctx.nonempty.push(s);
                        let ok_f = self.total_filter_predicate_in(f, ctx);
                        ctx.nonempty.pop();
                        ok_t && ok_f
                    }
                    None => self.total_filter_predicate_in(t, ctx) && self.total_filter_predicate_in(f, ctx),
                }
            }
            ExprKind::Exists { bind, set, body } | ExprKind::Forall { bind, set, body } => {
                if !self.total_iter_source(set, ctx) {
                    return false;
                }
                let ib_len = ctx.int_bounds.len();
                self.push_iter_bounds(*bind, set, ctx);
                let ok = self.total_filter_predicate_in(body, ctx);
                ctx.int_bounds.truncate(ib_len);
                ok
            }
            ExprKind::Filter { bind, set, pred } => {
                if !self.total_filter_predicate_in(set, ctx) {
                    return false;
                }
                let ib_len = ctx.int_bounds.len();
                self.push_iter_bounds(*bind, set, ctx);
                let ok = self.total_filter_predicate_in(pred, ctx);
                ctx.int_bounds.truncate(ib_len);
                ok
            }
            ExprKind::MapSet { bind, set, elem, cond } => {
                let Some(Shape::Set { elem: es, .. }) = self.shape_of(e.ty).cloned() else { return false };
                let Some(u) = bitset_universe(&es) else { return false };
                if !self.total_iter_source(set, ctx) {
                    return false;
                }
                let ib_len = ctx.int_bounds.len();
                self.push_iter_bounds(*bind, set, ctx);
                let ok = cond.as_ref().is_none_or(|c| self.total_filter_predicate_in(c, ctx))
                    && self.total_filter_predicate_in(elem, ctx)
                    && self.rank_within_universe(elem, u, ctx);
                ctx.int_bounds.truncate(ib_len);
                ok
            }
            ExprKind::Choose { bind, set, body } => {
                let ExprKind::Temp(s) = &*set.kind else { return false };
                if !ctx.nonempty.contains(s) || !matches!(self.shape_of(set.ty), Some(Shape::Set { .. })) {
                    return false;
                }
                if matches!(&*body.kind, ExprKind::Const(Value::Bool(true))) {
                    return true;
                }
                // A total minimum/maximum over a nonempty finite set
                // (`\A u \in s : key(t) <= key(u)` or `>=`) always has a witness.
                let ExprKind::Forall { bind: u, set: s2, body: inner } = &*body.kind else { return false };
                if *bind == *u || !matches!(&*s2.kind, ExprKind::Temp(t2) if t2 == s) {
                    return false;
                }
                let ExprKind::IntCmp(CmpOp::Le | CmpOp::Ge, lhs, rhs) = &*inner.kind else { return false };
                let ib_len = ctx.int_bounds.len();
                self.push_iter_bounds(*bind, set, ctx);
                let ok = self.total_filter_predicate_in(lhs, ctx) && expr_alpha_eq(lhs, rhs, *bind, *u);
                ctx.int_bounds.truncate(ib_len);
                ok
            }
            ExprKind::Call { func, args } => {
                if self.pending_fn(*func).is_some() || ctx.seen_funcs.contains(func) {
                    return false;
                }
                if !args.iter().all(|a| self.total_filter_predicate_in(a, ctx)) {
                    return false;
                }
                let Some((params, body, budgeted)) =
                    self.typing.funcs.get(*func as usize).map(|f| (f.params.clone(), f.body.clone(), f.budgeted))
                else {
                    return false;
                };
                if budgeted {
                    return false;
                }
                let mut callee_ctx = TotalCtx {
                    nonempty: Vec::new(),
                    seen_funcs: std::mem::take(&mut ctx.seen_funcs),
                    int_bounds: Vec::new(),
                    set_elem_bounds: Vec::new(),
                    in_callee: true,
                };
                for (&pt, arg) in params.iter().zip(args) {
                    if let Some(r) = self.bound_int_value(arg, ctx) {
                        callee_ctx.int_bounds.push((pt, None, r));
                    }
                    if let Some(r) = self.set_int_elem_bound(arg, ctx) {
                        callee_ctx.set_elem_bounds.push((pt, r));
                    }
                }
                callee_ctx.seen_funcs.push(*func);
                let ok = self.total_filter_predicate_in(&body, &mut callee_ctx);
                callee_ctx.seen_funcs.pop();
                ctx.seen_funcs = callee_ctx.seen_funcs;
                ok
            }
            _ => false,
        }
    }

    fn total_iter_source(&mut self, set: &Expr, ctx: &mut TotalCtx) -> bool {
        match &*set.kind {
            ExprKind::ConstElems { .. } => true,
            ExprKind::IntRange(lo, hi) => {
                self.total_filter_predicate_in(lo, ctx)
                    && self.total_filter_predicate_in(hi, ctx)
                    && self.total_int_range(lo, ctx).is_some()
                    && self.total_int_range(hi, ctx).is_some()
            }
            ExprKind::Subsets { set: s, .. } => {
                matches!(self.shape_of(s.ty), Some(Shape::Set { elem, .. }) if elem.cardinality().is_some_and(|c| c <= 24))
                    && self.total_filter_predicate_in(s, ctx)
            }
            ExprKind::OrderedSet { set: s, .. } | ExprKind::SortedMapKeys { map: s, .. } => self.total_filter_predicate_in(s, ctx),
            _ if matches!(self.shape_of(set.ty), Some(Shape::Set { .. })) => self.total_filter_predicate_in(set, ctx),
            _ => false,
        }
    }

    /// Record tight integer bounds for `bind` iterating over `set` (`ConstElems`,
    /// bounded bitset temp, `Filter`, `MapSet`, or `IntRange`).
    fn push_iter_bounds(&mut self, bind: Temp, set: &Expr, ctx: &mut TotalCtx) {
        if let ExprKind::ConstElems { elem, words, count } = &*set.kind {
            self.push_const_elems_bounds(bind, *elem, words, *count, &mut ctx.int_bounds);
            return;
        }
        if let Some(r) = self.set_int_elem_bound(set, ctx) {
            ctx.int_bounds.push((bind, None, r));
        }
    }

    fn push_const_elems_bounds(
        &self,
        bind: Temp,
        elem: ShapeId,
        words: &[u64],
        count: u32,
        out: &mut Vec<(Temp, Option<FieldLoc>, (i64, i64))>,
    ) {
        let count = count as usize;
        let wpe = self.words(elem) as usize;
        if count == 0 || wpe == 0 || words.len() != wpe * count {
            return;
        }
        let sh = self.typing.shape(elem);
        match sh {
            Shape::Int { lo, .. } if wpe == 1 => {
                let (mut mn, mut mx) = (u64::MAX, 0u64);
                for &w in words {
                    mn = mn.min(w);
                    mx = mx.max(w);
                }
                if let (Some(a), Some(b)) =
                    (i64::try_from(mn).ok().and_then(|d| lo.checked_add(d)), i64::try_from(mx).ok().and_then(|d| lo.checked_add(d)))
                {
                    out.push((bind, None, (a, b)));
                }
            }
            Shape::Tuple(_) | Shape::Record(_) => {
                let Some(fl) = FieldLayout::of_shape(sh) else { return };
                let fields: Vec<&Shape> = match sh {
                    Shape::Tuple(es) => es.iter().collect(),
                    Shape::Record(fs) => fs.iter().map(|(_, f)| f).collect(),
                    _ => unreachable!(),
                };
                for (fsh, &loc) in fields.iter().zip(fl.locs.iter()) {
                    let Shape::Int { lo, .. } = fsh else { continue };
                    let (mut mn, mut mx) = (u64::MAX, 0u64);
                    let mut ok = true;
                    for chunk in words.chunks_exact(wpe) {
                        let raw = match loc {
                            FieldLoc::Words(w) if w < chunk.len() => chunk[w],
                            FieldLoc::Bits(pos) if pos.valid_in(chunk.len()) => pos.extract(chunk),
                            _ => {
                                ok = false;
                                break;
                            }
                        };
                        mn = mn.min(raw);
                        mx = mx.max(raw);
                    }
                    if ok {
                        if let (Some(a), Some(b)) =
                            (i64::try_from(mn).ok().and_then(|d| lo.checked_add(d)), i64::try_from(mx).ok().and_then(|d| lo.checked_add(d)))
                        {
                            out.push((bind, Some(loc), (a, b)));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// Tight integer element range of a set expression (only when every element
    /// of the set is known to lie in `[lo, hi]`).
    fn set_int_elem_bound(&mut self, set: &Expr, ctx: &TotalCtx) -> Option<(i64, i64)> {
        match &*set.kind {
            ExprKind::Temp(t) => ctx.set_elem_bounds.iter().rev().find(|(x, _)| x == t).map(|(_, r)| *r),
            ExprKind::ConstElems { elem, words, count } => {
                let mut tmp = Vec::new();
                self.push_const_elems_bounds(0, *elem, words, *count, &mut tmp);
                tmp.into_iter().find(|(_, loc, _)| loc.is_none()).map(|(_, _, r)| r)
            }
            ExprKind::Filter { set: inner, .. } => self.set_int_elem_bound(inner, ctx),
            ExprKind::MapSet { bind, set: inner, elem, .. } => {
                let Some(Shape::Set { elem: es, .. }) = self.shape_of(set.ty).cloned() else { return None };
                let Shape::Int { lo: slo, .. } = *es else { return None };
                let inner_r = self.set_int_elem_bound(inner, ctx)?;
                // `elem` is `Convert(Temp(bind)) - slo` (identity filter over `inner`).
                let ExprKind::IntBin(IntOp::Sub, lhs, rhs) = &*elem.kind else { return None };
                let ExprKind::Const(Value::Int(k)) = &*rhs.kind else { return None };
                if *k != slo {
                    return None;
                }
                let ExprKind::Convert(c) = &*lhs.kind else { return None };
                matches!(&*c.kind, ExprKind::Temp(b) if b == bind).then_some(inner_r)
            }
            ExprKind::IntRange(lo, hi) => {
                let (a, _) = self.total_int_range(lo, ctx)?;
                let (_, b) = self.total_int_range(hi, ctx)?;
                (a <= b).then_some((a, b))
            }
            ExprKind::Let { body, .. } => self.set_int_elem_bound(body, ctx),
            _ => None,
        }
    }

    /// Tight integer range of an integer or `Shape::Int`-encoded expression
    /// (for propagating through `Let` and `Call` bindings).
    fn bound_int_value(&mut self, e: &Expr, ctx: &TotalCtx) -> Option<(i64, i64)> {
        if e.ty == Ty::Int {
            return self.total_int_range(e, ctx);
        }
        if matches!(self.shape_of(e.ty), Some(Shape::Int { .. })) {
            return self.encoded_int_bound(e, ctx);
        }
        None
    }

    fn encoded_int_bound(&self, inner: &Expr, ctx: &TotalCtx) -> Option<(i64, i64)> {
        match &*inner.kind {
            ExprKind::Temp(t) => {
                if let Some((_, _, r)) = ctx.int_bounds.iter().rev().find(|(x, loc, _)| x == t && loc.is_none()) {
                    return Some(*r);
                }
            }
            ExprKind::Slice { base, loc } => {
                if let ExprKind::Temp(t) = &*base.kind {
                    if let Some((_, _, r)) = ctx.int_bounds.iter().rev().find(|(x, l, _)| x == t && *l == Some(*loc)) {
                        return Some(*r);
                    }
                }
            }
            _ => {}
        }
        match *self.shape_of(inner.ty)? {
            Shape::Int { lo, hi } => Some((lo, hi)),
            _ => None,
        }
    }

    fn total_int_range(&mut self, e: &Expr, ctx: &TotalCtx) -> Option<(i64, i64)> {
        const LIMIT: i64 = 1 << 20;
        let r = match &*e.kind {
            ExprKind::Const(Value::Int(i)) => (*i, *i),
            ExprKind::Temp(t) => {
                if let Some((_, _, r)) = ctx.int_bounds.iter().rev().find(|(x, loc, _)| x == t && loc.is_none()) {
                    *r
                } else if !ctx.in_callee {
                    *self.temp_ranges.get(t)?
                } else {
                    return None;
                }
            }
            ExprKind::Convert(inner) => self.encoded_int_bound(inner, ctx)?,
            ExprKind::If(_, a, b) => {
                let (a, b) = (self.total_int_range(a, ctx)?, self.total_int_range(b, ctx)?);
                (a.0.min(b.0), a.1.max(b.1))
            }
            ExprKind::Neg(a) => {
                let (lo, hi) = self.total_int_range(a, ctx)?;
                (-hi, -lo)
            }
            ExprKind::IntBin(IntOp::Add, a, b) => {
                let (a, b) = (self.total_int_range(a, ctx)?, self.total_int_range(b, ctx)?);
                (a.0 + b.0, a.1 + b.1)
            }
            ExprKind::IntBin(IntOp::Sub, a, b) => {
                let (a, b) = (self.total_int_range(a, ctx)?, self.total_int_range(b, ctx)?);
                (a.0 - b.1, a.1 - b.0)
            }
            ExprKind::IntBin(IntOp::Mul, a, b) => {
                let (a, b) = (self.total_int_range(a, ctx)?, self.total_int_range(b, ctx)?);
                let p = [a.0 * b.0, a.0 * b.1, a.1 * b.0, a.1 * b.1];
                (*p.iter().min().unwrap(), *p.iter().max().unwrap())
            }
            ExprKind::Let { body, .. } => self.total_int_range(body, ctx)?,
            ExprKind::SeqLen(s) => match self.shape_of(s.ty)? {
                Shape::Seq { max_len, .. } => (0, *max_len as i64),
                _ => return None,
            },
            ExprKind::BitCard(s) => match self.shape_of(s.ty)? {
                Shape::Set { elem, .. } if bitset_universe(elem).is_some() => (0, elem.cardinality()? as i64),
                _ => return None,
            },
            _ if !ctx.in_callee => self.int_range(e)?,
            _ => return None,
        };
        (r.0 >= -LIMIT && r.1 <= LIMIT).then_some(r)
    }

    fn rank_within_universe(&mut self, r: &Expr, u: u64, ctx: &TotalCtx) -> bool {
        match &*r.kind {
            ExprKind::Rank(x) => {
                if let Some(sh) = self.shape_of(x.ty) {
                    if sh.cardinality().is_some_and(|c| c <= u) {
                        return true;
                    }
                }
            }
            ExprKind::RankFlat { radices, .. } => {
                if radices.iter().try_fold(1u64, |acc, &rad| acc.checked_mul(rad)).is_some_and(|prod| prod <= u) {
                    return true;
                }
            }
            ExprKind::RankUnion { arms, .. } => {
                let total = arms.iter().try_fold(0u64, |sum, radices| {
                    let prod = radices.iter().try_fold(1u64, |acc, &rad| acc.checked_mul(rad))?;
                    sum.checked_add(prod)
                });
                if total.is_some_and(|prod| prod <= u) {
                    return true;
                }
            }
            _ => {}
        }
        self.total_int_range(r, ctx).is_some_and(|(lo, hi)| lo >= 0 && (hi as u64) < u)
    }

    /// If `cond` is a bitset empty/nonempty test on a temp `t`, return
    /// `Some((t, true))` when `cond` implies `t` is nonempty (so `t` is
    /// nonempty in the `then` branch) or `Some((t, false))` when `cond`
    /// implies `t` is empty (so `t` is nonempty in the `else` branch).
    fn nonempty_set_cond(&self, cond: &Expr) -> Option<(Temp, bool)> {
        let eq_zero_bitset = |a: &Expr, b: &Expr| -> Option<Temp> {
            for (t, z) in [(a, b), (b, a)] {
                if let (ExprKind::Temp(tmp), ExprKind::ConstWords(ws)) = (&*t.kind, &*z.kind) {
                    if self.is_bitset(t.ty) && ws.iter().all(|&w| w == 0) {
                        return Some(*tmp);
                    }
                }
            }
            None
        };
        match &*cond.kind {
            ExprKind::Not(inner) => match &*inner.kind {
                ExprKind::Eq(a, b) => eq_zero_bitset(a, b).map(|t| (t, true)),
                _ => None,
            },
            ExprKind::Eq(a, b) => eq_zero_bitset(a, b).map(|t| (t, false)),
            ExprKind::IntCmp(CmpOp::Gt, a, b) => match (&*a.kind, &*b.kind) {
                (ExprKind::BitCard(s), ExprKind::Const(Value::Int(k))) if *k >= 0 => match &*s.kind {
                    ExprKind::Temp(t) if self.is_bitset(s.ty) => Some((*t, true)),
                    _ => None,
                },
                _ => None,
            },
            ExprKind::IntCmp(CmpOp::Ge, a, b) => match (&*a.kind, &*b.kind) {
                (ExprKind::BitCard(s), ExprKind::Const(Value::Int(k))) if *k >= 1 => match &*s.kind {
                    ExprKind::Temp(t) if self.is_bitset(s.ty) => Some((*t, true)),
                    _ => None,
                },
                _ => None,
            },
            ExprKind::IntCmp(CmpOp::Lt, a, b) => match (&*a.kind, &*b.kind) {
                (ExprKind::Const(Value::Int(k)), ExprKind::BitCard(s)) if *k >= 0 => match &*s.kind {
                    ExprKind::Temp(t) if self.is_bitset(s.ty) => Some((*t, true)),
                    _ => None,
                },
                _ => None,
            },
            ExprKind::IntCmp(CmpOp::Le, a, b) => match (&*a.kind, &*b.kind) {
                (ExprKind::Const(Value::Int(k)), ExprKind::BitCard(s)) if *k >= 1 => match &*s.kind {
                    ExprKind::Temp(t) if self.is_bitset(s.ty) => Some((*t, true)),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }
}

/// Structural equality of `a` and `b` where `Temp(x)` in `a` corresponds to
/// `Temp(y)` in `b` (and `y` does not appear in `a`, nor `x` in `b`). Used to
/// recognize total minimum/maximum `CHOOSE` predicates (`key(x) <= key(y)`).
fn expr_alpha_eq(a: &Expr, b: &Expr, x: Temp, y: Temp) -> bool {
    if a.ty != b.ty {
        return false;
    }
    let eq_all = |xs: &[Expr], ys: &[Expr]| xs.len() == ys.len() && xs.iter().zip(ys).all(|(p, q)| expr_alpha_eq(p, q, x, y));
    match (&*a.kind, &*b.kind) {
        (ExprKind::Temp(t1), ExprKind::Temp(t2)) => {
            if *t1 == x {
                *t2 == y
            } else {
                *t1 != y && *t2 != x && t1 == t2
            }
        }
        (ExprKind::Const(v1), ExprKind::Const(v2)) => v1 == v2,
        (ExprKind::ConstWords(w1), ExprKind::ConstWords(w2)) => w1 == w2,
        (ExprKind::Var(v1), ExprKind::Var(v2)) | (ExprKind::NextVar(v1), ExprKind::NextVar(v2)) => v1 == v2,
        (ExprKind::Slice { base: b1, loc: l1 }, ExprKind::Slice { base: b2, loc: l2 }) => l1 == l2 && expr_alpha_eq(b1, b2, x, y),
        (ExprKind::Convert(e1), ExprKind::Convert(e2))
        | (ExprKind::Neg(e1), ExprKind::Neg(e2))
        | (ExprKind::Not(e1), ExprKind::Not(e2))
        | (ExprKind::Rank(e1), ExprKind::Rank(e2))
        | (ExprKind::BitCard(e1), ExprKind::BitCard(e2))
        | (ExprKind::SeqLen(e1), ExprKind::SeqLen(e2)) => expr_alpha_eq(e1, e2, x, y),
        (ExprKind::RankFlat { x: e1, radices: r1 }, ExprKind::RankFlat { x: e2, radices: r2 }) => r1 == r2 && expr_alpha_eq(e1, e2, x, y),
        (ExprKind::IntBin(op1, l1, r1), ExprKind::IntBin(op2, l2, r2)) => {
            op1 == op2 && expr_alpha_eq(l1, l2, x, y) && expr_alpha_eq(r1, r2, x, y)
        }
        (ExprKind::IntCmp(op1, l1, r1), ExprKind::IntCmp(op2, l2, r2)) => {
            op1 == op2 && expr_alpha_eq(l1, l2, x, y) && expr_alpha_eq(r1, r2, x, y)
        }
        (ExprKind::Eq(l1, r1), ExprKind::Eq(l2, r2)) => expr_alpha_eq(l1, l2, x, y) && expr_alpha_eq(r1, r2, x, y),
        (ExprKind::BitMember { set: s1, rank: r1 }, ExprKind::BitMember { set: s2, rank: r2 }) => {
            expr_alpha_eq(s1, s2, x, y) && expr_alpha_eq(r1, r2, x, y)
        }
        (ExprKind::BitSetOp(op1, l1, r1), ExprKind::BitSetOp(op2, l2, r2)) => {
            op1 == op2 && expr_alpha_eq(l1, l2, x, y) && expr_alpha_eq(r1, r2, x, y)
        }
        (ExprKind::And(xs), ExprKind::And(ys)) | (ExprKind::Or(xs), ExprKind::Or(ys)) | (ExprKind::Concat(xs), ExprKind::Concat(ys)) => {
            eq_all(xs, ys)
        }
        (ExprKind::If(c1, t1, f1), ExprKind::If(c2, t2, f2)) => {
            expr_alpha_eq(c1, c2, x, y) && expr_alpha_eq(t1, t2, x, y) && expr_alpha_eq(f1, f2, x, y)
        }
        (ExprKind::Index { base: b1, arg: a1, map: m1, slot: s1 }, ExprKind::Index { base: b2, arg: a2, map: m2, slot: s2 }) => {
            m1 == m2 && s1 == s2 && expr_alpha_eq(b1, b2, x, y) && expr_alpha_eq(a1, a2, x, y)
        }
        _ => false,
    }
}
