//! Structural set-space membership `x \in S` (`[D -> R]`, `[f1 : S1, ...]`,
//! `S1 \X ... \X Sn`, `Seq(S)`, `SUBSET S`) shared across both constant
//! `LazySet` values (`member.rs`) and HIR set-space expressions whose outer
//! constant value was not folded (e.g. cardinality `> -maxSetSize`, or dynamic
//! component sets).
//!
//! The HIR entry point (`member_space_hir`) preserves TLC evaluation order and
//! error behavior: `x` is evaluated once before any set-space operand;
//! construct-infallible set spaces stay lazy HIR, while dynamic or potentially
//! fallible component sets are evaluated up front in declaration order before
//! any short-circuiting shape or slot check. Both constant and HIR paths then
//! delegate to the same shape-traversal helpers below (`CODE-08`).

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, ExprKind as H};
use tlx_value::{Sym, Value};

use super::*;

/// Maximum structural recursion depth for HIR set-space decomposition.
const MAX_SPACE_DEPTH: usize = 8;

/// Prepared component set of a composite set-space expression.
pub(super) enum SpaceOperand<'a> {
    /// HIR expression proven not to fail or produce effects on construction.
    InfallibleHir(&'a hir::Expr),
    /// Dynamic set expression already evaluated and shared up front.
    Evaluated(Expr),
    /// Dynamic `lo..hi` interval with both bounds converted to `Ty::Int` and
    /// shared up front in evaluation order.
    IntRange(Expr, Expr),
}

/// Prepared domain of a function-set membership test `[domain -> range]`.
pub(super) enum FnSpaceDomain<'a> {
    /// Constant domain value within `-maxSetSize`.
    Const(&'a Value),
    /// Dynamic encoded `Shape::Set` already evaluated and shared up front.
    DynamicSet(Expr),
}

/// Whether every value of `shape` is an untyped `ModelValue`.
pub(super) fn is_untyped_mv_only(shape: &Shape) -> bool {
    matches!(shape, Shape::Atom(vs) if vs.iter().all(|v| matches!(v, Value::ModelValue(m) if m.model_value_type().is_none())))
}

/// Required sequence length for `x \in [dom -> R]` when `x` is `Shape::Seq`:
/// - `Some(Some(n))`: domain equals `1..n` (`n >= 0`), so `Len(x) = n`;
/// - `Some(None)`: domain is comparable with `1..k` for every `k` and equals
///   none of them, so membership is `FALSE`;
/// - `None`: domain is non-set or may raise an incomparable-value error.
fn seq_fixed_dom_len(dom: &Value) -> Option<Option<i64>> {
    if !dom.is_set() {
        return None;
    }
    match dom {
        Value::Interval(lo, hi) => {
            if hi < lo {
                Some(Some(0))
            } else if *lo == 1 {
                Some(Some(*hi))
            } else {
                Some(None)
            }
        }
        Value::Set(es) => {
            if es.is_empty() {
                return Some(Some(0));
            }
            if es.iter().all(|e| matches!(e, Value::Int(_))) {
                let contiguous = es.iter().enumerate().all(|(i, e)| *e == Value::Int(i as i64 + 1));
                return Some(contiguous.then_some(es.len() as i64));
            }
            let all_int_or_untyped_mv =
                es.iter().all(|e| matches!(e, Value::Int(_)) || matches!(e, Value::ModelValue(m) if m.model_value_type().is_none()));
            all_int_or_untyped_mv.then_some(None)
        }
        _ => None,
    }
}

impl Lowerer<'_> {
    // -----------------------------------------------------------------------
    // Shared shape-traversal helpers (used by both constant and HIR paths)
    // -----------------------------------------------------------------------

    /// Dispatch a membership test across `Shape::Union` arms by arm tag
    /// (word 0), passing each arm's payload slice and shape ID to `check_arm`.
    pub(super) fn member_union_with(
        &mut self,
        xs: &Expr,
        arms: &[Shape],
        mut check_arm: impl FnMut(&mut Self, &Expr, ShapeId) -> Option<Expr>,
    ) -> Option<Expr> {
        let tag = self.int_word(xs.clone(), 0, arms.len() as i64 - 1);
        let mut alts = Vec::new();
        for (i, arm) in arms.iter().enumerate() {
            let asid = self.sid(arm);
            let payload = Expr::new(Ty::Enc(asid), ExprKind::Slice { base: xs.clone(), loc: FieldLoc::Words(1) });
            let m = check_arm(self, &payload, asid)?;
            if is_false(&m) {
                continue;
            }
            alts.push(and_all(vec![eq(tag.clone(), int_lit(i as i64)), m]));
        }
        Some(or_any(alts))
    }

    /// Structural membership of a sequence or fixed-domain function/tuple/record
    /// `xs` (of `shape`) in `[dom -> R]`, delegating each element's range check
    /// to `check_elem`.
    pub(super) fn member_fn_set_fixed_with(
        &mut self,
        xs: &Expr,
        shape: &Shape,
        dom: &FnSpaceDomain<'_>,
        mut check_elem: impl FnMut(&mut Self, Expr, ShapeId) -> Option<Expr>,
    ) -> Option<Expr> {
        if let Shape::Seq { elem, max_len } = shape {
            let FnSpaceDomain::Const(dom_val) = dom else { return None };
            let Some(n) = seq_fixed_dom_len(dom_val)? else {
                return Some(bool_lit(false));
            };
            if n < 0 || n as usize > *max_len {
                return Some(bool_lit(false));
            }
            let len_ok = eq(Expr::new(Ty::Int, ExprKind::SeqLen(xs.clone())), int_lit(n));
            let esid = self.sid(elem);
            let slot = SlotLayout::of(elem);
            if n <= 64 {
                let mut parts = vec![len_ok];
                for i in 1..=n {
                    let xi = Expr::new(Ty::Enc(esid), ExprKind::SeqIndex { base: xs.clone(), arg: int_lit(i), slot });
                    parts.push(check_elem(self, xi, esid)?);
                }
                return Some(and_all(parts));
            }
            let i = self.temp(Ty::Int);
            let range = Expr::new(Ty::Val, ExprKind::IntRange(int_lit(1), int_lit(n)));
            let xi = Expr::new(Ty::Enc(esid), ExprKind::SeqIndex { base: xs.clone(), arg: temp_ref(Ty::Int, i), slot });
            let body = check_elem(self, xi, esid)?;
            let all = Expr::new(Ty::Bool, ExprKind::Forall { bind: i, set: range, body });
            return Some(and_all(vec![len_ok, all]));
        }
        let slots = self.slots(shape)?;
        let actual_dom = match shape {
            Shape::Tuple(_) => Value::Interval(1, slots.len() as i64),
            _ => Value::set_from(slots.iter().map(|(k, _, _)| k.clone()).collect()).ok()?,
        };
        let mut parts = Vec::with_capacity(slots.len() + 1);
        match dom {
            FnSpaceDomain::Const(dom_val) => {
                let dom_ok = match shape {
                    Shape::Tuple(_) => tlx_value::order::eq_tlc(&actual_dom, dom_val).ok()?,
                    _ => tlx_value::order::eq_tlc(dom_val, &actual_dom).ok()?,
                };
                if !dom_ok {
                    return Some(bool_lit(false));
                }
            }
            FnSpaceDomain::DynamicSet(dl) => {
                if self.ip.is_builtin_overridden(B::Eq) {
                    return None;
                }
                let same = to_bool(self.typed_eq(dl.clone(), const_expr(actual_dom)));
                if member::has_boxed_member(&same) {
                    return None;
                }
                parts.push(same);
            }
        }
        for (_, loc, sh) in slots {
            let ssid = self.sid(&sh);
            let slot = Expr::new(Ty::Enc(ssid), ExprKind::Slice { base: xs.clone(), loc });
            parts.push(check_elem(self, slot, ssid)?);
        }
        Some(and_all(parts))
    }

    /// Whether `e` is guaranteed to evaluate to `Ok(false)` without errors or
    /// side effects (literal `FALSE`, or a `BitMember` with an all-zero
    /// constant mask and a total rank expression such as a disjoint tag atom).
    fn is_statically_false(&mut self, e: &Expr) -> bool {
        if is_false(e) {
            return true;
        }
        match &*e.kind {
            ExprKind::BitMember { set, rank } => {
                matches!(&*set.kind, ExprKind::ConstWords(ws) if ws.iter().all(|&w| w == 0)) && self.total_filter_predicate(rank)
            }
            _ => false,
        }
    }

    /// Structural membership of `xs` (of `shape`) in `[f1 : S1, ...]` where
    /// `fields` is sorted by field `Sym`, preserving earlier-field errors
    /// before any later field-name mismatch or statically `FALSE` field check.
    pub(super) fn member_record_set_with<T>(
        &mut self,
        xs: &Expr,
        shape: &Shape,
        fields: &[(Sym, T)],
        mut check_field: impl FnMut(&mut Self, Expr, ShapeId, &T) -> Option<Expr>,
    ) -> Option<Expr> {
        if let Shape::Tuple(es) = shape {
            return es.is_empty().then(|| bool_lit(fields.is_empty()));
        }
        if !matches!(shape, Shape::Record(_)) {
            return None;
        }
        let slots = self.slots(shape)?;
        if slots.len() != fields.len() {
            return Some(bool_lit(false));
        }
        let mismatch_at = slots.iter().zip(fields.iter()).position(|((k, _, _), (name, _))| *k != Value::Str(*name));
        if mismatch_at == Some(0) {
            return Some(bool_lit(false));
        }
        let prefix_len = mismatch_at.unwrap_or(slots.len());
        let mut guaranteed_false = mismatch_at.is_some();
        let entry_mark = self.frame.snapshot();
        let mut parts: Vec<(Expr, frame::FrameMark)> = Vec::with_capacity(prefix_len);
        let mut restore_to: Option<frame::FrameMark> = None;
        for ((_, loc, sh), (_, fset)) in slots[..prefix_len].iter().zip(fields[..prefix_len].iter()) {
            let mark = self.frame.snapshot();
            let ssid = self.sid(sh);
            let slot = Expr::new(Ty::Enc(ssid), ExprKind::Slice { base: xs.clone(), loc: *loc });
            let Some(part) = check_field(self, slot, ssid, fset) else {
                self.frame.restore(entry_mark);
                return None;
            };
            if self.is_statically_false(&part) {
                guaranteed_false = true;
                restore_to = Some(mark);
                break;
            }
            parts.push((part, mark));
        }
        if guaranteed_false {
            // Trailing total, side-effect-free prefix checks cannot fail before
            // the field-name mismatch (or `FALSE` field check) returns `FALSE`.
            // Dropping them preserves exact left-to-right error/short-circuit
            // semantics while folding all-total mismatched arms to
            // `bool_lit(false)` so enclosing `Cup`/`Union` lowerers eliminate
            // dead arms completely.
            while parts.last().is_some_and(|(p, _)| self.total_filter_predicate(p)) {
                let (_, mark) = parts.pop().unwrap();
                restore_to = Some(mark);
            }
            if let Some(mark) = restore_to {
                self.frame.restore(mark);
            }
            if parts.is_empty() {
                return Some(bool_lit(false));
            }
            let mut exprs: Vec<Expr> = parts.into_iter().map(|(p, _)| p).collect();
            exprs.push(bool_lit(false));
            return Some(and_all(exprs));
        }
        Some(and_all(parts.into_iter().map(|(p, _)| p).collect()))
    }

    /// Structural membership of `xs` (of `shape`) in `S1 \X ... \X Sn`.
    pub(super) fn member_product_with<T>(
        &mut self,
        xs: &Expr,
        shape: &Shape,
        sets: &[T],
        mut check_elem: impl FnMut(&mut Self, Expr, ShapeId, &T) -> Option<Expr>,
    ) -> Option<Expr> {
        match shape {
            Shape::Tuple(_) => {
                let slots = self.slots(shape)?;
                if slots.len() != sets.len() {
                    return Some(bool_lit(false));
                }
                let mut parts = Vec::with_capacity(slots.len());
                for ((_, loc, sh), s) in slots.iter().zip(sets.iter()) {
                    let ssid = self.sid(sh);
                    let slot = Expr::new(Ty::Enc(ssid), ExprKind::Slice { base: xs.clone(), loc: *loc });
                    parts.push(check_elem(self, slot, ssid, s)?);
                }
                Some(and_all(parts))
            }
            Shape::Seq { elem, max_len } => {
                if sets.len() > *max_len {
                    return Some(bool_lit(false));
                }
                let len_ok = eq(Expr::new(Ty::Int, ExprKind::SeqLen(xs.clone())), int_lit(sets.len() as i64));
                let esid = self.sid(elem);
                let slot = SlotLayout::of(elem);
                let mut parts = Vec::with_capacity(sets.len() + 1);
                parts.push(len_ok);
                for (i, s) in sets.iter().enumerate() {
                    let xi = Expr::new(Ty::Enc(esid), ExprKind::SeqIndex { base: xs.clone(), arg: int_lit(i as i64 + 1), slot });
                    parts.push(check_elem(self, xi, esid, s)?);
                }
                Some(and_all(parts))
            }
            _ => None,
        }
    }

    /// Structural membership of `xs` (of `shape`) in `Seq(T)`:
    /// `\A i \in 1..Len(xs) : xs[i] \in T` for `Shape::Seq`, or slot-wise
    /// conjunction for `Shape::Tuple`.
    pub(super) fn member_seq_with(
        &mut self,
        xs: &Expr,
        shape: &Shape,
        mut check_elem: impl FnMut(&mut Self, Expr, ShapeId) -> Option<Expr>,
    ) -> Option<Expr> {
        match shape {
            Shape::Seq { elem, .. } => {
                let esid = self.sid(elem);
                let slot = SlotLayout::of(elem);
                let i = self.temp(Ty::Int);
                let len = Expr::new(Ty::Int, ExprKind::SeqLen(xs.clone()));
                let range = Expr::new(Ty::Val, ExprKind::IntRange(int_lit(1), len));
                let xi = Expr::new(Ty::Enc(esid), ExprKind::SeqIndex { base: xs.clone(), arg: temp_ref(Ty::Int, i), slot });
                let body = check_elem(self, xi, esid)?;
                Some(Expr::new(Ty::Bool, ExprKind::Forall { bind: i, set: range, body }))
            }
            Shape::Tuple(_) => {
                let slots = self.slots(shape)?;
                let mut parts = Vec::with_capacity(slots.len());
                for (_, loc, sh) in slots {
                    let ssid = self.sid(&sh);
                    let slot = Expr::new(Ty::Enc(ssid), ExprKind::Slice { base: xs.clone(), loc });
                    parts.push(check_elem(self, slot, ssid)?);
                }
                Some(and_all(parts))
            }
            _ => None,
        }
    }

    // -----------------------------------------------------------------------
    // HIR set-space membership entry point & operand preparation
    // -----------------------------------------------------------------------

    /// Decompose `x \in set` structurally on HIR for composite set spaces
    /// (`FnSet`, `RecordSet`, `Times`, `Seq`, `Subset`) when `const_value(set)`
    /// is `None`.
    pub(super) fn member_space_hir(&mut self, x: Expr, set: &hir::Expr, senv: &LEnv, st: &St, depth: usize) -> Option<Expr> {
        if depth > MAX_SPACE_DEPTH || self.volatile_expr(set, senv) {
            return None;
        }
        let Ty::Enc(sid) = x.ty else { return None };
        let mark = self.frame.snapshot();
        let (xs, bind_x) = if self.cannot_fail(&x) && member::is_slice_path(&x) { (x, None) } else { self.share(x) };
        let mut binds: Vec<(Temp, Expr)> = bind_x.into_iter().collect();
        let res = match &*set.kind {
            H::FnSet { domain, range } => self.member_fn_set_hir(&xs, sid, domain, range, senv, st, depth, &mut binds),
            H::RecordSet(fields) => self.member_record_set_hir(&xs, sid, fields, senv, st, depth, &mut binds),
            H::Builtin { op: B::Times, args } if !self.ip.is_builtin_overridden(B::Times) => {
                self.member_times_hir(&xs, sid, args, senv, st, depth, &mut binds)
            }
            H::Builtin { op: B::Seq, args } if args.len() == 1 && !self.ip.is_builtin_overridden(B::Seq) => {
                self.member_seq_space_hir(&xs, sid, &args[0], senv, st, depth, &mut binds)
            }
            H::Builtin { op: B::Subset, args } if args.len() == 1 && !self.ip.is_builtin_overridden(B::Subset) => {
                self.member_subset_space_hir(&xs, sid, &args[0], senv, st, depth, &mut binds)
            }
            _ => None,
        };
        match res {
            Some(m) => Some(let_in(binds.into_iter().rev(), m)),
            None => {
                self.frame.restore(mark);
                None
            }
        }
    }

    /// Whether evaluating `e` to construct a set value (before `ops::member`)
    /// is guaranteed not to fail, create strings, or execute side effects.
    fn set_space_construct_infallible(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> bool {
        if depth > MAX_SPACE_DEPTH || self.volatile_expr(e, env) || self.expr_makes_strings(e, env) {
            return false;
        }
        if self.const_value(e, env).is_some_and(|v| v.is_set()) {
            return true;
        }
        let Some((p, penv)) = self.peel_call(e, env) else { return false };
        match &*p.kind {
            H::FnSet { domain, range } => {
                self.set_space_construct_infallible(domain, &penv, depth + 1)
                    && self.set_space_construct_infallible(range, &penv, depth + 1)
            }
            H::RecordSet(fields) => fields.iter().all(|(_, s)| self.set_space_construct_infallible(s, &penv, depth + 1)),
            H::Builtin { op: B::Times, args } if !self.ip.is_builtin_overridden(B::Times) => {
                args.iter().all(|a| self.set_space_construct_infallible(a, &penv, depth + 1))
            }
            H::Builtin { op: op @ (B::Seq | B::Subset), args } if args.len() == 1 && !self.ip.is_builtin_overridden(*op) => {
                self.set_space_construct_infallible(&args[0], &penv, depth + 1)
            }
            H::Builtin { op: B::Cup, args } if args.len() == 2 && !self.ip.is_builtin_overridden(B::Cup) => {
                (self.is_non_reducible_set_space(&args[0], &penv) || self.is_non_reducible_set_space(&args[1], &penv))
                    && self.set_space_construct_infallible(&args[0], &penv, depth + 1)
                    && self.set_space_construct_infallible(&args[1], &penv, depth + 1)
            }
            _ => false,
        }
    }

    /// Whether `e` evaluates to a non-reducible lazy set (`ops::union` then
    /// constructs `LazySet::Cup` without enumerating or comparing elements, and
    /// `{y \in e : P}` stays a lazy `SetPredValue`).
    pub(super) fn is_non_reducible_set_space(&self, e: &hir::Expr, env: &LEnv) -> bool {
        if let Some(v) = self.const_value(e, env) {
            return v.is_set() && !tlx_value::ops::is_reducible(&v);
        }
        let Some((p, _)) = self.peel_call(e, env) else { return false };
        match &*p.kind {
            H::FnSet { .. } | H::RecordSet(_) => true,
            H::Builtin { op: op @ (B::Times | B::Seq | B::Subset | B::Nat | B::Int | B::StringSet), .. } => {
                !self.ip.is_builtin_overridden(*op)
            }
            _ => false,
        }
    }

    /// Prepare one component set operand: leave construct-infallible set spaces
    /// as HIR, or evaluate dynamic typed/interval sets once up front into `binds`.
    pub(super) fn prepare_space_operand<'a>(
        &mut self,
        e: &'a hir::Expr,
        env: &LEnv,
        st: &St,
        binds: &mut Vec<(Temp, Expr)>,
    ) -> Option<SpaceOperand<'a>> {
        if self.set_space_construct_infallible(e, env, 0) {
            return Some(SpaceOperand::InfallibleHir(e));
        }
        let s = self.extensional_set_expr(e, env, st);
        if !self.ip.is_builtin_overridden(B::DotDot) {
            if let ExprKind::ValOp { op: B::DotDot, args } = &*s.kind {
                let lo = self.as_int(args[0].clone()).ok()?;
                let hi = self.as_int(args[1].clone()).ok()?;
                let (lo, blo) = self.share(lo);
                let (hi, bhi) = self.share(hi);
                binds.extend(blo);
                binds.extend(bhi);
                return Some(SpaceOperand::IntRange(lo, hi));
            }
        }
        if !matches!(self.shape_of(s.ty), Some(Shape::Set { .. })) && !matches!(&*s.kind, ExprKind::Const(v) if v.is_set()) {
            return None;
        }
        let (s, bs) = self.share(s);
        binds.extend(bs);
        Some(SpaceOperand::Evaluated(s))
    }

    /// Test membership of an already-lowered element `slot` in a prepared
    /// `SpaceOperand`.
    pub(super) fn member_space_operand(&mut self, slot: Expr, op: &SpaceOperand<'_>, senv: &LEnv, st: &St, depth: usize) -> Expr {
        match op {
            SpaceOperand::InfallibleHir(e) => self.member_of_at(slot, e, senv, st, depth),
            SpaceOperand::Evaluated(s) => self.member_lowered(slot, None, s.clone(), senv, st),
            SpaceOperand::IntRange(lo, hi) => self.member_dotdot_expr(&slot, lo.clone(), hi.clone()).unwrap_or_else(|| {
                let iv = self.val_op(B::DotDot, vec![lo.clone(), hi.clone()]);
                self.val_op(B::In, vec![slot, iv])
            }),
        }
    }

    /// `xs \in [domain -> range]` on HIR.
    #[allow(clippy::too_many_arguments)]
    fn member_fn_set_hir(
        &mut self,
        xs: &Expr,
        sid: ShapeId,
        domain: &hir::Expr,
        range: &hir::Expr,
        senv: &LEnv,
        st: &St,
        depth: usize,
        binds: &mut Vec<(Temp, Expr)>,
    ) -> Option<Expr> {
        let shape = self.typing.shape(sid).clone();
        if matches!(shape, Shape::Map { .. }) {
            return self.map_in_fn_set_hir(xs.clone(), domain, range, senv, st, depth, binds);
        }
        let dom_const = self.const_value(domain, senv);
        let dom = match &dom_const {
            Some(v) if v.is_set() => FnSpaceDomain::Const(v),
            Some(_) => return None,
            None => {
                let dl = self.extensional_set_expr(domain, senv, st);
                if !matches!(self.shape_of(dl.ty), Some(Shape::Set { .. })) {
                    return None;
                }
                let (dl, bd) = self.share(dl);
                binds.extend(bd);
                FnSpaceDomain::DynamicSet(dl)
            }
        };
        let range_op = self.prepare_space_operand(range, senv, st, binds)?;
        self.member_fn_set_shape(xs, sid, &dom, domain, range, &range_op, senv, st, depth)
    }

    #[allow(clippy::too_many_arguments)]
    fn member_fn_set_shape(
        &mut self,
        xs: &Expr,
        sid: ShapeId,
        dom: &FnSpaceDomain<'_>,
        domain_hir: &hir::Expr,
        range_hir: &hir::Expr,
        range_op: &SpaceOperand<'_>,
        senv: &LEnv,
        st: &St,
        depth: usize,
    ) -> Option<Expr> {
        if depth > MAX_SPACE_DEPTH {
            return None;
        }
        let shape = self.typing.shape(sid).clone();
        if let Shape::Union(arms) = &shape {
            return self.member_union_with(xs, arms, |this, payload, asid| {
                this.member_fn_set_shape(payload, asid, dom, domain_hir, range_hir, range_op, senv, st, depth + 1)
            });
        }
        if is_untyped_mv_only(&shape) {
            return Some(bool_lit(false));
        }
        if matches!(shape, Shape::Map { .. }) {
            if matches!(dom, FnSpaceDomain::Const(_)) && matches!(range_op, SpaceOperand::InfallibleHir(_)) {
                let mut arm_binds = Vec::new();
                let body = self.map_in_fn_set_hir(xs.clone(), domain_hir, range_hir, senv, st, depth, &mut arm_binds)?;
                return Some(let_in(arm_binds.into_iter().rev(), body));
            }
            return None;
        }
        self.member_fn_set_fixed_with(xs, &shape, dom, |this, slot, _| {
            Some(to_bool(this.member_space_operand(slot, range_op, senv, st, depth + 1)))
        })
    }

    /// `xs \in [f1 : S1, f2 : S2, ...]` on HIR.
    #[allow(clippy::too_many_arguments)]
    fn member_record_set_hir(
        &mut self,
        xs: &Expr,
        sid: ShapeId,
        fields: &[(Arc<str>, hir::Expr)],
        senv: &LEnv,
        st: &St,
        depth: usize,
        binds: &mut Vec<(Temp, Expr)>,
    ) -> Option<Expr> {
        let mut prepared: Vec<(Sym, SpaceOperand<'_>)> = Vec::with_capacity(fields.len());
        for (name, fset) in fields {
            let op = self.prepare_space_operand(fset, senv, st, binds)?;
            prepared.push((Sym::new(name), op));
        }
        prepared.sort_by_key(|(k, _)| *k);
        let mut sorted: Vec<(Sym, SpaceOperand<'_>)> = Vec::with_capacity(prepared.len());
        for entry in prepared {
            match sorted.last_mut() {
                Some(last) if last.0 == entry.0 => *last = entry,
                _ => sorted.push(entry),
            }
        }
        self.member_record_set_shape(xs, sid, &sorted, senv, st, depth)
    }

    fn member_record_set_shape(
        &mut self,
        xs: &Expr,
        sid: ShapeId,
        fields: &[(Sym, SpaceOperand<'_>)],
        senv: &LEnv,
        st: &St,
        depth: usize,
    ) -> Option<Expr> {
        if depth > MAX_SPACE_DEPTH {
            return None;
        }
        let shape = self.typing.shape(sid).clone();
        if let Shape::Union(arms) = &shape {
            return self.member_union_with(xs, arms, |this, payload, asid| {
                this.member_record_set_shape(payload, asid, fields, senv, st, depth + 1)
            });
        }
        if is_untyped_mv_only(&shape) {
            return Some(bool_lit(false));
        }
        self.member_record_set_with(xs, &shape, fields, |this, slot, _, fop| {
            Some(to_bool(this.member_space_operand(slot, fop, senv, st, depth + 1)))
        })
    }

    /// `xs \in S1 \X ... \X Sn` on HIR.
    #[allow(clippy::too_many_arguments)]
    fn member_times_hir(
        &mut self,
        xs: &Expr,
        sid: ShapeId,
        args: &[hir::Expr],
        senv: &LEnv,
        st: &St,
        depth: usize,
        binds: &mut Vec<(Temp, Expr)>,
    ) -> Option<Expr> {
        let mut ops = Vec::with_capacity(args.len());
        for a in args {
            ops.push(self.prepare_space_operand(a, senv, st, binds)?);
        }
        self.member_times_shape(xs, sid, &ops, senv, st, depth)
    }

    fn member_times_shape(
        &mut self,
        xs: &Expr,
        sid: ShapeId,
        ops: &[SpaceOperand<'_>],
        senv: &LEnv,
        st: &St,
        depth: usize,
    ) -> Option<Expr> {
        if depth > MAX_SPACE_DEPTH {
            return None;
        }
        let shape = self.typing.shape(sid).clone();
        if let Shape::Union(arms) = &shape {
            return self
                .member_union_with(xs, arms, |this, payload, asid| this.member_times_shape(payload, asid, ops, senv, st, depth + 1));
        }
        if is_untyped_mv_only(&shape) {
            return Some(bool_lit(false));
        }
        self.member_product_with(xs, &shape, ops, |this, slot, _, op| {
            Some(to_bool(this.member_space_operand(slot, op, senv, st, depth + 1)))
        })
    }

    /// `xs \in Seq(elem_set)` on HIR.
    #[allow(clippy::too_many_arguments)]
    fn member_seq_space_hir(
        &mut self,
        xs: &Expr,
        sid: ShapeId,
        elem_set: &hir::Expr,
        senv: &LEnv,
        st: &St,
        depth: usize,
        binds: &mut Vec<(Temp, Expr)>,
    ) -> Option<Expr> {
        let elem_op = self.prepare_space_operand(elem_set, senv, st, binds)?;
        self.member_seq_space_shape(xs, sid, &elem_op, senv, st, depth)
    }

    fn member_seq_space_shape(
        &mut self,
        xs: &Expr,
        sid: ShapeId,
        elem_op: &SpaceOperand<'_>,
        senv: &LEnv,
        st: &St,
        depth: usize,
    ) -> Option<Expr> {
        if depth > MAX_SPACE_DEPTH {
            return None;
        }
        let shape = self.typing.shape(sid).clone();
        if let Shape::Union(arms) = &shape {
            return self.member_union_with(xs, arms, |this, payload, asid| {
                this.member_seq_space_shape(payload, asid, elem_op, senv, st, depth + 1)
            });
        }
        if is_untyped_mv_only(&shape) {
            return Some(bool_lit(false));
        }
        self.member_seq_with(xs, &shape, |this, slot, _| Some(to_bool(this.member_space_operand(slot, elem_op, senv, st, depth + 1))))
    }

    /// `xs \in SUBSET base_set` on HIR.
    #[allow(clippy::too_many_arguments)]
    fn member_subset_space_hir(
        &mut self,
        xs: &Expr,
        sid: ShapeId,
        base_set: &hir::Expr,
        senv: &LEnv,
        st: &St,
        depth: usize,
        binds: &mut Vec<(Temp, Expr)>,
    ) -> Option<Expr> {
        let base_op = self.prepare_space_operand(base_set, senv, st, binds)?;
        self.member_subset_space_shape(xs, sid, &base_op, senv, st, depth)
    }

    fn member_subset_space_shape(
        &mut self,
        xs: &Expr,
        sid: ShapeId,
        base_op: &SpaceOperand<'_>,
        senv: &LEnv,
        st: &St,
        depth: usize,
    ) -> Option<Expr> {
        if depth > MAX_SPACE_DEPTH {
            return None;
        }
        let shape = self.typing.shape(sid).clone();
        if let Shape::Union(arms) = &shape {
            return self.member_union_with(xs, arms, |this, payload, asid| {
                this.member_subset_space_shape(payload, asid, base_op, senv, st, depth + 1)
            });
        }
        if !matches!(shape, Shape::Set { .. }) {
            return None;
        }
        let (src, ety) = self.typed_iter_in(xs.clone(), true);
        if !src.is_typed_source() {
            return None;
        }
        let e = self.iter_temp(ety, &src);
        let body = to_bool(self.member_space_operand(temp_ref(ety, e), base_op, senv, st, depth + 1));
        Some(Expr::new(Ty::Bool, ExprKind::Forall { bind: e, set: src, body }))
    }
}
