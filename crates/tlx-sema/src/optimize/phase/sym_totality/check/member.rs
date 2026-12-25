//! Finite enumerability and exact runtime membership precondition checks for
//! `TotalityChecker`.

use std::collections::BTreeMap;

use tlx_front::cfg::CfgValue;

use super::super::shape::*;
use super::super::{CheckEnv, ConstInfo, MvType, Shape, TotalityChecker, MAX_I32_U32};
use crate::{builtins::Builtin as B, hir::*};

impl<'a> TotalityChecker<'a> {
    /// Recursive finite enumerability + verified `<= i32::MAX` cardinality bound.
    /// Explicitly rejects `Nat`, `Int`, `STRING`, `Seq(S)`, `SUBSET Nat`, `SUBSET (1..31)`,
    /// and any set whose cardinality is not bounded by `i32::MAX`.
    pub(in crate::optimize::phase::sym_totality) fn check_enumerable_set(
        &self,
        s: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(Shape, u32)> {
        if *steps == 0 {
            return None;
        }
        match &*s.kind {
            ExprKind::Builtin { op: B::Nat | B::Int | B::StringSet | B::Seq, .. } => None,
            _ => match self.check_expr(s, allow_prime, in_prime, env, steps)? {
                Shape::Bottom => Some((Shape::Bottom, 0)),
                Shape::Set { elem, finite: true, max_card } => {
                    if !shape_self_comparable(&elem) || !shape_has_safe_set_cards(&elem, self.groups) {
                        return None;
                    }
                    let bound = tighten_card(max_card, shape_universe_size(&elem, self.groups))
                        .or_else(|| {
                            (self.allow_unbounded_seq_len
                                && matches!(
                                    &*s.kind,
                                    ExprKind::Builtin { op: B::DotDot, args }
                                        if args.len() == 2
                                            && matches!(&*args[0].kind, ExprKind::Num(1))
                                            && matches!(&*args[1].kind, ExprKind::Builtin { op: B::Len, args: la } if la.len() == 1)
                                ))
                            .then_some(MAX_I32_U32)
                        })
                        .filter(|&v| v <= MAX_I32_U32)?;
                    Some((*elem, bound))
                }
                _ => None,
            },
        }
    }

    /// Check a quantifier domain. `\E S \in SUBSET X` (or `\A`) enumerates the
    /// powerset lazily at run time, so the domain is enumerable whenever `X` is
    /// finite and the powerset's own cardinality — an over-approximation of the
    /// model, and the reason `check_enumerable_set` caps `SUBSET` results — is
    /// not required here. Value-position `SUBSET` keeps the exact guard, so
    /// `Cardinality(SUBSET X)` still refuses when `2^|X|` would overflow.
    pub(in crate::optimize::phase::sym_totality) fn check_quant_domain(
        &self,
        s: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(Shape, u32)> {
        if let ExprKind::Builtin { op: B::Subset, args } = &*s.kind {
            if let [base] = args.as_slice() {
                let (elem, _) = self.check_enumerable_set(base, allow_prime, in_prime, env, steps)?;
                return Some((Shape::Set { elem: Box::new(elem), finite: true, max_card: None }, MAX_I32_U32));
            }
        }
        self.check_enumerable_set(s, allow_prime, in_prime, env, steps)
    }

    /// Check `x \in S` membership with exact runtime preconditions for each set
    /// constructor (matching `tlx-value/src/ops/member.rs`).
    pub(super) fn check_membership(
        &self,
        val: &Shape,
        set: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        match &*set.kind {
            ExprKind::Builtin { op: B::Nat | B::Int, args } if args.is_empty() => shapes_comparable(val, &Shape::Int(None)),
            ExprKind::Builtin { op: B::StringSet, args } if args.is_empty() => {
                shapes_comparable(val, &Shape::Str { groups: self.str_groups_mask(), unmoved: None })
            }
            ExprKind::Builtin { op: B::Boolean, args } if args.is_empty() => shapes_comparable(val, &Shape::Bool),
            ExprKind::Builtin { op: B::Seq, args } if args.len() == 1 => {
                if !is_seq_or_untyped_model(val) || self.check_membership_domain_elem(&args[0], allow_prime, in_prime, env, steps).is_none()
                {
                    return false;
                }
                self.check_seq_set_member(val, &args[0], allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => {
                // `v \in SUBSET S` requires `v` to be a finitely enumerable Set with safe cardinality
                // (untyped model values and overflowing sets ERROR at runtime!).
                let Some(val_elem) = set_elem_of_shape_strict(val) else { return false };
                shape_has_safe_set_cards(val, self.groups) && self.check_membership(&val_elem, &args[0], allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::KSubset, args } if args.len() == 2 => {
                if self.check_expr(set, allow_prime, in_prime, env, steps).is_none() {
                    return false;
                }
                let Some(val_elem) = set_elem_of_shape_strict(val) else { return false };
                shape_has_safe_set_cards(val, self.groups) && self.check_membership(&val_elem, &args[1], allow_prime, in_prime, env, steps)
            }
            ExprKind::SetFilter { bound, .. } => {
                self.check_expr(set, allow_prime, in_prime, env, steps).is_some()
                    && shape_has_safe_set_cards(val, self.groups)
                    && self.check_membership(val, &bound.set, allow_prime, in_prime, env, steps)
            }
            ExprKind::FnSet { domain, range } => {
                if !is_fn_like_or_untyped_model(val) {
                    return false;
                }
                let Some((dom, _)) = self.check_enumerable_set(domain, allow_prime, in_prime, env, steps) else { return false };
                if self.check_membership_domain_elem(range, allow_prime, in_prime, env, steps).is_none() {
                    return false;
                }
                self.check_fn_set_member(val, (&dom, range), allow_prime, in_prime, env, steps)
            }
            ExprKind::RecordSet(fs) => {
                if !is_record_or_empty_tuple_or_untyped_model(val) {
                    return false;
                }
                let mut sorted: BTreeMap<&str, &Expr> = BTreeMap::new();
                for (name, s) in fs {
                    if self.check_membership_domain_elem(s, allow_prime, in_prime, env, steps).is_none() {
                        return false;
                    }
                    sorted.insert(name.as_ref(), s);
                }
                self.check_record_set_member(val, &sorted, allow_prime, in_prime, env, steps)
            }
            ExprKind::If { cond, then, els } => {
                if !self.check_form(cond, allow_prime, in_prime, env, steps) {
                    return false;
                }
                let mut t_env = env.clone();
                if !self.apply_fact_checked(cond, true, in_prime, &mut t_env, steps)
                    || !self.check_membership(val, then, allow_prime, in_prime, &t_env, steps)
                {
                    return false;
                }
                let mut e_env = env.clone();
                self.apply_fact_checked(cond, false, in_prime, &mut e_env, steps)
                    && self.check_membership(val, els, allow_prime, in_prime, &e_env, steps)
            }
            ExprKind::Case { arms, other } => {
                let Some(o) = other else { return false };
                arms.iter().all(|(c, b)| {
                    self.check_form(c, allow_prime, in_prime, env, steps)
                        && self.check_membership(val, b, allow_prime, in_prime, env, steps)
                }) && self.check_membership(val, o, allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => {
                self.check_membership(val, &args[0], allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
                // Eager union construction requires comparable element shapes across both operands.
                let Some(ea) = self.check_membership_domain_elem(&args[0], allow_prime, in_prime, env, steps) else {
                    return false;
                };
                let Some(eb) = self.check_membership_domain_elem(&args[1], allow_prime, in_prime, env, steps) else {
                    return false;
                };
                if !shapes_comparable(&ea, &eb) {
                    return false;
                }
                self.check_membership(val, &args[0], allow_prime, in_prime, env, steps)
                    && self.check_membership(val, &args[1], allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::Cap | B::SetMinus, args } if args.len() == 2 => {
                self.check_expr(set, allow_prime, in_prime, env, steps).is_some()
                    && shape_has_safe_set_cards(val, self.groups)
                    && self.check_membership(val, &args[0], allow_prime, in_prime, env, steps)
                    && self.check_membership(val, &args[1], allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::Times, args } if args.len() >= 2 => {
                if !is_tuple_or_untyped_model(val) {
                    return false;
                }
                for a in args {
                    if self.check_membership_domain_elem(a, allow_prime, in_prime, env, steps).is_none() {
                        return false;
                    }
                }
                self.check_times_set_member(val, args, allow_prime, in_prime, env, steps)
            }
            _ => {
                // Only truly materialized sets (explicit enumerations, intervals, literal cfg sets,
                // and completed pre-state variables normalized by `to_state`) skip lazy-set
                // membership checks; freshly bound `Init` variables (`bound_vars == Some((false, _))`),
                // primed `Next` variables, `UNION`, `DOMAIN`, `Const(Subst)`, `Local`, and computed
                // expressions may still hold lazy sets during enumeration.
                let is_materialized = match &*set.kind {
                    ExprKind::SetEnum(_) | ExprKind::SetMap { .. } | ExprKind::Builtin { op: B::DotDot | B::Boolean, .. } => true,
                    ExprKind::Const(c) => matches!(self.consts.get(c), Some(ConstInfo::Value(_))),
                    ExprKind::CfgLiteral(v) => matches!(&**v, CfgValue::Set(_)),
                    ExprKind::Local(l) if env.materialized_locals.contains(l) => true,
                    _ if !in_prime && !matches!(env.bound_vars, Some((false, _))) && is_prestate_var_projection(set) => true,
                    _ => self.const_oracle.is_some_and(|o| o.is_materialized_closed(set)),
                };
                match self.check_enumerable_set(set, allow_prime, in_prime, env, steps) {
                    Some((elem, _)) => {
                        if !is_materialized
                            && (shape_may_contain_lazy_strict(&elem) || !shape_safe_for_lazy_membership(val, &elem, self.groups))
                        {
                            return false;
                        }
                        shapes_comparable(val, &elem) && shape_has_safe_set_cards(val, self.groups)
                    }
                    None => false,
                }
            }
        }
    }

    fn check_seq_set_member(
        &self,
        val: &Shape,
        range_expr: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        match val {
            Shape::Bottom | Shape::Model { mv_type: MvType::Untyped, .. } => true,
            Shape::Tuple(ts) => ts.iter().all(|t| self.check_membership(t, range_expr, allow_prime, in_prime, env, steps)),
            Shape::Seq { elem, .. } => self.check_membership(elem, range_expr, allow_prime, in_prime, env, steps),
            Shape::Union(us) if !us.is_empty() => {
                us.iter().all(|u| self.check_seq_set_member(u, range_expr, allow_prime, in_prime, env, steps))
            }
            _ => false,
        }
    }

    fn check_fn_set_member(
        &self,
        val: &Shape,
        (dom, range_expr): (&Shape, &Expr),
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        match val {
            Shape::Bottom | Shape::Model { mv_type: MvType::Untyped, .. } => true,
            Shape::Union(us) if !us.is_empty() => {
                us.iter().all(|u| self.check_fn_set_member(u, (dom, range_expr), allow_prime, in_prime, env, steps))
            }
            _ => {
                let Some((vdom, vrng, _)) = fn_dom_range(val) else { return false };
                shapes_comparable(&vdom, dom)
                    && shape_has_safe_set_cards(&vdom, self.groups)
                    && shape_has_safe_set_cards(dom, self.groups)
                    && self.check_membership(&vrng, range_expr, allow_prime, in_prime, env, steps)
            }
        }
    }

    fn check_times_set_member(
        &self,
        val: &Shape,
        factors: &[Expr],
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        match val {
            Shape::Bottom | Shape::Model { mv_type: MvType::Untyped, .. } => true,
            Shape::Tuple(ts) => {
                ts.len() != factors.len()
                    || ts.iter().zip(factors).all(|(t, f)| self.check_membership(t, f, allow_prime, in_prime, env, steps))
            }
            Shape::Union(us) if !us.is_empty() => {
                us.iter().all(|u| self.check_times_set_member(u, factors, allow_prime, in_prime, env, steps))
            }
            _ => false,
        }
    }

    /// Check `val \in [f1 : S1, ...]` in exact runtime field order (`member.rs:138-148`):
    /// when field counts match, the runtime evaluates `member(r[k], S[k])` for every
    /// matching prefix field before stopping at the first differing field name.
    fn check_record_set_member(
        &self,
        val: &Shape,
        sorted_fields: &BTreeMap<&str, &Expr>,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        match val {
            Shape::Bottom | Shape::Model { mv_type: MvType::Untyped, .. } => true,
            Shape::Tuple(ts) => ts.is_empty(),
            Shape::Union(us) if !us.is_empty() => {
                us.iter().all(|u| self.check_record_set_member(u, sorted_fields, allow_prime, in_prime, env, steps))
            }
            Shape::Record(r) => {
                if r.len() != sorted_fields.len() {
                    return true;
                }
                // Runtime records iterate `Sym`s in intern order, so any shared field may be
                // checked before a differing field name is reached.
                for (name, v_shape) in r.iter() {
                    if let Some(&s_expr) = sorted_fields.get(name.as_ref()) {
                        if !self.check_membership(v_shape, s_expr, allow_prime, in_prime, env, steps) {
                            return false;
                        }
                    }
                }
                true
            }
            _ => false,
        }
    }

    fn check_membership_domain_elem(
        &self,
        set: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        match &*set.kind {
            ExprKind::Builtin { op: B::Nat, args } if args.is_empty() => Some(Shape::Int(Some((0, i32::MAX)))),
            ExprKind::Builtin { op: B::Int, args } if args.is_empty() => Some(Shape::Int(None)),
            ExprKind::Builtin { op: B::StringSet, args } if args.is_empty() => {
                Some(Shape::Str { groups: self.str_groups_mask(), unmoved: None })
            }
            ExprKind::Builtin { op: B::Boolean, args } if args.is_empty() => Some(Shape::Bool),
            ExprKind::Builtin { op: B::Seq, args } if args.len() == 1 => {
                let elem = self.check_membership_domain_elem(&args[0], allow_prime, in_prime, env, steps)?;
                Some(Shape::Seq { elem: Box::new(elem), min_len: 0, max_len: None })
            }
            ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => {
                let finite = self.check_enumerable_set(&args[0], allow_prime, in_prime, env, steps).is_some();
                let elem = self.check_membership_domain_elem(&args[0], allow_prime, in_prime, env, steps)?;
                Some(Shape::Set { elem: Box::new(elem), finite, max_card: None })
            }
            ExprKind::FnSet { domain, range } => {
                let (dom, _) = self.check_enumerable_set(domain, allow_prime, in_prime, env, steps)?;
                let rng = self.check_membership_domain_elem(range, allow_prime, in_prime, env, steps)?;
                Some(Shape::Func { dom: Box::new(dom), exact_dom: false, range: Box::new(rng), max_dom: None })
            }
            ExprKind::RecordSet(fs) => {
                let mut map = BTreeMap::new();
                for (name, s) in fs {
                    map.insert(name.clone(), self.check_membership_domain_elem(s, allow_prime, in_prime, env, steps)?);
                }
                Some(Shape::record(map))
            }
            ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
                let a = self.check_membership_domain_elem(&args[0], allow_prime, in_prime, env, steps)?;
                let b = self.check_membership_domain_elem(&args[1], allow_prime, in_prime, env, steps)?;
                if !shapes_comparable(&a, &b) {
                    return None;
                }
                Some(join_shape(&a, &b))
            }
            ExprKind::Builtin { op: B::Times, args } if args.len() >= 2 => {
                let mut parts = Vec::with_capacity(args.len());
                for a in args {
                    parts.push(self.check_membership_domain_elem(a, allow_prime, in_prime, env, steps)?);
                }
                Some(Shape::tuple(parts))
            }
            _ => self.check_enumerable_set(set, allow_prime, in_prime, env, steps).map(|(elem, _)| elem),
        }
    }
}

fn is_prestate_var_projection(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Var(_) => true,
        ExprKind::Field { record, .. } => is_prestate_var_projection(record),
        ExprKind::FnApp { func, .. } => is_prestate_var_projection(func),
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => is_prestate_var_projection(&args[0]),
        _ => false,
    }
}
