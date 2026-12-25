//! Post-conjunct primed bound clamping for `TotalityChecker` fixed-point shape
//! inference.
//!
//! When a primed `And(es)` transition formula contains both state-variable
//! assignments and direct or universally quantified bounds on primed variables
//! (e.g., `(IncAge \/ TickPause) /\ (\A m \in inTransit' : m.age <= DELTA)`),
//! every transition satisfying `And(es)` must satisfy all conjuncts in `es`.
//! Clamping `And(es)`'s local `sub_out` before joining into the outer `out`
//! preserves soundness across `Or` branches and is re-executed identically by
//! `verify_post_fixpoint`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::super::narrow::{expr_mentions_free_at, flip_cmp, negate_cmp};
use super::super::shape::*;
use super::super::{CheckEnv, Shape, TotalityChecker, MAX_I32_U32};
use crate::optimize::phase::hir_util::{mentions_any_local, mentions_prime_or_unchanged};
use crate::{builtins::Builtin as B, hir::*};

const MAX_CONJUNCT_DEPTH: usize = 16;
const MAX_POST_CONJUNCTS: usize = 256;
const MAX_THRESHOLD_DEPTH: usize = 64;
const MAX_THRESHOLD_NODES: usize = 4096;
const MAX_INT_THRESHOLDS: usize = 128;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ClampTarget {
    /// Direct primed scalar variable: `v'`.
    Var(VarId),
    /// Every element of a primed function, sequence, or tuple: `\A i \in S : v'[i]`.
    FnElem(VarId),
    /// A record field of every element of a primed function, sequence, or tuple:
    /// `\A i \in S : v'[i].field`.
    FnElemRecordField(VarId, Arc<str>),
    /// Every element of a primed set of integers: `\A x \in v' : x`.
    SetElem(VarId),
    /// A record field of every element of a primed set of records: `\A m \in v' : m.field`.
    SetRecordField(VarId, Arc<str>),
}

/// Accumulated integer bounds derived from post-state conjuncts.
/// Uses `i64` endpoints to avoid `i32::MIN - 1` / `i32::MAX + 1` overflow on
/// strict inequalities (`<`, `>`), converting back to `i32` only when applying
/// to an existing `Shape::Int`.
#[derive(Clone, Copy, Default)]
struct IntConstraint {
    lo: Option<i64>,
    hi: Option<i64>,
    unsat: bool,
}

impl IntConstraint {
    fn from_cmp(op: B, (k_lo, k_hi): (i32, i32)) -> Option<Self> {
        match op {
            B::Le => Some(Self { lo: None, hi: Some(i64::from(k_hi)), unsat: false }),
            B::Lt => Some(Self { lo: None, hi: Some(i64::from(k_hi) - 1), unsat: false }),
            B::Ge => Some(Self { lo: Some(i64::from(k_lo)), hi: None, unsat: false }),
            B::Gt => Some(Self { lo: Some(i64::from(k_lo) + 1), hi: None, unsat: false }),
            B::Eq => Some(Self { lo: Some(i64::from(k_lo)), hi: Some(i64::from(k_hi)), unsat: false }),
            _ => None,
        }
    }

    fn from_interval(lo: i32, hi: i32) -> Self {
        if lo > hi {
            Self { lo: None, hi: None, unsat: true }
        } else {
            Self { lo: Some(i64::from(lo)), hi: Some(i64::from(hi)), unsat: false }
        }
    }

    fn unsat() -> Self {
        Self { lo: None, hi: None, unsat: true }
    }

    fn intersect(&mut self, other: Self) {
        self.unsat |= other.unsat;
        self.lo = match (self.lo, other.lo) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        };
        self.hi = match (self.hi, other.hi) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        if let (Some(l), Some(h)) = (self.lo, self.hi) {
            if l > h {
                self.unsat = true;
            }
        }
    }

    /// Soundly clamp ONLY an already-proven `Shape::Int(_)`. Never narrows
    /// `Shape::Top` or mixed `Shape::Union([Int, NonInt])` so type errors on
    /// non-integer values remain visible to `TotalityChecker::check_form`.
    fn apply(self, cur: &Shape) -> Option<Shape> {
        match cur {
            Shape::Int(Some((clo, chi))) => {
                if self.unsat {
                    return Some(Shape::Bottom);
                }
                let nlo = self.lo.map_or(i64::from(*clo), |l| i64::from(*clo).max(l));
                let nhi = self.hi.map_or(i64::from(*chi), |h| i64::from(*chi).min(h));
                if nlo <= nhi {
                    Some(Shape::Int(Some((i32::try_from(nlo).ok()?, i32::try_from(nhi).ok()?))))
                } else {
                    Some(Shape::Bottom)
                }
            }
            Shape::Int(None) => {
                if self.unsat {
                    return Some(Shape::Bottom);
                }
                match (self.lo, self.hi) {
                    (Some(l), Some(h)) if l > h => Some(Shape::Bottom),
                    (Some(l), Some(h)) => Some(Shape::Int(Some((i32::try_from(l).ok()?, i32::try_from(h).ok()?)))),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

/// Fast, allocation-free check for whether any top-level conjunct in `es` may
/// contribute a primed post-state bound, letting ordinary `And` nodes skip
/// allocating a local `sub_out`.
pub(super) fn has_post_primed_constraint(es: &[Expr]) -> bool {
    let mut budget = MAX_POST_CONJUNCTS;
    es.iter().any(|e| conjunct_may_clamp_primed(e, 0, &mut budget))
}

fn conjunct_may_clamp_primed(e: &Expr, depth: usize, budget: &mut usize) -> bool {
    if depth >= MAX_CONJUNCT_DEPTH || *budget == 0 {
        return false;
    }
    *budget -= 1;
    let inner = peel_singleton_connectives(e);
    match &*inner.kind {
        ExprKind::And(items) => items.iter().any(|x| conjunct_may_clamp_primed(x, depth + 1, budget)),
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } if bounds.len() == 1 => {
            let BoundVars::Many(ids) = &bounds[0].vars else { return false };
            let [local] = ids.as_slice() else { return false };
            if target_var(peel_singleton_connectives(&bounds[0].set), true).is_some() {
                return true;
            }
            body_has_fn_elem_bound(body, *local, 0, budget)
        }
        _ => is_direct_primed_bound(inner),
    }
}

fn body_has_fn_elem_bound(e: &Expr, local: LocalId, depth: usize, budget: &mut usize) -> bool {
    if depth >= MAX_CONJUNCT_DEPTH || *budget == 0 {
        return false;
    }
    *budget -= 1;
    let inner = peel_singleton_connectives(e);
    match &*inner.kind {
        ExprKind::And(items) => items.iter().any(|x| body_has_fn_elem_bound(x, local, depth + 1, budget)),
        _ => {
            let (expr, negated) = peel_not(inner);
            match &*expr.kind {
                ExprKind::Builtin { op: B::Lt | B::Le | B::Gt | B::Ge | B::Eq, args } if args.len() == 2 => {
                    is_primed_fn_elem_place(&args[0], local) || is_primed_fn_elem_place(&args[1], local)
                }
                ExprKind::Builtin { op: B::In, args } if !negated && args.len() == 2 => is_primed_fn_elem_place(&args[0], local),
                _ => false,
            }
        }
    }
}

fn is_direct_primed_bound(e: &Expr) -> bool {
    let (expr, negated) = peel_not(e);
    match &*expr.kind {
        ExprKind::Builtin { op: B::Lt | B::Le | B::Gt | B::Ge, args } if args.len() == 2 => {
            target_var(peel_singleton_connectives(&args[0]), true).is_some()
                || target_var(peel_singleton_connectives(&args[1]), true).is_some()
        }
        ExprKind::Builtin { op: B::In, args } if !negated && args.len() == 2 => {
            target_var(peel_singleton_connectives(&args[0]), true).is_some()
        }
        _ => false,
    }
}

fn is_local(e: &Expr, id: LocalId) -> bool {
    matches!(&*peel_singleton_connectives(e).kind, ExprKind::Local(l) if *l == id)
}

fn match_primed_fn_app(e: &Expr, local: LocalId) -> Option<VarId> {
    let ExprKind::FnApp { func, args } = &*peel_singleton_connectives(e).kind else { return None };
    let [arg] = args.as_slice() else { return None };
    if !is_local(arg, local) {
        return None;
    }
    target_var(peel_singleton_connectives(func), true)
}

fn is_primed_fn_elem_place(e: &Expr, local: LocalId) -> bool {
    match_fn_elem_target(e, local).is_some()
}

fn peel_not(e: &Expr) -> (&Expr, bool) {
    let mut cur = peel_singleton_connectives(e);
    let mut neg = false;
    while let ExprKind::Builtin { op: B::Not, args } = &*cur.kind {
        if args.len() == 1 {
            neg = !neg;
            cur = peel_singleton_connectives(&args[0]);
        } else {
            break;
        }
    }
    (cur, neg)
}

fn flatten_and_conjuncts<'a>(e: &'a Expr, depth: usize, out: &mut Vec<&'a Expr>) {
    if depth >= MAX_CONJUNCT_DEPTH || out.len() >= MAX_POST_CONJUNCTS {
        return;
    }
    let inner = peel_singleton_connectives(e);
    match &*inner.kind {
        ExprKind::And(items) => {
            for item in items {
                flatten_and_conjuncts(item, depth + 1, out);
            }
        }
        _ => out.push(inner),
    }
}

/// Clamp `field` inside a `Shape::Record` or a homogeneous `Shape::Union` of
/// `Shape::Record`s. Aborts (`None`) if any union member is not a record or
/// lacks a `Shape::Int(_)` `field`, preserving potential runtime errors.
fn clamp_record_or_union_field(elem: &Shape, field: &str, constraint: IntConstraint) -> Option<Shape> {
    match elem {
        Shape::Record(fs) => {
            let fval = fs.get(field)?;
            let clamped = constraint.apply(fval)?;
            if matches!(clamped, Shape::Bottom) {
                return Some(Shape::Bottom);
            }
            if &clamped == fval {
                return Some(elem.clone());
            }
            let mut next = (**fs).clone();
            next.insert(Arc::from(field), clamped);
            Some(Shape::record(next))
        }
        Shape::Union(us) if !us.is_empty() => {
            let mut kept = Vec::with_capacity(us.len());
            for u in us.iter() {
                let Shape::Record(fs) = u else { return None };
                let fval = fs.get(field)?;
                let clamped = constraint.apply(fval)?;
                if !matches!(clamped, Shape::Bottom) {
                    let mut next = (**fs).clone();
                    next.insert(Arc::from(field), clamped);
                    kept.push(Shape::record(next));
                }
            }
            match kept.len() {
                0 => Some(Shape::Bottom),
                1 => Some(kept.pop().unwrap()),
                _ => {
                    kept.sort();
                    Some(Shape::union(kept))
                }
            }
        }
        _ => None,
    }
}

impl<'a> TotalityChecker<'a> {
    /// Collect sorted candidate integer thresholds from comparisons and intervals
    /// in `next` for threshold widening during `run_next_fixpoint`. Every widened
    /// candidate is re-verified in subsequent iterations and `verify_post_fixpoint`.
    pub(super) fn collect_int_thresholds(&self, next: &Expr, init_shapes: &[Shape]) -> Vec<i32> {
        let mut out = BTreeSet::new();
        let mut budget = MAX_THRESHOLD_NODES;
        self.collect_int_thresholds_rec(next, init_shapes, 0, &mut budget, &mut out);
        out.into_iter().collect()
    }

    fn collect_int_thresholds_rec(&self, e: &Expr, init_shapes: &[Shape], depth: usize, budget: &mut usize, out: &mut BTreeSet<i32>) {
        if depth >= MAX_THRESHOLD_DEPTH || *budget == 0 || out.len() >= MAX_INT_THRESHOLDS {
            return;
        }
        *budget -= 1;
        match &*e.kind {
            ExprKind::Builtin { op: op @ (B::Lt | B::Le | B::Gt | B::Ge | B::Eq | B::DotDot), args } if args.len() == 2 => {
                let strict = matches!(op, B::Lt | B::Gt);
                for arg in args {
                    self.record_expr_thresholds(arg, strict, init_shapes, out);
                }
            }
            _ => {}
        }
        crate::visit::children(e, &mut |child| {
            self.collect_int_thresholds_rec(child, init_shapes, depth + 1, budget, out);
        });
    }

    fn record_expr_thresholds(&self, arg: &Expr, strict: bool, init_shapes: &[Shape], out: &mut BTreeSet<i32>) {
        if out.len() >= MAX_INT_THRESHOLDS || mentions_prime_or_unchanged(arg) || mentions_any_local(arg) || expr_mentions_free_at(arg) {
            return;
        }
        let mut steps = 200;
        let sh = self.infer_expr(arg, false, init_shapes, &CheckEnv::default(), &mut steps);
        let Shape::Int(Some((lo, hi))) = sh else { return };
        let candidates = if strict { [Some(lo), Some(hi), lo.checked_add(1), hi.checked_sub(1)] } else { [Some(lo), Some(hi), None, None] };
        for v in candidates.into_iter().flatten() {
            if out.len() < MAX_INT_THRESHOLDS {
                out.insert(v);
            }
        }
    }

    /// Narrow existing candidate primed variable overrides in `env.var_overrides`
    /// after a checked positive `\A` guard (e.g., `\A m \in inTransit' : m.age <= DELTA`
    /// or `\A i \in Proc : procPause'[i] <= PHI`) executes during `check_action_formula`.
    pub(in crate::optimize::phase::sym_totality) fn narrow_primed_overrides_from_forall(
        &self,
        cond: &Expr,
        vars: &[Shape],
        env: &mut CheckEnv,
    ) {
        let mut primed_vars: Vec<(VarId, bool)> = Vec::new();
        let mut shapes = vec![Shape::Bottom; self.program.vars.len()];
        for (&(v, primed), sh) in &env.var_overrides {
            if primed {
                primed_vars.push((v, !matches!(sh, Shape::Bottom)));
                shapes[v.idx()] = sh.clone();
            }
        }
        if primed_vars.is_empty() {
            return;
        }
        let mut steps = 2000;
        let mut constraints = BTreeMap::new();
        self.collect_post_constraint(cond, vars, env, &shapes, &mut constraints, &mut steps);
        if steps == 0 || self.inference_work.exceeded() || constraints.is_empty() {
            return;
        }
        for (target, constraint) in constraints {
            self.apply_post_constraint(target, constraint, &mut shapes);
        }
        for (v, was_non_bottom) in primed_vars {
            let next_sh = &shapes[v.idx()];
            if was_non_bottom && matches!(next_sh, Shape::Bottom) {
                env.unreachable = true;
            } else {
                env.bind_var_override(v, true, next_sh.clone());
            }
        }
    }

    pub(super) fn clamp_primed_post_constraints(
        &self,
        es: &[Expr],
        vars: &[Shape],
        env: &CheckEnv,
        sub_out: &mut [Shape],
        steps: &mut usize,
    ) {
        let mut conjuncts = Vec::new();
        for item in es {
            flatten_and_conjuncts(item, 0, &mut conjuncts);
        }
        let mut constraints: BTreeMap<ClampTarget, IntConstraint> = BTreeMap::new();
        for c in conjuncts {
            if *steps == 0 || !self.inference_work.step() {
                *steps = 0;
                return;
            }
            *steps -= 1;
            self.collect_post_constraint(c, vars, env, sub_out, &mut constraints, steps);
            if *steps == 0 || self.inference_work.exceeded() {
                *steps = 0;
                return;
            }
        }
        for (target, constraint) in constraints {
            self.apply_post_constraint(target, constraint, sub_out);
        }
    }

    fn collect_post_constraint(
        &self,
        c: &Expr,
        vars: &[Shape],
        env: &CheckEnv,
        sub_out: &[Shape],
        out: &mut BTreeMap<ClampTarget, IntConstraint>,
        steps: &mut usize,
    ) {
        if let ExprKind::Quant { kind: QuantKind::Forall, bounds, body } = &*c.kind {
            if bounds.len() != 1 {
                return;
            }
            let BoundVars::Many(ids) = &bounds[0].vars else { return };
            let [local] = ids.as_slice() else { return };
            let set = peel_singleton_connectives(&bounds[0].set);
            let mut body_conjuncts = Vec::new();
            flatten_and_conjuncts(body, 0, &mut body_conjuncts);
            if let Some(v) = target_var(set, true) {
                for bc in body_conjuncts {
                    if *steps == 0 || !self.inference_work.step() {
                        *steps = 0;
                        return;
                    }
                    *steps -= 1;
                    self.extract_int_constraint(bc, Some(*local), &|e| match_set_elem_target(e, v, *local), vars, env, out, steps);
                }
            } else {
                for bc in body_conjuncts {
                    if *steps == 0 || !self.inference_work.step() {
                        *steps = 0;
                        return;
                    }
                    *steps -= 1;
                    self.extract_fn_elem_constraint(bc, set, *local, vars, env, sub_out, out, steps);
                    if *steps == 0 || self.inference_work.exceeded() {
                        *steps = 0;
                        return;
                    }
                }
            }
            return;
        }
        self.extract_int_constraint(
            c,
            None,
            &|e| target_var(peel_singleton_connectives(e), true).map(ClampTarget::Var),
            vars,
            env,
            out,
            steps,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_fn_elem_constraint(
        &self,
        bc: &Expr,
        set: &Expr,
        local: LocalId,
        vars: &[Shape],
        env: &CheckEnv,
        sub_out: &[Shape],
        out: &mut BTreeMap<ClampTarget, IntConstraint>,
        steps: &mut usize,
    ) {
        let mut raw = BTreeMap::new();
        self.extract_int_constraint(bc, Some(local), &|e| match_fn_elem_target(e, local), vars, env, &mut raw, steps);
        if *steps == 0 || self.inference_work.exceeded() {
            return;
        }
        for (target, constraint) in raw {
            let v = match &target {
                ClampTarget::FnElem(v) | ClampTarget::FnElemRecordField(v, _) => *v,
                _ => continue,
            };
            if self.set_covers_fn_domain(set, v, &sub_out[v.idx()], vars, env, steps) {
                out.entry(target).or_default().intersect(constraint);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_int_constraint<T: Ord>(
        &self,
        e: &Expr,
        forbidden_local: Option<LocalId>,
        match_target: &dyn Fn(&Expr) -> Option<T>,
        vars: &[Shape],
        env: &CheckEnv,
        out: &mut BTreeMap<T, IntConstraint>,
        steps: &mut usize,
    ) {
        let (inner, negated) = peel_not(e);
        match &*inner.kind {
            ExprKind::Builtin { op: op @ (B::Lt | B::Le | B::Gt | B::Ge | B::Eq), args } if args.len() == 2 => {
                let eff_op = if negated { negate_cmp(*op) } else { *op };
                if let Some(target) = match_target(&args[0]) {
                    if let Some(c) = self.eval_bound_expr(&args[1], eff_op, forbidden_local, vars, env, steps) {
                        out.entry(target).or_default().intersect(c);
                    }
                } else if let Some(target) = match_target(&args[1]) {
                    if let Some(c) = self.eval_bound_expr(&args[0], flip_cmp(eff_op), forbidden_local, vars, env, steps) {
                        out.entry(target).or_default().intersect(c);
                    }
                }
            }
            ExprKind::Builtin { op: B::In, args } if !negated && args.len() == 2 => {
                let Some(target) = match_target(&args[0]) else { return };
                let set_expr = peel_singleton_connectives(&args[1]);
                if mentions_prime_or_unchanged(set_expr)
                    || expr_mentions_free_at(set_expr)
                    || forbidden_local.is_some_and(|l| mentions_local(set_expr, l))
                {
                    return;
                }
                let (elem, finite, _) = self.infer_set_info(set_expr, false, vars, env, steps);
                if *steps == 0 || self.inference_work.exceeded() || !finite {
                    return;
                }
                let constraint = match elem {
                    Shape::Int(Some((lo, hi))) => IntConstraint::from_interval(lo, hi),
                    Shape::Bottom => IntConstraint::unsat(),
                    _ => return,
                };
                out.entry(target).or_default().intersect(constraint);
            }
            _ => {}
        }
    }

    fn eval_bound_expr(
        &self,
        bound: &Expr,
        op: B,
        forbidden_local: Option<LocalId>,
        vars: &[Shape],
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<IntConstraint> {
        let bound = peel_singleton_connectives(bound);
        if mentions_prime_or_unchanged(bound) || expr_mentions_free_at(bound) || forbidden_local.is_some_and(|l| mentions_local(bound, l)) {
            return None;
        }
        let sh = self.infer_expr(bound, false, vars, env, steps);
        if *steps == 0 || self.inference_work.exceeded() {
            return None;
        }
        let Shape::Int(Some(bounds)) = sh else { return None };
        IntConstraint::from_cmp(op, bounds)
    }

    fn set_covers_fn_domain(&self, set: &Expr, v: VarId, var_shape: &Shape, vars: &[Shape], env: &CheckEnv, steps: &mut usize) -> bool {
        if let ExprKind::Builtin { op: B::Domain, args } = &*set.kind {
            if args.len() == 1 && target_var(peel_singleton_connectives(&args[0]), true) == Some(v) {
                return matches!(var_shape, Shape::Func { .. } | Shape::Seq { .. } | Shape::Tuple(_));
            }
        }
        if mentions_prime_or_unchanged(set) || expr_mentions_free_at(set) || !self.is_exact_static_set(set) {
            return false;
        }
        let set_elem = self.infer_set_elem(set, false, vars, env, steps);
        if *steps == 0 || self.inference_work.exceeded() {
            return false;
        }
        match var_shape {
            Shape::Func { dom, exact_dom: true, .. } => shape_in_exact_domain(dom, &set_elem),
            Shape::Tuple(ts) => {
                ts.is_empty() || matches!(set_elem, Shape::Int(Some((lo, hi))) if lo <= 1 && i64::from(hi) >= ts.len() as i64)
            }
            Shape::Seq { max_len: Some(max_len), .. } => {
                *max_len == 0 || matches!(set_elem, Shape::Int(Some((lo, hi))) if lo <= 1 && i64::from(hi) >= i64::from(*max_len))
            }
            _ => false,
        }
    }

    fn apply_post_constraint(&self, target: ClampTarget, constraint: IntConstraint, sub_out: &mut [Shape]) {
        match target {
            ClampTarget::Var(v) => {
                if let Some(clamped) = constraint.apply(&sub_out[v.idx()]) {
                    sub_out[v.idx()] = clamped;
                }
            }
            ClampTarget::FnElem(v) => {
                if let Some(updated) = self.clamp_fn_container(&sub_out[v.idx()], &|s| constraint.apply(s)) {
                    sub_out[v.idx()] = updated;
                }
            }
            ClampTarget::FnElemRecordField(v, field) => {
                if let Some(updated) = self.clamp_fn_container(&sub_out[v.idx()], &|s| clamp_record_or_union_field(s, &field, constraint)) {
                    sub_out[v.idx()] = updated;
                }
            }
            ClampTarget::SetElem(v) => {
                if let Shape::Set { elem, finite, max_card } = &sub_out[v.idx()] {
                    if let Some(new_elem) = constraint.apply(elem) {
                        let new_card = if *finite {
                            tighten_card(*max_card, shape_universe_size(&new_elem, self.groups)).filter(|&c| c <= MAX_I32_U32)
                        } else {
                            None
                        };
                        sub_out[v.idx()] = Shape::Set { elem: Box::new(new_elem), finite: *finite, max_card: new_card };
                    }
                }
            }
            ClampTarget::SetRecordField(v, field) => {
                if let Shape::Set { elem, finite, max_card } = &sub_out[v.idx()] {
                    if let Some(new_elem) = clamp_record_or_union_field(elem, &field, constraint) {
                        let new_card = if *finite {
                            tighten_card(*max_card, shape_universe_size(&new_elem, self.groups)).filter(|&c| c <= MAX_I32_U32)
                        } else {
                            None
                        };
                        sub_out[v.idx()] = Shape::Set { elem: Box::new(new_elem), finite: *finite, max_card: new_card };
                    }
                }
            }
        }
    }

    fn clamp_fn_container(&self, container: &Shape, clamp_elem: &dyn Fn(&Shape) -> Option<Shape>) -> Option<Shape> {
        match container {
            Shape::Func { dom, exact_dom, range, max_dom } => {
                let new_range = clamp_elem(range)?;
                if matches!(new_range, Shape::Bottom) {
                    if *exact_dom && shape_provably_nonempty(dom, self.groups) {
                        Some(Shape::Bottom)
                    } else {
                        Some(Shape::Func {
                            dom: Box::new(Shape::Bottom),
                            exact_dom: false,
                            range: Box::new(Shape::Bottom),
                            max_dom: Some(0),
                        })
                    }
                } else {
                    Some(Shape::Func { dom: dom.clone(), exact_dom: *exact_dom, range: Box::new(new_range), max_dom: *max_dom })
                }
            }
            Shape::Seq { elem, min_len, max_len } => {
                let new_elem = clamp_elem(elem)?;
                if matches!(new_elem, Shape::Bottom) {
                    if *min_len > 0 {
                        Some(Shape::Bottom)
                    } else {
                        Some(Shape::Seq { elem: Box::new(Shape::Bottom), min_len: 0, max_len: Some(0) })
                    }
                } else {
                    Some(Shape::Seq { elem: Box::new(new_elem), min_len: *min_len, max_len: *max_len })
                }
            }
            Shape::Tuple(ts) if !ts.is_empty() => {
                let mut next = Vec::with_capacity(ts.len());
                for t in ts.iter() {
                    let clamped = clamp_elem(t)?;
                    if matches!(clamped, Shape::Bottom) {
                        return Some(Shape::Bottom);
                    }
                    next.push(clamped);
                }
                Some(Shape::tuple(next))
            }
            _ => None,
        }
    }
}

fn match_set_elem_target(e: &Expr, v: VarId, local: LocalId) -> Option<ClampTarget> {
    let inner = peel_singleton_connectives(e);
    if is_local(inner, local) {
        return Some(ClampTarget::SetElem(v));
    }
    match &*inner.kind {
        ExprKind::Field { record, field } if is_local(record, local) => Some(ClampTarget::SetRecordField(v, field.clone())),
        ExprKind::FnApp { func, args } if args.len() == 1 && is_local(func, local) => match &*peel_singleton_connectives(&args[0]).kind {
            ExprKind::Str(field) => Some(ClampTarget::SetRecordField(v, field.clone())),
            _ => None,
        },
        _ => None,
    }
}

fn match_fn_elem_target(e: &Expr, local: LocalId) -> Option<ClampTarget> {
    let inner = peel_singleton_connectives(e);
    if let Some(v) = match_primed_fn_app(inner, local) {
        return Some(ClampTarget::FnElem(v));
    }
    match &*inner.kind {
        ExprKind::Field { record, field } => match_primed_fn_app(record, local).map(|v| ClampTarget::FnElemRecordField(v, field.clone())),
        ExprKind::FnApp { func, args } if args.len() == 1 => match &*peel_singleton_connectives(&args[0]).kind {
            ExprKind::Str(field) => match_primed_fn_app(func, local).map(|v| ClampTarget::FnElemRecordField(v, field.clone())),
            _ => None,
        },
        _ => None,
    }
}
