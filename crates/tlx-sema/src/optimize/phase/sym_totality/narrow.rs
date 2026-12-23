//! Branch-guard refinement and unified domain, affine sequence-bound, and
//! non-emptiness fact extraction for `TotalityChecker`.

use std::sync::Arc;

use super::shape::*;
use super::{CheckEnv, PlaceKey, Shape, TotalityChecker};
use crate::{builtins::Builtin as B, hir::*};

/// Extra element or set unioned with `DOMAIN func` that must be ruled out by
/// set subtraction or branch guards before `l \in DOMAIN func` is established.
#[derive(Clone)]
pub(super) enum DomResidual {
    Elem(Expr),
    Set(Expr),
}

/// Unified domain membership fact for a bound local `l`:
/// `l \in DOMAIN func \cup residuals`. When `residuals.is_empty()`,
/// `l \in DOMAIN func` holds unconditionally.
#[derive(Clone)]
pub(super) struct DomOrigin {
    pub(super) func: Expr,
    pub(super) in_prime: bool,
    pub(super) residuals: Vec<DomResidual>,
}

impl DomOrigin {
    pub(super) fn exact(func: Expr, in_prime: bool) -> Self {
        Self { func, in_prime, residuals: Vec::new() }
    }

    pub(super) fn mentions_local(&self, id: LocalId) -> bool {
        mentions_local(&self.func, id)
            || self.residuals.iter().any(|r| match r {
                DomResidual::Elem(e) | DomResidual::Set(e) => mentions_local(e, id),
            })
    }

    pub(super) fn mentions_free_at(&self) -> bool {
        expr_mentions_free_at(&self.func)
            || self.residuals.iter().any(|r| match r {
                DomResidual::Elem(e) | DomResidual::Set(e) => expr_mentions_free_at(e),
            })
    }
}

/// True iff `e` contains a free occurrence of `EXCEPT`-scoped `@`
/// (i.e., `ExprKind::At` outside any nested `ExprKind::Except` update RHS).
pub(super) fn expr_mentions_free_at(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::At => true,
        ExprKind::Except { base, updates } => {
            expr_mentions_free_at(base)
                || updates.iter().any(|(path, _rhs)| {
                    path.iter().any(|k| match k {
                        ExceptKey::Field(_) => false,
                        ExceptKey::Index(ixs) => ixs.iter().any(expr_mentions_free_at),
                    })
                })
        }
        _ => {
            let mut found = false;
            crate::visit::children(e, &mut |child| {
                if !found {
                    found = expr_mentions_free_at(child);
                }
            });
            found
        }
    }
}

/// Affine index bound relative to `Len(seq)` for an integer local `l`:
/// `l + upper_margin <= Len(seq)` (equivalently `l <= Len(seq) - upper_margin`)
/// together with an optional constant lower bound `l >= min_val`.
#[derive(Clone)]
pub(super) struct SeqAffineBound {
    pub(super) seq: Expr,
    pub(super) in_prime: bool,
    pub(super) min_val: Option<i64>,
    pub(super) upper_margin: i64,
}

const MAX_DOM_RESIDUALS: usize = 8;
const MAX_POSITIVE_FACTS: usize = 64;

fn singleton_lit_val(s: &Shape) -> Option<super::progress::dag::LitVal> {
    use super::progress::dag::LitVal;
    match s {
        Shape::Int(Some((lo, hi))) if lo == hi => Some(LitVal::Int(*lo)),
        Shape::Str { groups: 0, unmoved: Some(ss) } if ss.len() == 1 => Some(LitVal::Str(ss.iter().next().unwrap().clone())),
        Shape::Model { groups: 0, unmoved: Some(ms), .. } if ms.len() == 1 => Some(LitVal::Model(ms.iter().next().unwrap().clone())),
        _ => None,
    }
}

fn is_cardinality_expr(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => is_cardinality_expr(&args[0]),
        ExprKind::Builtin { op: B::Cardinality, args } => args.len() == 1,
        _ => false,
    }
}

fn push_positive_fact(env: &mut CheckEnv, fact: Expr, in_prime: bool) {
    if env.positive_facts.len() < MAX_POSITIVE_FACTS {
        env.positive_facts.push((fact, in_prime));
    }
}

pub(super) fn is_empty_set_lit(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::SetEnum(es) => es.is_empty(),
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => is_empty_set_lit(&args[0]),
        _ => false,
    }
}

/// True iff `e` statically contains `{}` (e.g. `{{}}`, `{A, {}}`, `X \cup {{}}`).
pub(super) fn set_lit_contains_empty_set(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::SetEnum(es) => es.iter().any(is_empty_set_lit),
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
            set_lit_contains_empty_set(&args[0]) || set_lit_contains_empty_set(&args[1])
        }
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => set_lit_contains_empty_set(&args[0]),
        _ => false,
    }
}

/// True iff `guard` (with truth polarity `positive`) statically proves that `target`
/// is a non-empty set (`S # {}`, `~(S = {})`, `Cardinality(S) >= 1`, `Cardinality(S) > 0`,
/// `Cardinality(S) # 0`, `Cardinality(S) = k` for `k >= 1`, `e \in S`, `\E x \in S : ...`).
pub(super) fn guard_proves_nonempty_set(
    checker: &TotalityChecker<'_>,
    guard: &Expr,
    positive: bool,
    target: &Expr,
    guard_prime: bool,
    target_prime: bool,
) -> bool {
    guard_proves_nonempty_rec(checker, guard, positive, target, guard_prime, target_prime, 0)
}

fn guard_proves_nonempty_rec(
    checker: &TotalityChecker<'_>,
    guard: &Expr,
    positive: bool,
    target: &Expr,
    gp: bool,
    tp: bool,
    depth: usize,
) -> bool {
    if depth >= 16 {
        return false;
    }
    match &*guard.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => {
            guard_proves_nonempty_rec(checker, &args[0], positive, target, gp, tp, depth + 1)
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            guard_proves_nonempty_rec(checker, &args[0], !positive, target, gp, tp, depth + 1)
        }
        ExprKind::And(es) if positive => es.iter().any(|e| guard_proves_nonempty_rec(checker, e, true, target, gp, tp, depth + 1)),
        ExprKind::And(es) if !positive => {
            !es.is_empty() && es.iter().all(|e| guard_proves_nonempty_rec(checker, e, false, target, gp, tp, depth + 1))
        }
        ExprKind::Or(es) if !positive => es.iter().any(|e| guard_proves_nonempty_rec(checker, e, false, target, gp, tp, depth + 1)),
        ExprKind::Or(es) if positive => {
            !es.is_empty() && es.iter().all(|e| guard_proves_nonempty_rec(checker, e, true, target, gp, tp, depth + 1))
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            if !positive
                && ((expr_alpha_eq(&args[0], gp, target, tp) && is_empty_set_lit(&args[1]))
                    || (expr_alpha_eq(&args[1], gp, target, tp) && is_empty_set_lit(&args[0])))
            {
                return true;
            }
            card_eq_proves_nonempty(checker, &args[0], &args[1], positive, target, gp, tp)
                || card_eq_proves_nonempty(checker, &args[1], &args[0], positive, target, gp, tp)
        }
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
            if positive
                && ((expr_alpha_eq(&args[0], gp, target, tp) && is_empty_set_lit(&args[1]))
                    || (expr_alpha_eq(&args[1], gp, target, tp) && is_empty_set_lit(&args[0])))
            {
                return true;
            }
            card_eq_proves_nonempty(checker, &args[0], &args[1], !positive, target, gp, tp)
                || card_eq_proves_nonempty(checker, &args[1], &args[0], !positive, target, gp, tp)
        }
        ExprKind::Builtin { op: op @ (B::Lt | B::Le | B::Gt | B::Ge), args } if args.len() == 2 => {
            let eff = if positive { *op } else { negate_cmp(*op) };
            card_cmp_proves_nonempty(checker, &args[0], eff, &args[1], target, gp, tp)
                || card_cmp_proves_nonempty(checker, &args[1], flip_cmp(eff), &args[0], target, gp, tp)
        }
        ExprKind::Builtin { op: B::In, args } if positive && args.len() == 2 => expr_alpha_eq(&args[1], gp, target, tp),
        ExprKind::Quant { kind: QuantKind::Exists, bounds, .. } if positive => {
            let mut shadowed = Vec::new();
            for b in bounds {
                if !shadowed.iter().any(|&l| mentions_local(&b.set, l)) && expr_alpha_eq(&b.set, gp, target, tp) {
                    return true;
                }
                shadowed.extend_from_slice(b.vars.locals());
            }
            false
        }
        _ => false,
    }
}

fn card_eq_proves_nonempty(checker: &TotalityChecker<'_>, lhs: &Expr, rhs: &Expr, eq: bool, target: &Expr, gp: bool, tp: bool) -> bool {
    let ExprKind::Builtin { op: B::Cardinality, args } = &*lhs.kind else { return false };
    let [s] = args.as_slice() else { return false };
    let Some(k) = checker.const_exact_i32(rhs) else { return false };
    ((!eq && k == 0) || (eq && k >= 1)) && expr_alpha_eq(s, gp, target, tp)
}

fn card_cmp_proves_nonempty(checker: &TotalityChecker<'_>, lhs: &Expr, op: B, rhs: &Expr, target: &Expr, gp: bool, tp: bool) -> bool {
    let ExprKind::Builtin { op: B::Cardinality, args } = &*lhs.kind else { return false };
    let [s] = args.as_slice() else { return false };
    let Some(k) = checker.const_exact_i32(rhs) else { return false };
    ((op == B::Gt && k >= 0) || (op == B::Ge && k >= 1)) && expr_alpha_eq(s, gp, target, tp)
}

/// True iff every element drawn from `set` is statically guaranteed to be a non-empty set
/// (e.g. `(SUBSET S) \ {{}}`, `{B \in SUBSET S : B # {}}`, `{B \in SUBSET S : Cardinality(B) >= 1}`,
/// `kSubset(k, S)` for `k >= 1`).
pub(super) fn set_elems_provably_nonempty(checker: &TotalityChecker<'_>, set: &Expr) -> bool {
    match &*set.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => set_elems_provably_nonempty(checker, &args[0]),
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => {
            set_elems_provably_nonempty(checker, &args[0]) || set_lit_contains_empty_set(&args[1])
        }
        ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => {
            set_elems_provably_nonempty(checker, &args[0]) || set_elems_provably_nonempty(checker, &args[1])
        }
        ExprKind::Builtin { op: B::KSubset, args } if args.len() == 2 => checker.const_exact_i32(&args[0]).is_some_and(|k| k >= 1),
        ExprKind::SetFilter { bound, pred } => {
            if set_elems_provably_nonempty(checker, &bound.set) {
                return true;
            }
            if let BoundVars::Many(ids) = &bound.vars {
                if let [fid] = ids.as_slice() {
                    let target = Expr::new(ExprKind::Local(*fid), set.span);
                    return guard_proves_nonempty_set(checker, pred, true, &target, false, false);
                }
            }
            false
        }
        ExprKind::SetEnum(es) => !es.is_empty() && es.iter().all(|e| matches!(&*e.kind, ExprKind::SetEnum(inner) if !inner.is_empty())),
        _ => false,
    }
}

/// Parse an integer affine expression `l + offset` (where `offset` may be negative, zero,
/// or positive), supporting arbitrary nested `+`/`-` with constant integers.
pub(super) fn extract_local_offset(checker: &TotalityChecker<'_>, e: &Expr) -> Option<(LocalId, i64)> {
    extract_local_offset_rec(checker, e, 0)
}

fn extract_local_offset_rec(checker: &TotalityChecker<'_>, e: &Expr, depth: usize) -> Option<(LocalId, i64)> {
    if depth >= 16 {
        return None;
    }
    match &*e.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => extract_local_offset_rec(checker, &args[0], depth + 1),
        ExprKind::Local(l) => Some((*l, 0)),
        ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 => {
            if let (Some((l, c1)), Some(c2)) = (extract_local_offset_rec(checker, &args[0], depth + 1), checker.const_exact_i32(&args[1])) {
                c1.checked_add(i64::from(c2)).map(|c| (l, c))
            } else if let (Some(c1), Some((l, c2))) =
                (checker.const_exact_i32(&args[0]), extract_local_offset_rec(checker, &args[1], depth + 1))
            {
                c2.checked_add(i64::from(c1)).map(|c| (l, c))
            } else {
                None
            }
        }
        ExprKind::Builtin { op: B::Minus, args } if args.len() == 2 => {
            let (l, c1) = extract_local_offset_rec(checker, &args[0], depth + 1)?;
            let c2 = checker.const_exact_i32(&args[1])?;
            c1.checked_sub(i64::from(c2)).map(|c| (l, c))
        }
        _ => None,
    }
}

/// Parse an affine sequence-length expression `Len(seq) + offset` (`offset` may be negative,
/// zero, or positive).
pub(super) fn extract_seq_len_offset(checker: &TotalityChecker<'_>, e: &Expr) -> Option<(Expr, i64)> {
    extract_seq_len_offset_rec(checker, e, 0)
}

fn extract_seq_len_offset_rec(checker: &TotalityChecker<'_>, e: &Expr, depth: usize) -> Option<(Expr, i64)> {
    if depth >= 16 {
        return None;
    }
    match &*e.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => extract_seq_len_offset_rec(checker, &args[0], depth + 1),
        ExprKind::Builtin { op: B::Len, args } if args.len() == 1 => Some((args[0].clone(), 0)),
        ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 => {
            if let (Some((s, c1)), Some(c2)) = (extract_seq_len_offset_rec(checker, &args[0], depth + 1), checker.const_exact_i32(&args[1]))
            {
                c1.checked_add(i64::from(c2)).map(|c| (s, c))
            } else if let (Some(c1), Some((s, c2))) =
                (checker.const_exact_i32(&args[0]), extract_seq_len_offset_rec(checker, &args[1], depth + 1))
            {
                c2.checked_add(i64::from(c1)).map(|c| (s, c))
            } else {
                None
            }
        }
        ExprKind::Builtin { op: B::Minus, args } if args.len() == 2 => {
            let (s, c1) = extract_seq_len_offset_rec(checker, &args[0], depth + 1)?;
            let c2 = checker.const_exact_i32(&args[1])?;
            c1.checked_sub(i64::from(c2)).map(|c| (s, c))
        }
        _ => None,
    }
}

pub(in crate::optimize::phase::sym_totality) fn negate_cmp(op: B) -> B {
    match op {
        B::Lt => B::Ge,
        B::Le => B::Gt,
        B::Gt => B::Le,
        B::Ge => B::Lt,
        B::Eq => B::Neq,
        B::Neq => B::Eq,
        other => other,
    }
}

pub(in crate::optimize::phase::sym_totality) fn flip_cmp(op: B) -> B {
    match op {
        B::Lt => B::Gt,
        B::Le => B::Ge,
        B::Gt => B::Lt,
        B::Ge => B::Le,
        other => other,
    }
}

/// Restrict a closed `i32` interval `(lo, hi)` by `x <op> k`.
/// Returns `None` iff no `i32` value in `[lo, hi]` satisfies `x <op> k`.
pub(in crate::optimize::phase::sym_totality) fn restrict_int_interval((mut lo, mut hi): (i32, i32), op: B, k: i32) -> Option<(i32, i32)> {
    match op {
        B::Lt => hi = hi.min(k.checked_sub(1)?),
        B::Le => hi = hi.min(k),
        B::Gt => lo = lo.max(k.checked_add(1)?),
        B::Ge => lo = lo.max(k),
        B::Eq => {
            lo = lo.max(k);
            hi = hi.min(k);
        }
        B::Neq => {
            if lo == k {
                lo = lo.checked_add(1)?;
            }
            if hi == k {
                hi = hi.checked_sub(1)?;
            }
        }
        _ => return Some((lo, hi)),
    }
    (lo <= hi).then_some((lo, hi))
}

fn append_set_residuals(origin: &mut DomOrigin, extra: &Expr) -> bool {
    match &*extra.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => append_set_residuals(origin, &args[0]),
        ExprKind::SetEnum(es) => {
            if origin.residuals.len() + es.len() > MAX_DOM_RESIDUALS {
                return false;
            }
            for e in es {
                origin.residuals.push(DomResidual::Elem(e.clone()));
            }
            true
        }
        _ => {
            if origin.residuals.len() >= MAX_DOM_RESIDUALS {
                return false;
            }
            origin.residuals.push(DomResidual::Set(extra.clone()));
            true
        }
    }
}

pub(super) fn discharge_origin_by_elem(origin: &mut DomOrigin, excl: &Expr, in_prime: bool) {
    origin.residuals.retain(|r| !matches!(r, DomResidual::Elem(e) if expr_alpha_eq(e, origin.in_prime, excl, in_prime)));
}

pub(super) fn discharge_origin_by_set(origin: &mut DomOrigin, excl_set: &Expr, in_prime: bool) {
    let inner = match &*excl_set.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => &args[0],
        _ => excl_set,
    };
    origin.residuals.retain(|r| match r {
        DomResidual::Set(s) => !expr_alpha_eq(s, origin.in_prime, inner, in_prime),
        DomResidual::Elem(e) => match &*inner.kind {
            ExprKind::SetEnum(es) => !es.iter().any(|x| expr_alpha_eq(e, origin.in_prime, x, in_prime)),
            _ => true,
        },
    });
}

impl<'a> TotalityChecker<'a> {
    pub(super) fn is_definitely_seq_with_vars(&self, e: &Expr, in_prime: bool, vars: &[Shape], env: &CheckEnv) -> bool {
        let mut steps = 2000;
        let s = self.infer_expr(e, in_prime, vars, env, &mut steps);
        is_seq_shape(&s)
    }

    pub(super) fn extract_seq_bounds(&self, set: &Expr, in_prime: bool, vars: &[Shape], env: &CheckEnv) -> Vec<SeqAffineBound> {
        match &*set.kind {
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => self.extract_seq_bounds(&args[0], in_prime, vars, env),
            ExprKind::SetFilter { bound, .. } => self.extract_seq_bounds(&bound.set, in_prime, vars, env),
            ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => self.extract_seq_bounds(&args[0], in_prime, vars, env),
            ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => {
                let mut out = self.extract_seq_bounds(&args[0], in_prime, vars, env);
                out.extend(self.extract_seq_bounds(&args[1], in_prime, vars, env));
                out
            }
            ExprKind::Builtin { op: B::DotDot, args } if args.len() == 2 => {
                let Some((seq, c_s)) = extract_seq_len_offset(self, &args[1]) else {
                    return Vec::new();
                };
                if !self.is_definitely_seq_with_vars(&seq, in_prime, vars, env) {
                    return Vec::new();
                }
                let Some(upper_margin) = c_s.checked_neg() else {
                    return Vec::new();
                };
                let mut steps = 2000;
                let min_val = match self.infer_expr(&args[0], in_prime, vars, env, &mut steps) {
                    Shape::Int(Some((lo, _))) => Some(i64::from(lo)),
                    _ => self.const_exact_i32(&args[0]).map(i64::from),
                };
                vec![SeqAffineBound { seq, in_prime, min_val, upper_margin }]
            }
            _ => Vec::new(),
        }
    }

    pub(super) fn extract_dom_origins(&self, set: &Expr, in_prime: bool, vars: &[Shape], env: &CheckEnv) -> Vec<DomOrigin> {
        match &*set.kind {
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => self.extract_dom_origins(&args[0], in_prime, vars, env),
            ExprKind::Builtin { op: B::Domain | B::BagToSet, args } if args.len() == 1 => {
                vec![DomOrigin::exact(args[0].clone(), in_prime)]
            }
            ExprKind::Builtin { op: B::DotDot, .. } => self
                .extract_seq_bounds(set, in_prime, vars, env)
                .into_iter()
                .filter(|b| b.min_val.is_some_and(|lo| lo >= 1) && b.upper_margin >= 0)
                .map(|b| DomOrigin::exact(b.seq, b.in_prime))
                .collect(),
            ExprKind::SetFilter { bound, .. } => self.extract_dom_origins(&bound.set, in_prime, vars, env),
            ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => {
                let mut origins = self.extract_dom_origins(&args[0], in_prime, vars, env);
                for o in &mut origins {
                    discharge_origin_by_set(o, &args[1], in_prime);
                }
                origins
            }
            ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => {
                let mut out = self.extract_dom_origins(&args[0], in_prime, vars, env);
                out.extend(self.extract_dom_origins(&args[1], in_prime, vars, env));
                out
            }
            ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
                let mut out = Vec::new();
                for mut o in self.extract_dom_origins(&args[0], in_prime, vars, env) {
                    if append_set_residuals(&mut o, &args[1]) {
                        out.push(o);
                    }
                }
                for mut o in self.extract_dom_origins(&args[1], in_prime, vars, env) {
                    if append_set_residuals(&mut o, &args[0]) {
                        out.push(o);
                    }
                }
                out
            }
            _ => Vec::new(),
        }
    }

    pub(super) fn dom_origin_of_set(&self, set: &Expr, in_prime: bool, env: &CheckEnv) -> Option<(Expr, bool)> {
        self.extract_dom_origins(set, in_prime, &self.var_shapes, env)
            .into_iter()
            .find(|o| o.residuals.is_empty())
            .map(|o| (o.func, o.in_prime))
    }

    /// Bind a single local `id` drawn from `set`, recording its element shape,
    /// refined domain origins, affine sequence-length bounds, non-emptiness facts,
    /// and any filter predicate refinements when `set` is a `SetFilter`.
    pub(super) fn bind_local_from_set(&self, id: LocalId, set: &Expr, elem: Shape, in_prime: bool, env: &mut CheckEnv) {
        env.bind_local(id, elem, None);
        let dom_origins = self.extract_dom_origins(set, in_prime, &self.var_shapes, env);
        if self.inference_work.exceeded() {
            return;
        }
        env.add_dom_origins(id, dom_origins);
        for bound in self.extract_seq_bounds(set, in_prime, &self.var_shapes, env) {
            env.add_seq_bound(id, bound);
        }
        if self.inference_work.exceeded() {
            return;
        }
        if set_elems_provably_nonempty(self, set) {
            env.nonempty_sets.push((Expr::new(ExprKind::Local(id), set.span), in_prime));
        }
        if !expr_mentions_free_at(set) {
            env.proven_members.push((Expr::new(ExprKind::Local(id), set.span), set.clone(), in_prime));
        }
        self.apply_set_filter_facts_to_local(id, set, in_prime, env);
    }

    fn apply_set_filter_facts_to_local(&self, id: LocalId, set: &Expr, in_prime: bool, env: &mut CheckEnv) {
        let mut cur = set;
        loop {
            match &*cur.kind {
                ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => cur = &args[0],
                ExprKind::SetFilter { bound, pred } => {
                    self.apply_set_filter_facts_to_local(id, &bound.set, in_prime, env);
                    if self.inference_work.exceeded() {
                        return;
                    }
                    if let BoundVars::Many(ids) = &bound.vars {
                        if let [fid] = ids.as_slice() {
                            let mut tmp_env = env.clone();
                            if *fid != id {
                                if let Some(sh) = env.locals.get(&id).cloned() {
                                    tmp_env.bind_local(*fid, sh, None);
                                }
                                if let Some(os) = env.local_dom.get(&id).cloned() {
                                    tmp_env.add_dom_origins(*fid, os);
                                }
                                if let Some(bs) = env.seq_bounds.get(&id).cloned() {
                                    for b in bs {
                                        tmp_env.add_seq_bound(*fid, b);
                                    }
                                }
                            }
                            self.apply_fact_with_vars(pred, true, in_prime, &self.var_shapes, &mut tmp_env);
                            if self.inference_work.exceeded() {
                                return;
                            }
                            if let Some(refined) = tmp_env.locals.get(fid).cloned() {
                                env.refine_local_shape(id, refined, None);
                            }
                            if let Some(os) = tmp_env.local_dom.get(fid) {
                                let transferred: Vec<DomOrigin> = os.iter().filter(|o| !o.mentions_local(*fid)).cloned().collect();
                                if !transferred.is_empty() {
                                    env.local_dom.insert(id, transferred);
                                }
                            }
                            if let Some(bs) = tmp_env.seq_bounds.get(fid) {
                                for b in bs {
                                    if !mentions_local(&b.seq, *fid) {
                                        env.add_seq_bound(id, b.clone());
                                    }
                                }
                            }
                            let fid_expr = Expr::new(ExprKind::Local(*fid), set.span);
                            if tmp_env.nonempty_sets.iter().any(|(ns, np)| expr_alpha_eq(&fid_expr, in_prime, ns, *np)) {
                                let id_expr = Expr::new(ExprKind::Local(id), set.span);
                                if !env.nonempty_sets.iter().any(|(ns, np)| expr_alpha_eq(&id_expr, in_prime, ns, *np)) {
                                    env.nonempty_sets.push((id_expr, in_prime));
                                }
                            }
                        }
                    }
                    break;
                }
                _ => break,
            }
        }
    }

    pub(super) fn bind_bound_vars_checked(
        &self,
        vars: &BoundVars,
        set: &Expr,
        elem: Shape,
        in_prime: bool,
        env: &mut CheckEnv,
    ) -> Option<()> {
        match vars {
            BoundVars::Many(ids) => {
                for &id in ids {
                    self.bind_local_from_set(id, set, elem.clone(), in_prime, env);
                }
            }
            BoundVars::Tuple(ids) => {
                let parts = extract_exact_tuple_arity(&elem, ids.len())?;
                for (&id, p) in ids.iter().zip(parts) {
                    env.bind_local(id, p, None);
                }
            }
        }
        Some(())
    }

    // ---- Sound narrowing (exact single-atom exclusion & integer/domain/seq bounds ONLY) ----

    pub(super) fn apply_fact(&self, cond: &Expr, positive: bool, in_prime: bool, env: &mut CheckEnv) {
        self.apply_fact_with_vars(cond, positive, in_prime, &self.var_shapes, env);
    }

    pub(super) fn apply_fact_checked(&self, cond: &Expr, positive: bool, in_prime: bool, env: &mut CheckEnv, steps: &mut usize) -> bool {
        self.apply_fact_with_vars_checked(cond, positive, in_prime, &self.var_shapes, env, steps)
    }

    pub(super) fn apply_fact_with_vars_checked(
        &self,
        cond: &Expr,
        positive: bool,
        in_prime: bool,
        vars: &[Shape],
        env: &mut CheckEnv,
        steps: &mut usize,
    ) -> bool {
        self.apply_fact_with_vars(cond, positive, in_prime, vars, env);
        if self.inference_work.exceeded() {
            *steps = 0;
            return false;
        }
        true
    }

    fn infer_narrow_expr(&self, e: &Expr, in_prime: bool, vars: &[Shape], env: &CheckEnv, limit: usize) -> Option<Shape> {
        let mut steps = limit;
        let sh = self.infer_expr(e, in_prime, vars, env, &mut steps);
        (!self.inference_work.exceeded()).then_some(sh)
    }

    /// Refine the element shape of `{x \in S : pred}` by assuming `pred` on the
    /// bound element. Every element of the filtered set satisfies `pred`, so the
    /// existing place narrowing (tagged record unions, integer ranges,
    /// membership) applies. Only the single-binder form is refined.
    pub(super) fn narrow_filter_elem(
        &self,
        bound: &Bound,
        pred: &Expr,
        elem: &Shape,
        in_prime: bool,
        vars: &[Shape],
        env: &CheckEnv,
    ) -> Shape {
        let BoundVars::Many(ids) = &bound.vars else { return elem.clone() };
        let [id] = ids.as_slice() else { return elem.clone() };
        let mut local_env = env.clone();
        local_env.bind_local(*id, elem.clone(), None);
        self.apply_fact_with_vars(pred, true, in_prime, vars, &mut local_env);
        local_env.locals.get(id).cloned().unwrap_or_else(|| elem.clone())
    }

    pub(super) fn apply_fact_with_vars(&self, cond: &Expr, positive: bool, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        let _scope = self.inference_work.enter(super::MAX_STEPS);
        if !self.inference_work.step() {
            return;
        }
        self.apply_eval_domain_facts(cond, in_prime, vars, env);
        if self.inference_work.exceeded() {
            return;
        }
        self.apply_fact_with_vars_inner(cond, positive, in_prime, vars, env);
        if !self.inference_work.exceeded() && !in_prime && !env.cond_prime_shapes.is_empty() {
            self.apply_cond_prime_shapes(vars, env);
        }
    }

    /// Narrow variable/local shapes from `FnApp` subexpressions that MUST be
    /// evaluated without error whenever `e` yields a boolean result.
    fn apply_eval_domain_facts(&self, e: &Expr, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        if self.inference_work.exceeded() {
            return;
        }
        match &*e.kind {
            ExprKind::Builtin { op: B::TLCEval | B::Not, args } if args.len() == 1 => {
                self.apply_eval_domain_facts(&args[0], in_prime, vars, env);
            }
            ExprKind::Builtin { op: B::In | B::NotIn | B::Eq | B::Neq | B::Lt | B::Le | B::Gt | B::Ge, args } if args.len() == 2 => {
                self.apply_eval_domain_facts(&args[0], in_prime, vars, env);
                self.apply_eval_domain_facts(&args[1], in_prime, vars, env);
            }
            ExprKind::And(es) | ExprKind::Or(es) if !es.is_empty() => {
                self.apply_eval_domain_facts(&es[0], in_prime, vars, env);
            }
            ExprKind::FnApp { func, args } if args.len() == 1 => {
                let Some(fs) = self.infer_narrow_expr(func, in_prime, vars, env, 1000) else { return };
                let dom_shape = match fs {
                    Shape::Func { dom, .. } => Some(*dom),
                    Shape::Seq { max_len: Some(hi), .. } if hi <= i32::MAX as u32 => {
                        Some(if hi == 0 { Shape::Bottom } else { Shape::Int(Some((1, hi as i32))) })
                    }
                    Shape::Tuple(ts) if ts.len() <= i32::MAX as usize => {
                        Some(if ts.is_empty() { Shape::Bottom } else { Shape::Int(Some((1, ts.len() as i32))) })
                    }
                    _ => None,
                };
                if let Some(dom) = dom_shape {
                    let Some(cur) = self.infer_narrow_expr(&args[0], in_prime, vars, env, 1000) else { return };
                    let narrowed = narrow_shape(&cur, &dom);
                    if matches!(narrowed, Shape::Bottom) {
                        env.unreachable = true;
                    } else if narrowed != cur {
                        self.write_place(&args[0], in_prime, vars, narrowed, None, env);
                    }
                }
            }
            _ => {}
        }
    }

    fn apply_cond_prime_shapes(&self, vars: &[Shape], env: &mut CheckEnv) {
        let entries = env.cond_prime_shapes.clone();
        for (c, v, s_true, s_false) in entries {
            let ExprKind::Builtin { op: op @ (B::Eq | B::Neq), args } = &*c.kind else { continue };
            if args.len() != 2 {
                continue;
            }
            let Some(s0) = self.infer_narrow_expr(&args[0], false, vars, env, 1000) else { return };
            let Some(s1) = self.infer_narrow_expr(&args[1], false, vars, env, 1000) else { return };
            let eq_truth = if disjoint_shapes(&s0, &s1) {
                Some(false)
            } else {
                match (singleton_lit_val(&s0), singleton_lit_val(&s1)) {
                    (Some(a), Some(b)) => Some(a == b),
                    _ => None,
                }
            };
            let Some(eq_holds) = eq_truth else { continue };
            let cond_holds = if *op == B::Eq { eq_holds } else { !eq_holds };
            let chosen = if cond_holds { s_true } else { s_false };
            let narrowed = match env.var_overrides.get(&(v, true)) {
                Some(prev) => narrow_shape(prev, &chosen),
                None => chosen,
            };
            env.bind_var_override(v, true, narrowed);
        }
    }

    fn apply_fact_with_vars_inner(&self, cond: &Expr, positive: bool, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        match &*cond.kind {
            ExprKind::Bool(b) => {
                if *b != positive {
                    env.unreachable = true;
                }
            }
            ExprKind::And(es) if positive => {
                for item in es {
                    if self.inference_work.exceeded() {
                        return;
                    }
                    self.apply_fact_with_vars(item, true, in_prime, vars, env);
                }
            }
            ExprKind::Or(es) if !positive => {
                for item in es {
                    if self.inference_work.exceeded() {
                        return;
                    }
                    self.apply_fact_with_vars(item, false, in_prime, vars, env);
                }
            }
            ExprKind::Field { record, field } => {
                self.narrow_bool_tag_field(record, field, positive, in_prime, vars, env);
            }
            ExprKind::FnApp { func, args } if positive && args.len() == 1 && matches!(&*func.kind, ExprKind::Var(_)) => {
                if !expr_mentions_free_at(cond) {
                    push_positive_fact(env, cond.clone(), in_prime);
                }
            }
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => {
                self.apply_fact_with_vars(&args[0], positive, in_prime, vars, env);
            }
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
                self.apply_fact_with_vars(&args[0], !positive, in_prime, vars, env);
            }
            ExprKind::Quant { kind: QuantKind::Exists, bounds, .. } if positive => {
                push_positive_fact(env, cond.clone(), in_prime);
                let mut shadowed = Vec::new();
                for b in bounds {
                    if !shadowed.iter().any(|&l| mentions_local(&b.set, l)) {
                        env.nonempty_sets.push((b.set.clone(), in_prime));
                    }
                    shadowed.extend_from_slice(b.vars.locals());
                }
            }
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                if positive && (is_cardinality_expr(&args[0]) || is_cardinality_expr(&args[1])) {
                    push_positive_fact(env, cond.clone(), in_prime);
                }
                if positive && !expr_mentions_free_at(cond) {
                    let bool_app = if matches!(&*args[1].kind, ExprKind::Bool(true)) {
                        Some(&args[0])
                    } else if matches!(&*args[0].kind, ExprKind::Bool(true)) {
                        Some(&args[1])
                    } else {
                        None
                    };
                    if let Some(app) = bool_app {
                        if matches!(&*app.kind, ExprKind::FnApp { func, args: fa } if fa.len() == 1 && matches!(&*func.kind, ExprKind::Var(_)))
                        {
                            push_positive_fact(env, app.clone(), in_prime);
                        }
                    }
                }
                if !positive {
                    if is_empty_set_lit(&args[1]) {
                        env.nonempty_sets.push((args[0].clone(), in_prime));
                    } else if is_empty_set_lit(&args[0]) {
                        env.nonempty_sets.push((args[1].clone(), in_prime));
                    }
                }
                self.narrow_eq(&args[0], &args[1], positive, in_prime, vars, env);
                if !self.inference_work.exceeded() {
                    self.narrow_eq(&args[1], &args[0], positive, in_prime, vars, env);
                }
            }
            ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
                if positive {
                    if is_empty_set_lit(&args[1]) {
                        env.nonempty_sets.push((args[0].clone(), in_prime));
                    } else if is_empty_set_lit(&args[0]) {
                        env.nonempty_sets.push((args[1].clone(), in_prime));
                    }
                }
                self.narrow_eq(&args[0], &args[1], !positive, in_prime, vars, env);
                if !self.inference_work.exceeded() {
                    self.narrow_eq(&args[1], &args[0], !positive, in_prime, vars, env);
                }
            }
            ExprKind::Builtin { op: B::In, args } if positive && args.len() == 2 => {
                self.narrow_membership_fact(&args[0], &args[1], in_prime, vars, env);
            }
            ExprKind::Builtin { op: B::In, args } if !positive && args.len() == 2 => {
                if let ExprKind::Local(l) = &*args[0].kind {
                    env.discharge_dom_set(*l, &args[1], in_prime);
                }
                self.narrow_non_membership_fact(&args[0], &args[1], in_prime, vars, env);
            }
            ExprKind::Builtin { op: B::NotIn, args } if positive && args.len() == 2 => {
                if let ExprKind::Local(l) = &*args[0].kind {
                    env.discharge_dom_set(*l, &args[1], in_prime);
                }
                self.narrow_non_membership_fact(&args[0], &args[1], in_prime, vars, env);
            }
            ExprKind::Builtin { op: B::NotIn, args } if !positive && args.len() == 2 => {
                self.narrow_membership_fact(&args[0], &args[1], in_prime, vars, env);
            }
            ExprKind::Builtin { op: B::BagIn, args } if positive && args.len() == 2 => {
                let Some(sb) = self.infer_narrow_expr(&args[1], in_prime, vars, env, 2000) else { return };
                env.proven_in_dom.push((args[0].clone(), args[1].clone(), in_prime));
                let origin = Some((args[1].clone(), in_prime));
                if let Some((dom, _, _)) = super::bags::bag_fn_info(&sb) {
                    if let Some(cur) = self.read_place(&args[0], in_prime, vars, env) {
                        let narrowed = narrow_shape(&cur, &dom);
                        self.write_place(&args[0], in_prime, vars, narrowed, origin, env);
                    }
                }
            }
            ExprKind::Builtin { op: op @ (B::Lt | B::Le | B::Gt | B::Ge), args } if args.len() == 2 => {
                let eff = if positive { *op } else { negate_cmp(*op) };
                if is_cardinality_expr(&args[0]) || is_cardinality_expr(&args[1]) {
                    push_positive_fact(env, Expr::new(ExprKind::Builtin { op: eff, args: args.clone() }, cond.span), in_prime);
                }
                if let Some(k) = self.const_exact_i32(&args[1]) {
                    self.narrow_int_cmp(&args[0], eff, k, in_prime, vars, env);
                } else if let Some(k) = self.const_exact_i32(&args[0]) {
                    self.narrow_int_cmp(&args[1], flip_cmp(eff), k, in_prime, vars, env);
                } else {
                    let Some(s1) = self.infer_narrow_expr(&args[1], in_prime, vars, env, 1000) else { return };
                    if let Shape::Int(Some((lo1, hi1))) = s1 {
                        let bound = match eff {
                            B::Lt | B::Le => hi1,
                            B::Gt | B::Ge => lo1,
                            _ => hi1,
                        };
                        self.narrow_int_cmp(&args[0], eff, bound, in_prime, vars, env);
                    }
                    let Some(s0) = self.infer_narrow_expr(&args[0], in_prime, vars, env, 1000) else { return };
                    if let Shape::Int(Some((lo0, hi0))) = s0 {
                        let flipped = flip_cmp(eff);
                        let bound = match flipped {
                            B::Lt | B::Le => hi0,
                            B::Gt | B::Ge => lo0,
                            _ => hi0,
                        };
                        self.narrow_int_cmp(&args[1], flipped, bound, in_prime, vars, env);
                    }
                }
                if !self.inference_work.exceeded() {
                    self.narrow_affine_seq_cmp(&args[0], eff, &args[1], in_prime, vars, env);
                }
            }
            _ => {}
        }
    }

    /// Soundly refine `elem \notin {e_1, ..., e_k}` (or `~(elem \in {e_1, ..., e_k})`)
    /// by applying `elem /= e_i` for every enumerated member.
    fn narrow_non_membership_fact(&self, elem_expr: &Expr, set_expr: &Expr, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        let mut s = set_expr;
        while let ExprKind::Builtin { op: B::TLCEval, args } = &*s.kind {
            if args.len() == 1 {
                s = &args[0];
            } else {
                break;
            }
        }
        if let ExprKind::SetEnum(es) = &*s.kind {
            for e in es {
                if self.inference_work.exceeded() {
                    return;
                }
                self.narrow_eq(elem_expr, e, false, in_prime, vars, env);
            }
        }
    }

    fn narrow_membership_fact(&self, elem_expr: &Expr, set_expr: &Expr, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        env.nonempty_sets.push((set_expr.clone(), in_prime));
        env.proven_members.push((elem_expr.clone(), set_expr.clone(), in_prime));
        let mut steps = 2000;
        let elem = self.infer_set_elem(set_expr, in_prime, vars, env, &mut steps);
        if self.inference_work.exceeded() {
            return;
        }
        // `r.f \in S` rules out tagged-record-union variants whose `f`
        // cannot be in `S`, exactly like `r.f = lit` does.
        if let ExprKind::Field { record, field } = &*elem_expr.kind {
            if let Some(cur) = self.read_place(record, in_prime, vars, env) {
                if let Some(narrowed) = narrow_record_field_eq(&cur, field, &elem, true) {
                    if !matches!(cur, Shape::Bottom) && matches!(narrowed, Shape::Bottom) {
                        env.unreachable = true;
                    }
                    self.write_place(record, in_prime, vars, narrowed, None, env);
                }
            }
        }
        let origin = match &*set_expr.kind {
            ExprKind::Builtin { op: B::Domain | B::BagToSet, args: da } if da.len() == 1 => {
                env.proven_in_dom.push((elem_expr.clone(), da[0].clone(), in_prime));
                Some((da[0].clone(), in_prime))
            }
            _ => None,
        };
        if let ExprKind::Local(l) = &*elem_expr.kind {
            for bound in self.extract_seq_bounds(set_expr, in_prime, vars, env) {
                env.add_seq_bound(*l, bound);
            }
            let origins = self.extract_dom_origins(set_expr, in_prime, vars, env);
            env.add_dom_origins(*l, origins);
            if set_elems_provably_nonempty(self, set_expr) {
                env.nonempty_sets.push((elem_expr.clone(), in_prime));
            }
        }
        if let Some(cur) = self.read_place(elem_expr, in_prime, vars, env) {
            let narrowed = narrow_shape(&cur, &elem);
            if !matches!(cur, Shape::Bottom) && matches!(narrowed, Shape::Bottom) {
                env.unreachable = true;
            }
            self.write_place(elem_expr, in_prime, vars, narrowed, origin, env);
        } else if !matches!(elem, Shape::Top | Shape::Bottom) {
            let Some(cur) = self.infer_narrow_expr(elem_expr, in_prime, vars, env, 2000) else { return };
            let narrowed = narrow_shape(&cur, &elem);
            if !matches!(cur, Shape::Bottom) && matches!(narrowed, Shape::Bottom) {
                env.unreachable = true;
            }
            if narrowed != cur {
                env.expr_overrides.push((elem_expr.clone(), in_prime, narrowed));
            }
        }
    }

    fn narrow_affine_seq_cmp(&self, lhs: &Expr, op: B, rhs: &Expr, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        let (lo_expr, extra, hi_expr) = match op {
            B::Le => (lhs, 0i64, rhs),
            B::Lt => (lhs, 1i64, rhs),
            B::Ge => (rhs, 0i64, lhs),
            B::Gt => (rhs, 1i64, lhs),
            _ => return,
        };
        let Some((l, c_l)) = extract_local_offset(self, lo_expr) else { return };
        let Some((seq, c_s)) = extract_seq_len_offset(self, hi_expr) else { return };
        if !env.locals.get(&l).is_some_and(is_int_shape) || !self.is_definitely_seq_with_vars(&seq, in_prime, vars, env) {
            return;
        }
        let Some(upper_margin) = c_l.checked_add(extra).and_then(|v| v.checked_sub(c_s)) else { return };
        env.add_seq_bound(l, SeqAffineBound { seq, in_prime, min_val: None, upper_margin });
    }

    fn narrow_eq(&self, place: &Expr, other: &Expr, eq: bool, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        // Sound tagged-record union narrowing: `m.field = lit` or `m.field /= lit`
        // filters variants of a `Shape::Union` of `Shape::Record`s held in `m`.
        if let ExprKind::Field { record, field } = &*place.kind {
            if let ExprKind::Bool(b) = &*other.kind {
                self.narrow_bool_tag_field(record, field, if eq { *b } else { !*b }, in_prime, vars, env);
            }
            if let Some(cur) = self.read_place(record, in_prime, vars, env) {
                let Some(other_s) = self.infer_narrow_expr(other, in_prime, vars, env, 2000) else { return };
                if let Some(narrowed) = narrow_record_field_eq(&cur, field, &other_s, eq) {
                    if !matches!(cur, Shape::Bottom) && matches!(narrowed, Shape::Bottom) {
                        env.unreachable = true;
                    }
                    self.write_place(record, in_prime, vars, narrowed, None, env);
                }
            }
            return;
        }
        // Sound `Len(seq) = k` narrowing:
        if let ExprKind::Builtin { op: B::Len, args } = &*place.kind {
            if args.len() == 1 {
                if let Some(k) = self.const_exact_i32(other) {
                    if eq {
                        self.narrow_seq_len(&args[0], B::Ge, k, in_prime, vars, env);
                        self.narrow_seq_len(&args[0], B::Le, k, in_prime, vars, env);
                    } else if k == 0 {
                        self.narrow_seq_len(&args[0], B::Gt, 0, in_prime, vars, env);
                    }
                }
            }
            return;
        }
        // Sound `Cardinality(S) # 0` / `Cardinality(S) = k` (`k >= 1`) non-emptiness tracking:
        if let ExprKind::Builtin { op: B::Cardinality, args } = &*place.kind {
            if args.len() == 1 {
                if let Some(k) = self.const_exact_i32(other) {
                    if (!eq && k == 0) || (eq && k >= 1) {
                        env.nonempty_sets.push((args[0].clone(), in_prime));
                    }
                }
            }
            return;
        }
        // Expression-level narrowing for non-var `FnApp` (e.g. constant tuple `TaskParent[t] # 0`).
        let Some(cur) = self.read_place(place, in_prime, vars, env) else {
            self.narrow_non_place_eq(place, other, eq, in_prime, vars, env);
            return;
        };
        let Some(other_s) = self.infer_narrow_expr(other, in_prime, vars, env, 2000) else { return };
        if eq {
            if let ExprKind::Local(l) = &*place.kind {
                if let Some(ok) = place_key_of(other, in_prime) {
                    let lk = PlaceKey::Local(*l);
                    let extra: Vec<_> = env
                        .fn_app_overrides
                        .iter()
                        .filter(|((_, _, ks), _)| ks.contains(&ok))
                        .map(|((v, pr, ks), sh)| {
                            let mapped: Vec<_> = ks.iter().map(|&k| if k == ok { lk } else { k }).collect();
                            ((*v, *pr, mapped), sh.clone())
                        })
                        .collect();
                    for (k, sh) in extra {
                        env.fn_app_overrides.insert(k, sh);
                    }
                }
            }
            if !matches!(other_s, Shape::Top | Shape::Bottom) {
                let narrowed = narrow_shape(&cur, &other_s);
                if !matches!(cur, Shape::Bottom) && matches!(narrowed, Shape::Bottom) {
                    env.unreachable = true;
                }
                self.write_place(place, in_prime, vars, narrowed, None, env);
            }
        } else {
            // Refined-domain subtraction (`l \in DOMAIN f \cup E` + `l # x`) and
            // strict sequence endpoint exclusion (`l <= Len(seq) + c` + `l # Len(seq) + c`).
            if let ExprKind::Local(l) = &*place.kind {
                env.discharge_dom_elem(*l, other, in_prime);
                if let Some((seq, c_s)) = extract_seq_len_offset(self, other) {
                    if let Some(neg_c) = c_s.checked_neg() {
                        if let Some(bounds) = env.seq_bounds.get_mut(l) {
                            for b in bounds {
                                if b.upper_margin == neg_c && expr_alpha_eq(&b.seq, b.in_prime, &seq, in_prime) {
                                    if let Some(next_m) = b.upper_margin.checked_add(1) {
                                        b.upper_margin = next_m;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // `seq # <<>>` proves `min_len >= 1` (and makes an empty tuple unreachable):
            if matches!(&other_s, Shape::Tuple(ts) if ts.is_empty()) {
                if matches!(&cur, Shape::Tuple(ts) if ts.is_empty()) {
                    env.unreachable = true;
                    self.write_place(place, in_prime, vars, Shape::Bottom, None, env);
                    return;
                }
                if let Shape::Seq { elem, min_len, max_len } = &cur {
                    self.write_place(
                        place,
                        in_prime,
                        vars,
                        Shape::Seq { elem: elem.clone(), min_len: (*min_len).max(1), max_len: *max_len },
                        None,
                        env,
                    );
                    return;
                }
            }
            // Exact single-value exclusion ONLY: never remove all unmoved values on `slot # A`!
            if let Some(excluded) = exclude_single_value(&cur, &other_s) {
                if !matches!(cur, Shape::Bottom) && matches!(excluded, Shape::Bottom) {
                    env.unreachable = true;
                }
                self.write_place(place, in_prime, vars, excluded, None, env);
            }
        }
    }

    fn narrow_bool_tag_field(
        &self,
        record: &Expr,
        field: &std::sync::Arc<str>,
        positive: bool,
        in_prime: bool,
        vars: &[Shape],
        env: &mut CheckEnv,
    ) {
        if in_prime {
            return;
        }
        let var = match &*record.kind {
            ExprKind::Var(v) if matches!(vars.get(v.idx()), Some(Shape::Record(_))) => Some(*v),
            ExprKind::FnApp { func, .. } => match &*func.kind {
                ExprKind::Var(v) if matches!(vars.get(v.idx()), Some(Shape::Func { .. })) => Some(*v),
                _ => None,
            },
            _ => None,
        };
        let Some(v) = var else { return };
        let Some((when_false, when_true)) = self.bool_tags.get(&(v, field.clone())) else { return };
        let target = if positive { when_true } else { when_false };
        if let Some(cur) = self.read_place(record, in_prime, vars, env) {
            let narrowed = narrow_shape(&cur, target);
            if !matches!(cur, Shape::Bottom) && matches!(narrowed, Shape::Bottom) {
                env.unreachable = true;
            }
            self.write_place(record, in_prime, vars, narrowed, None, env);
        }
    }

    fn narrow_non_place_eq(&self, place: &Expr, other: &Expr, eq: bool, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        if matches!(&*place.kind, ExprKind::FnApp { .. } | ExprKind::If { .. } | ExprKind::Case { .. }) && !expr_mentions_free_at(place) {
            let Some(cur) = self.infer_narrow_expr(place, in_prime, vars, env, 2000) else { return };
            let Some(other_s) = self.infer_narrow_expr(other, in_prime, vars, env, 2000) else { return };
            if eq {
                if !matches!(cur, Shape::Top | Shape::Bottom) && !matches!(other_s, Shape::Top | Shape::Bottom) {
                    let narrowed = narrow_shape(&cur, &other_s);
                    if matches!(narrowed, Shape::Bottom) {
                        env.unreachable = true;
                    }
                    if narrowed != cur {
                        env.expr_overrides.push((place.clone(), in_prime, narrowed));
                    }
                }
            } else if let Some(excluded) = exclude_single_value(&cur, &other_s) {
                if !matches!(cur, Shape::Bottom) && matches!(excluded, Shape::Bottom) {
                    env.unreachable = true;
                }
                env.expr_overrides.push((place.clone(), in_prime, excluded));
            }
        } else {
            let Some(sa) = self.infer_narrow_expr(place, in_prime, vars, env, 2000) else { return };
            let Some(sb) = self.infer_narrow_expr(other, in_prime, vars, env, 2000) else { return };
            if (!eq && is_singleton_equal(&sa, &sb))
                || (eq
                    && !matches!(sa, Shape::Top | Shape::Bottom)
                    && !matches!(sb, Shape::Top | Shape::Bottom)
                    && matches!(narrow_shape(&sa, &sb), Shape::Bottom))
            {
                env.unreachable = true;
            }
        }
    }

    fn narrow_int_cmp(&self, place: &Expr, op: B, k: i32, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        if let ExprKind::Builtin { op: B::Cardinality, args } = &*place.kind {
            if args.len() == 1 && ((op == B::Gt && k >= 0) || (op == B::Ge && k >= 1)) {
                env.nonempty_sets.push((args[0].clone(), in_prime));
            }
            return;
        }
        if let ExprKind::Builtin { op: B::Len, args } = &*place.kind {
            if args.len() == 1 {
                self.narrow_seq_len(&args[0], op, k, in_prime, vars, env);
            }
            return;
        }
        if let ExprKind::Builtin { op: B::BagCardinality, args } = &*place.kind {
            if args.len() == 1 {
                self.narrow_bag_card(&args[0], op, k, in_prime, vars, env);
            }
            return;
        }
        if let ExprKind::Builtin { op: B::CopiesIn, args } = &*place.kind {
            if let [elem, bag] = args.as_slice() {
                self.narrow_copies_in((elem, bag), op, k, in_prime, vars, env);
            }
            return;
        }
        let Some(Shape::Int(bounds)) = self.read_place(place, in_prime, vars, env) else {
            if let Some(Shape::Int(Some(b))) = self.infer_narrow_expr(place, in_prime, vars, env, 2000) {
                if restrict_int_interval(b, op, k).is_none() {
                    env.unreachable = true;
                }
            }
            return;
        };
        match bounds {
            Some(b) => match restrict_int_interval(b, op, k) {
                Some(next) => self.write_place(place, in_prime, vars, Shape::Int(Some(next)), None, env),
                None => env.unreachable = true,
            },
            // Unbounded `Shape::Int(None)` ranges over mathematical integers (not just `i32`):
            // if `x < i32::MIN` or `x > i32::MAX` yields `None`, leave the place unbounded rather
            // than marking the branch unreachable.
            None => {
                if let Some(next) = restrict_int_interval((i32::MIN, i32::MAX), op, k) {
                    self.write_place(place, in_prime, vars, Shape::Int(Some(next)), None, env);
                }
            }
        }
    }

    fn narrow_seq_len(&self, place: &Expr, op: B, k: i32, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        let Some(cur) = self.read_place(place, in_prime, vars, env) else { return };
        if let Shape::Tuple(ts) = &cur {
            let len = ts.len() as i32;
            let holds = match op {
                B::Lt => len < k,
                B::Le => len <= k,
                B::Gt => len > k,
                B::Ge => len >= k,
                _ => true,
            };
            if !holds {
                self.write_place(place, in_prime, vars, Shape::Bottom, None, env);
            }
            return;
        }
        let Shape::Seq { elem, min_len, max_len } = cur else { return };
        let (mut lo, mut hi) = (min_len, max_len);
        match op {
            B::Lt => {
                if k <= 0 {
                    return;
                }
                let bound = (k - 1) as u32;
                hi = Some(hi.map_or(bound, |m| m.min(bound)));
            }
            B::Le => {
                if k < 0 {
                    return;
                }
                let bound = k as u32;
                hi = Some(hi.map_or(bound, |m| m.min(bound)));
            }
            B::Gt => {
                if k >= 0 {
                    lo = lo.max((k as u32).saturating_add(1));
                }
            }
            B::Ge => {
                if k >= 0 {
                    lo = lo.max(k as u32);
                }
            }
            _ => return,
        }
        if hi.is_none_or(|h| lo <= h) {
            self.write_place(place, in_prime, vars, Shape::Seq { elem, min_len: lo, max_len: hi }, None, env);
        }
    }

    fn narrow_bag_card(&self, bag: &Expr, op: B, k: i32, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        let max_total = match op {
            B::Lt => k.checked_sub(1),
            B::Le => Some(k),
            _ => None,
        };
        let Some(max_total) = max_total else { return };
        let Some(Shape::Func { dom, exact_dom, range, max_dom }) = self.read_place(bag, in_prime, vars, env) else {
            return;
        };
        // Only narrow an already-proved bag (`lo >= 1`) or empty bag; never fabricate positivity.
        if max_total < 0 {
            return;
        }
        if max_total == 0 {
            if matches!(*range, Shape::Bottom) || matches!(*range, Shape::Int(Some((lo, _))) if lo >= 1) {
                self.write_place(bag, in_prime, vars, super::bags::empty_bag_shape(), None, env);
            }
            return;
        }
        let Shape::Int(Some((lo, hi))) = *range else { return };
        if lo < 1 {
            return;
        }
        let new_hi = hi.min(max_total);
        let new_max_dom = Some(max_dom.map_or(max_total as u32, |m| m.min(max_total as u32)));
        if lo <= new_hi {
            self.write_place(
                bag,
                in_prime,
                vars,
                Shape::Func { dom, exact_dom, range: Box::new(Shape::Int(Some((lo, new_hi)))), max_dom: new_max_dom },
                None,
                env,
            );
        }
    }

    fn narrow_copies_in(&self, (elem, bag): (&Expr, &Expr), op: B, k: i32, in_prime: bool, vars: &[Shape], env: &mut CheckEnv) {
        let Some(key) = fn_app_place(bag, std::slice::from_ref(elem), in_prime) else { return };
        let cur = if let Some(ov) = env.fn_app_overrides.get(&key) {
            ov.clone()
        } else {
            let Some(fs) = self.read_place(bag, in_prime, vars, env) else { return };
            fn_app_range(&fs)
        };
        let Shape::Int(bounds) = cur else { return };
        let (lo, hi) = bounds.unwrap_or((i32::MIN, i32::MAX));
        let (nlo, nhi, implies_in_dom) = match op {
            B::Lt => (lo, hi.min(k.saturating_sub(1)), false),
            B::Le => (lo, hi.min(k), false),
            B::Gt => (lo.max(k.saturating_add(1)), hi, k >= 0),
            B::Ge => (lo.max(k), hi, k >= 1),
            _ => return,
        };
        if implies_in_dom {
            env.proven_in_dom.push((elem.clone(), bag.clone(), in_prime));
        }
        if nlo <= nhi {
            env.fn_app_overrides.insert(key, Shape::Int(Some((nlo, nhi))));
        }
    }

    fn read_place(&self, e: &Expr, in_prime: bool, vars: &[Shape], env: &CheckEnv) -> Option<Shape> {
        match &*e.kind {
            ExprKind::Var(v) => Some(env.var_overrides.get(&(*v, in_prime)).cloned().unwrap_or_else(|| vars[v.idx()].clone())),
            ExprKind::Local(l) => env.locals.get(l).cloned(),
            ExprKind::Field { record, field } => {
                let rs = self.read_place(record, in_prime, vars, env)?;
                Some(field_of_shape(&rs, field))
            }
            ExprKind::FnApp { func, args } => {
                if let Some(key) = fn_app_place(func, args, in_prime) {
                    if let Some(ov) = env.fn_app_overrides.get(&key) {
                        return Some(ov.clone());
                    }
                }
                let mut base = self.read_place(func, in_prime, vars, env).map(|fs| fn_app_range(&fs));
                for (oe, op, os) in &env.expr_overrides {
                    if expr_alpha_eq(e, in_prime, oe, *op) {
                        base = Some(match base {
                            Some(b) => narrow_shape(&b, os),
                            None => os.clone(),
                        });
                    }
                }
                base
            }
            _ => None,
        }
    }

    fn write_place(&self, e: &Expr, in_prime: bool, vars: &[Shape], shape: Shape, origin: Option<(Expr, bool)>, env: &mut CheckEnv) {
        match &*e.kind {
            ExprKind::Var(v) => {
                let phase_lit = (!in_prime && (!self.phase_int_bounds.is_empty() || !self.phase_var_shapes.is_empty()))
                    .then(|| singleton_lit_val(&shape))
                    .flatten();
                env.bind_var_override(*v, in_prime, shape);
                if let Some(lit) = phase_lit {
                    if let Some(shapes) = self.phase_var_shapes.get(&(*v, lit.clone())) {
                        for (tv, tsh) in shapes {
                            let cur = env.var_overrides.get(&(*tv, false)).cloned().unwrap_or_else(|| vars[tv.idx()].clone());
                            let refined = narrow_shape(&cur, tsh);
                            if matches!(refined, Shape::Bottom) {
                                env.unreachable = true;
                            } else {
                                env.bind_var_override(*tv, false, refined);
                            }
                        }
                    }
                    if let Some(bounds) = self.phase_int_bounds.get(&(*v, lit)) {
                        for &(cv, lo, hi) in bounds {
                            let cur = env.var_overrides.get(&(cv, false)).cloned().unwrap_or_else(|| vars[cv.idx()].clone());
                            let refined = match cur {
                                Shape::Int(Some((clo, chi))) => {
                                    let nlo = clo.max(lo);
                                    let nhi = chi.min(hi);
                                    if nlo <= nhi {
                                        Some(Shape::Int(Some((nlo, nhi))))
                                    } else {
                                        env.unreachable = true;
                                        None
                                    }
                                }
                                Shape::Int(None) => Some(Shape::Int(Some((lo, hi)))),
                                _ => None,
                            };
                            if let Some(sh) = refined {
                                env.bind_var_override(cv, false, sh);
                            }
                        }
                    }
                }
            }
            ExprKind::Local(l) => env.refine_local_shape(*l, shape, origin),
            ExprKind::Field { record, field } => match self.read_place(record, in_prime, vars, env) {
                Some(Shape::Record(mut map)) => {
                    std::sync::Arc::make_mut(&mut map).insert(field.clone(), shape);
                    self.write_place(record, in_prime, vars, Shape::Record(map), None, env);
                }
                // A tagged-record union narrows the field inside every variant
                // that carries it, so `m.acc \in Acceptor` refines `m` instead
                // of being dropped with the union structure.
                Some(Shape::Union(us)) => {
                    let updated: Vec<Shape> = us
                        .iter()
                        .map(|u| match u {
                            Shape::Record(fs) => match fs.get(field) {
                                Some(cur) => {
                                    let mut map = (**fs).clone();
                                    map.insert(field.clone(), narrow_shape(cur, &shape));
                                    Shape::record(map)
                                }
                                None => u.clone(),
                            },
                            _ => u.clone(),
                        })
                        .collect();
                    self.write_place(record, in_prime, vars, Shape::union(updated), None, env);
                }
                _ => {}
            },
            ExprKind::FnApp { func, args } => {
                if let [idx_expr] = args.as_slice() {
                    if let ExprKind::Num(idx) = &*idx_expr.kind {
                        if let Some(Shape::Tuple(mut ts)) = self.read_place(func, in_prime, vars, env) {
                            if *idx >= 1 && (*idx as usize) <= ts.len() {
                                let i = *idx as usize - 1;
                                let narrowed = narrow_shape(&ts[i], &shape);
                                Arc::make_mut(&mut ts)[i] = narrowed;
                                self.write_place(func, in_prime, vars, Shape::Tuple(ts), None, env);
                                return;
                            }
                        }
                    }
                }
                if let Some(key) = fn_app_place(func, args, in_prime) {
                    env.fn_app_overrides.insert(key, shape);
                } else if !expr_mentions_free_at(e) {
                    if let Some((_, _, existing)) =
                        env.expr_overrides.iter_mut().rev().find(|(oe, op, _)| expr_alpha_eq(e, in_prime, oe, *op))
                    {
                        *existing = narrow_shape(existing, &shape);
                    } else {
                        env.expr_overrides.push((e.clone(), in_prime, shape));
                    }
                }
            }
            _ => {}
        }
    }
}
