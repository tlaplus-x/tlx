//! Stateless non-emptiness, affine offset, and comparison helpers shared by
//! `sym_totality::narrow` and sibling totality modules.

use super::shape::*;
use super::TotalityChecker;
use crate::{builtins::Builtin as B, hir::*};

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
        ExprKind::Quant { kind, bounds, .. } if matches!((kind, positive), (QuantKind::Exists, true) | (QuantKind::Forall, false)) => {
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

const MAX_AFFINE_DEPTH: usize = 16;
const MAX_AFFINE_STEPS: usize = 64;

/// Parse an affine integer expression `a * Cardinality(S) + b` (`a != 0`) using
/// checked `i64` arithmetic, bounded recursion depth, and a step budget.
pub(super) fn extract_card_affine(checker: &TotalityChecker<'_>, e: &Expr) -> Option<(Expr, i64, i64)> {
    let mut steps = MAX_AFFINE_STEPS;
    extract_card_affine_rec(checker, e, 0, &mut steps)
}

fn extract_card_affine_rec(checker: &TotalityChecker<'_>, e: &Expr, depth: usize, steps: &mut usize) -> Option<(Expr, i64, i64)> {
    if depth >= MAX_AFFINE_DEPTH || *steps == 0 {
        return None;
    }
    *steps -= 1;
    match &*e.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => extract_card_affine_rec(checker, &args[0], depth + 1, steps),
        ExprKind::Builtin { op: B::Cardinality, args } if args.len() == 1 => Some((args[0].clone(), 1, 0)),
        ExprKind::Builtin { op: B::Neg, args } if args.len() == 1 => {
            let (s, a, b) = extract_card_affine_rec(checker, &args[0], depth + 1, steps)?;
            let na = a.checked_neg()?;
            let nb = b.checked_neg()?;
            (na != 0).then_some((s, na, nb))
        }
        ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 => {
            if let Some(c) = checker.const_exact_i32(&args[1]) {
                let (s, a, b) = extract_card_affine_rec(checker, &args[0], depth + 1, steps)?;
                b.checked_add(i64::from(c)).map(|nb| (s, a, nb))
            } else if let Some(c) = checker.const_exact_i32(&args[0]) {
                let (s, a, b) = extract_card_affine_rec(checker, &args[1], depth + 1, steps)?;
                b.checked_add(i64::from(c)).map(|nb| (s, a, nb))
            } else {
                let (s1, a1, b1) = extract_card_affine_rec(checker, &args[0], depth + 1, steps)?;
                let (s2, a2, b2) = extract_card_affine_rec(checker, &args[1], depth + 1, steps)?;
                if !expr_alpha_eq(&s1, false, &s2, false) {
                    return None;
                }
                let na = a1.checked_add(a2)?;
                let nb = b1.checked_add(b2)?;
                (na != 0).then_some((s1, na, nb))
            }
        }
        ExprKind::Builtin { op: B::Minus, args } if args.len() == 2 => {
            if let Some(c) = checker.const_exact_i32(&args[1]) {
                let (s, a, b) = extract_card_affine_rec(checker, &args[0], depth + 1, steps)?;
                b.checked_sub(i64::from(c)).map(|nb| (s, a, nb))
            } else if let Some(c) = checker.const_exact_i32(&args[0]) {
                let (s, a, b) = extract_card_affine_rec(checker, &args[1], depth + 1, steps)?;
                let na = a.checked_neg()?;
                let nb = i64::from(c).checked_sub(b)?;
                (na != 0).then_some((s, na, nb))
            } else {
                let (s1, a1, b1) = extract_card_affine_rec(checker, &args[0], depth + 1, steps)?;
                let (s2, a2, b2) = extract_card_affine_rec(checker, &args[1], depth + 1, steps)?;
                if !expr_alpha_eq(&s1, false, &s2, false) {
                    return None;
                }
                let na = a1.checked_sub(a2)?;
                let nb = b1.checked_sub(b2)?;
                (na != 0).then_some((s1, na, nb))
            }
        }
        ExprKind::Builtin { op: B::Mul, args } if args.len() == 2 => {
            if let Some(c) = checker.const_exact_i32(&args[1]) {
                if c == 0 {
                    return None;
                }
                let (s, a, b) = extract_card_affine_rec(checker, &args[0], depth + 1, steps)?;
                let factor = i64::from(c);
                let na = a.checked_mul(factor)?;
                let nb = b.checked_mul(factor)?;
                (na != 0).then_some((s, na, nb))
            } else if let Some(c) = checker.const_exact_i32(&args[0]) {
                if c == 0 {
                    return None;
                }
                let (s, a, b) = extract_card_affine_rec(checker, &args[1], depth + 1, steps)?;
                let factor = i64::from(c);
                let na = a.checked_mul(factor)?;
                let nb = b.checked_mul(factor)?;
                (na != 0).then_some((s, na, nb))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// True iff `a * card + b == k` (when `eq`) or `a * card + b != k` (when `!eq`)
/// rules out `card == 0` for every non-negative integer `card`.
pub(super) fn affine_eq_forces_pos_card(a: i64, b: i64, eq: bool, k: i64) -> bool {
    a != 0 && if eq { b != k } else { b == k }
}

/// True iff `a * card + b <op> k` (with `a != 0`) rules out `card == 0` for
/// every non-negative integer `card` (monotone direction only).
pub(super) fn affine_cmp_forces_pos_card(a: i64, b: i64, op: B, k: i64) -> bool {
    match op {
        B::Gt if a > 0 => b <= k,
        B::Ge if a > 0 => b < k,
        B::Lt if a < 0 => b >= k,
        B::Le if a < 0 => b > k,
        _ => false,
    }
}

fn card_eq_proves_nonempty(checker: &TotalityChecker<'_>, lhs: &Expr, rhs: &Expr, eq: bool, target: &Expr, gp: bool, tp: bool) -> bool {
    let Some((s, a, b)) = extract_card_affine(checker, lhs) else { return false };
    if let Some(k) = checker.const_exact_i32(rhs) {
        return affine_eq_forces_pos_card(a, b, eq, i64::from(k)) && expr_alpha_eq(&s, gp, target, tp);
    }
    if let Some((s2, a2, b2)) = extract_card_affine(checker, rhs) {
        if expr_alpha_eq(&s, gp, &s2, gp) && expr_alpha_eq(&s, gp, target, tp) {
            if let (Some(da), Some(db)) = (a.checked_sub(a2), b.checked_sub(b2)) {
                return affine_eq_forces_pos_card(da, db, eq, 0);
            }
        }
    }
    false
}

fn card_cmp_proves_nonempty(checker: &TotalityChecker<'_>, lhs: &Expr, op: B, rhs: &Expr, target: &Expr, gp: bool, tp: bool) -> bool {
    let Some((s, a, b)) = extract_card_affine(checker, lhs) else { return false };
    if let Some(k) = checker.const_exact_i32(rhs) {
        return affine_cmp_forces_pos_card(a, b, op, i64::from(k)) && expr_alpha_eq(&s, gp, target, tp);
    }
    if let Some((s2, a2, b2)) = extract_card_affine(checker, rhs) {
        if expr_alpha_eq(&s, gp, &s2, gp) && expr_alpha_eq(&s, gp, target, tp) {
            if let (Some(da), Some(db)) = (a.checked_sub(a2), b.checked_sub(b2)) {
                return affine_cmp_forces_pos_card(da, db, op, 0);
            }
        }
    }
    false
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
