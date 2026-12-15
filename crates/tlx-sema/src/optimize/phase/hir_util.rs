//! Shared structural HIR walkers and predicates used by several projection
//! passes.
//!
//! These queries inspect only [`Expr`] structure: the shape of an `UNCHANGED`
//! argument, whether a variable or local is referenced, the highest allocated
//! `LocalId`, and syntactic comparison. They carry no pass-specific domain,
//! field-summary or certificate-IR rules; those stay with the pass that owns
//! them (for example the `independent` rules of the age, threshold and nested
//! ordered emitters).

use std::collections::{BTreeSet, HashSet, VecDeque};

use super::domain::{Atom, Domains};
use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::{visit, Program};

/// Walk every variable inside an `UNCHANGED` frame expression (`Var` or nested
/// `Tuple`), returning `true` iff every leaf is a bare `Var`.
fn visit_unchanged_vars(e: &Expr, f: &mut impl FnMut(VarId, &Expr)) -> bool {
    match &*e.kind {
        ExprKind::Var(v) => {
            f(*v, e);
            true
        }
        ExprKind::Tuple(es) => {
            let mut all_ok = true;
            for x in es {
                all_ok &= visit_unchanged_vars(x, f);
            }
            all_ok
        }
        _ => false,
    }
}

/// True for an `UNCHANGED` argument that is a bare variable or a tuple of such
/// frames. Any computed expression makes `UNCHANGED` a guard rather than a
/// frame, so it is not accepted here.
pub(in crate::optimize::phase) fn ordinary_unchanged(e: &Expr) -> bool {
    visit_unchanged_vars(e, &mut |_, _| {})
}

/// True when `term` is an ordinary `UNCHANGED` frame (`Var` or nested `Tuple`
/// of `Var`s) that includes `var`.
pub(in crate::optimize::phase) fn is_ordinary_unchanged_of(term: &Expr, var: VarId) -> bool {
    matches!(&*term.kind, ExprKind::Builtin { op: B::Unchanged, args }
        if args.len() == 1 && ordinary_unchanged(&args[0]) && mentions_var(&args[0], var))
}

/// Collect every state variable inside an `UNCHANGED` frame expression,
/// recursing into nested tuples and ignoring non-variable leaves.
pub(in crate::optimize::phase) fn collect_unchanged_vars(e: &Expr, out: &mut Vec<VarId>) {
    let _ = visit_unchanged_vars(e, &mut |v, _| out.push(v));
}

/// Collect every variable expression inside an ordinary `UNCHANGED` frame that
/// is not excluded by `exclude`. Fails closed (`None`) on non-variable /
/// non-tuple expressions without retaining partial pushes.
pub(in crate::optimize::phase) fn collect_unchanged_excluding(
    e: &Expr,
    exclude: &mut impl FnMut(VarId) -> bool,
    out: &mut Vec<Expr>,
) -> Option<()> {
    let mark = out.len();
    if visit_unchanged_vars(e, &mut |v, expr| {
        if !exclude(v) {
            out.push(expr.clone());
        }
    }) {
        Some(())
    } else {
        out.truncate(mark);
        None
    }
}

/// Strip any enclosing unary `TLCEval(...)` wrappers from `e`.
pub fn unwrap_tlc_eval(mut e: &Expr) -> &Expr {
    while let ExprKind::Builtin { op: B::TLCEval, args } = &*e.kind {
        if args.len() == 1 {
            e = &args[0];
        } else {
            break;
        }
    }
    e
}

/// Binary integer extremum recognized from a conditional expression
/// (`IF a >= b THEN a ELSE b` and its equivalent comparison/branch spellings).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtremaKind {
    Max,
    Min,
}

fn expr_contains_volatile(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Builtin { op, .. } | ExprKind::Apply { op: OpRef::Builtin(op), .. } if op.is_volatile() => true,
        _ => {
            let mut found = false;
            visit::children(e, &mut |c| found |= expr_contains_volatile(c));
            found
        }
    }
}

/// Classify a conditional `IF cond THEN then_br ELSE else_br` as binary integer
/// `max(lhs, rhs)` or `min(lhs, rhs)` across all 8 comparison/branch spellings
/// (stripping transparent `TLCEval` wrappers and optional unary `~` negations on
/// `cond`), using alpha-equivalent structural equality on pure subexpressions.
pub fn classify_extrema_ite<'a>(cond: &'a Expr, then_br: &'a Expr, else_br: &'a Expr) -> Option<(ExtremaKind, &'a Expr, &'a Expr)> {
    let mut c = unwrap_tlc_eval(cond);
    let mut negated = false;
    while let ExprKind::Builtin { op: B::Not, args } = &*c.kind {
        let [inner] = args.as_slice() else { return None };
        negated = !negated;
        c = unwrap_tlc_eval(inner);
    }
    let ExprKind::Builtin { op, args } = &*c.kind else { return None };
    let [lhs, rhs] = args.as_slice() else { return None };
    let is_ge_gt = match op {
        B::Ge | B::Gt => !negated,
        B::Le | B::Lt => negated,
        _ => return None,
    };
    let lhs = unwrap_tlc_eval(lhs);
    let rhs = unwrap_tlc_eval(rhs);
    if expr_contains_volatile(lhs) || expr_contains_volatile(rhs) {
        return None;
    }
    let then_br = unwrap_tlc_eval(then_br);
    let else_br = unwrap_tlc_eval(else_br);
    if expr_alpha_eq_strict_prime(then_br, lhs) && expr_alpha_eq_strict_prime(else_br, rhs) {
        let kind = if is_ge_gt { ExtremaKind::Max } else { ExtremaKind::Min };
        Some((kind, lhs, rhs))
    } else if expr_alpha_eq_strict_prime(then_br, rhs) && expr_alpha_eq_strict_prime(else_br, lhs) {
        let kind = if is_ge_gt { ExtremaKind::Min } else { ExtremaKind::Max };
        Some((kind, lhs, rhs))
    } else {
        None
    }
}

/// Whether `e` references any state variable accepted by `selected`.
pub(in crate::optimize::phase) fn mentions_var_where(e: &Expr, selected: &mut impl FnMut(VarId) -> bool) -> bool {
    let selected_var = match &*e.kind {
        ExprKind::Var(v) => selected(*v),
        _ => false,
    };
    if selected_var {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |child| found |= mentions_var_where(child, selected));
    found
}

/// Whether `e` references any state variable.
pub(in crate::optimize::phase) fn mentions_any_var(e: &Expr) -> bool {
    mentions_var_where(e, &mut |_| true)
}

/// Whether `e` references state variable `var`.
pub(in crate::optimize::phase) fn mentions_var(e: &Expr, var: VarId) -> bool {
    mentions_var_where(e, &mut |v| v == var)
}

/// Whether `e` references any state variable in `vars`.
pub(in crate::optimize::phase) fn mentions_vars(e: &Expr, vars: &[VarId]) -> bool {
    mentions_var_where(e, &mut |v| vars.contains(&v))
}

/// Whether `e` contains any prime (`x'`) or `UNCHANGED` operator.
pub(in crate::optimize::phase) fn mentions_prime_or_unchanged(e: &Expr) -> bool {
    if matches!(&*e.kind, ExprKind::Builtin { op: B::Prime | B::Unchanged, .. }) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |child| found |= mentions_prime_or_unchanged(child));
    found
}

/// Whether `e` references `target` inside a `Prime` or `UNCHANGED` context
/// (starting from `in_prime`).
pub(in crate::optimize::phase) fn mentions_primed_var(e: &Expr, in_prime: bool, target: VarId) -> bool {
    match &*e.kind {
        ExprKind::Var(v) => in_prime && *v == target,
        ExprKind::Builtin { op: B::Prime | B::Unchanged, args } => args.iter().any(|a| mentions_primed_var(a, true, target)),
        _ => {
            let mut found = false;
            visit::children(e, &mut |c| found |= mentions_primed_var(c, in_prime, target));
            found
        }
    }
}

/// Whether `e` references bound variable or operator parameter `local`.
pub(in crate::optimize::phase) fn mentions_local(e: &Expr, local: LocalId) -> bool {
    if matches!(&*e.kind, ExprKind::Local(id) if *id == local) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |child| found |= mentions_local(child, local));
    found
}

/// The highest `LocalId` used by `e` or declared by one of its binders.
///
/// Bound declarations are included even when the body never references them:
/// a fresh hole allocated above this id cannot be captured by an unused bound
/// variable.
pub(in crate::optimize::phase) fn max_local(e: &Expr) -> u32 {
    let mut max = 0;
    let mut ids = |ids: &[LocalId]| {
        for id in ids {
            max = max.max(id.0);
        }
    };
    match &*e.kind {
        ExprKind::Local(id) => ids(&[*id]),
        ExprKind::Quant { bounds, .. } | ExprKind::FnConstruct { bounds, .. } | ExprKind::SetMap { bounds, .. } => {
            for b in bounds {
                ids(b.vars.locals());
            }
        }
        ExprKind::SetFilter { bound, .. } => ids(bound.vars.locals()),
        ExprKind::Choose { vars, .. } => ids(vars.locals()),
        ExprKind::Lambda { params, .. } => ids(params),
        ExprKind::QuantUnbounded { vars, .. } | ExprKind::TemporalQuant { vars, .. } => ids(vars),
        _ => {}
    }
    crate::visit::children(e, &mut |e| max = max.max(max_local(e)));
    max
}

/// First fresh `LocalId` strictly above both `program.locals` and every local
/// referenced or bound inside `exprs`, preventing capture when re-normalizing
/// an expression that already contains caller-allocated locals.
pub(in crate::optimize::phase) fn next_fresh_local(program: &Program, exprs: &[Expr]) -> u32 {
    exprs.iter().map(max_local).fold(program.locals.len() as u32, |acc, m| acc.max(m.saturating_add(1)))
}

/// Expand a definition's body into a single HIR expression (`DefKind::Fn`
/// becomes `ExprKind::FnConstruct`), returning `None` for `DefKind::Pending`.
pub(in crate::optimize::phase) fn def_body(d: &Def) -> Option<Expr> {
    match &d.kind {
        DefKind::Op(body) => Some(body.clone()),
        DefKind::Fn { bounds, body } => Some(Expr::new(ExprKind::FnConstruct { bounds: bounds.clone(), body: body.clone() }, d.span)),
        DefKind::Pending => None,
    }
}

/// Visit every [`DefId`] referenced by `e` (direct calls, operator arguments,
/// and `LET`-bound definitions).
pub(in crate::optimize::phase) fn collect_def_callees(e: &Expr, f: &mut impl FnMut(DefId)) {
    match &*e.kind {
        ExprKind::Apply { op: OpRef::Def(d), .. } | ExprKind::OpArg(OpRef::Def(d)) => f(*d),
        ExprKind::Let { defs, .. } => defs.iter().for_each(|d| f(*d)),
        _ => {}
    }
    visit::children(e, &mut |c| collect_def_callees(c, f));
}

/// Whether `root` is (directly or transitively) recursive. Unresolved
/// (`DefKind::Pending`) bodies and an exhausted work budget count as recursive
/// so callers fail closed.
pub(in crate::optimize::phase) fn def_is_recursive(program: &Program, root: DefId) -> bool {
    let mut seen = HashSet::new();
    let mut stack = vec![root];
    let mut work = 10_000usize;
    while let Some(d) = stack.pop() {
        if work == 0 {
            return true;
        }
        work -= 1;
        let mut reaches_root = false;
        let mut push_callee = |c: DefId| {
            if c == root {
                reaches_root = true;
            } else if seen.insert(c) {
                stack.push(c);
            }
        };
        match &program.defs[d.idx()].kind {
            DefKind::Op(body) => collect_def_callees(body, &mut push_callee),
            DefKind::Fn { bounds, body } => {
                for b in bounds {
                    collect_def_callees(&b.set, &mut push_callee);
                }
                collect_def_callees(body, &mut push_callee);
            }
            DefKind::Pending => return true,
        }
        if reaches_root {
            return true;
        }
    }
    false
}

/// A natural-number scalar atom in `0..=i32::MAX`, if `domains` proves one.
pub(in crate::optimize::phase) fn atom_nat(domains: &Domains, e: &Expr) -> Option<i128> {
    let Atom::Num(n) = domains.atom_value(e)? else { return None };
    (0..=i128::from(i32::MAX)).contains(&n).then_some(n)
}

/// Whether `a` and `b` are structurally identical over the scalar, tuple,
/// set-enumeration, field, function-application and builtin applications
/// compared by the threshold-counter and `sym_norm` passes.
pub(in crate::optimize::phase) fn expr_structurally_eq(a: &Expr, b: &Expr) -> bool {
    match (&*a.kind, &*b.kind) {
        (ExprKind::Var(x), ExprKind::Var(y)) => x == y,
        (ExprKind::Local(x), ExprKind::Local(y)) => x == y,
        (ExprKind::Const(x), ExprKind::Const(y)) => x == y,
        (ExprKind::Num(x), ExprKind::Num(y)) => x == y,
        (ExprKind::Str(x), ExprKind::Str(y)) => x == y,
        (ExprKind::Bool(x), ExprKind::Bool(y)) => x == y,
        (ExprKind::CfgLiteral(x), ExprKind::CfgLiteral(y)) => x == y,
        (ExprKind::Tuple(xs), ExprKind::Tuple(ys)) | (ExprKind::SetEnum(xs), ExprKind::SetEnum(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| expr_structurally_eq(x, y))
        }
        (ExprKind::Field { record: r1, field: f1 }, ExprKind::Field { record: r2, field: f2 }) => f1 == f2 && expr_structurally_eq(r1, r2),
        (ExprKind::FnApp { func: f1, args: a1 }, ExprKind::FnApp { func: f2, args: a2 }) => {
            a1.len() == a2.len() && expr_structurally_eq(f1, f2) && a1.iter().zip(a2).all(|(x, y)| expr_structurally_eq(x, y))
        }
        (ExprKind::Builtin { op: o1, args: a1 }, ExprKind::Builtin { op: o2, args: a2 }) => {
            o1 == o2 && a1.len() == a2.len() && a1.iter().zip(a2).all(|(x, y)| expr_structurally_eq(x, y))
        }
        _ => false,
    }
}

/// Alpha-equivalent structural equality on HIR expressions (ignoring spans).
pub(in crate::optimize::phase) fn expr_alpha_eq(a: &Expr, b: &Expr) -> bool {
    expr_alpha_eq_primed(a, false, b, false, &[])
}

/// Replace every `target'` (`B::Prime(Var(target))`) in `e` with `repl`.
pub(in crate::optimize::phase) fn subst_primed_var(e: &mut Expr, target: VarId, repl: &Expr) {
    if let ExprKind::Builtin { op: B::Prime, args } = &*e.kind {
        if args.len() == 1 && matches!(&*args[0].kind, ExprKind::Var(v) if *v == target) {
            *e = repl.clone();
            return;
        }
    }
    crate::visit::children_mut(e, &mut |c| subst_primed_var(c, target, repl));
}

/// Alpha-equivalent structural equality seeded with an initial local-binder mapping.
pub(in crate::optimize::phase) fn expr_alpha_eq_with_locals(a: &Expr, b: &Expr, locals: &[(LocalId, LocalId)]) -> bool {
    expr_alpha_eq_primed(a, false, b, false, locals)
}

/// Alpha-equivalent structural equality on raw or normalized HIR expressions
/// that treats `Prime` as a strict syntactic boundary (never distributing `'`
/// across operator calls or operator parameters).
fn expr_alpha_eq_strict_prime(a: &Expr, b: &Expr) -> bool {
    let mut map = Vec::new();
    let mut budget = 4096usize;
    expr_alpha_eq_rec(a, false, b, false, false, &mut map, &mut budget)
}

/// Budgeted, bijective, prime-context-aware alpha-equivalent structural equality on HIR
/// expressions (ignoring spans and transparent `TLCEval` wrappers).
pub(in crate::optimize::phase) fn expr_alpha_eq_primed(a: &Expr, ap: bool, b: &Expr, bp: bool, locals: &[(LocalId, LocalId)]) -> bool {
    let mut map = locals.to_vec();
    let mut budget = 4096usize;
    expr_alpha_eq_rec(a, ap, b, bp, true, &mut map, &mut budget)
}

fn push_bound_vars_alpha(v1: &BoundVars, v2: &BoundVars, map: &mut Vec<(LocalId, LocalId)>) -> Option<usize> {
    match (v1, v2) {
        (BoundVars::Many(a), BoundVars::Many(b)) | (BoundVars::Tuple(a), BoundVars::Tuple(b)) if a.len() == b.len() => {
            for (&x, &y) in a.iter().zip(b.iter()) {
                map.push((x, y));
            }
            Some(a.len())
        }
        _ => None,
    }
}

fn expr_alpha_eq_rec(
    a: &Expr,
    ap: bool,
    b: &Expr,
    bp: bool,
    distribute_prime: bool,
    map: &mut Vec<(LocalId, LocalId)>,
    budget: &mut usize,
) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match (&*a.kind, &*b.kind) {
        (ExprKind::Builtin { op: B::TLCEval, args }, _) if args.len() == 1 => {
            expr_alpha_eq_rec(&args[0], ap, b, bp, distribute_prime, map, budget)
        }
        (_, ExprKind::Builtin { op: B::TLCEval, args }) if args.len() == 1 => {
            expr_alpha_eq_rec(a, ap, &args[0], bp, distribute_prime, map, budget)
        }
        (ExprKind::Builtin { op: B::Prime, args: aa }, _) if distribute_prime && !ap && aa.len() == 1 => {
            expr_alpha_eq_rec(&aa[0], true, b, bp, distribute_prime, map, budget)
        }
        (_, ExprKind::Builtin { op: B::Prime, args: ba }) if distribute_prime && !bp && ba.len() == 1 => {
            expr_alpha_eq_rec(a, ap, &ba[0], true, distribute_prime, map, budget)
        }
        (ExprKind::Var(v1), ExprKind::Var(v2)) => v1 == v2 && ap == bp,
        (ExprKind::Local(l1), ExprKind::Local(l2)) => {
            for &(x, y) in map.iter().rev() {
                if x == *l1 || y == *l2 {
                    return x == *l1 && y == *l2;
                }
            }
            l1 == l2
        }
        (ExprKind::Const(c1), ExprKind::Const(c2)) => c1 == c2,
        (ExprKind::Num(n1), ExprKind::Num(n2)) => n1 == n2,
        (ExprKind::Decimal(d1), ExprKind::Decimal(d2)) => d1 == d2,
        (ExprKind::Str(s1), ExprKind::Str(s2)) => s1 == s2,
        (ExprKind::Bool(b1), ExprKind::Bool(b2)) => b1 == b2,
        (ExprKind::CfgLiteral(v1), ExprKind::CfgLiteral(v2)) => v1 == v2,
        (ExprKind::At, ExprKind::At) => ap == bp,
        (ExprKind::Field { record: r1, field: f1 }, ExprKind::Field { record: r2, field: f2 }) => {
            f1 == f2 && expr_alpha_eq_rec(r1, ap, r2, bp, distribute_prime, map, budget)
        }
        (ExprKind::FnApp { func: f1, args: a1 }, ExprKind::FnApp { func: f2, args: a2 }) => {
            a1.len() == a2.len()
                && expr_alpha_eq_rec(f1, ap, f2, bp, distribute_prime, map, budget)
                && a1.iter().zip(a2).all(|(x, y)| expr_alpha_eq_rec(x, ap, y, bp, distribute_prime, map, budget))
        }
        (ExprKind::Tuple(a1), ExprKind::Tuple(a2))
        | (ExprKind::SetEnum(a1), ExprKind::SetEnum(a2))
        | (ExprKind::And(a1), ExprKind::And(a2))
        | (ExprKind::Or(a1), ExprKind::Or(a2)) => {
            a1.len() == a2.len() && a1.iter().zip(a2).all(|(x, y)| expr_alpha_eq_rec(x, ap, y, bp, distribute_prime, map, budget))
        }
        (ExprKind::Record(f1), ExprKind::Record(f2)) | (ExprKind::RecordSet(f1), ExprKind::RecordSet(f2)) => {
            f1.len() == f2.len()
                && f1
                    .iter()
                    .zip(f2)
                    .all(|((k1, v1), (k2, v2))| k1 == k2 && expr_alpha_eq_rec(v1, ap, v2, bp, distribute_prime, map, budget))
        }
        (ExprKind::FnSet { domain: d1, range: r1 }, ExprKind::FnSet { domain: d2, range: r2 }) => {
            expr_alpha_eq_rec(d1, ap, d2, bp, distribute_prime, map, budget)
                && expr_alpha_eq_rec(r1, ap, r2, bp, distribute_prime, map, budget)
        }
        (ExprKind::BoxAction { action: a1, sub: s1 }, ExprKind::BoxAction { action: a2, sub: s2 })
        | (ExprKind::AngleAction { action: a1, sub: s1 }, ExprKind::AngleAction { action: a2, sub: s2 }) => {
            ap == bp
                && expr_alpha_eq_rec(a1, ap, a2, bp, distribute_prime, map, budget)
                && expr_alpha_eq_rec(s1, ap, s2, bp, distribute_prime, map, budget)
        }
        (ExprKind::If { cond: c1, then: t1, els: e1 }, ExprKind::If { cond: c2, then: t2, els: e2 }) => {
            expr_alpha_eq_rec(c1, ap, c2, bp, distribute_prime, map, budget)
                && expr_alpha_eq_rec(t1, ap, t2, bp, distribute_prime, map, budget)
                && expr_alpha_eq_rec(e1, ap, e2, bp, distribute_prime, map, budget)
        }
        (ExprKind::Case { arms: a1, other: o1 }, ExprKind::Case { arms: a2, other: o2 }) => {
            a1.len() == a2.len()
                && a1.iter().zip(a2).all(|((c1, v1), (c2, v2))| {
                    expr_alpha_eq_rec(c1, ap, c2, bp, distribute_prime, map, budget)
                        && expr_alpha_eq_rec(v1, ap, v2, bp, distribute_prime, map, budget)
                })
                && match (o1, o2) {
                    (Some(x), Some(y)) => expr_alpha_eq_rec(x, ap, y, bp, distribute_prime, map, budget),
                    (None, None) => true,
                    _ => false,
                }
        }
        (ExprKind::Builtin { op: op1, args: a1 }, ExprKind::Builtin { op: op2, args: a2 }) => {
            op1 == op2
                && (!matches!(op1, B::Prime | B::Unchanged | B::Enabled) || ap == bp)
                && a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(x, y)| expr_alpha_eq_rec(x, ap, y, bp, distribute_prime, map, budget))
        }
        (ExprKind::Apply { op: op1, args: a1 }, ExprKind::Apply { op: op2, args: a2 }) => {
            ap == bp
                && op1 == op2
                && a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(x, y)| expr_alpha_eq_rec(x, ap, y, bp, distribute_prime, map, budget))
        }
        (ExprKind::Lambda { params: p1, body: b1 }, ExprKind::Lambda { params: p2, body: b2 }) if p1.len() == p2.len() => {
            let saved = map.len();
            for (&x, &y) in p1.iter().zip(p2.iter()) {
                map.push((x, y));
            }
            let eq = expr_alpha_eq_rec(b1, ap, b2, bp, distribute_prime, map, budget);
            map.truncate(saved);
            eq
        }
        (ExprKind::SetFilter { bound: b1, pred: p1 }, ExprKind::SetFilter { bound: b2, pred: p2 }) => {
            if !expr_alpha_eq_rec(&b1.set, ap, &b2.set, bp, distribute_prime, map, budget) {
                return false;
            }
            let saved = map.len();
            if push_bound_vars_alpha(&b1.vars, &b2.vars, map).is_none() {
                return false;
            }
            let eq = expr_alpha_eq_rec(p1, ap, p2, bp, distribute_prime, map, budget);
            map.truncate(saved);
            eq
        }
        (ExprKind::SetMap { expr: e1, bounds: bs1 }, ExprKind::SetMap { expr: e2, bounds: bs2 })
        | (ExprKind::FnConstruct { bounds: bs1, body: e1 }, ExprKind::FnConstruct { bounds: bs2, body: e2 }) => {
            if bs1.len() != bs2.len() {
                return false;
            }
            let saved = map.len();
            for (b1, b2) in bs1.iter().zip(bs2.iter()) {
                if !expr_alpha_eq_rec(&b1.set, ap, &b2.set, bp, distribute_prime, map, budget)
                    || push_bound_vars_alpha(&b1.vars, &b2.vars, map).is_none()
                {
                    map.truncate(saved);
                    return false;
                }
            }
            let eq = expr_alpha_eq_rec(e1, ap, e2, bp, distribute_prime, map, budget);
            map.truncate(saved);
            eq
        }
        (ExprKind::Quant { kind: k1, bounds: bs1, body: e1 }, ExprKind::Quant { kind: k2, bounds: bs2, body: e2 })
            if k1 == k2 && bs1.len() == bs2.len() =>
        {
            let saved = map.len();
            for (b1, b2) in bs1.iter().zip(bs2.iter()) {
                if !expr_alpha_eq_rec(&b1.set, ap, &b2.set, bp, distribute_prime, map, budget)
                    || push_bound_vars_alpha(&b1.vars, &b2.vars, map).is_none()
                {
                    map.truncate(saved);
                    return false;
                }
            }
            let eq = expr_alpha_eq_rec(e1, ap, e2, bp, distribute_prime, map, budget);
            map.truncate(saved);
            eq
        }
        (ExprKind::Choose { vars: v1, set: s1, body: e1 }, ExprKind::Choose { vars: v2, set: s2, body: e2 }) => {
            let sets_eq = match (s1, s2) {
                (Some(x), Some(y)) => expr_alpha_eq_rec(x, ap, y, bp, distribute_prime, map, budget),
                (None, None) => true,
                _ => false,
            };
            if !sets_eq {
                return false;
            }
            let saved = map.len();
            if push_bound_vars_alpha(v1, v2, map).is_none() {
                return false;
            }
            let eq = expr_alpha_eq_rec(e1, ap, e2, bp, distribute_prime, map, budget);
            map.truncate(saved);
            eq
        }
        (ExprKind::Except { base: b1, updates: u1 }, ExprKind::Except { base: b2, updates: u2 }) => {
            u1.len() == u2.len()
                && expr_alpha_eq_rec(b1, ap, b2, bp, distribute_prime, map, budget)
                && u1.iter().zip(u2).all(|((p1, r1), (p2, r2))| {
                    p1.len() == p2.len()
                        && p1.iter().zip(p2).all(|(k1, k2)| match (k1, k2) {
                            (ExceptKey::Field(f1), ExceptKey::Field(f2)) => f1 == f2,
                            (ExceptKey::Index(x1), ExceptKey::Index(x2)) => {
                                x1.len() == x2.len()
                                    && x1.iter().zip(x2).all(|(i1, i2)| expr_alpha_eq_rec(i1, ap, i2, bp, distribute_prime, map, budget))
                            }
                            _ => false,
                        })
                        && expr_alpha_eq_rec(r1, ap, r2, bp, distribute_prime, map, budget)
                })
        }
        _ => false,
    }
}

/// Computes longest-path-to-sink ranks on a finite directed graph (`rank[u] > rank[v]`
/// for every edge `u -> v`, with sinks at rank `0`). Returns `Err(remaining_cycle_nodes)`
/// containing vertices that could not be peeled from sinks if the graph has a cycle.
pub(in crate::optimize::phase) fn compute_dag_ranks(adj: &[BTreeSet<usize>]) -> Result<Vec<usize>, BTreeSet<usize>> {
    let n = adj.len();
    let mut out_deg = vec![0usize; n];
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, nbrs) in adj.iter().enumerate() {
        out_deg[u] = nbrs.len();
        for &v in nbrs {
            rev[v].push(u);
        }
    }
    let mut queue = VecDeque::new();
    for (u, &deg) in out_deg.iter().enumerate() {
        if deg == 0 {
            queue.push_back(u);
        }
    }
    let mut ranks = vec![0usize; n];
    let mut visited = 0usize;
    while let Some(v) = queue.pop_front() {
        visited += 1;
        for &u in &rev[v] {
            ranks[u] = ranks[u].max(ranks[v] + 1);
            out_deg[u] -= 1;
            if out_deg[u] == 0 {
                queue.push_back(u);
            }
        }
    }
    if visited == n {
        Ok(ranks)
    } else {
        let cycle_nodes: BTreeSet<usize> = out_deg.iter().enumerate().filter_map(|(u, &d)| (d > 0).then_some(u)).collect();
        Err(cycle_nodes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::builtins::Builtin as B;

    fn e(kind: ExprKind) -> Expr {
        Expr::new(kind, Span::default())
    }

    fn var(id: u32) -> Expr {
        e(ExprKind::Var(VarId(id)))
    }

    fn local(id: u32) -> Expr {
        e(ExprKind::Local(LocalId(id)))
    }

    fn num(n: i128) -> Expr {
        e(ExprKind::Num(n))
    }

    fn quant(bound: u32, body: Expr) -> Expr {
        let bound = Bound { vars: BoundVars::Many(vec![LocalId(bound)]), set: num(1) };
        e(ExprKind::Quant { kind: QuantKind::Forall, bounds: vec![bound], body })
    }

    #[test]
    fn ordinary_unchanged_accepts_variable_frames_only() {
        assert!(ordinary_unchanged(&var(0)));
        assert!(ordinary_unchanged(&e(ExprKind::Tuple(vec![var(0), e(ExprKind::Tuple(vec![var(1)]))]))));
        assert!(!ordinary_unchanged(&num(1)));
        assert!(!ordinary_unchanged(&e(ExprKind::Tuple(vec![var(0), num(1)]))));
        assert!(!ordinary_unchanged(&e(ExprKind::FnApp { func: var(0), args: vec![] })));

        let nested = e(ExprKind::Tuple(vec![var(0), e(ExprKind::Tuple(vec![var(1), var(2)]))]));
        let mut all_vars = Vec::new();
        collect_unchanged_vars(&nested, &mut all_vars);
        assert_eq!(all_vars, vec![VarId(0), VarId(1), VarId(2)]);
        let mut kept = Vec::new();
        assert!(collect_unchanged_excluding(&nested, &mut |v| v == VarId(1), &mut kept).is_some());
        assert_eq!(kept.len(), 2);
        assert!(matches!(&*kept[0].kind, ExprKind::Var(VarId(0))));
        assert!(matches!(&*kept[1].kind, ExprKind::Var(VarId(2))));
        assert!(collect_unchanged_excluding(&e(ExprKind::Tuple(vec![var(0), num(1)])), &mut |_| false, &mut kept).is_none());
        assert_eq!(kept.len(), 2);
    }

    #[test]
    fn mentions_var_follows_children_and_distinguishes_selection() {
        let expr = e(ExprKind::FnApp { func: var(0), args: vec![local(1), num(2)] });
        assert!(mentions_any_var(&expr));
        assert!(!mentions_any_var(&e(ExprKind::Tuple(vec![local(1), num(2)]))));
        assert!(mentions_var(&expr, VarId(0)));
        assert!(!mentions_var(&expr, VarId(1)));
        assert!(mentions_var_where(&expr, &mut |v| v == VarId(0)));
        assert!(mentions_vars(&expr, &[VarId(3), VarId(0)]));
        assert!(!mentions_vars(&expr, &[VarId(2)]));
        assert!(!mentions_local(&expr, LocalId(0)));
        assert!(mentions_local(&expr, LocalId(1)));
        let wrapped = e(ExprKind::Builtin { op: B::TLCEval, args: vec![e(ExprKind::Builtin { op: B::TLCEval, args: vec![var(0)] })] });
        assert!(matches!(&*unwrap_tlc_eval(&wrapped).kind, ExprKind::Var(VarId(0))));
        assert!(!mentions_prime_or_unchanged(&expr));
        assert!(mentions_prime_or_unchanged(&e(ExprKind::Builtin { op: B::Prime, args: vec![var(0)] })));
        assert!(mentions_prime_or_unchanged(&e(ExprKind::Builtin { op: B::Unchanged, args: vec![var(0)] })));

        let unch_pair = e(ExprKind::Builtin { op: B::Unchanged, args: vec![e(ExprKind::Tuple(vec![var(0), var(2)]))] });
        assert!(is_ordinary_unchanged_of(&unch_pair, VarId(0)));
        assert!(is_ordinary_unchanged_of(&unch_pair, VarId(2)));
        assert!(!is_ordinary_unchanged_of(&unch_pair, VarId(1)));
        let unch_computed = e(ExprKind::Builtin { op: B::Unchanged, args: vec![e(ExprKind::Tuple(vec![var(0), num(1)]))] });
        assert!(!is_ordinary_unchanged_of(&unch_computed, VarId(0)));
        assert!(!is_ordinary_unchanged_of(&var(0), VarId(0)));

        let primed_fn = e(ExprKind::Builtin { op: B::Prime, args: vec![e(ExprKind::FnApp { func: var(0), args: vec![var(1)] })] });
        assert!(!mentions_primed_var(&expr, false, VarId(0)));
        assert!(mentions_primed_var(&expr, true, VarId(0)));
        assert!(mentions_primed_var(&primed_fn, false, VarId(0)));
        assert!(mentions_primed_var(&primed_fn, false, VarId(1)));
        assert!(!mentions_primed_var(&primed_fn, false, VarId(2)));
        assert!(mentions_primed_var(&unch_pair, false, VarId(2)));
        assert!(!mentions_primed_var(&unch_pair, false, VarId(1)));
    }

    #[test]
    fn mentions_var_sees_nested_binders() {
        let expr = quant(4, e(ExprKind::Tuple(vec![local(4), e(ExprKind::Builtin { op: B::Prime, args: vec![var(6)] })])));
        assert!(mentions_var(&expr, VarId(6)));
        assert!(!mentions_var(&expr, VarId(5)));
    }

    #[test]
    fn max_local_counts_unused_binder_declarations() {
        assert_eq!(max_local(&num(0)), 0);
        assert_eq!(max_local(&local(7)), 7);
        assert_eq!(max_local(&e(ExprKind::Tuple(vec![local(2), local(5)]))), 5);
        // The binder body does not mention local 9, but a fresh hole above the
        // reported maximum must still not capture it.
        assert_eq!(max_local(&quant(9, num(0))), 9);

        let lambda = e(ExprKind::Lambda { params: vec![LocalId(3)], body: local(1) });
        assert_eq!(max_local(&lambda), 3);

        let choose = e(ExprKind::Choose { vars: BoundVars::Tuple(vec![LocalId(8)]), set: None, body: num(0) });
        assert_eq!(max_local(&choose), 8);
    }

    #[test]
    fn expr_structurally_eq_covers_scalar_container_and_builtin_arms() {
        assert!(expr_structurally_eq(&var(0), &var(0)));
        assert!(!expr_structurally_eq(&var(0), &var(1)));

        let set = e(ExprKind::SetEnum(vec![num(1), e(ExprKind::SetEnum(vec![num(2)]))]));
        assert!(expr_structurally_eq(&set, &set));
        assert!(!expr_structurally_eq(&set, &e(ExprKind::SetEnum(vec![num(1)]))));

        let sum = |a: i128, b: i128| e(ExprKind::Builtin { op: B::Plus, args: vec![num(a), num(b)] });
        assert!(expr_structurally_eq(&sum(1, 2), &sum(1, 2)));
        assert!(!expr_structurally_eq(&sum(1, 2), &sum(2, 1)));
        assert!(!expr_structurally_eq(&sum(1, 2), &e(ExprKind::Builtin { op: B::Minus, args: vec![num(1), num(2)] })));

        let field = |f: &str| e(ExprKind::Field { record: e(ExprKind::Tuple(vec![num(0)])), field: f.into() });
        assert!(expr_structurally_eq(&field("a"), &field("a")));
        assert!(!expr_structurally_eq(&field("a"), &field("b")));

        let app = |arg: Expr| e(ExprKind::FnApp { func: var(0), args: vec![arg] });
        assert!(expr_structurally_eq(&app(num(1)), &app(num(1))));
        assert!(!expr_structurally_eq(&app(num(1)), &app(num(2))));
        assert!(!expr_structurally_eq(&e(ExprKind::Tuple(vec![num(1)])), &e(ExprKind::SetEnum(vec![num(1)]))));
    }

    #[test]
    fn expr_alpha_eq_matches_renamed_fn_binders_and_respects_free_locals() {
        let fn1 = e(ExprKind::FnConstruct {
            bounds: vec![Bound { vars: BoundVars::Many(vec![LocalId(1)]), set: var(0) }],
            body: e(ExprKind::FnApp { func: var(1), args: vec![local(1)] }),
        });
        let fn2 = e(ExprKind::FnConstruct {
            bounds: vec![Bound { vars: BoundVars::Many(vec![LocalId(9)]), set: var(0) }],
            body: e(ExprKind::FnApp { func: var(1), args: vec![local(9)] }),
        });
        assert!(expr_alpha_eq(&fn1, &fn2));
        assert!(!expr_alpha_eq(&local(1), &local(9)));
        assert!(expr_alpha_eq_with_locals(&local(1), &local(9), &[(LocalId(1), LocalId(9))]));
    }

    #[test]
    fn prime_context_distinguishes_state_dependent_defs_and_raw_fold_params() {
        let prime = |inner: Expr| e(ExprKind::Builtin { op: B::Prime, args: vec![inner] });
        let apply_w = e(ExprKind::Apply { op: OpRef::Def(DefId(0)), args: vec![] });
        let idx = local(1);
        let w_app = e(ExprKind::FnApp { func: apply_w.clone(), args: vec![idx.clone()] });
        let w_prime_app = e(ExprKind::FnApp { func: prime(apply_w.clone()), args: vec![idx.clone()] });
        let param_app = e(ExprKind::FnApp { func: local(2), args: vec![idx.clone()] });
        let param_prime_app = e(ExprKind::FnApp { func: prime(local(2)), args: vec![idx.clone()] });
        let r = local(3);

        // `expr_alpha_eq` must not equate primed and unprimed operator applications.
        assert!(!expr_alpha_eq(&w_app, &w_prime_app));
        assert!(expr_alpha_eq(&w_prime_app, &w_prime_app));
        assert!(!expr_alpha_eq(&e(ExprKind::At), &prime(e(ExprKind::At))));

        // `classify_extrema_ite` must reject mismatched primes on both defs (`Weights'[x]`)
        // and operator parameters (`f'[x]`), while accepting identically primed operands.
        let ge_w = e(ExprKind::Builtin { op: B::Ge, args: vec![w_app.clone(), r.clone()] });
        assert!(classify_extrema_ite(&ge_w, &w_prime_app, &r).is_none());
        let ge_wp = e(ExprKind::Builtin { op: B::Ge, args: vec![w_prime_app.clone(), r.clone()] });
        assert_eq!(classify_extrema_ite(&ge_wp, &w_prime_app, &r).map(|(k, _, _)| k), Some(ExtremaKind::Max));

        let ge_p = e(ExprKind::Builtin { op: B::Ge, args: vec![param_app.clone(), r.clone()] });
        assert!(classify_extrema_ite(&ge_p, &param_prime_app, &r).is_none());
        let ge_pp = e(ExprKind::Builtin { op: B::Ge, args: vec![param_prime_app.clone(), r.clone()] });
        assert_eq!(classify_extrema_ite(&ge_pp, &param_prime_app, &r).map(|(k, _, _)| k), Some(ExtremaKind::Max));
    }

    #[test]
    fn def_is_recursive_detects_direct_mutual_fn_bound_and_let_cycles() {
        let tla = r#"---- MODULE RecCheck ----
EXTENDS Naturals
VARIABLE x
Leaf == 1
RECURSIVE Direct(_)
Direct(n) == IF n = 0 THEN 0 ELSE Direct(n - 1)
RECURSIVE MutA(_), MutB(_)
MutA(n) == IF n = 0 THEN 0 ELSE MutB(n - 1)
MutB(n) == MutA(n)
RECURSIVE ViaLet(_)
ViaLet(n) == LET Helper == ViaLet(0) IN IF n = 0 THEN 0 ELSE Helper
FnBound[a \in {Leaf}] == a
RecFn[a \in {0}] == RecFn[0]
Init == x = Leaf
Next == x' = x
====
"#;
        let dir = tlx_testkit::TempDir::with_spec("rec-check", tla, "INIT Init\nNEXT Next\n");
        let mut p = Program::load(&dir.join("RecCheck.tla"), &[]).unwrap();
        p.resolve_all_root();
        let def_id = |name: &str| {
            let Some(RootSymbol::Def(id)) = p.lookup_resolved_root(name) else { panic!("missing {name}") };
            id
        };
        assert!(!def_is_recursive(&p, def_id("Leaf")));
        assert!(!def_is_recursive(&p, def_id("FnBound")));
        assert!(def_is_recursive(&p, def_id("Direct")));
        assert!(def_is_recursive(&p, def_id("MutA")));
        assert!(def_is_recursive(&p, def_id("MutB")));
        assert!(def_is_recursive(&p, def_id("ViaLet")));
        assert!(def_is_recursive(&p, def_id("RecFn")));
    }
}
