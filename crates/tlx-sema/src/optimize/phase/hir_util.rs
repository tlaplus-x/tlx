//! Shared structural HIR walkers and predicates used by several projection
//! passes.
//!
//! These queries inspect only [`Expr`] structure: the shape of an `UNCHANGED`
//! argument, projection-path peeling, whether a variable or local is
//! referenced, the highest allocated `LocalId`, and syntactic comparison. They
//! carry no pass-specific domain, field-summary or certificate-IR rules; those
//! stay with the pass that owns them (for example the `independent` rules of
//! the age, threshold and nested ordered emitters).

mod projection;

pub(in crate::optimize::phase) use projection::{peel_projection_spine, ProjStep, ProjectionPolicy, MAX_PROJECTION_STEPS};
#[cfg(test)]
pub(in crate::optimize::phase) use projection::{ProjectionPath, RootPrimePolicy, WrapperPolicy};

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use super::domain::{Atom, Domains};
use crate::builtins::{Builtin as B, Effect};
use crate::hir::*;
use crate::{visit, Program};

/// Maximum expression nesting depth permitted by bounded HIR substitution helpers.
pub(in crate::optimize::phase) const MAX_SUBST_DEPTH: usize = 256;

const DEFAULT_ALPHA_EQ_BUDGET: usize = 4096;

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

/// Direct local or operator-parameter reference carried by node `e`, if any.
fn expr_local_ref(e: &Expr) -> Option<LocalId> {
    match &*e.kind {
        ExprKind::Local(id) | ExprKind::OpArg(OpRef::Param(id)) | ExprKind::Apply { op: OpRef::Param(id), .. } => Some(*id),
        _ => None,
    }
}

/// Whether `e` references bound variable or operator parameter `local`.
pub(in crate::optimize::phase) fn mentions_local(e: &Expr, local: LocalId) -> bool {
    if expr_local_ref(e) == Some(local) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |child| {
        if !found {
            found = mentions_local(child, local);
        }
    });
    found
}

/// Whether `e` references any bound variable or operator parameter (`Local`,
/// `OpArg(OpRef::Param)`, or `Apply { op: OpRef::Param, .. }`).
pub(in crate::optimize::phase) fn mentions_any_local(e: &Expr) -> bool {
    if expr_local_ref(e).is_some() {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |child| {
        if !found {
            found = mentions_any_local(child);
        }
    });
    found
}

fn visit_free_locals_rec(e: &Expr, shadowed: &mut Vec<LocalId>, f: &mut impl FnMut(LocalId) -> bool) -> bool {
    if let Some(id) = expr_local_ref(e) {
        if !shadowed.contains(&id) && !f(id) {
            return false;
        }
    }
    visit::for_each_scoped_child(e, shadowed, &mut |child, sh| visit_free_locals_rec(child, sh, f))
}

/// Whether `e` contains a free occurrence of bound variable or operator
/// parameter `target` (`None` matches any free local or operator parameter),
/// respecting all HIR binder scopes via [`visit::for_each_scoped_child`].
pub(in crate::optimize::phase) fn mentions_free_local(e: &Expr, target: Option<LocalId>) -> bool {
    !visit_free_locals_rec(e, &mut Vec::new(), &mut |id| target.is_some_and(|t| id != t))
}

/// Collect every free bound variable or operator parameter referenced in `e`,
/// respecting all HIR binder scopes via [`visit::for_each_scoped_child`].
pub(in crate::optimize::phase) fn collect_free_locals(e: &Expr, out: &mut BTreeSet<LocalId>) {
    visit_free_locals_rec(e, &mut Vec::new(), &mut |id| {
        out.insert(id);
        true
    });
}

/// The highest `LocalId` used by `e` (including operator parameters) or
/// declared by one of its binders.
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
        ExprKind::Local(id) | ExprKind::OpArg(OpRef::Param(id)) | ExprKind::Apply { op: OpRef::Param(id), .. } => ids(&[*id]),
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

/// Flatten nested conjunctions (`ExprKind::And`) into `out` in left-to-right
/// order without call-stack recursion.
pub(in crate::optimize) fn flatten_conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        match &*cur.kind {
            ExprKind::And(es) => stack.extend(es.iter().rev()),
            _ => out.push(cur),
        }
    }
}

/// Replace free occurrences of `target` in `e` with `repl` via
/// [`visit::subst_locals_bounded`], failing closed (`None`) if expression
/// nesting reaches [`MAX_SUBST_DEPTH`].
pub(in crate::optimize::phase) fn try_subst_local(e: &Expr, target: LocalId, repl: &Expr) -> Option<Expr> {
    try_subst_local_bounded(e, target, repl, MAX_SUBST_DEPTH)
}

/// Like [`try_subst_local`] with an explicit nesting-depth limit.
pub(in crate::optimize::phase) fn try_subst_local_bounded(e: &Expr, target: LocalId, repl: &Expr, max_depth: usize) -> Option<Expr> {
    let mut out = e.clone();
    let map = HashMap::from([(target, repl.clone())]);
    visit::subst_locals_bounded(&mut out, &map, max_depth).then_some(out)
}

/// Replace free occurrences of locals in `map` via
/// [`visit::subst_locals_bounded`], failing closed (`None`) if expression
/// nesting reaches [`MAX_SUBST_DEPTH`].
pub(in crate::optimize::phase) fn try_subst_locals(e: &Expr, map: &HashMap<LocalId, Expr>) -> Option<Expr> {
    if map.is_empty() {
        return Some(e.clone());
    }
    let mut out = e.clone();
    visit::subst_locals_bounded(&mut out, map, MAX_SUBST_DEPTH).then_some(out)
}

fn subst_at_in_place(e: &mut Expr, replacement: &Expr, depth: usize, max_depth: usize, replaced: &mut bool) -> bool {
    if depth >= max_depth {
        return false;
    }
    match &*e.kind {
        ExprKind::At => {
            *replaced = true;
            let mut next = replacement.clone();
            if e.labeled {
                next.labeled = true;
                next.span = e.span;
            }
            *e = next;
            true
        }
        ExprKind::Except { .. } => {
            // Inside a nested `EXCEPT`, `@` in update RHSes refers to the inner
            // `EXCEPT`'s base, while `base` and `ExceptKey::Index` expressions
            // remain in the outer `@` scope.
            if let ExprKind::Except { base, updates } = std::sync::Arc::make_mut(&mut e.kind) {
                if !subst_at_in_place(base, replacement, depth + 1, max_depth, replaced) {
                    return false;
                }
                for (path, _rhs) in updates.iter_mut() {
                    for seg in path.iter_mut() {
                        if let ExceptKey::Index(args) = seg {
                            for arg in args.iter_mut() {
                                if !subst_at_in_place(arg, replacement, depth + 1, max_depth, replaced) {
                                    return false;
                                }
                            }
                        }
                    }
                }
            }
            true
        }
        _ => {
            let mut ok = true;
            visit::children_mut(e, &mut |c| ok = ok && subst_at_in_place(c, replacement, depth + 1, max_depth, replaced));
            ok
        }
    }
}

/// Replace every free `ExprKind::At` (`@`) in `e` with `replacement`, also
/// reporting whether at least one free `@` was actually replaced. Stops before
/// nested `ExprKind::Except` update values and fails closed at `max_depth`.
pub(in crate::optimize::phase) fn try_subst_at_bounded_tracked(e: &Expr, replacement: &Expr, max_depth: usize) -> Option<(Expr, bool)> {
    let mut out = e.clone();
    let mut replaced = false;
    subst_at_in_place(&mut out, replacement, 0, max_depth, &mut replaced).then_some((out, replaced))
}

/// Like [`try_subst_at_bounded_tracked`], discarding the replacement flag.
pub(in crate::optimize::phase) fn try_subst_at_bounded(e: &Expr, replacement: &Expr, max_depth: usize) -> Option<Expr> {
    try_subst_at_bounded_tracked(e, replacement, max_depth).map(|(out, _)| out)
}

/// Whether a normalized HIR expression contains only pure, non-temporal,
/// statically supported constructs within the bounded nesting depth (`128`),
/// rejecting impure builtins (including `TLCGet`/`TLCSet` via `Effect::Run`),
/// temporal/enabled operators, decimals, unbounded quantifiers, unexpanded
/// applications/lambdas/lets, `InstVar`, and free `@` outside `EXCEPT` RHSs
/// (`CODE-08`).
pub(in crate::optimize::phase) fn is_supported_normalized_hir(e: &Expr) -> bool {
    is_supported_normalized_hir_opts(e, false)
}

/// Like [`is_supported_normalized_hir`], also permitting `ExprKind::BoxAction`
/// (`[A]_v`) for normalized `ACTION_CONSTRAINT` and action `PROPERTY` checks
/// while still rejecting `AngleAction`, `Fairness`, and temporal operators.
pub(in crate::optimize::phase) fn is_supported_normalized_action_hir(e: &Expr) -> bool {
    is_supported_normalized_hir_opts(e, true)
}

fn is_supported_normalized_hir_opts(e: &Expr, allow_box_action: bool) -> bool {
    fn check(e: &Expr, in_except: bool, allow_box_action: bool, depth: usize, ok: &mut bool) {
        if !*ok || depth >= 128 {
            *ok = false;
            return;
        }
        match &*e.kind {
            ExprKind::Builtin { op, .. } => {
                if op.metadata().effect != Effect::Pure || matches!(op, B::Enabled | B::Always | B::Eventually | B::LeadsTo) {
                    *ok = false;
                    return;
                }
            }
            ExprKind::At => {
                if !in_except {
                    *ok = false;
                }
                return;
            }
            ExprKind::Except { base, updates } => {
                check(base, in_except, allow_box_action, depth + 1, ok);
                for (path, rhs) in updates {
                    for seg in path {
                        if let ExceptKey::Index(args) = seg {
                            for arg in args {
                                check(arg, in_except, allow_box_action, depth + 1, ok);
                            }
                        }
                    }
                    check(rhs, true, allow_box_action, depth + 1, ok);
                }
                return;
            }
            ExprKind::BoxAction { .. } if allow_box_action => {}
            ExprKind::Decimal(_)
            | ExprKind::BoxAction { .. }
            | ExprKind::AngleAction { .. }
            | ExprKind::Fairness { .. }
            | ExprKind::QuantUnbounded { .. }
            | ExprKind::TemporalQuant { .. }
            | ExprKind::InstVar { .. }
            | ExprKind::Apply { .. }
            | ExprKind::OpArg(_)
            | ExprKind::Lambda { .. }
            | ExprKind::Let { .. } => {
                *ok = false;
                return;
            }
            _ => {}
        }
        visit::children(e, &mut |c| check(c, in_except, allow_box_action, depth + 1, ok));
    }
    let mut ok = true;
    check(e, false, allow_box_action, 0, &mut ok);
    ok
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

/// Whether `e` contains any `ExprKind::Choose` node.
pub(in crate::optimize::phase) fn expr_has_choose(e: &Expr) -> bool {
    if matches!(&*e.kind, ExprKind::Choose { .. }) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |c| {
        if !found {
            found = expr_has_choose(c);
        }
    });
    found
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
        (ExprKind::BigNum(x), ExprKind::BigNum(y)) => x == y,
        (ExprKind::Decimal(x), ExprKind::Decimal(y)) => x == y,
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

/// Budgeted, bijective alpha-equivalent structural equality seeded with an
/// initial local-binder mapping and an optional `CHOOSE` fold-marker table
/// (`fold_vars`: when `Some`, two `Choose` binders match only when both have
/// compatible fold annotations, including alpha-equivalent optional domain
/// supersets under the shared step budget).
pub(in crate::optimize::phase) fn expr_alpha_eq_with_bindings(
    a: &Expr,
    b: &Expr,
    locals: &[(LocalId, LocalId)],
    fold_vars: Option<&HashMap<LocalId, Option<Expr>>>,
) -> bool {
    expr_alpha_eq_with_bindings_budget(a, b, locals, fold_vars, DEFAULT_ALPHA_EQ_BUDGET)
}

/// Like [`expr_alpha_eq_with_bindings`] with an explicit step budget.
pub(in crate::optimize::phase) fn expr_alpha_eq_with_bindings_budget(
    a: &Expr,
    b: &Expr,
    locals: &[(LocalId, LocalId)],
    fold_vars: Option<&HashMap<LocalId, Option<Expr>>>,
    budget: usize,
) -> bool {
    let ctx = AlphaEqCtx { distribute_prime: true, strip_tlc_eval: true, fold_vars, atom_cmp: None };
    let mut state = AlphaEqState { map: locals.to_vec(), budget };
    expr_alpha_eq_rec(a, false, b, false, &ctx, &mut state)
}

/// Alpha-equivalent structural equality on raw or normalized HIR expressions
/// that treats `Prime` as a strict syntactic boundary (never distributing `'`
/// across operator calls or operator parameters).
fn expr_alpha_eq_strict_prime(a: &Expr, b: &Expr) -> bool {
    let ctx = AlphaEqCtx { distribute_prime: false, strip_tlc_eval: true, fold_vars: None, atom_cmp: None };
    let mut state = AlphaEqState { map: Vec::new(), budget: DEFAULT_ALPHA_EQ_BUDGET };
    expr_alpha_eq_rec(a, false, b, false, &ctx, &mut state)
}

/// Strict syntactic alpha-equivalence (`distribute_prime = false`,
/// `strip_tlc_eval = false`) with a caller-supplied leaf comparator for
/// `Const`, `Str`, and `CfgLiteral` nodes so symmetry-permuted action matching
/// reuses the shared binder-aware HIR comparator (`CODE-08`, `CODE-13`).
pub(in crate::optimize::phase) fn expr_alpha_eq_strict_atoms(a: &Expr, b: &Expr, atom_cmp: &dyn Fn(&Expr, &Expr) -> bool) -> bool {
    let ctx = AlphaEqCtx { distribute_prime: false, strip_tlc_eval: false, fold_vars: None, atom_cmp: Some(atom_cmp) };
    let mut state = AlphaEqState { map: Vec::new(), budget: DEFAULT_ALPHA_EQ_BUDGET };
    expr_alpha_eq_rec(a, false, b, false, &ctx, &mut state)
}

/// Budgeted, bijective, prime-context-aware alpha-equivalent structural equality on HIR
/// expressions (ignoring spans and transparent `TLCEval` wrappers).
pub(in crate::optimize::phase) fn expr_alpha_eq_primed(a: &Expr, ap: bool, b: &Expr, bp: bool, locals: &[(LocalId, LocalId)]) -> bool {
    let ctx = AlphaEqCtx { distribute_prime: true, strip_tlc_eval: true, fold_vars: None, atom_cmp: None };
    let mut state = AlphaEqState { map: locals.to_vec(), budget: DEFAULT_ALPHA_EQ_BUDGET };
    expr_alpha_eq_rec(a, ap, b, bp, &ctx, &mut state)
}

type AtomLeafCmp<'a> = &'a dyn Fn(&Expr, &Expr) -> bool;

struct AlphaEqCtx<'a> {
    distribute_prime: bool,
    strip_tlc_eval: bool,
    fold_vars: Option<&'a HashMap<LocalId, Option<Expr>>>,
    atom_cmp: Option<AtomLeafCmp<'a>>,
}

struct AlphaEqState {
    map: Vec<(LocalId, LocalId)>,
    budget: usize,
}

fn locals_alpha_eq(l1: LocalId, l2: LocalId, map: &[(LocalId, LocalId)]) -> bool {
    for &(x, y) in map.iter().rev() {
        if x == l1 || y == l2 {
            return x == l1 && y == l2;
        }
    }
    l1 == l2
}

fn op_refs_alpha_eq(op1: OpRef, op2: OpRef, map: &[(LocalId, LocalId)]) -> bool {
    match (op1, op2) {
        (OpRef::Param(l1), OpRef::Param(l2)) => locals_alpha_eq(l1, l2, map),
        _ => op1 == op2,
    }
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

fn alpha_eq_simple_binder(
    lhs: (&[LocalId], &Expr, bool),
    rhs: (&[LocalId], &Expr, bool),
    ctx: &AlphaEqCtx<'_>,
    state: &mut AlphaEqState,
) -> bool {
    let ((v1, b1, ap), (v2, b2, bp)) = (lhs, rhs);
    if v1.len() != v2.len() {
        return false;
    }
    let saved = state.map.len();
    for (&x, &y) in v1.iter().zip(v2.iter()) {
        state.map.push((x, y));
    }
    let eq = expr_alpha_eq_rec(b1, ap, b2, bp, ctx, state);
    state.map.truncate(saved);
    eq
}

fn alpha_eq_bounded_body(
    lhs: (&[Bound], &Expr, bool),
    rhs: (&[Bound], &Expr, bool),
    ctx: &AlphaEqCtx<'_>,
    state: &mut AlphaEqState,
) -> bool {
    let ((bs1, e1, ap), (bs2, e2, bp)) = (lhs, rhs);
    if bs1.len() != bs2.len() {
        return false;
    }
    let saved = state.map.len();
    for (b1, b2) in bs1.iter().zip(bs2.iter()) {
        if !expr_alpha_eq_rec(&b1.set, ap, &b2.set, bp, ctx, state) || push_bound_vars_alpha(&b1.vars, &b2.vars, &mut state.map).is_none() {
            state.map.truncate(saved);
            return false;
        }
    }
    let eq = expr_alpha_eq_rec(e1, ap, e2, bp, ctx, state);
    state.map.truncate(saved);
    eq
}

fn expr_alpha_eq_rec(a: &Expr, ap: bool, b: &Expr, bp: bool, ctx: &AlphaEqCtx<'_>, state: &mut AlphaEqState) -> bool {
    if state.budget == 0 {
        return false;
    }
    state.budget -= 1;
    if ctx.strip_tlc_eval {
        if let ExprKind::Builtin { op: B::TLCEval, args } = &*a.kind {
            if args.len() == 1 {
                return expr_alpha_eq_rec(&args[0], ap, b, bp, ctx, state);
            }
        }
        if let ExprKind::Builtin { op: B::TLCEval, args } = &*b.kind {
            if args.len() == 1 {
                return expr_alpha_eq_rec(a, ap, &args[0], bp, ctx, state);
            }
        }
    }
    if ctx.distribute_prime && !ap {
        if let ExprKind::Builtin { op: B::Prime, args } = &*a.kind {
            if args.len() == 1 {
                return expr_alpha_eq_rec(&args[0], true, b, bp, ctx, state);
            }
        }
    }
    if ctx.distribute_prime && !bp {
        if let ExprKind::Builtin { op: B::Prime, args } = &*b.kind {
            if args.len() == 1 {
                return expr_alpha_eq_rec(a, ap, &args[0], true, ctx, state);
            }
        }
    }
    let all = |xs: &[Expr], ys: &[Expr], state: &mut AlphaEqState| {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| expr_alpha_eq_rec(x, ap, y, bp, ctx, state))
    };
    let opt = |x: &Option<Expr>, y: &Option<Expr>, state: &mut AlphaEqState| match (x, y) {
        (Some(x), Some(y)) => expr_alpha_eq_rec(x, ap, y, bp, ctx, state),
        (None, None) => true,
        _ => false,
    };
    match &*a.kind {
        ExprKind::Var(v1) => matches!(&*b.kind, ExprKind::Var(v2) if v1 == v2 && ap == bp),
        ExprKind::Local(l1) => matches!(&*b.kind, ExprKind::Local(l2) if locals_alpha_eq(*l1, *l2, &state.map)),
        ExprKind::Const(c1) => match ctx.atom_cmp {
            Some(cmp) => cmp(a, b),
            None => matches!(&*b.kind, ExprKind::Const(c2) if c1 == c2),
        },
        ExprKind::Num(n1) => matches!(&*b.kind, ExprKind::Num(n2) if n1 == n2),
        ExprKind::BigNum(n1) => matches!(&*b.kind, ExprKind::BigNum(n2) if n1 == n2),
        ExprKind::Decimal(d1) => matches!(&*b.kind, ExprKind::Decimal(d2) if d1 == d2),
        ExprKind::Str(s1) => match ctx.atom_cmp {
            Some(cmp) => cmp(a, b),
            None => matches!(&*b.kind, ExprKind::Str(s2) if s1 == s2),
        },
        ExprKind::Bool(b1) => matches!(&*b.kind, ExprKind::Bool(b2) if b1 == b2),
        ExprKind::CfgLiteral(v1) => match ctx.atom_cmp {
            Some(cmp) => cmp(a, b),
            None => matches!(&*b.kind, ExprKind::CfgLiteral(v2) if v1 == v2),
        },
        ExprKind::At => matches!(&*b.kind, ExprKind::At) && ap == bp,
        ExprKind::OpArg(op1) => matches!(&*b.kind, ExprKind::OpArg(op2) if ap == bp && op_refs_alpha_eq(*op1, *op2, &state.map)),
        ExprKind::InstVar { slot: s1, subst: e1 } => {
            matches!(&*b.kind, ExprKind::InstVar { slot: s2, subst: e2 } if ap == bp && s1 == s2 && expr_alpha_eq_rec(e1, ap, e2, bp, ctx, state))
        }
        ExprKind::Let { defs: d1, body: b1 } => matches!(
            &*b.kind,
            ExprKind::Let { defs: d2, body: b2 }
                if ap == bp
                    && d1 == d2
                    && state.map.iter().all(|(x, y)| x == y)
                    && expr_alpha_eq_rec(b1, ap, b2, bp, ctx, state)
        ),
        ExprKind::Field { record: r1, field: f1 } => {
            matches!(&*b.kind, ExprKind::Field { record: r2, field: f2 } if f1 == f2 && expr_alpha_eq_rec(r1, ap, r2, bp, ctx, state))
        }
        ExprKind::FnApp { func: f1, args: a1 } => {
            matches!(&*b.kind, ExprKind::FnApp { func: f2, args: a2 } if expr_alpha_eq_rec(f1, ap, f2, bp, ctx, state) && all(a1, a2, state))
        }
        ExprKind::Tuple(a1) => matches!(&*b.kind, ExprKind::Tuple(a2) if all(a1, a2, state)),
        ExprKind::SetEnum(a1) => matches!(&*b.kind, ExprKind::SetEnum(a2) if all(a1, a2, state)),
        ExprKind::And(a1) => matches!(&*b.kind, ExprKind::And(a2) if all(a1, a2, state)),
        ExprKind::Or(a1) => matches!(&*b.kind, ExprKind::Or(a2) if all(a1, a2, state)),
        ExprKind::Record(f1) | ExprKind::RecordSet(f1) => match (&*a.kind, &*b.kind) {
            (ExprKind::Record(_), ExprKind::Record(f2)) | (ExprKind::RecordSet(_), ExprKind::RecordSet(f2)) => {
                f1.len() == f2.len()
                    && f1.iter().zip(f2).all(|((k1, v1), (k2, v2))| k1 == k2 && expr_alpha_eq_rec(v1, ap, v2, bp, ctx, state))
            }
            _ => false,
        },
        ExprKind::FnSet { domain: d1, range: r1 } => {
            matches!(&*b.kind, ExprKind::FnSet { domain: d2, range: r2 } if expr_alpha_eq_rec(d1, ap, d2, bp, ctx, state) && expr_alpha_eq_rec(r1, ap, r2, bp, ctx, state))
        }
        ExprKind::BoxAction { action: a1, sub: s1 } | ExprKind::AngleAction { action: a1, sub: s1 } => match (&*a.kind, &*b.kind) {
            (ExprKind::BoxAction { .. }, ExprKind::BoxAction { action: a2, sub: s2 })
            | (ExprKind::AngleAction { .. }, ExprKind::AngleAction { action: a2, sub: s2 }) => {
                ap == bp && expr_alpha_eq_rec(a1, ap, a2, bp, ctx, state) && expr_alpha_eq_rec(s1, ap, s2, bp, ctx, state)
            }
            _ => false,
        },
        ExprKind::Fairness { kind: k1, sub: s1, action: a1, enabled: e1 } => matches!(
            &*b.kind,
            ExprKind::Fairness { kind: k2, sub: s2, action: a2, enabled: e2 }
                if ap == bp
                    && k1 == k2
                    && expr_alpha_eq_rec(s1, ap, s2, bp, ctx, state)
                    && expr_alpha_eq_rec(a1, ap, a2, bp, ctx, state)
                    && opt(e1, e2, state)
        ),
        ExprKind::If { cond: c1, then: t1, els: e1 } => matches!(
            &*b.kind,
            ExprKind::If { cond: c2, then: t2, els: e2 }
                if expr_alpha_eq_rec(c1, ap, c2, bp, ctx, state)
                    && expr_alpha_eq_rec(t1, ap, t2, bp, ctx, state)
                    && expr_alpha_eq_rec(e1, ap, e2, bp, ctx, state)
        ),
        ExprKind::Case { arms: a1, other: o1 } => matches!(
            &*b.kind,
            ExprKind::Case { arms: a2, other: o2 }
                if a1.len() == a2.len()
                    && a1.iter().zip(a2).all(|((c1, v1), (c2, v2))| {
                        expr_alpha_eq_rec(c1, ap, c2, bp, ctx, state) && expr_alpha_eq_rec(v1, ap, v2, bp, ctx, state)
                    })
                    && opt(o1, o2, state)
        ),
        ExprKind::Builtin { op: op1, args: a1 } => matches!(
            &*b.kind,
            ExprKind::Builtin { op: op2, args: a2 }
                if op1 == op2 && (!matches!(op1, B::Prime | B::Unchanged | B::Enabled) || ap == bp) && all(a1, a2, state)
        ),
        ExprKind::Apply { op: op1, args: a1 } => matches!(
            &*b.kind,
            ExprKind::Apply { op: op2, args: a2 } if ap == bp && op_refs_alpha_eq(*op1, *op2, &state.map) && all(a1, a2, state)
        ),
        ExprKind::Lambda { params: p1, body: b1 } => {
            matches!(&*b.kind, ExprKind::Lambda { params: p2, body: b2 } if alpha_eq_simple_binder((p1, b1, ap), (p2, b2, bp), ctx, state))
        }
        ExprKind::QuantUnbounded { kind: k1, vars: v1, body: b1 } => matches!(
            &*b.kind,
            ExprKind::QuantUnbounded { kind: k2, vars: v2, body: b2 }
                if k1 == k2 && alpha_eq_simple_binder((v1, b1, ap), (v2, b2, bp), ctx, state)
        ),
        ExprKind::TemporalQuant { kind: k1, vars: v1, body: b1 } => matches!(
            &*b.kind,
            ExprKind::TemporalQuant { kind: k2, vars: v2, body: b2 }
                if ap == bp && k1 == k2 && alpha_eq_simple_binder((v1, b1, ap), (v2, b2, bp), ctx, state)
        ),
        ExprKind::SetFilter { bound: b1, pred: p1 } => matches!(
            &*b.kind,
            ExprKind::SetFilter { bound: b2, pred: p2 }
                if alpha_eq_bounded_body((std::slice::from_ref(b1), p1, ap), (std::slice::from_ref(b2), p2, bp), ctx, state)
        ),
        ExprKind::SetMap { expr: e1, bounds: bs1 } => matches!(
            &*b.kind,
            ExprKind::SetMap { expr: e2, bounds: bs2 } if alpha_eq_bounded_body((bs1, e1, ap), (bs2, e2, bp), ctx, state)
        ),
        ExprKind::FnConstruct { bounds: bs1, body: e1 } => matches!(
            &*b.kind,
            ExprKind::FnConstruct { bounds: bs2, body: e2 } if alpha_eq_bounded_body((bs1, e1, ap), (bs2, e2, bp), ctx, state)
        ),
        ExprKind::Quant { kind: k1, bounds: bs1, body: e1 } => matches!(
            &*b.kind,
            ExprKind::Quant { kind: k2, bounds: bs2, body: e2 }
                if k1 == k2 && alpha_eq_bounded_body((bs1, e1, ap), (bs2, e2, bp), ctx, state)
        ),
        ExprKind::Choose { vars: v1, set: s1, body: e1 } => {
            let ExprKind::Choose { vars: v2, set: s2, body: e2 } = &*b.kind else { return false };
            if let Some(fvs) = ctx.fold_vars {
                let (l1s, l2s) = (v1.locals(), v2.locals());
                if l1s.len() != l2s.len() {
                    return false;
                }
                for (&x, &y) in l1s.iter().zip(l2s.iter()) {
                    let fold_ok = match (fvs.get(&x), fvs.get(&y)) {
                        (None, None) | (Some(None), Some(None)) => true,
                        (Some(Some(sup_x)), Some(Some(sup_y))) => expr_alpha_eq_rec(sup_x, ap, sup_y, bp, ctx, state),
                        _ => false,
                    };
                    if !fold_ok {
                        return false;
                    }
                }
            }
            if !opt(s1, s2, state) {
                return false;
            }
            let saved = state.map.len();
            if push_bound_vars_alpha(v1, v2, &mut state.map).is_none() {
                return false;
            }
            let eq = expr_alpha_eq_rec(e1, ap, e2, bp, ctx, state);
            state.map.truncate(saved);
            eq
        }
        ExprKind::Except { base: b1, updates: u1 } => matches!(
            &*b.kind,
            ExprKind::Except { base: b2, updates: u2 }
                if u1.len() == u2.len()
                    && expr_alpha_eq_rec(b1, ap, b2, bp, ctx, state)
                    && u1.iter().zip(u2).all(|((p1, r1), (p2, r2))| {
                        p1.len() == p2.len()
                            && p1.iter().zip(p2).all(|(k1, k2)| match (k1, k2) {
                                (ExceptKey::Field(f1), ExceptKey::Field(f2)) => f1 == f2,
                                (ExceptKey::Index(x1), ExceptKey::Index(x2)) => all(x1, x2, state),
                                _ => false,
                            })
                            && expr_alpha_eq_rec(r1, ap, r2, bp, ctx, state)
                    })
        ),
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

/// Policy controlling which builtins/AST forms transitive purity checks accept.
#[derive(Clone, Copy)]
pub(in crate::optimize::phase) struct PurityPolicy {
    /// Reject temporal builtins (`Enabled`, `Always`, `Eventually`, `LeadsTo`) and temporal AST nodes.
    pub(in crate::optimize::phase) reject_temporal: bool,
    /// Permit `[A]_v` (`ExprKind::BoxAction`) inside action-level checks (`ACTION_CONSTRAINT` / `PROPERTY [][A]_v`)
    /// while still rejecting all other temporal operators.
    pub(in crate::optimize::phase) allow_box_action: bool,
}

fn builtin_is_pure(op: B, policy: PurityPolicy) -> bool {
    op.metadata().effect == Effect::Pure && (!policy.reject_temporal || !matches!(op, B::Enabled | B::Always | B::Eventually | B::LeadsTo))
}

fn push_pure_def(
    program: &Program,
    redirect: &super::CfgRedirects,
    policy: PurityPolicy,
    did: DefId,
    visited_defs: &mut BTreeSet<DefId>,
    stack: &mut Vec<Expr>,
) -> bool {
    if redirect.value_of(did).is_some() {
        return true;
    }
    let did = *redirect.defs.get(&did).unwrap_or(&did);
    if !visited_defs.insert(did) {
        return true;
    }
    let d = &program.defs[did.idx()];
    if let Some(op) = d.builtin {
        return match redirect.builtins.get(&op) {
            Some(&(_, target)) => push_pure_def(program, redirect, policy, target, visited_defs, stack),
            None => builtin_is_pure(op, policy),
        };
    }
    match &d.kind {
        DefKind::Op(body) => stack.push(body.clone()),
        DefKind::Fn { bounds, body } => {
            stack.extend(bounds.iter().map(|b| b.set.clone()));
            stack.push(body.clone());
        }
        DefKind::Pending => return false,
    }
    true
}

fn check_purity_worklist(
    program: &Program,
    cfg: &tlx_front::cfg::Config,
    redirect: &super::CfgRedirects,
    policy: PurityPolicy,
    budget: &mut usize,
    mut stack: Vec<Expr>,
    mut visited_defs: BTreeSet<DefId>,
) -> bool {
    let mut visited_consts = BTreeSet::new();
    let check_builtin = |op: B, vdefs: &mut BTreeSet<DefId>, st: &mut Vec<Expr>| match redirect.builtins.get(&op) {
        Some(&(_, target)) => push_pure_def(program, redirect, policy, target, vdefs, st),
        None => builtin_is_pure(op, policy),
    };
    let check_target = |t: Option<super::ConstSubstTarget>, arity: usize, span: Span, vd: &mut BTreeSet<DefId>, st: &mut Vec<Expr>| match t
    {
        Some(super::ConstSubstTarget::Def(d)) if program.defs[d.idx()].params.len() == arity => {
            push_pure_def(program, redirect, policy, d, vd, st)
        }
        Some(super::ConstSubstTarget::PureBuiltin(b, _)) if arity == 0 => builtin_is_pure(b, policy),
        Some(super::ConstSubstTarget::Const(other)) if arity == 0 => {
            st.push(Expr::new(ExprKind::Const(other), span));
            true
        }
        _ => false,
    };
    while let Some(e) = stack.pop() {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        let ok = match &*e.kind {
            ExprKind::Builtin { op, .. } => check_builtin(*op, &mut visited_defs, &mut stack),
            ExprKind::Apply { op, .. } | ExprKind::OpArg(op) => match op {
                OpRef::Builtin(b) => check_builtin(*b, &mut visited_defs, &mut stack),
                OpRef::Def(d) => push_pure_def(program, redirect, policy, *d, &mut visited_defs, &mut stack),
                OpRef::Const(c) => {
                    let info = &program.consts[c.idx()];
                    let Some(target) = cfg.last_constant_subst(&info.name) else { return false };
                    !visited_consts.insert(*c)
                        || check_target(super::resolve_override_name(program, target), info.arity, e.span, &mut visited_defs, &mut stack)
                }
                OpRef::Param(_) => true,
            },
            ExprKind::Let { defs, .. } => defs.iter().all(|&d| push_pure_def(program, redirect, policy, d, &mut visited_defs, &mut stack)),
            ExprKind::Const(c)
                if program.consts[c.idx()].arity == 0
                    && visited_consts.insert(*c)
                    && cfg.last_constant_subst(&program.consts[c.idx()].name).is_some() =>
            {
                check_target(super::resolve_const_subst_target(program, cfg, *c), 0, e.span, &mut visited_defs, &mut stack)
            }
            ExprKind::BoxAction { .. } if policy.reject_temporal && !policy.allow_box_action => false,
            ExprKind::AngleAction { .. } | ExprKind::Fairness { .. } | ExprKind::TemporalQuant { .. } if policy.reject_temporal => false,
            _ => true,
        };
        if !ok {
            return false;
        }
        visit::children(&e, &mut |child| stack.push(child.clone()));
    }
    true
}

/// Iterative, work-budgeted transitive purity check starting from definition `root_def`.
pub(in crate::optimize::phase) fn def_is_transitively_pure(
    program: &Program,
    cfg: &tlx_front::cfg::Config,
    redirect: &super::CfgRedirects,
    root_def: DefId,
    policy: PurityPolicy,
    budget: &mut usize,
) -> bool {
    let mut visited_defs = BTreeSet::new();
    let mut stack = Vec::new();
    push_pure_def(program, redirect, policy, root_def, &mut visited_defs, &mut stack)
        && check_purity_worklist(program, cfg, redirect, policy, budget, stack, visited_defs)
}

/// Iterative, work-budgeted transitive purity check across a slice of root expressions.
pub(in crate::optimize::phase) fn exprs_are_transitively_pure(
    program: &Program,
    cfg: &tlx_front::cfg::Config,
    redirect: &super::CfgRedirects,
    exprs: &[&Expr],
    policy: PurityPolicy,
    budget: &mut usize,
) -> bool {
    check_purity_worklist(program, cfg, redirect, policy, budget, exprs.iter().map(|e| (*e).clone()).collect(), BTreeSet::new())
}

#[cfg(test)]
mod tests;
