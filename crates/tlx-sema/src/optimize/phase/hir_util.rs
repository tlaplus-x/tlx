//! Shared structural HIR walkers and predicates used by several projection
//! passes.
//!
//! These queries inspect only [`Expr`] structure: the shape of an `UNCHANGED`
//! argument, whether a variable or local is referenced, the highest allocated
//! `LocalId`, and syntactic comparison. They carry no pass-specific domain,
//! field-summary or certificate-IR rules; those stay with the pass that owns
//! them (for example the `independent` rules of the age, threshold and nested
//! ordered emitters).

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
/// applications/lambdas/lets, `InstVar`, and free `@` (`CODE-08`).
pub(in crate::optimize::phase) fn is_supported_normalized_hir(e: &Expr) -> bool {
    fn check(e: &Expr, depth: usize, ok: &mut bool) {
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
            | ExprKind::Let { .. }
            | ExprKind::At => {
                *ok = false;
                return;
            }
            _ => {}
        }
        visit::children(e, &mut |c| check(c, depth + 1, ok));
    }
    let mut ok = true;
    check(e, 0, &mut ok);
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
    let ctx = AlphaEqCtx { distribute_prime: true, fold_vars };
    let mut state = AlphaEqState { map: locals.to_vec(), budget };
    expr_alpha_eq_rec(a, false, b, false, &ctx, &mut state)
}

/// Alpha-equivalent structural equality on raw or normalized HIR expressions
/// that treats `Prime` as a strict syntactic boundary (never distributing `'`
/// across operator calls or operator parameters).
fn expr_alpha_eq_strict_prime(a: &Expr, b: &Expr) -> bool {
    let ctx = AlphaEqCtx { distribute_prime: false, fold_vars: None };
    let mut state = AlphaEqState { map: Vec::new(), budget: DEFAULT_ALPHA_EQ_BUDGET };
    expr_alpha_eq_rec(a, false, b, false, &ctx, &mut state)
}

/// Budgeted, bijective, prime-context-aware alpha-equivalent structural equality on HIR
/// expressions (ignoring spans and transparent `TLCEval` wrappers).
pub(in crate::optimize::phase) fn expr_alpha_eq_primed(a: &Expr, ap: bool, b: &Expr, bp: bool, locals: &[(LocalId, LocalId)]) -> bool {
    let ctx = AlphaEqCtx { distribute_prime: true, fold_vars: None };
    let mut state = AlphaEqState { map: locals.to_vec(), budget: DEFAULT_ALPHA_EQ_BUDGET };
    expr_alpha_eq_rec(a, ap, b, bp, &ctx, &mut state)
}

struct AlphaEqCtx<'a> {
    distribute_prime: bool,
    fold_vars: Option<&'a HashMap<LocalId, Option<Expr>>>,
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
        ExprKind::Const(c1) => matches!(&*b.kind, ExprKind::Const(c2) if c1 == c2),
        ExprKind::Num(n1) => matches!(&*b.kind, ExprKind::Num(n2) if n1 == n2),
        ExprKind::BigNum(n1) => matches!(&*b.kind, ExprKind::BigNum(n2) if n1 == n2),
        ExprKind::Decimal(d1) => matches!(&*b.kind, ExprKind::Decimal(d2) if d1 == d2),
        ExprKind::Str(s1) => matches!(&*b.kind, ExprKind::Str(s2) if s1 == s2),
        ExprKind::Bool(b1) => matches!(&*b.kind, ExprKind::Bool(b2) if b1 == b2),
        ExprKind::CfgLiteral(v1) => matches!(&*b.kind, ExprKind::CfgLiteral(v2) if v1 == v2),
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
            ExprKind::BoxAction { .. } | ExprKind::AngleAction { .. } | ExprKind::Fairness { .. } | ExprKind::TemporalQuant { .. }
                if policy.reject_temporal =>
            {
                false
            }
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

    #[test]
    fn local_walkers_cover_op_ref_params_and_all_binder_scopes() {
        let op_arg = e(ExprKind::OpArg(OpRef::Param(LocalId(11))));
        let op_apply = e(ExprKind::Apply { op: OpRef::Param(LocalId(12)), args: vec![local(13)] });

        assert!(mentions_local(&op_arg, LocalId(11)));
        assert!(!mentions_local(&op_arg, LocalId(12)));
        assert!(mentions_any_local(&op_arg));
        assert_eq!(max_local(&op_arg), 11);
        assert!(mentions_free_local(&op_arg, Some(LocalId(11))));
        assert!(mentions_free_local(&op_arg, None));

        assert!(mentions_local(&op_apply, LocalId(12)));
        assert!(mentions_local(&op_apply, LocalId(13)));
        assert!(!mentions_local(&op_apply, LocalId(11)));
        assert!(mentions_any_local(&op_apply));
        assert_eq!(max_local(&op_apply), 13);
        assert!(mentions_free_local(&op_apply, Some(LocalId(12))));
        assert!(mentions_free_local(&op_apply, Some(LocalId(13))));

        // Lambda shadows its operator parameter in both OpArg and Apply positions.
        let lam_op_arg = e(ExprKind::Lambda { params: vec![LocalId(11)], body: op_arg.clone() });
        assert!(mentions_local(&lam_op_arg, LocalId(11)));
        assert!(!mentions_free_local(&lam_op_arg, Some(LocalId(11))));
        assert!(!mentions_free_local(&lam_op_arg, None));
        assert_eq!(max_local(&lam_op_arg), 11);

        let lam_apply = e(ExprKind::Lambda { params: vec![LocalId(12)], body: op_apply.clone() });
        assert!(!mentions_free_local(&lam_apply, Some(LocalId(12))));
        assert!(mentions_free_local(&lam_apply, Some(LocalId(13))));
        assert!(mentions_free_local(&lam_apply, None));

        // QuantUnbounded and TemporalQuant shadow their bound locals and contribute to max_local.
        let qu_bound = e(ExprKind::QuantUnbounded { kind: QuantKind::Forall, vars: vec![LocalId(21)], body: local(21) });
        assert!(!mentions_free_local(&qu_bound, Some(LocalId(21))));
        assert!(!mentions_free_local(&qu_bound, None));
        assert_eq!(max_local(&qu_bound), 21);

        let qu_free = e(ExprKind::QuantUnbounded { kind: QuantKind::Exists, vars: vec![LocalId(22)], body: local(21) });
        assert!(mentions_free_local(&qu_free, Some(LocalId(21))));
        assert!(!mentions_free_local(&qu_free, Some(LocalId(22))));
        assert_eq!(max_local(&qu_free), 22);

        let tq_bound = e(ExprKind::TemporalQuant { kind: QuantKind::Exists, vars: vec![LocalId(31)], body: op_arg.clone() });
        assert!(mentions_free_local(&tq_bound, Some(LocalId(11))));
        assert!(!mentions_free_local(&tq_bound, Some(LocalId(31))));
        assert_eq!(max_local(&tq_bound), 31);

        let tq_shadowed = e(ExprKind::TemporalQuant { kind: QuantKind::Forall, vars: vec![LocalId(11)], body: op_arg.clone() });
        assert!(!mentions_free_local(&tq_shadowed, Some(LocalId(11))));
        assert!(!mentions_free_local(&tq_shadowed, None));

        // Sequential bounds in Quant / SetMap / FnConstruct: first bound's set is outside its own scope,
        // while the second bound's set sees the first bound's local.
        let seq_quant = e(ExprKind::Quant {
            kind: QuantKind::Forall,
            bounds: vec![
                Bound { vars: BoundVars::Many(vec![LocalId(40)]), set: local(40) },
                Bound { vars: BoundVars::Many(vec![LocalId(41)]), set: local(40) },
            ],
            body: e(ExprKind::Tuple(vec![local(40), local(41)])),
        });
        assert!(mentions_free_local(&seq_quant, Some(LocalId(40))));
        assert!(!mentions_free_local(&seq_quant, Some(LocalId(41))));
        assert_eq!(max_local(&seq_quant), 41);

        let seq_closed = e(ExprKind::Quant {
            kind: QuantKind::Forall,
            bounds: vec![
                Bound { vars: BoundVars::Many(vec![LocalId(40)]), set: num(1) },
                Bound { vars: BoundVars::Many(vec![LocalId(41)]), set: local(40) },
            ],
            body: e(ExprKind::Tuple(vec![local(40), local(41)])),
        });
        assert!(!mentions_free_local(&seq_closed, Some(LocalId(40))));
        assert!(!mentions_free_local(&seq_closed, None));

        // Branch::max_local scans bound declarations, bound sets, and terms uniformly.
        let branch =
            super::super::Branch { bounds: vec![Bound { vars: BoundVars::Many(vec![LocalId(50)]), set: op_arg }], terms: vec![op_apply] };
        assert_eq!(branch.max_local(), 50);

        // flatten_conjuncts flattens arbitrarily nested And trees left-to-right.
        let nested_and = e(ExprKind::And(vec![
            e(ExprKind::And(vec![num(1), num(2)])),
            num(3),
            e(ExprKind::And(vec![num(4), e(ExprKind::And(vec![num(5)]))])),
        ]));
        let mut flat = Vec::new();
        flatten_conjuncts(&nested_and, &mut flat);
        let vals: Vec<i128> = flat
            .iter()
            .map(|x| match &*x.kind {
                ExprKind::Num(n) => *n,
                other => panic!("expected Num, got {other:?}"),
            })
            .collect();
        assert_eq!(vals, vec![1, 2, 3, 4, 5]);
    }

    #[test]
    fn expr_alpha_eq_with_bindings_handles_nested_choose_sentinel_locals_and_budget() {
        let sentinel = LocalId(u32::MAX - 1);
        let mk_choose = |v: LocalId, set: Expr, body: Expr| e(ExprKind::Choose { vars: BoundVars::Many(vec![v]), set: Some(set), body });

        // Nested Choose with distinct binder IDs (including `u32::MAX - 1`) must compare
        // alpha-equivalent without sentinel collision.
        let a = mk_choose(
            LocalId(1),
            var(0),
            mk_choose(LocalId(2), local(1), e(ExprKind::Tuple(vec![local(1), local(2), e(ExprKind::Local(sentinel))]))),
        );
        let b = mk_choose(
            LocalId(10),
            var(0),
            mk_choose(LocalId(20), local(10), e(ExprKind::Tuple(vec![local(10), local(20), e(ExprKind::Local(sentinel))]))),
        );
        assert!(expr_alpha_eq_with_bindings(&a, &b, &[], None));

        // Confusing a free `LocalId(u32::MAX - 1)` with a Choose-bound variable MUST fail.
        let collision_a = mk_choose(LocalId(1), var(0), e(ExprKind::Local(sentinel)));
        let collision_b = mk_choose(LocalId(2), var(0), local(2));
        assert!(!expr_alpha_eq_with_bindings(&collision_a, &collision_b, &[], None));

        // Binding `LocalId(u32::MAX - 1)` itself in an outer Choose with an inner Choose also works.
        let bound_sentinel_a = mk_choose(sentinel, var(0), mk_choose(LocalId(2), e(ExprKind::Local(sentinel)), local(2)));
        let bound_sentinel_b = mk_choose(LocalId(7), var(0), mk_choose(LocalId(8), local(7), local(8)));
        assert!(expr_alpha_eq_with_bindings(&bound_sentinel_a, &bound_sentinel_b, &[], None));

        // Fold annotations distinguish fold-marked Choose nodes from plain Choose nodes and
        // check superset alpha-equivalence.
        let plain = mk_choose(LocalId(1), var(0), local(1));
        let folded = mk_choose(LocalId(2), var(0), local(2));
        let mut fold_vars: HashMap<LocalId, Option<Expr>> = HashMap::new();
        fold_vars.insert(LocalId(2), Some(var(1)));
        assert!(!expr_alpha_eq_with_bindings(&plain, &folded, &[], Some(&fold_vars)));
        fold_vars.insert(LocalId(1), Some(var(1)));
        assert!(expr_alpha_eq_with_bindings(&plain, &folded, &[], Some(&fold_vars)));
        fold_vars.insert(LocalId(1), Some(var(2)));
        assert!(!expr_alpha_eq_with_bindings(&plain, &folded, &[], Some(&fold_vars)));

        // Exhausted step budget fails closed (`false`).
        assert!(!expr_alpha_eq_with_bindings_budget(&a, &b, &[], None, 2));
        assert!(expr_alpha_eq_with_bindings_budget(&a, &b, &[], None, 64));
    }

    #[test]
    fn bounded_subst_helpers_enforce_depth_limit_and_nested_except_at_scoping() {
        // Deep tree (> 256 levels) fails closed in both `try_subst_local` and `try_subst_at_bounded`.
        let mut deep_local = local(1);
        let mut deep_at = e(ExprKind::At);
        for _ in 0..(MAX_SUBST_DEPTH + 4) {
            deep_local = e(ExprKind::Tuple(vec![deep_local]));
            deep_at = e(ExprKind::Tuple(vec![deep_at]));
        }
        assert!(try_subst_local(&deep_local, LocalId(1), &num(9)).is_none());
        assert!(try_subst_at_bounded(&deep_at, &num(9), MAX_SUBST_DEPTH).is_none());

        // Shallow substitution preserves binder shadowing and `e.labeled`.
        let mut labeled_loc = local(1);
        labeled_loc.labeled = true;
        let shadowed_tree = e(ExprKind::Tuple(vec![labeled_loc, e(ExprKind::Lambda { params: vec![LocalId(1)], body: local(1) })]));
        let rewritten = try_subst_local(&shadowed_tree, LocalId(1), &num(42)).expect("within depth bound");
        let ExprKind::Tuple(items) = &*rewritten.kind else { panic!("expected Tuple") };
        assert!(matches!(&*items[0].kind, ExprKind::Num(42)));
        assert!(items[0].labeled, "outer labeled flag must be preserved");
        let ExprKind::Lambda { body, .. } = &*items[1].kind else { panic!("expected Lambda") };
        assert!(matches!(&*body.kind, ExprKind::Local(LocalId(1))), "shadowed local must stay untouched");

        // Nested `EXCEPT`: outer `@` in `base` and `ExceptKey::Index` is rewritten,
        // while inner update RHS `@` stays bound to the inner `EXCEPT`.
        let nested_except = e(ExprKind::Tuple(vec![
            e(ExprKind::At),
            e(ExprKind::Except {
                base: e(ExprKind::At),
                updates: vec![(
                    vec![ExceptKey::Field("f".into()), ExceptKey::Index(vec![e(ExprKind::At)])],
                    e(ExprKind::Builtin { op: B::Plus, args: vec![e(ExprKind::At), num(1)] }),
                )],
            }),
        ]));
        let repl = var(7);
        let subst_at = try_subst_at_bounded(&nested_except, &repl, MAX_SUBST_DEPTH).expect("within depth bound");
        let ExprKind::Tuple(parts) = &*subst_at.kind else { panic!("expected Tuple") };
        assert!(matches!(&*parts[0].kind, ExprKind::Var(VarId(7))));
        let ExprKind::Except { base, updates } = &*parts[1].kind else { panic!("expected Except") };
        assert!(matches!(&*base.kind, ExprKind::Var(VarId(7))), "nested Except.base must rewrite outer @");
        let (path, rhs) = &updates[0];
        assert!(matches!(&path[0], ExceptKey::Field(f) if f.as_ref() == "f"));
        let ExceptKey::Index(idx_args) = &path[1] else { panic!("expected ExceptKey::Index") };
        assert!(matches!(&*idx_args[0].kind, ExprKind::Var(VarId(7))), "nested ExceptKey::Index must rewrite outer @");
        let ExprKind::Builtin { op: B::Plus, args } = &*rhs.kind else { panic!("expected Plus") };
        assert!(matches!(&*args[0].kind, ExprKind::At), "nested Except RHS must preserve inner @");
    }

    #[test]
    fn expr_alpha_eq_covers_bignum_fairness_instvar_and_let() {
        let big_a = e(ExprKind::BigNum("123456789012345678901234567890".into()));
        let big_b = e(ExprKind::BigNum("987654321098765432109876543210".into()));
        assert!(expr_alpha_eq(&big_a, &big_a));
        assert!(!expr_alpha_eq(&big_a, &big_b));
        assert!(expr_structurally_eq(&big_a, &big_a));
        assert!(!expr_structurally_eq(&big_a, &big_b));
        let dec = e(ExprKind::Decimal("3.14".into()));
        assert!(expr_structurally_eq(&dec, &dec));
        assert!(!expr_structurally_eq(&dec, &e(ExprKind::Decimal("2.71".into()))));

        let wf = e(ExprKind::Fairness { kind: FairnessKind::Weak, sub: var(0), action: var(1), enabled: None });
        let sf = e(ExprKind::Fairness { kind: FairnessKind::Strong, sub: var(0), action: var(1), enabled: None });
        assert!(expr_alpha_eq(&wf, &wf));
        assert!(!expr_alpha_eq(&wf, &sf));

        let iv0 = e(ExprKind::InstVar { slot: 0, subst: var(0) });
        let iv1 = e(ExprKind::InstVar { slot: 1, subst: var(0) });
        assert!(expr_alpha_eq(&iv0, &iv0));
        assert!(!expr_alpha_eq(&iv0, &iv1));

        let let_a = e(ExprKind::Let { defs: vec![DefId(3)], body: var(0) });
        let let_b = e(ExprKind::Let { defs: vec![DefId(4)], body: var(0) });
        assert!(expr_alpha_eq(&let_a, &let_a));
        assert!(!expr_alpha_eq(&let_a, &let_b));
        // Non-identity outer binder renaming fails closed on `Let` because `DefId` bodies may capture outer locals.
        assert!(!expr_alpha_eq_with_bindings(&let_a, &let_a, &[(LocalId(1), LocalId(2))], None));
    }
}
