//! Shared `Domains` + optional [`ConstOracle`] constant-evaluation and
//! ground-alias substitution helpers for `optimize::phase` passes.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::visit;

use super::domain::{atoms_mutually_comparable, Atom, Domains};
use super::{mentions_any_var, unwrap_tlc_eval, ConstOracle, RawConst};

const MAX_SUBST_DEPTH: usize = 64;
const MAX_ORACLE_SET_CARD: usize = 64;

/// Shared static domain table and optional runtime constant-evaluation oracle.
#[derive(Clone, Copy)]
pub(in crate::optimize::phase) struct EvalCtx<'a> {
    pub(in crate::optimize::phase) domains: &'a Domains,
    pub(in crate::optimize::phase) oracle: Option<&'a dyn ConstOracle>,
}

impl<'a> EvalCtx<'a> {
    pub(in crate::optimize::phase) fn new(domains: &'a Domains, oracle: Option<&'a dyn ConstOracle>) -> Self {
        Self { domains, oracle }
    }
}

/// Lower a ground [`Atom`] back into a closed HIR literal expression.
pub(in crate::optimize::phase) fn atom_to_expr(atom: &Atom, span: Span) -> Expr {
    match atom {
        Atom::Num(n) => Expr::new(ExprKind::Num(*n), span),
        Atom::Str(s) => Expr::new(ExprKind::Str(s.clone()), span),
        Atom::Bool(b) => Expr::new(ExprKind::Bool(*b), span),
        Atom::Model(m) => Expr::new(ExprKind::CfgLiteral(Arc::new(CfgValue::ModelValue(m.to_string()))), span),
    }
}

/// Convert a scalar [`RawConst`] returned by [`ConstOracle`] into an [`Atom`].
pub(in crate::optimize::phase) fn raw_const_to_atom(raw: &RawConst) -> Option<Atom> {
    match raw {
        RawConst::Bool(b) => Some(Atom::Bool(*b)),
        RawConst::Int(n) => i32::try_from(*n).ok().map(|k| Atom::Num(i128::from(k))),
        RawConst::Str(s) => Some(Atom::Str(s.clone())),
        RawConst::Model(m) => Some(Atom::Model(m.clone())),
        _ => None,
    }
}

/// Substitute ground local aliases into `e` via [`visit::subst_locals_bounded`].
/// Preserves the empty-alias fast path and fails closed (`None`) if
/// `MAX_SUBST_DEPTH` is exceeded.
pub(in crate::optimize::phase) fn subst_aliases<'a>(e: &'a Expr, aliases: &BTreeMap<LocalId, Atom>) -> Option<Cow<'a, Expr>> {
    if aliases.is_empty() {
        return Some(Cow::Borrowed(e));
    }
    let map: HashMap<LocalId, Expr> = aliases.iter().map(|(&lid, atom)| (lid, atom_to_expr(atom, e.span))).collect();
    let mut out = e.clone();
    visit::subst_locals_bounded(&mut out, &map, MAX_SUBST_DEPTH).then_some(Cow::Owned(out))
}

/// Evaluate a closed constant expression to an [`Atom`] via `Domains::atom_value`
/// and the optional `tlx-eval` [`ConstOracle`] after substituting `aliases`.
pub(in crate::optimize::phase) fn eval_const_atom(ctx: EvalCtx<'_>, e: &Expr, aliases: &BTreeMap<LocalId, Atom>) -> Option<Atom> {
    let e = unwrap_tlc_eval(e);
    if let ExprKind::Local(id) = &*e.kind {
        return aliases.get(id).cloned();
    }
    if mentions_any_var(e) {
        return None;
    }
    let closed = subst_aliases(e, aliases)?;
    if let Some(a) = ctx.domains.atom_value(&closed) {
        return Some(a);
    }
    let raw = ctx.oracle?.eval_closed(&closed)?;
    raw_const_to_atom(&raw)
}

/// Evaluate a closed constant set expression to a bounded comparable atom set
/// via `Domains::exact_set` and the optional `tlx-eval` [`ConstOracle`].
pub(in crate::optimize::phase) fn eval_const_exact_set(
    ctx: EvalCtx<'_>,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<BTreeSet<Atom>> {
    if mentions_any_var(e) {
        return None;
    }
    let closed = subst_aliases(e, aliases)?;
    if let Some(s) = ctx.domains.exact_set(&closed) {
        return Some(s);
    }
    let RawConst::Set(elems) = ctx.oracle?.eval_closed(&closed)? else {
        return None;
    };
    if elems.len() > MAX_ORACLE_SET_CARD {
        return None;
    }
    let set: BTreeSet<Atom> = elems.iter().map(raw_const_to_atom).collect::<Option<_>>()?;
    atoms_mutually_comparable(&set).then_some(set)
}

/// Whether `e` denotes scalar slot `v` (`key == None`) or constant-indexed map
/// slot `v[k]` (`key == Some(k)`), after unwrapping `TLCEval` and resolving
/// constant keys via `ctx` and `aliases`.
pub(in crate::optimize::phase) fn matches_slot_expr(
    ctx: EvalCtx<'_>,
    e: &Expr,
    v: VarId,
    key: Option<&Atom>,
    aliases: &BTreeMap<LocalId, Atom>,
) -> bool {
    let e = unwrap_tlc_eval(e);
    match key {
        None => matches!(&*e.kind, ExprKind::Var(ev) if *ev == v),
        Some(k) => match &*e.kind {
            ExprKind::FnApp { func, args } if args.len() == 1 => {
                matches!(&*unwrap_tlc_eval(func).kind, ExprKind::Var(ev) if *ev == v)
                    && eval_const_atom(ctx, &args[0], aliases).as_ref() == Some(k)
            }
            _ => false,
        },
    }
}

/// Policy knobs controlling [`is_closed_pure_expr`].
#[derive(Clone, Copy, Debug)]
pub(in crate::optimize::phase) struct ClosedExprPolicy {
    pub max_depth: Option<usize>,
    pub unwrap_tlc_eval: bool,
    pub allow_lambda: bool,
    pub allow_choose: bool,
    pub allow_except_at: bool,
}

/// Shared fail-closed traversal checking that `e` is a closed, pure,
/// state-independent normalized HIR expression with no free locals, state
/// variables, or modal/action constructs, parameterized by [`ClosedExprPolicy`]
/// and `builtin_ok`.
pub(in crate::optimize::phase) fn is_closed_pure_expr(e: &Expr, policy: ClosedExprPolicy, builtin_ok: impl Fn(B) -> bool) -> bool {
    let mut bound = Vec::new();
    is_closed_pure_expr_rec(e, &mut bound, false, 0, policy, &builtin_ok)
}

fn is_closed_pure_expr_rec(
    e: &Expr,
    bound: &mut Vec<LocalId>,
    allow_at: bool,
    depth: usize,
    policy: ClosedExprPolicy,
    builtin_ok: &impl Fn(B) -> bool,
) -> bool {
    if policy.max_depth.is_some_and(|limit| depth >= limit) {
        return false;
    }
    let e = if policy.unwrap_tlc_eval { unwrap_tlc_eval(e) } else { e };
    match &*e.kind {
        ExprKind::Num(_)
        | ExprKind::BigNum(_)
        | ExprKind::Decimal(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Const(_)
        | ExprKind::CfgLiteral(_) => true,
        ExprKind::Var(_)
        | ExprKind::InstVar { .. }
        | ExprKind::Apply { .. }
        | ExprKind::OpArg(_)
        | ExprKind::QuantUnbounded { .. }
        | ExprKind::TemporalQuant { .. }
        | ExprKind::Let { .. }
        | ExprKind::BoxAction { .. }
        | ExprKind::AngleAction { .. }
        | ExprKind::Fairness { .. } => false,
        ExprKind::Local(l) => bound.contains(l),
        ExprKind::At => policy.allow_except_at && allow_at,
        ExprKind::Lambda { params, body } => {
            if !policy.allow_lambda {
                return false;
            }
            let mark = bound.len();
            bound.extend(params.iter().copied());
            let ok = is_closed_pure_expr_rec(body, bound, allow_at, depth + 1, policy, builtin_ok);
            bound.truncate(mark);
            ok
        }
        ExprKind::Choose { vars, set, body } => {
            if !policy.allow_choose {
                return false;
            }
            let Some(set) = set else { return false };
            if !is_closed_pure_expr_rec(set, bound, allow_at, depth + 1, policy, builtin_ok) {
                return false;
            }
            let mark = bound.len();
            bound.extend(vars.locals());
            let ok = is_closed_pure_expr_rec(body, bound, allow_at, depth + 1, policy, builtin_ok);
            bound.truncate(mark);
            ok
        }
        ExprKind::Tuple(es) | ExprKind::SetEnum(es) | ExprKind::And(es) | ExprKind::Or(es) => {
            es.iter().all(|x| is_closed_pure_expr_rec(x, bound, allow_at, depth + 1, policy, builtin_ok))
        }
        ExprKind::Record(fs) | ExprKind::RecordSet(fs) => {
            fs.iter().all(|(_, v)| is_closed_pure_expr_rec(v, bound, allow_at, depth + 1, policy, builtin_ok))
        }
        ExprKind::Field { record, .. } => is_closed_pure_expr_rec(record, bound, allow_at, depth + 1, policy, builtin_ok),
        ExprKind::FnApp { func, args } => {
            is_closed_pure_expr_rec(func, bound, allow_at, depth + 1, policy, builtin_ok)
                && args.iter().all(|a| is_closed_pure_expr_rec(a, bound, allow_at, depth + 1, policy, builtin_ok))
        }
        ExprKind::FnSet { domain, range } => {
            is_closed_pure_expr_rec(domain, bound, allow_at, depth + 1, policy, builtin_ok)
                && is_closed_pure_expr_rec(range, bound, allow_at, depth + 1, policy, builtin_ok)
        }
        ExprKind::If { cond, then, els } => {
            is_closed_pure_expr_rec(cond, bound, allow_at, depth + 1, policy, builtin_ok)
                && is_closed_pure_expr_rec(then, bound, allow_at, depth + 1, policy, builtin_ok)
                && is_closed_pure_expr_rec(els, bound, allow_at, depth + 1, policy, builtin_ok)
        }
        ExprKind::Case { arms, other } => {
            arms.iter().all(|(c, b)| {
                is_closed_pure_expr_rec(c, bound, allow_at, depth + 1, policy, builtin_ok)
                    && is_closed_pure_expr_rec(b, bound, allow_at, depth + 1, policy, builtin_ok)
            }) && other.as_ref().is_none_or(|o| is_closed_pure_expr_rec(o, bound, allow_at, depth + 1, policy, builtin_ok))
        }
        ExprKind::Except { base, updates } => {
            if !is_closed_pure_expr_rec(base, bound, allow_at, depth + 1, policy, builtin_ok) {
                return false;
            }
            for (path, value) in updates {
                for key in path {
                    if let ExceptKey::Index(ixs) = key {
                        if !ixs.iter().all(|x| is_closed_pure_expr_rec(x, bound, allow_at, depth + 1, policy, builtin_ok)) {
                            return false;
                        }
                    }
                }
                if !is_closed_pure_expr_rec(value, bound, policy.allow_except_at, depth + 1, policy, builtin_ok) {
                    return false;
                }
            }
            true
        }
        ExprKind::SetFilter { bound: b, pred } => {
            if !is_closed_pure_expr_rec(&b.set, bound, allow_at, depth + 1, policy, builtin_ok) {
                return false;
            }
            let mark = bound.len();
            bound.extend(b.vars.locals());
            let ok = is_closed_pure_expr_rec(pred, bound, allow_at, depth + 1, policy, builtin_ok);
            bound.truncate(mark);
            ok
        }
        ExprKind::SetMap { expr, bounds } | ExprKind::FnConstruct { bounds, body: expr } | ExprKind::Quant { bounds, body: expr, .. } => {
            let mark = bound.len();
            for b in bounds {
                if !is_closed_pure_expr_rec(&b.set, bound, allow_at, depth + 1, policy, builtin_ok) {
                    bound.truncate(mark);
                    return false;
                }
                bound.extend(b.vars.locals());
            }
            let ok = is_closed_pure_expr_rec(expr, bound, allow_at, depth + 1, policy, builtin_ok);
            bound.truncate(mark);
            ok
        }
        ExprKind::Builtin { op, args } => {
            builtin_ok(*op) && args.iter().all(|a| is_closed_pure_expr_rec(a, bound, allow_at, depth + 1, policy, builtin_ok))
        }
    }
}
