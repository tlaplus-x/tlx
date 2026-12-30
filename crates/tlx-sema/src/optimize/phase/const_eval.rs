//! Shared `Domains` + optional [`ConstOracle`] constant-evaluation and
//! ground-alias substitution helpers for `optimize::phase` passes.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use crate::builtins::{Builtin as B, Effect};
use crate::hir::*;
use crate::visit;

use super::domain::{atoms_mutually_comparable, Atom, Domains};
use super::{mentions_any_var, unwrap_tlc_eval, ConstOracle, RawConst};

const MAX_SUBST_DEPTH: usize = 64;
const MAX_ORACLE_SET_CARD: usize = 64;

/// Policy governing closed pure-expression classification in [`is_closed_pure_expr`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) struct ClosedExprPolicy {
    /// Optional recursion depth cap (`None` = unbounded, matching `equiv_sym::is_closed_expr`).
    pub(in crate::optimize::phase) max_depth: Option<usize>,
    /// When `true`, transparent 1-arg `TLC!TLCEval(e)` wrappers are unwrapped
    /// without invoking `builtin_ok(Builtin::TLCEval)`.
    pub(in crate::optimize::phase) unwrap_tlc_eval: bool,
    /// Whether `LAMBDA` expressions are admitted.
    pub(in crate::optimize::phase) allow_lambda: bool,
    /// Whether bounded `CHOOSE x \in S : P` expressions are admitted (unbounded
    /// `CHOOSE` is always rejected).
    pub(in crate::optimize::phase) allow_choose: bool,
    /// Whether `@` (`ExprKind::At`) is admitted inside an `EXCEPT` update RHS
    /// (bare `@` outside an `EXCEPT` RHS is always rejected).
    pub(in crate::optimize::phase) allow_except_at: bool,
}

impl ClosedExprPolicy {
    /// Policy used by `equiv_sym::const_eval::is_closed_expr`.
    pub(in crate::optimize::phase) const EQUIV_SYM: Self =
        Self { max_depth: None, unwrap_tlc_eval: false, allow_lambda: true, allow_choose: true, allow_except_at: true };
}

/// True iff `op` is a pure, non-volatile, non-action, non-temporal,
/// tlx-supported state-level builtin.
pub(in crate::optimize::phase) fn is_pure_state_builtin(op: B) -> bool {
    op.metadata().effect == Effect::Pure
        && op.java_only_name().is_none()
        && !matches!(
            op,
            B::Prime
                | B::Unchanged
                | B::Enabled
                | B::Always
                | B::Eventually
                | B::LeadsTo
                | B::Compose
                | B::WhilePlus
                | B::Assert
                | B::AssertError
                | B::IOEnv
                | B::TLCCache
        )
}

/// True iff `e` is a closed, pure, non-volatile normalized HIR expression under
/// `policy` and `builtin_ok`, with no state variables, no primed/action/temporal
/// constructs, no unexpanded `Apply`/`Let`/`OpArg`, and no free locals or
/// out-of-scope `@`.
pub(in crate::optimize::phase) fn is_closed_pure_expr(e: &Expr, policy: ClosedExprPolicy, builtin_ok: fn(B) -> bool) -> bool {
    let mut bound = Vec::new();
    is_closed_pure_rec(e, &mut bound, false, 0, policy, builtin_ok)
}

fn is_closed_pure_rec(
    e: &Expr,
    bound: &mut Vec<LocalId>,
    in_except_rhs: bool,
    depth: usize,
    policy: ClosedExprPolicy,
    builtin_ok: fn(B) -> bool,
) -> bool {
    if policy.max_depth.is_some_and(|limit| depth > limit) {
        return false;
    }
    let next_depth = depth + 1;
    match &*e.kind {
        ExprKind::Num(_)
        | ExprKind::BigNum(_)
        | ExprKind::Decimal(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Const(_)
        | ExprKind::CfgLiteral(_) => return true,
        ExprKind::Var(_)
        | ExprKind::InstVar { .. }
        | ExprKind::Apply { .. }
        | ExprKind::OpArg(_)
        | ExprKind::QuantUnbounded { .. }
        | ExprKind::TemporalQuant { .. }
        | ExprKind::Let { .. }
        | ExprKind::BoxAction { .. }
        | ExprKind::AngleAction { .. }
        | ExprKind::Fairness { .. } => return false,
        ExprKind::Local(l) => return bound.contains(l),
        ExprKind::At => return in_except_rhs,
        ExprKind::Lambda { .. } if !policy.allow_lambda => return false,
        ExprKind::Choose { set, .. } if !policy.allow_choose || set.is_none() => return false,
        ExprKind::Except { base, updates } => {
            if !is_closed_pure_rec(base, bound, in_except_rhs, next_depth, policy, builtin_ok) {
                return false;
            }
            for (path, value) in updates {
                for key in path {
                    if let ExceptKey::Index(ixs) = key {
                        if !ixs.iter().all(|x| is_closed_pure_rec(x, bound, in_except_rhs, next_depth, policy, builtin_ok)) {
                            return false;
                        }
                    }
                }
                if !is_closed_pure_rec(value, bound, policy.allow_except_at, next_depth, policy, builtin_ok) {
                    return false;
                }
            }
            return true;
        }
        ExprKind::Builtin { op, args } => {
            if policy.unwrap_tlc_eval && *op == B::TLCEval && args.len() == 1 {
                return is_closed_pure_rec(&args[0], bound, in_except_rhs, next_depth, policy, builtin_ok);
            }
            if !is_pure_state_builtin(*op) || !builtin_ok(*op) {
                return false;
            }
        }
        ExprKind::Lambda { .. }
        | ExprKind::Choose { .. }
        | ExprKind::Tuple(_)
        | ExprKind::SetEnum(_)
        | ExprKind::And(_)
        | ExprKind::Or(_)
        | ExprKind::Record(_)
        | ExprKind::RecordSet(_)
        | ExprKind::Field { .. }
        | ExprKind::FnApp { .. }
        | ExprKind::FnSet { .. }
        | ExprKind::If { .. }
        | ExprKind::Case { .. }
        | ExprKind::SetFilter { .. }
        | ExprKind::SetMap { .. }
        | ExprKind::FnConstruct { .. }
        | ExprKind::Quant { .. } => {}
    }
    visit::for_each_scoped_child(e, bound, &mut |child, bound| {
        is_closed_pure_rec(child, bound, in_except_rhs, next_depth, policy, builtin_ok)
    })
}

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

#[cfg(test)]
mod tests {
    use tlx_front::ast::{FairnessKind, QuantKind};

    use super::super::equiv_sym::const_eval::is_closed_expr;
    use super::*;

    fn mk(kind: ExprKind) -> Expr {
        Expr::new(kind, Span::default())
    }

    fn num(n: i128) -> Expr {
        mk(ExprKind::Num(n))
    }

    fn local(id: u32) -> Expr {
        mk(ExprKind::Local(LocalId(id)))
    }

    fn var(id: u32) -> Expr {
        mk(ExprKind::Var(VarId(id)))
    }

    fn single_bound(id: u32, set: Expr) -> Bound {
        Bound { vars: BoundVars::Many(vec![LocalId(id)]), set }
    }

    #[test]
    fn closed_pure_expr_respects_sequential_binders_and_shadowing() {
        let all_ok = |_: B| true;
        // Sequential bounds: `\A x \in {1, 2}, y \in {x} : x + y = 2` (closed).
        let seq_ok = mk(ExprKind::Quant {
            kind: QuantKind::Forall,
            bounds: vec![
                single_bound(0, mk(ExprKind::SetEnum(vec![num(1), num(2)]))),
                single_bound(1, mk(ExprKind::SetEnum(vec![local(0)]))),
            ],
            body: mk(ExprKind::Builtin {
                op: B::Eq,
                args: vec![mk(ExprKind::Builtin { op: B::Plus, args: vec![local(0), local(1)] }), num(2)],
            }),
        });
        assert!(is_closed_pure_expr(&seq_ok, ClosedExprPolicy::EQUIV_SYM, all_ok));
        assert!(is_closed_expr(&seq_ok));

        // First bound referencing a later binder (`LocalId(1)` before it is bound) is free.
        let forward_ref = mk(ExprKind::SetMap {
            bounds: vec![single_bound(0, mk(ExprKind::SetEnum(vec![local(1)]))), single_bound(1, mk(ExprKind::SetEnum(vec![num(1)])))],
            expr: local(0),
        });
        assert!(!is_closed_pure_expr(&forward_ref, ClosedExprPolicy::EQUIV_SYM, all_ok));
        assert!(!is_closed_expr(&forward_ref));

        // Local bound inside `SetFilter` does not leak to sibling tuple element.
        let filter = mk(ExprKind::SetFilter {
            bound: single_bound(7, mk(ExprKind::SetEnum(vec![num(1)]))),
            pred: mk(ExprKind::Builtin { op: B::Eq, args: vec![local(7), num(1)] }),
        });
        assert!(is_closed_pure_expr(&filter, ClosedExprPolicy::EQUIV_SYM, all_ok));
        let leaked = mk(ExprKind::Tuple(vec![filter, local(7)]));
        assert!(!is_closed_pure_expr(&leaked, ClosedExprPolicy::EQUIV_SYM, all_ok));
    }

    #[test]
    fn closed_pure_expr_enforces_policy_toggles_and_depth_cap() {
        let all_ok = |_: B| true;

        // `allow_except_at`: `@` allowed only inside EXCEPT RHS when enabled, never bare or in index.
        let except_at = mk(ExprKind::Except {
            base: mk(ExprKind::FnConstruct { bounds: vec![single_bound(0, mk(ExprKind::SetEnum(vec![num(1)])))], body: num(0) }),
            updates: vec![(
                vec![ExceptKey::Index(vec![num(1)])],
                mk(ExprKind::Builtin { op: B::Plus, args: vec![mk(ExprKind::At), num(1)] }),
            )],
        });
        assert!(is_closed_pure_expr(&except_at, ClosedExprPolicy::EQUIV_SYM, all_ok));
        assert!(!is_closed_pure_expr(&except_at, ClosedExprPolicy { allow_except_at: false, ..ClosedExprPolicy::EQUIV_SYM }, all_ok));
        assert!(!is_closed_pure_expr(&mk(ExprKind::At), ClosedExprPolicy::EQUIV_SYM, all_ok));
        let at_in_index = mk(ExprKind::Except {
            base: mk(ExprKind::Tuple(vec![num(1)])),
            updates: vec![(vec![ExceptKey::Index(vec![mk(ExprKind::At)])], num(2))],
        });
        assert!(!is_closed_pure_expr(&at_in_index, ClosedExprPolicy::EQUIV_SYM, all_ok));

        // `allow_lambda` and `allow_choose` (unbounded CHOOSE is always rejected).
        let lam = mk(ExprKind::Lambda { params: vec![LocalId(0)], body: local(0) });
        assert!(is_closed_pure_expr(&lam, ClosedExprPolicy::EQUIV_SYM, all_ok));
        assert!(!is_closed_pure_expr(&lam, ClosedExprPolicy { allow_lambda: false, ..ClosedExprPolicy::EQUIV_SYM }, all_ok));
        let lam_free = mk(ExprKind::Lambda { params: vec![LocalId(0)], body: local(1) });
        assert!(!is_closed_pure_expr(&lam_free, ClosedExprPolicy::EQUIV_SYM, all_ok));

        let choose_bounded = mk(ExprKind::Choose {
            vars: BoundVars::Many(vec![LocalId(0)]),
            set: Some(mk(ExprKind::SetEnum(vec![num(1)]))),
            body: mk(ExprKind::Builtin { op: B::Eq, args: vec![local(0), num(1)] }),
        });
        assert!(is_closed_pure_expr(&choose_bounded, ClosedExprPolicy::EQUIV_SYM, all_ok));
        assert!(!is_closed_pure_expr(&choose_bounded, ClosedExprPolicy { allow_choose: false, ..ClosedExprPolicy::EQUIV_SYM }, all_ok));
        let choose_unbounded = mk(ExprKind::Choose { vars: BoundVars::Many(vec![LocalId(0)]), set: None, body: mk(ExprKind::Bool(true)) });
        assert!(!is_closed_pure_expr(&choose_unbounded, ClosedExprPolicy::EQUIV_SYM, all_ok));

        // `unwrap_tlc_eval` unwraps 1-arg `TLCEval` even when `builtin_ok` rejects `B::TLCEval`.
        let wrapped = mk(ExprKind::Builtin { op: B::TLCEval, args: vec![num(42)] });
        let no_tlc_eval = |op: B| op != B::TLCEval;
        assert!(!is_closed_pure_expr(&wrapped, ClosedExprPolicy::EQUIV_SYM, no_tlc_eval));
        assert!(is_closed_pure_expr(&wrapped, ClosedExprPolicy { unwrap_tlc_eval: true, ..ClosedExprPolicy::EQUIV_SYM }, no_tlc_eval));

        // `max_depth` refuses deeper nesting cleanly.
        let depth2 = mk(ExprKind::Tuple(vec![mk(ExprKind::Tuple(vec![num(1)]))]));
        assert!(is_closed_pure_expr(&depth2, ClosedExprPolicy { max_depth: Some(2), ..ClosedExprPolicy::EQUIV_SYM }, all_ok));
        assert!(!is_closed_pure_expr(&depth2, ClosedExprPolicy { max_depth: Some(1), ..ClosedExprPolicy::EQUIV_SYM }, all_ok));
    }

    #[test]
    fn closed_pure_expr_rejects_state_temporal_effectful_and_unsupported_nodes() {
        let all_ok = |_: B| true;
        let bad_exprs = vec![
            var(0),
            mk(ExprKind::InstVar { slot: 0, subst: var(0) }),
            mk(ExprKind::Apply { op: OpRef::Def(DefId(0)), args: vec![] }),
            mk(ExprKind::OpArg(OpRef::Param(LocalId(0)))),
            mk(ExprKind::Let { defs: vec![], body: num(1) }),
            mk(ExprKind::QuantUnbounded { kind: QuantKind::Exists, vars: vec![LocalId(0)], body: mk(ExprKind::Bool(true)) }),
            mk(ExprKind::TemporalQuant { kind: QuantKind::Exists, vars: vec![LocalId(0)], body: mk(ExprKind::Bool(true)) }),
            mk(ExprKind::BoxAction { action: mk(ExprKind::Bool(true)), sub: num(1) }),
            mk(ExprKind::AngleAction { action: mk(ExprKind::Bool(true)), sub: num(1) }),
            mk(ExprKind::Fairness { kind: FairnessKind::Weak, sub: num(1), action: mk(ExprKind::Bool(true)), enabled: None }),
            mk(ExprKind::Builtin { op: B::Prime, args: vec![num(1)] }),
            mk(ExprKind::Builtin { op: B::Unchanged, args: vec![num(1)] }),
            mk(ExprKind::Builtin { op: B::Enabled, args: vec![mk(ExprKind::Bool(true))] }),
            mk(ExprKind::Builtin { op: B::Always, args: vec![mk(ExprKind::Bool(true))] }),
            mk(ExprKind::Builtin { op: B::WhilePlus, args: vec![mk(ExprKind::Bool(true)), mk(ExprKind::Bool(true))] }),
            mk(ExprKind::Builtin { op: B::TLCGet, args: vec![mk(ExprKind::Str(Arc::from("level")))] }),
            mk(ExprKind::Builtin { op: B::PrintT, args: vec![num(1)] }),
            mk(ExprKind::Builtin { op: B::IOEnv, args: vec![] }),
            mk(ExprKind::Builtin { op: B::TLCCache, args: vec![num(1), num(2)] }),
            mk(ExprKind::Builtin { op: B::UnsupportedCounterExample, args: vec![] }),
        ];
        for e in &bad_exprs {
            assert!(!is_closed_pure_expr(e, ClosedExprPolicy::EQUIV_SYM, all_ok), "expected rejection for {e:?}");
            assert!(!is_closed_expr(e), "equiv_sym::is_closed_expr parity failed for {e:?}");
        }
    }
}
