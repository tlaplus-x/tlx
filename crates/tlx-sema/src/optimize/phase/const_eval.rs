//! Shared `Domains` + optional [`ConstOracle`] constant-evaluation and
//! ground-alias substitution helpers for `optimize::phase` passes.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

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
