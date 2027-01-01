//! Count-expression rewriting (`rewrite_to_count_expr`) converting verified
//! tag-only buffer observations into equivalent count-map HIR expressions using
//! `MapThenFoldSet(LAMBDA p, q : p + q, 0, ...)` sums (shared with Stage 9
//! equivariant symmetry lowering).

use std::collections::BTreeMap;

use tlx_front::ast::QuantKind;

use crate::{builtins::Builtin as B, hir::*};

use super::super::{
    const_eval::is_pure_state_builtin, domain::Domains, mentions_local, temporal_util::push_prime_to_vars, unwrap_tlc_eval, variable,
};
use super::analyze::is_empty_set_expr;
use super::observe::MAX_OBS_DEPTH;
use super::shape::{match_buf_set_ref, match_elem_field_access, BufSetRef};
use super::{BufShape, MsgCountPlan};

#[derive(Clone)]
enum TagLocalSubst {
    Whole(BTreeMap<usize, LocalId>),
    Slot(LocalId),
}

struct RewriteCtx<'a> {
    plan: &'a MsgCountPlan,
    domains: Option<&'a Domains>,
    pre_count: &'a Expr,
    post_count: &'a Expr,
    fresh: &'a mut u32,
}

impl RewriteCtx<'_> {
    fn alloc_local(&mut self) -> LocalId {
        let id = LocalId(*self.fresh);
        *self.fresh += 1;
        id
    }
}

/// Rewrite a verified tag-only expression on `plan.buf_var` into an equivalent
/// expression over the projected count map (`pre_count` / `post_count`), using
/// nested `MapThenFoldSet(LAMBDA p, q : p + q, 0, ...)` sums for `Cardinality`.
///
/// Pass `domains = Some(domains)` to resolve constant tuple-slot selectors
/// identically to `observe`, or `None` to restrict tuple selectors to literals.
pub(in crate::optimize::phase) fn rewrite_to_count_expr(
    plan: &MsgCountPlan,
    domains: Option<&Domains>,
    expr: &Expr,
    pre_count: &Expr,
    post_count: &Expr,
    fresh: &mut u32,
) -> Option<Expr> {
    rewrite_tag_pred_to_count_expr(plan, domains, expr, None, pre_count, post_count, fresh)
}

/// Rewrite a verified tag-filter predicate that may project tag fields from an
/// optional consumed element binder `(elem_lid, tag_locals)` into an equivalent
/// count-map expression, sharing the same field substitution, binder shadowing,
/// and depth limit as [`rewrite_to_count_expr`]. Fails closed if `elem_lid`
/// survives substitution.
pub(in crate::optimize::phase) fn rewrite_tag_pred_to_count_expr(
    plan: &MsgCountPlan,
    domains: Option<&Domains>,
    expr: &Expr,
    elem_binding: Option<(LocalId, &[LocalId])>,
    pre_count: &Expr,
    post_count: &Expr,
    fresh: &mut u32,
) -> Option<Expr> {
    let mut env: BTreeMap<LocalId, TagLocalSubst> = BTreeMap::new();
    if let Some((lid, tag_locals)) = elem_binding {
        if tag_locals.len() != plan.tag_indices.len() {
            return None;
        }
        env = bind_tag_subst(plan, &env, &BoundVars::Many(vec![lid]), tag_locals)?;
    }
    let mut ctx = RewriteCtx { plan, domains, pre_count, post_count, fresh };
    let res = rewrite_rec(&mut ctx, expr, &env, 0)?;
    if let Some((lid, _)) = elem_binding {
        if mentions_local(&res, lid) {
            return None;
        }
    }
    Some(res)
}

fn rewrite_rec(ctx: &mut RewriteCtx<'_>, expr: &Expr, env: &BTreeMap<LocalId, TagLocalSubst>, depth: usize) -> Option<Expr> {
    if depth > MAX_OBS_DEPTH {
        return None;
    }
    let e = unwrap_tlc_eval(expr);
    let span = e.span;
    let next = depth + 1;

    if let Some((l, fi)) = match_elem_field_access(e, &ctx.plan.elem_shape, ctx.domains) {
        if let Some(TagLocalSubst::Whole(map)) = env.get(&l) {
            return Some(Expr::new(ExprKind::Local(*map.get(&fi)?), span));
        }
    }
    if let Some(rewritten) = rewrite_buf_consumer(ctx, e, env, next) {
        return Some(rewritten);
    }

    match &*e.kind {
        ExprKind::Num(_)
        | ExprKind::BigNum(_)
        | ExprKind::Decimal(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Const(_)
        | ExprKind::CfgLiteral(_)
        | ExprKind::At => Some(e.clone()),
        ExprKind::Var(v) => (*v != ctx.plan.buf_var).then(|| e.clone()),
        ExprKind::Local(l) => match env.get(l) {
            None => Some(e.clone()),
            Some(TagLocalSubst::Slot(tl)) => Some(Expr::new(ExprKind::Local(*tl), span)),
            Some(TagLocalSubst::Whole(_)) => None,
        },
        ExprKind::Quant { kind, bounds, body } => rewrite_quant_or_map(ctx, Some(*kind), bounds, body, env, next, span),
        ExprKind::SetMap { expr: map_expr, bounds } => rewrite_quant_or_map(ctx, None, bounds, map_expr, env, next, span),
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => {
            if let ExprKind::Var(v) = &*unwrap_tlc_eval(&args[0]).kind {
                return (*v != ctx.plan.buf_var).then(|| e.clone());
            }
            let pushed = push_prime_to_vars(&args[0])?;
            rewrite_rec(ctx, &pushed, env, next)
        }
        ExprKind::Builtin { op: B::Unchanged, args } if args.len() == 1 => {
            let inner = rewrite_rec(ctx, &args[0], env, next)?;
            Some(Expr::new(ExprKind::Builtin { op: B::Unchanged, args: vec![inner] }, span))
        }
        ExprKind::Builtin { op, args } if is_pure_state_builtin(*op) => {
            Some(Expr::new(ExprKind::Builtin { op: *op, args: rewrite_list(ctx, args, env, next)? }, span))
        }
        _ => rewrite_compound(ctx, e, env, next, span),
    }
}

fn rewrite_compound(ctx: &mut RewriteCtx<'_>, e: &Expr, env: &BTreeMap<LocalId, TagLocalSubst>, next: usize, span: Span) -> Option<Expr> {
    let kind = match &*e.kind {
        ExprKind::And(es) => ExprKind::And(rewrite_list(ctx, es, env, next)?),
        ExprKind::Or(es) => ExprKind::Or(rewrite_list(ctx, es, env, next)?),
        ExprKind::Tuple(es) => ExprKind::Tuple(rewrite_list(ctx, es, env, next)?),
        ExprKind::SetEnum(es) => ExprKind::SetEnum(rewrite_list(ctx, es, env, next)?),
        ExprKind::Record(fs) => {
            ExprKind::Record(fs.iter().map(|(k, v)| Some((k.clone(), rewrite_rec(ctx, v, env, next)?))).collect::<Option<_>>()?)
        }
        ExprKind::RecordSet(fs) => {
            ExprKind::RecordSet(fs.iter().map(|(k, v)| Some((k.clone(), rewrite_rec(ctx, v, env, next)?))).collect::<Option<_>>()?)
        }
        ExprKind::Field { record, field } => ExprKind::Field { record: rewrite_rec(ctx, record, env, next)?, field: field.clone() },
        ExprKind::FnApp { func, args } => {
            ExprKind::FnApp { func: rewrite_rec(ctx, func, env, next)?, args: rewrite_list(ctx, args, env, next)? }
        }
        ExprKind::FnSet { domain, range } => {
            ExprKind::FnSet { domain: rewrite_rec(ctx, domain, env, next)?, range: rewrite_rec(ctx, range, env, next)? }
        }
        ExprKind::If { cond, then, els } => ExprKind::If {
            cond: rewrite_rec(ctx, cond, env, next)?,
            then: rewrite_rec(ctx, then, env, next)?,
            els: rewrite_rec(ctx, els, env, next)?,
        },
        ExprKind::Case { arms, other } => ExprKind::Case {
            arms: arms
                .iter()
                .map(|(c, b)| Some((rewrite_rec(ctx, c, env, next)?, rewrite_rec(ctx, b, env, next)?)))
                .collect::<Option<_>>()?,
            other: match other {
                Some(o) => Some(rewrite_rec(ctx, o, env, next)?),
                None => None,
            },
        },
        ExprKind::SetFilter { bound, pred } => {
            let set = rewrite_rec(ctx, &bound.set, env, next)?;
            let inner = remove_env_locals(env, bound.vars.locals());
            let pred = rewrite_rec(ctx, pred, &inner, next)?;
            ExprKind::SetFilter { bound: Bound { vars: bound.vars.clone(), set }, pred }
        }
        ExprKind::FnConstruct { bounds, body } => {
            let (new_bounds, inner) = rewrite_plain_bounds(ctx, bounds, env, next)?;
            ExprKind::FnConstruct { bounds: new_bounds, body: rewrite_rec(ctx, body, &inner, next)? }
        }
        ExprKind::Choose { vars, set, body } => {
            let set = rewrite_rec(ctx, set.as_ref()?, env, next)?;
            let inner = remove_env_locals(env, vars.locals());
            ExprKind::Choose { vars: vars.clone(), set: Some(set), body: rewrite_rec(ctx, body, &inner, next)? }
        }
        ExprKind::Lambda { params, body } => {
            let inner = remove_env_locals(env, params);
            ExprKind::Lambda { params: params.clone(), body: rewrite_rec(ctx, body, &inner, next)? }
        }
        ExprKind::Except { base, updates } => {
            let base = rewrite_rec(ctx, base, env, next)?;
            let mut new_upds = Vec::with_capacity(updates.len());
            for (path, val) in updates {
                let mut new_path = Vec::with_capacity(path.len());
                for key in path {
                    match key {
                        ExceptKey::Field(f) => new_path.push(ExceptKey::Field(f.clone())),
                        ExceptKey::Index(ixs) => new_path.push(ExceptKey::Index(rewrite_list(ctx, ixs, env, next)?)),
                    }
                }
                new_upds.push((new_path, rewrite_rec(ctx, val, env, next)?));
            }
            ExprKind::Except { base, updates: new_upds }
        }
        _ => return None,
    };
    Some(Expr::new(kind, span))
}

fn remove_env_locals(env: &BTreeMap<LocalId, TagLocalSubst>, locals: &[LocalId]) -> BTreeMap<LocalId, TagLocalSubst> {
    let mut inner = env.clone();
    for l in locals {
        inner.remove(l);
    }
    inner
}

fn rewrite_list(ctx: &mut RewriteCtx<'_>, es: &[Expr], env: &BTreeMap<LocalId, TagLocalSubst>, depth: usize) -> Option<Vec<Expr>> {
    es.iter().map(|x| rewrite_rec(ctx, x, env, depth)).collect()
}

fn rewrite_plain_bounds(
    ctx: &mut RewriteCtx<'_>,
    bounds: &[Bound],
    env: &BTreeMap<LocalId, TagLocalSubst>,
    depth: usize,
) -> Option<(Vec<Bound>, BTreeMap<LocalId, TagLocalSubst>)> {
    let mut inner = env.clone();
    let mut out = Vec::with_capacity(bounds.len());
    for b in bounds {
        let set = rewrite_rec(ctx, &b.set, &inner, depth)?;
        for l in b.vars.locals() {
            inner.remove(l);
        }
        out.push(Bound { vars: b.vars.clone(), set });
    }
    Some((out, inner))
}

fn build_count_lookup(
    ctx: &mut RewriteCtx<'_>,
    bsr: &BufSetRef<'_>,
    tag_locals: &[LocalId],
    env: &BTreeMap<LocalId, TagLocalSubst>,
    depth: usize,
    span: Span,
) -> Option<Expr> {
    let mut acc = if bsr.primed { ctx.post_count.clone() } else { ctx.pre_count.clone() };
    if let Some(ix) = bsr.idx {
        let rw_ix = rewrite_rec(ctx, ix, env, depth)?;
        acc = Expr::new(ExprKind::FnApp { func: acc, args: vec![rw_ix] }, span);
    }
    for &tl in tag_locals {
        acc = Expr::new(ExprKind::FnApp { func: acc, args: vec![Expr::new(ExprKind::Local(tl), span)] }, span);
    }
    Some(acc)
}

fn bind_tag_subst(
    plan: &MsgCountPlan,
    env: &BTreeMap<LocalId, TagLocalSubst>,
    vars: &BoundVars,
    tag_locals: &[LocalId],
) -> Option<BTreeMap<LocalId, TagLocalSubst>> {
    let tag_map: BTreeMap<usize, LocalId> = plan.tag_indices.iter().copied().zip(tag_locals.iter().copied()).collect();
    let mut inner = env.clone();
    match vars {
        BoundVars::Many(ids) => {
            for &id in ids {
                inner.insert(id, TagLocalSubst::Whole(tag_map.clone()));
            }
            Some(inner)
        }
        BoundVars::Tuple(ids) => {
            if plan.elem_shape.is_record || ids.len() != plan.elem_shape.fields.len() {
                return None;
            }
            for (slot, &id) in ids.iter().enumerate() {
                if let Some(&tl) = tag_map.get(&slot) {
                    inner.insert(id, TagLocalSubst::Slot(tl));
                } else {
                    inner.remove(&id);
                }
            }
            Some(inner)
        }
    }
}

fn rewrite_filter_conjuncts(
    ctx: &mut RewriteCtx<'_>,
    bsr: &BufSetRef<'_>,
    tag_locals: &[LocalId],
    env: &BTreeMap<LocalId, TagLocalSubst>,
    depth: usize,
) -> Option<Vec<Expr>> {
    let mut conds = Vec::new();
    for &(vars, pred) in bsr.filters.iter().rev() {
        let inner = bind_tag_subst(ctx.plan, env, vars, tag_locals)?;
        conds.push(rewrite_rec(ctx, pred, &inner, depth)?);
    }
    Some(conds)
}

fn rewrite_buf_consumer(ctx: &mut RewriteCtx<'_>, e: &Expr, env: &BTreeMap<LocalId, TagLocalSubst>, depth: usize) -> Option<Expr> {
    let span = e.span;
    let ExprKind::Builtin { op, args } = &*e.kind else { return None };
    match (op, args.as_slice()) {
        (B::Domain, [arg]) => {
            let BufShape::Indexed { idx_expr, .. } = &ctx.plan.buf_shape else { return None };
            let a = unwrap_tlc_eval(arg);
            (variable(a, false) == Some(ctx.plan.buf_var) || variable(a, true) == Some(ctx.plan.buf_var)).then(|| idx_expr.clone())
        }
        (B::IsFiniteSet, [arg]) => {
            let _ = match_buf_set_ref(ctx.plan.buf_var, &ctx.plan.buf_shape, arg, true)?;
            Some(Expr::new(ExprKind::Bool(true), span))
        }
        (B::Cardinality, [arg]) => {
            let bsr = match_buf_set_ref(ctx.plan.buf_var, &ctx.plan.buf_shape, arg, true)?;
            let tag_locals: Vec<LocalId> = ctx.plan.tag_indices.iter().map(|_| ctx.alloc_local()).collect();
            let count_leaf = build_count_lookup(ctx, &bsr, &tag_locals, env, depth, span)?;
            let conds = rewrite_filter_conjuncts(ctx, &bsr, &tag_locals, env, depth)?;
            let mut term = if conds.is_empty() {
                count_leaf
            } else {
                let cond = if conds.len() == 1 { conds.into_iter().next().unwrap() } else { Expr::new(ExprKind::And(conds), span) };
                Expr::new(ExprKind::If { cond, then: count_leaf, els: Expr::new(ExprKind::Num(0), span) }, span)
            };
            let doms: Vec<Expr> =
                ctx.plan.tag_indices.iter().map(|&ti| ctx.plan.elem_shape.fields[ti].dom_expr.clone()).collect::<Option<_>>()?;
            for (tl, dom) in tag_locals.into_iter().zip(doms).rev() {
                term = build_map_then_fold_sum(ctx, tl, term, dom, span);
            }
            Some(term)
        }
        (B::Eq | B::Neq, [a, b]) => rewrite_buf_empty_cmp(ctx, *op == B::Eq, a, b, env, depth, span),
        _ => None,
    }
}

fn rewrite_buf_empty_cmp(
    ctx: &mut RewriteCtx<'_>,
    is_eq: bool,
    a: &Expr,
    b: &Expr,
    env: &BTreeMap<LocalId, TagLocalSubst>,
    depth: usize,
    span: Span,
) -> Option<Expr> {
    let target = if is_empty_set_expr(a) {
        b
    } else if is_empty_set_expr(b) {
        a
    } else {
        return None;
    };
    let bsr = match_buf_set_ref(ctx.plan.buf_var, &ctx.plan.buf_shape, target, true)?;
    let tag_locals: Vec<LocalId> = ctx.plan.tag_indices.iter().map(|_| ctx.alloc_local()).collect();
    let count_leaf = build_count_lookup(ctx, &bsr, &tag_locals, env, depth, span)?;
    let conds = rewrite_filter_conjuncts(ctx, &bsr, &tag_locals, env, depth)?;
    let zero = Expr::new(ExprKind::Num(0), span);
    let test = if is_eq {
        let eq0 = Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![count_leaf, zero] }, span);
        if conds.is_empty() {
            eq0
        } else {
            let cond = if conds.len() == 1 { conds.into_iter().next().unwrap() } else { Expr::new(ExprKind::And(conds), span) };
            Expr::new(ExprKind::Builtin { op: B::Implies, args: vec![cond, eq0] }, span)
        }
    } else {
        let gt0 = Expr::new(ExprKind::Builtin { op: B::Gt, args: vec![count_leaf, zero] }, span);
        if conds.is_empty() {
            gt0
        } else {
            let mut all = conds;
            all.push(gt0);
            Expr::new(ExprKind::And(all), span)
        }
    };
    if tag_locals.is_empty() {
        return Some(test);
    }
    let bounds: Vec<Bound> = ctx
        .plan
        .tag_indices
        .iter()
        .zip(&tag_locals)
        .map(|(&ti, &tl)| Some(Bound { vars: BoundVars::Many(vec![tl]), set: ctx.plan.elem_shape.fields[ti].dom_expr.clone()? }))
        .collect::<Option<_>>()?;
    let qk = if is_eq { QuantKind::Forall } else { QuantKind::Exists };
    Some(Expr::new(ExprKind::Quant { kind: qk, bounds, body: test }, span))
}

fn rewrite_quant_or_map(
    ctx: &mut RewriteCtx<'_>,
    quant_kind: Option<QuantKind>,
    bounds: &[Bound],
    body: &Expr,
    env: &BTreeMap<LocalId, TagLocalSubst>,
    depth: usize,
    span: Span,
) -> Option<Expr> {
    let mut new_bounds: Vec<Bound> = Vec::new();
    let mut guards: Vec<Expr> = Vec::new();
    let mut inner = env.clone();
    for b in bounds {
        if let Some(bsr) = match_buf_set_ref(ctx.plan.buf_var, &ctx.plan.buf_shape, &b.set, true) {
            let units: Vec<BoundVars> = match &b.vars {
                BoundVars::Many(ids) => ids.iter().map(|&id| BoundVars::Many(vec![id])).collect(),
                BoundVars::Tuple(_) => vec![b.vars.clone()],
            };
            for unit in units {
                let tag_locals: Vec<LocalId> = ctx.plan.tag_indices.iter().map(|_| ctx.alloc_local()).collect();
                for (&ti, &tl) in ctx.plan.tag_indices.iter().zip(&tag_locals) {
                    new_bounds.push(Bound { vars: BoundVars::Many(vec![tl]), set: ctx.plan.elem_shape.fields[ti].dom_expr.clone()? });
                }
                let count_leaf = build_count_lookup(ctx, &bsr, &tag_locals, &inner, depth, span)?;
                guards.push(Expr::new(ExprKind::Builtin { op: B::Gt, args: vec![count_leaf, Expr::new(ExprKind::Num(0), span)] }, span));
                guards.extend(rewrite_filter_conjuncts(ctx, &bsr, &tag_locals, &inner, depth)?);
                inner = bind_tag_subst(ctx.plan, &inner, &unit, &tag_locals)?;
            }
        } else {
            let set = rewrite_rec(ctx, &b.set, &inner, depth)?;
            for l in b.vars.locals() {
                inner.remove(l);
            }
            new_bounds.push(Bound { vars: b.vars.clone(), set });
        }
    }
    let rw_body = rewrite_rec(ctx, body, &inner, depth)?;
    let guard_opt = match guards.len() {
        0 => None,
        1 => Some(guards.into_iter().next().unwrap()),
        _ => Some(Expr::new(ExprKind::And(guards), span)),
    };
    match quant_kind {
        Some(qk) => {
            let guarded_body = match (qk, guard_opt) {
                (_, None) => rw_body,
                (QuantKind::Exists, Some(g)) => Expr::new(ExprKind::And(vec![g, rw_body]), span),
                (QuantKind::Forall, Some(g)) => Expr::new(ExprKind::Builtin { op: B::Implies, args: vec![g, rw_body] }, span),
            };
            if new_bounds.is_empty() {
                Some(guarded_body)
            } else {
                Some(Expr::new(ExprKind::Quant { kind: qk, bounds: new_bounds, body: guarded_body }, span))
            }
        }
        None => match guard_opt {
            None => Some(Expr::new(ExprKind::SetMap { expr: rw_body, bounds: new_bounds }, span)),
            Some(g) => {
                let ite = Expr::new(
                    ExprKind::If {
                        cond: g,
                        then: Expr::new(ExprKind::SetEnum(vec![rw_body]), span),
                        els: Expr::new(ExprKind::SetEnum(vec![]), span),
                    },
                    span,
                );
                if new_bounds.is_empty() {
                    Some(ite)
                } else {
                    let mapped = Expr::new(ExprKind::SetMap { expr: ite, bounds: new_bounds }, span);
                    Some(Expr::new(ExprKind::Builtin { op: B::Union, args: vec![mapped] }, span))
                }
            }
        },
    }
}

/// Build `MapThenFoldSet(LAMBDA p, q : p + q, 0, LAMBDA x : body, LAMBDA s : CHOOSE y \in s : TRUE, dom)`
/// matching `sym_norm::folds` so Stage 9's `equiv_sym` lowers it directly.
fn build_map_then_fold_sum(ctx: &mut RewriteCtx<'_>, x: LocalId, body: Expr, dom: Expr, span: Span) -> Expr {
    let p = ctx.alloc_local();
    let q = ctx.alloc_local();
    let s = ctx.alloc_local();
    let y = ctx.alloc_local();
    let op_lam = Expr::new(
        ExprKind::Lambda {
            params: vec![p, q],
            body: Expr::new(
                ExprKind::Builtin { op: B::Plus, args: vec![Expr::new(ExprKind::Local(p), span), Expr::new(ExprKind::Local(q), span)] },
                span,
            ),
        },
        span,
    );
    let f_lam = Expr::new(ExprKind::Lambda { params: vec![x], body }, span);
    let choose_lam = Expr::new(
        ExprKind::Lambda {
            params: vec![s],
            body: Expr::new(
                ExprKind::Choose {
                    vars: BoundVars::Many(vec![y]),
                    set: Some(Expr::new(ExprKind::Local(s), span)),
                    body: Expr::new(ExprKind::Bool(true), span),
                },
                span,
            ),
        },
        span,
    );
    Expr::new(
        ExprKind::Builtin { op: B::MapThenFoldSet, args: vec![op_lam, Expr::new(ExprKind::Num(0), span), f_lam, choose_lam, dom] },
        span,
    )
}
