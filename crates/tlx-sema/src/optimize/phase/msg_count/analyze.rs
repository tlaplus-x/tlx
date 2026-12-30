//! `Init` / `Next` branch classification, pool-monotonicity checking, recursive
//! `UNCHANGED` stripping, and proved in-domain target index verification for
//! [`super::MsgCountPlan`].

use std::collections::BTreeSet;

use crate::{builtins::Builtin as B, hir::*, Program};

use super::super::{
    collect_unchanged_excluding,
    domain::{Atom, Domain, Domains, Locals},
    expr_alpha_eq, flatten_conjuncts,
    hir_util::{is_ordinary_unchanged_of, ordinary_unchanged},
    mentions_local, mentions_var, try_subst_at_bounded, try_subst_local, unwrap_tlc_eval, variable, Branch, MAX_SUBST_DEPTH,
};
use super::shape::{branch_locals, collect_pool_candidates, infer_buf_shape, infer_elem_shape};
use super::{BufShape, ElemShape, InitBranchInfo, InitBufKind, PoolSpec, ResetMode, StepBranchInfo, StepBufKind};

/// Candidate plan before observation verification partitions fields into `(T, U)`.
pub(super) struct CandidatePlan {
    pub(super) buf_var: VarId,
    pub(super) buf_shape: BufShape,
    pub(super) pool: PoolSpec,
    pub(super) elem_shape: ElemShape,
    pub(super) init_branches: Vec<InitBranchInfo>,
    pub(super) step_branches: Vec<StepBranchInfo>,
}

/// Discover all structurally valid `(R, B)` message-buffer candidates across
/// `Init` and `Next` branches.
pub(super) fn discover_candidates(
    program: &Program,
    domains: &Domains,
    init_branches: &[Branch],
    step_branches: &[Branch],
    span: Span,
) -> Vec<CandidatePlan> {
    let mut out = Vec::new();
    for var_idx in 0..program.vars.len() {
        let buf_var = VarId(var_idx as u32);
        let Some(buf_shape) = infer_buf_shape(program, domains, buf_var, init_branches, step_branches, span) else {
            continue;
        };
        let pools = collect_pool_candidates(program, domains, buf_var, init_branches, step_branches);
        for pool in pools {
            let Some(elem_shape) = infer_elem_shape(program, domains, buf_var, &pool, init_branches, step_branches, span) else {
                continue;
            };
            let Some(init_info) = classify_all_init(buf_var, &buf_shape, &pool, &elem_shape, domains, init_branches) else {
                continue;
            };
            let Some(step_info) = classify_all_steps(buf_var, &buf_shape, &pool, &elem_shape, domains, step_branches) else {
                continue;
            };
            out.push(CandidatePlan {
                buf_var,
                buf_shape: buf_shape.clone(),
                pool,
                elem_shape,
                init_branches: init_info,
                step_branches: step_info,
            });
        }
    }
    out
}

pub(super) fn is_empty_set_expr(e: &Expr) -> bool {
    matches!(&*unwrap_tlc_eval(e).kind, ExprKind::SetEnum(es) if es.is_empty())
}

pub(super) fn matches_pool_pre(e: &Expr, pool: &PoolSpec) -> bool {
    let e = unwrap_tlc_eval(e);
    match pool {
        PoolSpec::Var(pv) => variable(e, false) == Some(*pv),
        PoolSpec::ConstExpr(pe) => expr_alpha_eq(e, pe),
    }
}

fn matches_pool_post(e: &Expr, pool: &PoolSpec, pool_post_rhs: Option<&Expr>, pool_unchanged: bool) -> bool {
    let e = unwrap_tlc_eval(e);
    match pool {
        PoolSpec::ConstExpr(pe) => expr_alpha_eq(e, pe),
        PoolSpec::Var(pv) => {
            variable(e, true) == Some(*pv)
                || (pool_unchanged && variable(e, false) == Some(*pv))
                || pool_post_rhs.is_some_and(|rhs| expr_alpha_eq(e, rhs))
        }
    }
}

fn match_pool_src(e: &Expr, pool: &PoolSpec, pool_post_rhs: Option<&Expr>) -> Option<bool> {
    let e = unwrap_tlc_eval(e);
    match pool {
        PoolSpec::ConstExpr(pe) => expr_alpha_eq(e, pe).then_some(false),
        PoolSpec::Var(pv) => {
            if variable(e, false) == Some(*pv) {
                Some(false)
            } else if variable(e, true) == Some(*pv) || pool_post_rhs.is_some_and(|rhs| expr_alpha_eq(e, rhs)) {
                Some(true)
            } else {
                None
            }
        }
    }
}

fn classify_all_init(
    buf_var: VarId,
    buf_shape: &BufShape,
    pool: &PoolSpec,
    elem_shape: &ElemShape,
    domains: &Domains,
    init_branches: &[Branch],
) -> Option<Vec<InitBranchInfo>> {
    let mut out = Vec::with_capacity(init_branches.len());
    for b in init_branches {
        if b.bounds.iter().any(|bnd| mentions_var(&bnd.set, buf_var)) {
            return None;
        }
        let mut chosen: Option<(usize, InitBufKind)> = None;
        for (ti, term) in b.terms.iter().enumerate() {
            if let Some(kind) = classify_init_term(term, buf_var, buf_shape, pool, domains) {
                if chosen.is_none_or(|(_, prev)| init_kind_rank(kind) > init_kind_rank(prev)) {
                    chosen = Some((ti, kind));
                }
            }
        }
        let (bind_idx, kind) = chosen?;
        for (ti, term) in b.terms.iter().enumerate() {
            if ti == bind_idx || !mentions_var(term, buf_var) {
                continue;
            }
            if !super::observe::is_inductive_buf_conjunct(term, buf_var, buf_shape, pool, elem_shape, domains) {
                return None;
            }
        }
        out.push(InitBranchInfo { kind, branch: b.clone() });
    }
    Some(out)
}

fn init_kind_rank(k: InitBufKind) -> u8 {
    match k {
        InitBufKind::SubsetPool => 1,
        InitBufKind::EqPool => 2,
        InitBufKind::Empty => 3,
    }
}

fn classify_init_term(term: &Expr, buf_var: VarId, buf_shape: &BufShape, pool: &PoolSpec, domains: &Domains) -> Option<InitBufKind> {
    let t = unwrap_tlc_eval(term);
    let ExprKind::Builtin { op, args } = &*t.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    match buf_shape {
        BufShape::Scalar => match op {
            B::Eq => {
                let rhs = if variable(&args[0], false) == Some(buf_var) {
                    &args[1]
                } else if variable(&args[1], false) == Some(buf_var) {
                    &args[0]
                } else {
                    return None;
                };
                if is_empty_set_expr(rhs) {
                    Some(InitBufKind::Empty)
                } else if matches_pool_pre(rhs, pool) {
                    Some(InitBufKind::EqPool)
                } else {
                    None
                }
            }
            B::SubsetEq if variable(&args[0], false) == Some(buf_var) && matches_pool_pre(&args[1], pool) => Some(InitBufKind::SubsetPool),
            B::In if variable(&args[0], false) == Some(buf_var) => match &*unwrap_tlc_eval(&args[1]).kind {
                ExprKind::Builtin { op: B::Subset, args: sargs } if sargs.len() == 1 && matches_pool_pre(&sargs[0], pool) => {
                    Some(InitBufKind::SubsetPool)
                }
                _ => None,
            },
            _ => None,
        },
        BufShape::Indexed { idx_atoms, .. } => match op {
            B::Eq => {
                let rhs = if variable(&args[0], false) == Some(buf_var) {
                    &args[1]
                } else if variable(&args[1], false) == Some(buf_var) {
                    &args[0]
                } else {
                    return None;
                };
                let ExprKind::FnConstruct { bounds, body } = &*unwrap_tlc_eval(rhs).kind else {
                    return None;
                };
                let [bnd] = bounds.as_slice() else { return None };
                let BoundVars::Many(vs) = &bnd.vars else { return None };
                let [j_id] = vs.as_slice() else { return None };
                if domains.exact_set(&bnd.set).as_ref() != Some(idx_atoms) || mentions_local(body, *j_id) {
                    return None;
                }
                if is_empty_set_expr(body) {
                    Some(InitBufKind::Empty)
                } else if matches_pool_pre(body, pool) {
                    Some(InitBufKind::EqPool)
                } else {
                    None
                }
            }
            B::In if variable(&args[0], false) == Some(buf_var) => {
                let ExprKind::FnSet { domain, range } = &*unwrap_tlc_eval(&args[1]).kind else {
                    return None;
                };
                if domains.exact_set(domain).as_ref() != Some(idx_atoms) {
                    return None;
                }
                match &*unwrap_tlc_eval(range).kind {
                    ExprKind::Builtin { op: B::Subset, args: sargs } if sargs.len() == 1 && matches_pool_pre(&sargs[0], pool) => {
                        Some(InitBufKind::SubsetPool)
                    }
                    ExprKind::SetEnum(es) if es.len() == 1 && is_empty_set_expr(&es[0]) => Some(InitBufKind::Empty),
                    ExprKind::SetEnum(es) if es.len() == 1 && matches_pool_pre(&es[0], pool) => Some(InitBufKind::EqPool),
                    _ => None,
                }
            }
            _ => None,
        },
    }
}

fn classify_all_steps(
    buf_var: VarId,
    buf_shape: &BufShape,
    pool: &PoolSpec,
    elem_shape: &ElemShape,
    domains: &Domains,
    step_branches: &[Branch],
) -> Option<Vec<StepBranchInfo>> {
    step_branches.iter().map(|b| classify_step_branch(buf_var, buf_shape, pool, elem_shape, domains, b)).collect()
}

fn analyze_pool_step(pool: &PoolSpec, branch: &Branch) -> (bool, Option<Expr>, bool) {
    match pool {
        PoolSpec::ConstExpr(_) => (true, None, true),
        PoolSpec::Var(pv) => {
            let mut mono = false;
            let mut unchanged = false;
            let mut post_rhs: Option<Expr> = None;
            for t in &branch.terms {
                let u = unwrap_tlc_eval(t);
                if is_ordinary_unchanged_of(u, *pv) {
                    mono = true;
                    unchanged = true;
                    continue;
                }
                if let ExprKind::Builtin { op, args } = &*u.kind {
                    if args.len() == 2 {
                        match op {
                            B::Eq if variable(&args[0], true) == Some(*pv) => {
                                mono |= is_superset_of_var(&args[1], *pv);
                                unchanged |= variable(&args[1], false) == Some(*pv);
                                post_rhs = Some(args[1].clone());
                            }
                            B::Eq if variable(&args[1], true) == Some(*pv) => {
                                mono |= is_superset_of_var(&args[0], *pv);
                                unchanged |= variable(&args[0], false) == Some(*pv);
                                post_rhs = Some(args[0].clone());
                            }
                            B::SubsetEq if variable(&args[0], false) == Some(*pv) && variable(&args[1], true) == Some(*pv) => {
                                mono = true;
                            }
                            _ => {}
                        }
                    }
                }
            }
            (mono, post_rhs, unchanged)
        }
    }
}

fn is_superset_of_var(e: &Expr, v: VarId) -> bool {
    let e = unwrap_tlc_eval(e);
    if variable(e, false) == Some(v) {
        return true;
    }
    match &*e.kind {
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => is_superset_of_var(&args[0], v) || is_superset_of_var(&args[1], v),
        ExprKind::If { then, els, .. } => is_superset_of_var(then, v) && is_superset_of_var(els, v),
        _ => false,
    }
}

/// Scoped per-branch state while classifying the primary buffer update term.
struct StepClassifyCtx<'a> {
    buf_var: VarId,
    pool: &'a PoolSpec,
    elem_shape: &'a ElemShape,
    pool_mono: bool,
    pool_post_rhs: Option<&'a Expr>,
    pool_unchanged: bool,
    branch: &'a Branch,
    domains: &'a Domains,
    locals: &'a Locals,
    consumed_terms: BTreeSet<usize>,
    consumed_bounds: BTreeSet<usize>,
    extra_tag_preds: Vec<(Option<LocalId>, Expr)>,
    target_idx: Option<Expr>,
    elem_binder: Option<LocalId>,
    subset_binder: Option<LocalId>,
    subset_disjoint: bool,
}

fn classify_step_branch(
    buf_var: VarId,
    buf_shape: &BufShape,
    pool: &PoolSpec,
    elem_shape: &ElemShape,
    domains: &Domains,
    branch: &Branch,
) -> Option<StepBranchInfo> {
    let (pool_mono, pool_post_rhs, pool_unchanged) = analyze_pool_step(pool, branch);
    let locals = branch_locals(branch, domains);
    let (bind_idx, primary_is_unchanged, stripped_terms) = partition_branch_terms(branch, buf_var)?;

    let mut sctx = StepClassifyCtx {
        buf_var,
        pool,
        elem_shape,
        pool_mono,
        pool_post_rhs: pool_post_rhs.as_ref(),
        pool_unchanged,
        branch,
        domains,
        locals: &locals,
        consumed_terms: BTreeSet::new(),
        consumed_bounds: BTreeSet::new(),
        extra_tag_preds: Vec::new(),
        target_idx: None,
        elem_binder: None,
        subset_binder: None,
        subset_disjoint: false,
    };

    let kind =
        if primary_is_unchanged { StepBufKind::Frame } else { classify_primary_buf_update(&mut sctx, &branch.terms[bind_idx], buf_shape)? };
    if !kind.step_ok(pool_mono) {
        return None;
    }

    let guard_terms: Vec<Expr> =
        stripped_terms.into_iter().enumerate().filter(|(ti, _)| !sctx.consumed_terms.contains(ti)).filter_map(|(_, opt_t)| opt_t).collect();
    let guard_bounds: Vec<Bound> =
        branch.bounds.iter().enumerate().filter(|(bi, _)| !sctx.consumed_bounds.contains(bi)).map(|(_, bnd)| bnd.clone()).collect();

    Some(StepBranchInfo {
        kind,
        pool_mono,
        elem_binder: sctx.elem_binder,
        subset_binder: sctx.subset_binder,
        subset_disjoint: sctx.subset_disjoint,
        guard_terms,
        guard_bounds,
        target_idx: sctx.target_idx,
        extra_tag_preds: sctx.extra_tag_preds,
        branch: branch.clone(),
    })
}

/// Strip `buf_var` from ordinary `UNCHANGED` terms using `collect_unchanged_excluding`,
/// failing closed on non-variable `UNCHANGED` expressions and locating the unique
/// primary buffer update term.
fn partition_branch_terms(branch: &Branch, buf_var: VarId) -> Option<(usize, bool, Vec<Option<Expr>>)> {
    let mut primary_binding_idx: Option<usize> = None;
    let mut primary_is_unchanged = false;
    let mut stripped_terms: Vec<Option<Expr>> = Vec::with_capacity(branch.terms.len());

    for (ti, term) in branch.terms.iter().enumerate() {
        let u = unwrap_tlc_eval(term);
        if let ExprKind::Builtin { op: B::Unchanged, args } = &*u.kind {
            if args.len() != 1 || !ordinary_unchanged(&args[0]) {
                return None;
            }
            if mentions_var(&args[0], buf_var) {
                if primary_binding_idx.is_some() {
                    return None;
                }
                primary_binding_idx = Some(ti);
                primary_is_unchanged = true;
                let mut retained = Vec::new();
                collect_unchanged_excluding(&args[0], &mut |v| v == buf_var, &mut retained)?;
                if retained.is_empty() {
                    stripped_terms.push(None);
                } else {
                    let arg = if retained.len() == 1 {
                        retained.into_iter().next().unwrap()
                    } else {
                        Expr::new(ExprKind::Tuple(retained), term.span)
                    };
                    stripped_terms.push(Some(Expr::new(ExprKind::Builtin { op: B::Unchanged, args: vec![arg] }, term.span)));
                }
                continue;
            }
        }
        if is_primary_buf_update(u, buf_var) {
            if primary_binding_idx.is_some() {
                return None;
            }
            primary_binding_idx = Some(ti);
            stripped_terms.push(None);
            continue;
        }
        stripped_terms.push(Some(term.clone()));
    }
    Some((primary_binding_idx?, primary_is_unchanged, stripped_terms))
}

fn is_primary_buf_update(u: &Expr, buf_var: VarId) -> bool {
    let ExprKind::Builtin { op, args } = &*u.kind else { return false };
    if args.len() != 2 {
        return false;
    }
    match op {
        B::Eq => variable(&args[0], true) == Some(buf_var) || variable(&args[1], true) == Some(buf_var),
        B::In | B::SubsetEq => variable(&args[0], true) == Some(buf_var),
        _ => false,
    }
}

fn classify_primary_buf_update(sctx: &mut StepClassifyCtx<'_>, term: &Expr, buf_shape: &BufShape) -> Option<StepBufKind> {
    let u = unwrap_tlc_eval(term);
    let ExprKind::Builtin { op, args } = &*u.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    match buf_shape {
        BufShape::Scalar => classify_scalar_buf_update(sctx, *op, args, term.span),
        BufShape::Indexed { idx_atoms, .. } => classify_indexed_buf_update(sctx, *op, args, idx_atoms, term.span),
    }
}

fn classify_scalar_buf_update(sctx: &mut StepClassifyCtx<'_>, op: B, args: &[Expr], span: Span) -> Option<StepBufKind> {
    let base = Expr::new(ExprKind::Var(sctx.buf_var), span);
    match op {
        B::Eq => {
            let rhs = if variable(&args[0], true) == Some(sctx.buf_var) { &args[1] } else { &args[0] };
            classify_set_rhs(sctx, rhs, &base, true)
        }
        B::SubsetEq if matches_pool_post(&args[1], sctx.pool, sctx.pool_post_rhs, sctx.pool_unchanged) => {
            Some(StepBufKind::ResetAll(ResetMode::SubsetPool))
        }
        B::In => match &*unwrap_tlc_eval(&args[1]).kind {
            ExprKind::Builtin { op: B::Subset, args: sargs }
                if sargs.len() == 1 && matches_pool_post(&sargs[0], sctx.pool, sctx.pool_post_rhs, sctx.pool_unchanged) =>
            {
                Some(StepBufKind::ResetAll(ResetMode::SubsetPool))
            }
            _ => None,
        },
        _ => None,
    }
}

fn classify_indexed_buf_update(
    sctx: &mut StepClassifyCtx<'_>,
    op: B,
    args: &[Expr],
    idx_atoms: &BTreeSet<Atom>,
    span: Span,
) -> Option<StepBufKind> {
    match op {
        B::Eq => {
            let rhs = if variable(&args[0], true) == Some(sctx.buf_var) { &args[1] } else { &args[0] };
            let rhs = unwrap_tlc_eval(rhs);
            if variable(rhs, false) == Some(sctx.buf_var) {
                return Some(StepBufKind::Frame);
            }
            match &*rhs.kind {
                ExprKind::Except { base: eb, updates } => classify_except_update(sctx, eb, updates, idx_atoms, span),
                ExprKind::FnConstruct { bounds, body } => classify_fn_construct_update(sctx, bounds, body, idx_atoms, span),
                _ => None,
            }
        }
        B::In => {
            let ExprKind::FnSet { domain, range } = &*unwrap_tlc_eval(&args[1]).kind else {
                return None;
            };
            if sctx.domains.exact_set(domain).as_ref() != Some(idx_atoms) {
                return None;
            }
            match &*unwrap_tlc_eval(range).kind {
                ExprKind::Builtin { op: B::Subset, args: sargs }
                    if sargs.len() == 1 && matches_pool_post(&sargs[0], sctx.pool, sctx.pool_post_rhs, sctx.pool_unchanged) =>
                {
                    Some(StepBufKind::ResetAll(ResetMode::SubsetPool))
                }
                ExprKind::SetEnum(es) if es.len() == 1 && is_empty_set_expr(&es[0]) => Some(StepBufKind::ResetAll(ResetMode::Empty)),
                ExprKind::SetEnum(es) if es.len() == 1 && matches_pool_post(&es[0], sctx.pool, sctx.pool_post_rhs, sctx.pool_unchanged) => {
                    Some(StepBufKind::ResetAll(ResetMode::EqPool))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn classify_except_update(
    sctx: &mut StepClassifyCtx<'_>,
    eb: &Expr,
    updates: &[(Vec<ExceptKey>, Expr)],
    idx_atoms: &BTreeSet<Atom>,
    span: Span,
) -> Option<StepBufKind> {
    if variable(unwrap_tlc_eval(eb), false) != Some(sctx.buf_var) || updates.len() != 1 {
        return None;
    }
    let (path, val) = &updates[0];
    let [ExceptKey::Index(ixs)] = path.as_slice() else { return None };
    let [ix] = ixs.as_slice() else { return None };
    if mentions_var(ix, sctx.buf_var) || !is_idx_guaranteed_in_domain(ix, sctx.buf_var, idx_atoms, sctx.branch, sctx.domains, sctx.locals) {
        return None;
    }
    sctx.target_idx = Some(ix.clone());
    let base = Expr::new(ExprKind::FnApp { func: Expr::new(ExprKind::Var(sctx.buf_var), span), args: vec![ix.clone()] }, span);
    let subst_val = try_subst_at_bounded(val, &base, MAX_SUBST_DEPTH)?;
    classify_set_rhs(sctx, &subst_val, &base, false)
}

fn classify_fn_construct_update(
    sctx: &mut StepClassifyCtx<'_>,
    bounds: &[Bound],
    body: &Expr,
    idx_atoms: &BTreeSet<Atom>,
    span: Span,
) -> Option<StepBufKind> {
    let [bnd] = bounds else { return None };
    let BoundVars::Many(vs) = &bnd.vars else { return None };
    let [j_id] = vs.as_slice() else { return None };
    if sctx.domains.exact_set(&bnd.set).as_ref() != Some(idx_atoms) {
        return None;
    }
    if !mentions_local(body, *j_id) {
        if is_empty_set_expr(body) {
            return Some(StepBufKind::ResetAll(ResetMode::Empty));
        }
        if matches_pool_post(body, sctx.pool, sctx.pool_post_rhs, sctx.pool_unchanged) {
            return Some(StepBufKind::ResetAll(ResetMode::EqPool));
        }
        return None;
    }
    if is_buf_local_lookup(body, sctx.buf_var, *j_id) {
        return Some(StepBufKind::Frame);
    }
    let (ix, then_e) = extract_comprehension_point_update(body, *j_id, sctx.buf_var)?;
    if mentions_local(&ix, *j_id)
        || mentions_var(&ix, sctx.buf_var)
        || !is_idx_guaranteed_in_domain(&ix, sctx.buf_var, idx_atoms, sctx.branch, sctx.domains, sctx.locals)
    {
        return None;
    }
    let then_subst = try_subst_local(&then_e, *j_id, &ix)?;
    if mentions_local(&then_subst, *j_id) {
        return None;
    }
    sctx.target_idx = Some(ix.clone());
    let base = Expr::new(ExprKind::FnApp { func: Expr::new(ExprKind::Var(sctx.buf_var), span), args: vec![ix] }, span);
    classify_set_rhs(sctx, &then_subst, &base, false)
}

fn extract_comprehension_point_update(body: &Expr, j_id: LocalId, buf_var: VarId) -> Option<(Expr, Expr)> {
    let ExprKind::If { cond, then, els } = &*unwrap_tlc_eval(body).kind else {
        return None;
    };
    let (ix, negated) = match_local_eq_guard(cond, j_id)?;
    let (upd, fallback) = if negated { (els, then) } else { (then, els) };
    is_buf_local_lookup(fallback, buf_var, j_id).then(|| (ix, upd.clone()))
}

fn match_local_eq_guard(cond: &Expr, j_id: LocalId) -> Option<(Expr, bool)> {
    let c = unwrap_tlc_eval(cond);
    match &*c.kind {
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            let (ix, neg) = match_local_eq_guard(&args[0], j_id)?;
            Some((ix, !neg))
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            if matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == j_id) {
                Some((args[1].clone(), false))
            } else if matches!(&*unwrap_tlc_eval(&args[1]).kind, ExprKind::Local(l) if *l == j_id) {
                Some((args[0].clone(), false))
            } else {
                None
            }
        }
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
            if matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == j_id) {
                Some((args[1].clone(), true))
            } else if matches!(&*unwrap_tlc_eval(&args[1]).kind, ExprKind::Local(l) if *l == j_id) {
                Some((args[0].clone(), true))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_buf_local_lookup(e: &Expr, buf_var: VarId, j_id: LocalId) -> bool {
    matches!(
        &*unwrap_tlc_eval(e).kind,
        ExprKind::FnApp { func, args }
            if variable(unwrap_tlc_eval(func), false) == Some(buf_var)
                && args.len() == 1
                && matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == j_id)
    )
}

/// Prove that target index `ix` is guaranteed to lie inside `idx_atoms` on every
/// execution of `branch`.
pub(super) fn is_idx_guaranteed_in_domain(
    ix: &Expr,
    buf_var: VarId,
    idx_atoms: &BTreeSet<Atom>,
    branch: &Branch,
    domains: &Domains,
    locals: &Locals,
) -> bool {
    let mut proven: Vec<Expr> = Vec::new();
    let check_direct = |e: &Expr| -> bool {
        if let Domain::Atoms(mut atoms) = domains.value(e, locals) {
            if !atoms.is_empty() {
                refine_atoms_from_branch_guards(e, &mut atoms, branch, domains);
                if !atoms.is_empty() && atoms.is_subset(idx_atoms) {
                    return true;
                }
            }
        }
        false
    };
    if check_direct(ix) {
        return true;
    }
    for t in &branch.terms {
        if let ExprKind::Builtin { op: B::In, args } = &*unwrap_tlc_eval(t).kind {
            if args.len() == 2 && is_set_subset_of_idx(&args[1], buf_var, idx_atoms, domains) {
                proven.push(args[0].clone());
            }
        }
    }
    for _ in 0..=branch.terms.len() {
        if proven.iter().any(|p| expr_alpha_eq(p, ix)) {
            return true;
        }
        let mut changed = false;
        for t in &branch.terms {
            let ExprKind::Builtin { op: B::Eq, args } = &*unwrap_tlc_eval(t).kind else { continue };
            if args.len() != 2 {
                continue;
            }
            let left_in = check_direct(&args[0]) || proven.iter().any(|p| expr_alpha_eq(p, &args[0]));
            let right_in = check_direct(&args[1]) || proven.iter().any(|p| expr_alpha_eq(p, &args[1]));
            if left_in && !proven.iter().any(|p| expr_alpha_eq(p, &args[1])) {
                proven.push(args[1].clone());
                changed = true;
            }
            if right_in && !proven.iter().any(|p| expr_alpha_eq(p, &args[0])) {
                proven.push(args[0].clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    proven.iter().any(|p| expr_alpha_eq(p, ix))
}

fn refine_atoms_from_branch_guards(target: &Expr, atoms: &mut BTreeSet<Atom>, branch: &Branch, domains: &Domains) {
    for t in &branch.terms {
        let u = unwrap_tlc_eval(t);
        let pair = match &*u.kind {
            ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => Some((&args[0], &args[1])),
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => match &*unwrap_tlc_eval(&args[0]).kind {
                ExprKind::Builtin { op: B::Eq, args: eq_args } if eq_args.len() == 2 => Some((&eq_args[0], &eq_args[1])),
                _ => None,
            },
            _ => None,
        };
        if let Some((a, b)) = pair {
            if expr_alpha_eq(a, target) {
                if let Some(atom) = domains.atom_value(b) {
                    atoms.remove(&atom);
                }
            } else if expr_alpha_eq(b, target) {
                if let Some(atom) = domains.atom_value(a) {
                    atoms.remove(&atom);
                }
            }
        }
    }
}

fn is_set_subset_of_idx(set: &Expr, buf_var: VarId, idx_atoms: &BTreeSet<Atom>, domains: &Domains) -> bool {
    let s = unwrap_tlc_eval(set);
    match &*s.kind {
        ExprKind::Builtin { op: B::Domain, args } if args.len() == 1 && variable(&args[0], false) == Some(buf_var) => true,
        ExprKind::SetFilter { bound, .. } => is_set_subset_of_idx(&bound.set, buf_var, idx_atoms, domains),
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => is_set_subset_of_idx(&args[0], buf_var, idx_atoms, domains),
        _ => domains.exact_set(s).is_some_and(|a| !a.is_empty() && a.is_subset(idx_atoms)),
    }
}

fn classify_set_rhs(sctx: &mut StepClassifyCtx<'_>, rhs: &Expr, base: &Expr, is_scalar: bool) -> Option<StepBufKind> {
    let r = unwrap_tlc_eval(rhs);
    let reset = |mode: ResetMode| if is_scalar { StepBufKind::ResetAll(mode) } else { StepBufKind::ResetIdx(mode) };

    if expr_alpha_eq(r, base) {
        return Some(StepBufKind::Frame);
    }
    if is_empty_set_expr(r) {
        return Some(reset(ResetMode::Empty));
    }
    if matches_pool_post(r, sctx.pool, sctx.pool_post_rhs, sctx.pool_unchanged) {
        return Some(reset(ResetMode::EqPool));
    }
    if let ExprKind::Local(s_id) = &*r.kind {
        if let Some((bi, sub_inner)) = find_subset_bound(*s_id, sctx.branch) {
            if matches_pool_post(sub_inner, sctx.pool, sctx.pool_post_rhs, sctx.pool_unchanged) {
                sctx.consumed_bounds.insert(bi);
                sctx.subset_binder = Some(*s_id);
                sctx.subset_disjoint = false;
                return Some(reset(ResetMode::SubsetPool));
            }
        }
    }
    let ExprKind::Builtin { op: B::Cup, args } = &*r.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let added = if expr_alpha_eq(&args[0], base) {
        unwrap_tlc_eval(&args[1])
    } else if expr_alpha_eq(&args[1], base) {
        unwrap_tlc_eval(&args[0])
    } else {
        return None;
    };
    if sctx.pool_mono && matches_pool_post(added, sctx.pool, sctx.pool_post_rhs, sctx.pool_unchanged) {
        return Some(reset(ResetMode::EqPool));
    }
    if let ExprKind::SetEnum(es) = &*added.kind {
        if es.len() == 1 {
            let ExprKind::Local(m_id) = &*unwrap_tlc_eval(&es[0]).kind else { return None };
            return classify_single_insert(sctx, *m_id, base);
        }
    }
    if let ExprKind::Local(s_id) = &*added.kind {
        let (bi, sub_inner) = find_subset_bound(*s_id, sctx.branch)?;
        let (from_post, disjoint, filter_pred) = classify_source_set(sub_inner, base, sctx.pool, sctx.pool_post_rhs)?;
        sctx.consumed_bounds.insert(bi);
        if let Some((lid, pred)) = filter_pred {
            sctx.extra_tag_preds.push((Some(lid), pred));
        }
        sctx.subset_binder = Some(*s_id);
        sctx.subset_disjoint = disjoint;
        return Some(StepBufKind::InsertSubset { from_post });
    }
    None
}

fn find_subset_bound(s_id: LocalId, branch: &Branch) -> Option<(usize, &Expr)> {
    for (bi, bnd) in branch.bounds.iter().enumerate() {
        let BoundVars::Many(vs) = &bnd.vars else { continue };
        if vs.as_slice() != [s_id] {
            continue;
        }
        if let ExprKind::Builtin { op: B::Subset, args } = &*unwrap_tlc_eval(&bnd.set).kind {
            if args.len() == 1 {
                return Some((bi, &args[0]));
            }
        }
    }
    None
}

fn classify_single_insert(sctx: &mut StepClassifyCtx<'_>, m_id: LocalId, base: &Expr) -> Option<StepBufKind> {
    let (bi, bnd) =
        sctx.branch.bounds.iter().enumerate().find(|(_, b)| matches!(&b.vars, BoundVars::Many(vs) if vs.as_slice() == [m_id]))?;

    let (from_post, mut fresh, filter_pred) = if let Some(res) = classify_source_set(&bnd.set, base, sctx.pool, sctx.pool_post_rhs) {
        sctx.consumed_bounds.insert(bi);
        res
    } else {
        let (outer_sup, outer_pred) = unwrap_optional_filter(&bnd.set, m_id)?;
        if !super::observe::elem_shape_contained_in_set(sctx.elem_shape, outer_sup, sctx.domains) {
            return None;
        }
        let mut found: Option<(usize, bool, bool, Option<(LocalId, Expr)>)> = None;
        for (ti, t) in sctx.branch.terms.iter().enumerate() {
            if let ExprKind::Builtin { op: B::In, args } = &*unwrap_tlc_eval(t).kind {
                if args.len() == 2 && matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == m_id) {
                    if let Some((fp, fr, pred)) = classify_source_set(&args[1], base, sctx.pool, sctx.pool_post_rhs) {
                        found = Some((ti, fp, fr, pred));
                        break;
                    }
                }
            }
        }
        let (ti, fp, fr, pred) = found?;
        sctx.consumed_bounds.insert(bi);
        sctx.consumed_terms.insert(ti);
        if let Some(op) = outer_pred {
            sctx.extra_tag_preds.push((None, op));
        }
        (fp, fr, pred)
    };

    if let Some((lid, pred)) = filter_pred {
        let subst = try_subst_local(&pred, lid, &Expr::new(ExprKind::Local(m_id), pred.span))?;
        let mut flat = Vec::new();
        flatten_conjuncts(&subst, &mut flat);
        for c in flat {
            if is_freshness_guard(c, m_id, base) {
                fresh = true;
            } else {
                sctx.extra_tag_preds.push((None, c.clone()));
            }
        }
    }
    for (ti, t) in sctx.branch.terms.iter().enumerate() {
        if is_freshness_guard(t, m_id, base) {
            fresh = true;
            sctx.consumed_terms.insert(ti);
        }
    }
    sctx.elem_binder = Some(m_id);
    Some(if fresh { StepBufKind::InsertFresh { from_post } } else { StepBufKind::InsertAny { from_post } })
}

fn unwrap_optional_filter(set: &Expr, target_local: LocalId) -> Option<(&Expr, Option<Expr>)> {
    let s = unwrap_tlc_eval(set);
    match &*s.kind {
        ExprKind::SetFilter { bound, pred } => {
            let BoundVars::Many(vs) = &bound.vars else { return None };
            let [x] = vs.as_slice() else { return None };
            let subst = try_subst_local(pred, *x, &Expr::new(ExprKind::Local(target_local), pred.span))?;
            Some((&bound.set, Some(subst)))
        }
        _ => Some((s, None)),
    }
}

fn classify_source_set(
    set: &Expr,
    base: &Expr,
    pool: &PoolSpec,
    pool_post_rhs: Option<&Expr>,
) -> Option<(bool, bool, Option<(LocalId, Expr)>)> {
    let s = unwrap_tlc_eval(set);
    if let Some(fp) = match_pool_src(s, pool, pool_post_rhs) {
        return Some((fp, false, None));
    }
    match &*s.kind {
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 && expr_alpha_eq(&args[1], base) => {
            let (fp, _, pred) = classify_source_set(&args[0], base, pool, pool_post_rhs)?;
            Some((fp, true, pred))
        }
        ExprKind::SetFilter { bound, pred } => {
            let BoundVars::Many(vs) = &bound.vars else { return None };
            let [x] = vs.as_slice() else { return None };
            let (fp, is_diff, inner_pred) = classify_source_set(&bound.set, base, pool, pool_post_rhs)?;
            let combined = match inner_pred {
                None => (*x, pred.clone()),
                Some((ix, ip)) => {
                    let ip_sub = try_subst_local(&ip, ix, &Expr::new(ExprKind::Local(*x), ip.span))?;
                    (*x, Expr::new(ExprKind::And(vec![ip_sub, pred.clone()]), pred.span))
                }
            };
            Some((fp, is_diff, Some(combined)))
        }
        _ => None,
    }
}

fn is_freshness_guard(term: &Expr, m_id: LocalId, base: &Expr) -> bool {
    let u = unwrap_tlc_eval(term);
    match &*u.kind {
        ExprKind::Builtin { op: B::NotIn, args } if args.len() == 2 => {
            matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == m_id) && expr_alpha_eq(&args[1], base)
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            matches!(
                &*unwrap_tlc_eval(&args[0]).kind,
                ExprKind::Builtin { op: B::In, args: in_args }
                    if in_args.len() == 2
                        && matches!(&*unwrap_tlc_eval(&in_args[0]).kind, ExprKind::Local(l) if *l == m_id)
                        && expr_alpha_eq(&in_args[1], base)
            )
        }
        _ => false,
    }
}
