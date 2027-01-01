//! `RuleIr` lowering for `MessageCountSymCertificate.lean`: pool expression,
//! `Init`/`Next` core residual branches, safety/constrained observations,
//! temporal state atoms, and unified `SymActionSpec` / `lower_subscript_form`.

use std::collections::BTreeSet;

use tlx_front::ast::QuantKind;

use crate::{builtins::Builtin as B, hir::*};

use super::super::super::{
    domain::Domains,
    equiv_sym::{
        ir::{ExprId, FormId, RuleExpr, RuleForm, SetPredId},
        lower::{LowerCtx, LowerScope},
        GroupInfo,
    },
    mentions_local, mentions_phase_var, mentions_var,
    sym_totality::{CheckEnv, TotalityChecker},
    temporal_util::{push_prime_to_vars, split_angle_step, unwrap_enabled, LoweredStateAtom},
    unwrap_tlc_eval, CheckSpec,
};
use super::super::{
    observe::{self, ObsCtx},
    rewrite::{rewrite_tag_pred_to_count_expr, rewrite_to_count_expr},
    shape::match_buf_set_ref,
    BufShape, BufSubKind, MsgCountPlan, PoolSpec, PreparedTemporal, StepBufKind,
};
use super::{build_sym_dom_shape, SymDom};

pub(super) struct LoweredInitBranch {
    pub(super) bounds: Vec<SetPredId>,
    pub(super) guard: FormId,
}

pub(super) struct LoweredStepBranch {
    pub(super) bounds: Vec<SetPredId>,
    pub(super) guard: FormId,
    pub(super) uses_idx: bool,
    pub(super) idx_expr: ExprId,
    pub(super) tag_filter: FormId,
    pub(super) subset_filter: FormId,
}

#[derive(Clone, Debug)]
pub(super) enum LoweredSymBufSub {
    None,
    Whole,
    FixedIndices(Vec<usize>),
}

#[derive(Clone, Debug)]
pub(super) enum LoweredSymAction {
    Form(FormId),
    Angle { act: FormId, core_sub: FormId, buf_sub: LoweredSymBufSub },
}

#[derive(Clone, Copy, Debug)]
pub(super) enum LoweredFairEnabled {
    GraphStep,
    StateForm(FormId),
    RawActionForm(FormId),
}

impl LoweredFairEnabled {
    pub(super) fn form_id(self) -> Option<FormId> {
        match self {
            Self::GraphStep => None,
            Self::StateForm(id) | Self::RawActionForm(id) => Some(id),
        }
    }
}

pub(super) struct LoweredFair {
    pub(super) strong: bool,
    pub(super) spec: LoweredSymAction,
    pub(super) enabled: LoweredFairEnabled,
}

pub(super) struct LoweredTemporal {
    pub(super) state_atoms: Vec<LoweredStateAtom>,
    pub(super) action_atoms: Vec<LoweredSymAction>,
    pub(super) fairness: Vec<LoweredFair>,
}

pub(super) struct LoweredModel {
    pub(super) pool_expr: ExprId,
    pub(super) init_branches: Vec<LoweredInitBranch>,
    pub(super) step_branches: Vec<LoweredStepBranch>,
    pub(super) obs_form: FormId,
    pub(super) init_obs_form: FormId,
    pub(super) constraint_form: FormId,
    pub(super) action_constraint_form: FormId,
    pub(super) action_obs_form: FormId,
    pub(super) temporal: Option<LoweredTemporal>,
}

struct LowerEnv<'a> {
    plan: &'a MsgCountPlan,
    rewrite_plan: &'a MsgCountPlan,
    domains: &'a Domains,
    obs_ctx: ObsCtx<'a>,
    idx_dom: &'a SymDom,
    tag_doms: &'a [SymDom],
    groups: &'a [GroupInfo],
    next_desugared: &'a Expr,
    pre_count: Expr,
    post_count: Expr,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_model(
    plan: &MsgCountPlan,
    rewrite_plan: &MsgCountPlan,
    domains: &Domains,
    totality: &TotalityChecker<'_>,
    idx_dom: &SymDom,
    tag_doms: &[SymDom],
    groups: &[GroupInfo],
    next_desugared: &Expr,
    spec: CheckSpec<'_>,
    prep_temp: Option<&PreparedTemporal>,
    ctx: &mut LowerCtx<'_>,
    fresh: &mut u32,
) -> Option<LoweredModel> {
    let span = next_desugared.span;
    let next_branches: Vec<super::super::super::Branch> = plan.step_branches.iter().map(|sb| sb.branch.clone()).collect();
    let all_preserve_eq = plan.step_branches.iter().all(|b| b.kind.preserves_buf_eq(b.pool_mono));
    let obs_ctx = ObsCtx {
        buf_var: plan.buf_var,
        buf_shape: &plan.buf_shape,
        pool: &plan.pool,
        elem_shape: &plan.elem_shape,
        domains,
        next_branches: &next_branches,
        all_steps_preserve_buf_eq: all_preserve_eq,
        totality: Some(totality),
        base_env: CheckEnv::default(),
    };
    let pre_count = Expr::new(ExprKind::Var(plan.buf_var), span);
    let post_count = Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![pre_count.clone()] }, span);
    let env = LowerEnv { plan, rewrite_plan, domains, obs_ctx, idx_dom, tag_doms, groups, next_desugared, pre_count, post_count };

    let pool_expr = lower_pool_expr(plan, span, ctx)?;
    let init_branches = lower_init_branches(&env, ctx)?;
    let step_branches = lower_step_branches(&env, ctx, fresh)?;

    let obs_form = lower_state_preds(&env, spec.invariants, ctx, fresh)?;
    let init_obs_form = lower_state_preds(&env, spec.init_props, ctx, fresh)?;
    let constraint_form = lower_state_preds(&env, spec.constraints, ctx, fresh)?;
    let action_constraint_form = lower_action_preds(&env, spec.action_constraints, ctx, fresh)?;
    let action_obs_form = lower_action_preds(&env, spec.action_props, ctx, fresh)?;

    let temporal = match prep_temp {
        Some(pt) => Some(lower_temporal(&env, pt, ctx, fresh)?),
        None => None,
    };

    Some(LoweredModel {
        pool_expr,
        init_branches,
        step_branches,
        obs_form,
        init_obs_form,
        constraint_form,
        action_constraint_form,
        action_obs_form,
        temporal,
    })
}

fn lower_pool_expr(plan: &MsgCountPlan, span: Span, ctx: &mut LowerCtx<'_>) -> Option<ExprId> {
    match &plan.pool {
        PoolSpec::Var(pv) => {
            if *pv == plan.buf_var {
                return None;
            }
            ctx.lower_expr_ir(&Expr::new(ExprKind::Var(*pv), span), false)
        }
        PoolSpec::ConstExpr(pe) => {
            if mentions_var(pe, plan.buf_var) {
                return None;
            }
            ctx.lower_expr_ir(pe, false)
        }
    }
}

fn lower_bounds_ir(scope: &mut LowerScope<'_, '_>, bounds: &[Bound], allow_prime: bool) -> Option<Vec<SetPredId>> {
    let mut out = Vec::new();
    for b in bounds {
        let BoundVars::Many(ids) = &b.vars else {
            return None;
        };
        for &id in ids {
            let sp = scope.lower_set_pred_ir(&b.set, allow_prime)?;
            out.push(sp);
            scope.bind_local(id, Some(&b.set));
        }
    }
    Some(out)
}

fn lower_init_branches(env: &LowerEnv<'_>, ctx: &mut LowerCtx<'_>) -> Option<Vec<LoweredInitBranch>> {
    let mut out = Vec::with_capacity(env.plan.init_branches.len());
    for ib in &env.plan.init_branches {
        let lowered = ctx.with_scope(|scope| {
            let bounds = lower_bounds_ir(scope, &ib.branch.bounds, false)?;
            let mut forms = Vec::new();
            for term in &ib.branch.terms {
                if mentions_var(term, env.plan.buf_var) {
                    continue;
                }
                forms.push(scope.lower_form_ir(term, false)?);
            }
            let guard = scope.ir.fold_form_conj(forms)?;
            Some(LoweredInitBranch { bounds, guard })
        })?;
        out.push(lowered);
    }
    Some(out)
}

fn lower_step_branches(env: &LowerEnv<'_>, ctx: &mut LowerCtx<'_>, fresh: &mut u32) -> Option<Vec<LoweredStepBranch>> {
    let mut out = Vec::with_capacity(env.plan.step_branches.len());
    for sb in &env.plan.step_branches {
        let lowered = ctx.with_scope(|scope| lower_one_step_branch(env, sb, scope, fresh))?;
        out.push(lowered);
    }
    Some(out)
}

fn lower_one_step_branch(
    env: &LowerEnv<'_>,
    sb: &super::super::StepBranchInfo,
    scope: &mut LowerScope<'_, '_>,
    fresh: &mut u32,
) -> Option<LoweredStepBranch> {
    let span = env.next_desugared.span;
    // Split `sb.guard_bounds` into plain witness bounds (not mentioning `buf_var`)
    // and trailing hoisted buffer-guard bounds (which get folded into `\E` and
    // rewritten to count expressions).
    let split_pos = sb
        .guard_bounds
        .iter()
        .position(|b| {
            match_buf_set_ref(env.plan.buf_var, &env.plan.buf_shape, &b.set, false).is_some() || mentions_var(&b.set, env.plan.buf_var)
        })
        .unwrap_or(sb.guard_bounds.len());
    let (plain_bounds, buf_bounds) = sb.guard_bounds.split_at(split_pos);
    let buf_bound_locals: BTreeSet<LocalId> = buf_bounds.iter().flat_map(|b| b.vars.locals().iter().copied()).collect();

    let bounds = lower_bounds_ir(scope, plain_bounds, true)?;

    // Reject stray subset binder references in guard terms or target_idx.
    if let Some(sub_id) = sb.subset_binder {
        if sb.guard_terms.iter().any(|t| mentions_local(t, sub_id)) || sb.target_idx.as_ref().is_some_and(|ix| mentions_local(ix, sub_id)) {
            return None;
        }
    }

    // Separate guard terms into plain residual terms vs. `elem_binder`-dependent
    // tag filter terms.
    let mut core_terms = Vec::new();
    let mut elem_filter_terms: Vec<(Option<LocalId>, Expr)> = Vec::new();
    for term in &sb.guard_terms {
        if sb.elem_binder.is_some_and(|m| mentions_local(term, m)) {
            if buf_bound_locals.iter().any(|l| mentions_local(term, *l)) {
                return None;
            }
            elem_filter_terms.push((sb.elem_binder, term.clone()));
        } else {
            core_terms.push(term.clone());
        }
    }

    let guard = if buf_bounds.is_empty() {
        let mut forms = Vec::with_capacity(core_terms.len());
        for t in &core_terms {
            let rw = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), t, &env.pre_count, &env.post_count, fresh)?;
            forms.push(scope.lower_form_ir(&rw, true)?);
        }
        scope.ir.fold_form_conj(forms)?
    } else {
        let body = match core_terms.as_slice() {
            [] => Expr::new(ExprKind::Bool(true), span),
            [one] => one.clone(),
            many => Expr::new(ExprKind::And(many.to_vec()), span),
        };
        let quant = Expr::new(ExprKind::Quant { kind: QuantKind::Exists, bounds: buf_bounds.to_vec(), body }, span);
        let rw = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), &quant, &env.pre_count, &env.post_count, fresh)?;
        scope.lower_form_ir(&rw, true)?
    };

    let needs_idx = matches!(env.plan.buf_shape, BufShape::Indexed { .. })
        && matches!(
            sb.kind,
            StepBufKind::InsertFresh { .. } | StepBufKind::InsertAny { .. } | StepBufKind::InsertSubset { .. } | StepBufKind::ResetIdx(_)
        );
    let (uses_idx, idx_expr) = if needs_idx {
        let ix = sb.target_idx.as_ref()?;
        if sb.elem_binder.is_some_and(|m| mentions_local(ix, m)) || buf_bound_locals.iter().any(|l| mentions_local(ix, *l)) {
            return None;
        }
        let rw_ix = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), ix, &env.pre_count, &env.post_count, fresh)?;
        (true, scope.lower_expr_ir(&rw_ix, true)?)
    } else {
        (false, scope.ir.push_expr(RuleExpr::Atom(0))?)
    };

    let truth_id = scope.ir.push_form(RuleForm::Truth(true))?;
    let (tag_filter, subset_filter) = match sb.kind {
        StepBufKind::InsertFresh { .. } | StepBufKind::InsertAny { .. } => {
            for (extra_lid, pred) in &sb.extra_tag_preds {
                elem_filter_terms.push(((*extra_lid).or(sb.elem_binder), pred.clone()));
            }
            let tf = lower_tag_preds(env, &elem_filter_terms, true, scope, fresh)?;
            (tf, truth_id)
        }
        StepBufKind::InsertSubset { .. } => {
            if !elem_filter_terms.is_empty() {
                return None;
            }
            for (_, pred) in &sb.extra_tag_preds {
                if mentions_var(pred, env.plan.buf_var) || mentions_phase_var(pred, true) {
                    return None;
                }
            }
            let sf = lower_tag_preds(env, &sb.extra_tag_preds, false, scope, fresh)?;
            (truth_id, sf)
        }
        StepBufKind::Frame | StepBufKind::ResetIdx(_) | StepBufKind::ResetAll(_) => {
            if !elem_filter_terms.is_empty() || !sb.extra_tag_preds.is_empty() {
                return None;
            }
            (truth_id, truth_id)
        }
    };

    Some(LoweredStepBranch { bounds, guard, uses_idx, idx_expr, tag_filter, subset_filter })
}

fn lower_tag_preds(
    env: &LowerEnv<'_>,
    preds: &[(Option<LocalId>, Expr)],
    allow_prime: bool,
    scope: &mut LowerScope<'_, '_>,
    fresh: &mut u32,
) -> Option<FormId> {
    if preds.is_empty() {
        return scope.ir.push_form(RuleForm::Truth(true));
    }
    let tag_locals: Vec<LocalId> = (0..env.plan.tag_indices.len())
        .map(|_| {
            let id = LocalId(*fresh);
            *fresh += 1;
            id
        })
        .collect();
    scope.with_scope(|inner| {
        for (&lid, tdom) in tag_locals.iter().zip(env.tag_doms) {
            let sh = build_sym_dom_shape(tdom, env.groups)?;
            inner.bind_local_with_shape(lid, sh);
        }
        let mut forms = Vec::with_capacity(preds.len());
        for (elem_lid, pred) in preds {
            let ready = rewrite_tag_pred_to_count_expr(
                env.rewrite_plan,
                Some(env.domains),
                pred,
                elem_lid.map(|lid| (lid, tag_locals.as_slice())),
                &env.pre_count,
                &env.post_count,
                fresh,
            )?;
            forms.push(inner.lower_form_ir(&ready, allow_prime)?);
        }
        inner.ir.fold_form_conj(forms)
    })
}

fn lower_state_preds(env: &LowerEnv<'_>, preds: &[Expr], ctx: &mut LowerCtx<'_>, fresh: &mut u32) -> Option<FormId> {
    let mut forms = Vec::new();
    for pred in preds {
        for rem in observe::discharge_state_preds(&env.obs_ctx, pred) {
            let rw = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), &rem, &env.pre_count, &env.post_count, fresh)?;
            forms.push(ctx.lower_form_ir(&rw, false)?);
        }
    }
    ctx.ir.fold_form_conj(forms)
}

fn lower_action_preds(env: &LowerEnv<'_>, preds: &[Expr], ctx: &mut LowerCtx<'_>, fresh: &mut u32) -> Option<FormId> {
    let mut forms = Vec::with_capacity(preds.len());
    for act in preds {
        forms.push(lower_one_action_pred(env, act, ctx, fresh)?);
    }
    ctx.ir.fold_form_conj(forms)
}

fn lower_one_action_pred(env: &LowerEnv<'_>, expr: &Expr, ctx: &mut LowerCtx<'_>, fresh: &mut u32) -> Option<FormId> {
    let e = unwrap_tlc_eval(expr);
    match &*e.kind {
        ExprKind::BoxAction { action, sub } => {
            let act_f = lower_action_body(env, action, Some(sub), ctx, fresh)?;
            let (core_neq, buf_sub) = lower_subscript_form(env, sub, ctx, fresh)?;
            let sub_eq = lower_subscript_eq_form(env, core_neq, &buf_sub, ctx)?;
            ctx.ir.push_form(RuleForm::Disj(act_f, sub_eq))
        }
        ExprKind::AngleAction { action, sub } => {
            let act_f = lower_action_body(env, action, Some(sub), ctx, fresh)?;
            let (core_neq, buf_sub) = lower_subscript_form(env, sub, ctx, fresh)?;
            let sub_eq = lower_subscript_eq_form(env, core_neq, &buf_sub, ctx)?;
            let sub_neq = ctx.ir.push_form(RuleForm::Neg(sub_eq))?;
            ctx.ir.push_form(RuleForm::Conj(act_f, sub_neq))
        }
        _ => {
            let rw = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), e, &env.pre_count, &env.post_count, fresh)?;
            ctx.lower_form_ir(&rw, true)
        }
    }
}

fn lower_action_body(env: &LowerEnv<'_>, action: &Expr, sub_opt: Option<&Expr>, ctx: &mut LowerCtx<'_>, fresh: &mut u32) -> Option<FormId> {
    let mut dummy_obs = BTreeSet::new();
    if sub_opt.is_some()
        && observe::verify_step_equiv_next(&env.obs_ctx, action, sub_opt, env.next_desugared, &env.obs_ctx.base_env, &mut dummy_obs)
    {
        return ctx.ir.push_form(RuleForm::Truth(true));
    }
    let rw = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), action, &env.pre_count, &env.post_count, fresh)?;
    ctx.lower_form_ir(&rw, true)
}

/// Shared subscript lowering (`CODE-08`) over Stage 8's `decompose_fair_subscript`
/// and Stage 7's `temporal_util::push_prime_to_vars`. Refuses fail-closed if any
/// bare buffer index is moved by symmetry or any computed leaf fails to lower.
fn lower_subscript_form(env: &LowerEnv<'_>, sub: &Expr, ctx: &mut LowerCtx<'_>, fresh: &mut u32) -> Option<(FormId, LoweredSymBufSub)> {
    let mut dummy_obs = BTreeSet::new();
    let decomp = observe::decompose_fair_subscript(&env.obs_ctx, sub, &mut dummy_obs)?;
    let buf_sub = map_buf_sub_to_sym(&decomp.buf_sub, &env.plan.buf_shape, env.idx_dom)?;
    if buf_sub.is_active() && !env.obs_ctx.all_steps_preserve_buf_eq {
        return None;
    }
    let mut neq_forms = Vec::with_capacity(decomp.core_leaves.len() + decomp.computed_leaves.len());
    for leaf in decomp.core_leaves.iter().chain(decomp.computed_leaves.iter()) {
        let primed = push_prime_to_vars(leaf)?;
        let rw_pre = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), leaf, &env.pre_count, &env.post_count, fresh)?;
        let rw_post = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), &primed, &env.pre_count, &env.post_count, fresh)?;
        let pre_id = ctx.lower_expr_ir(&rw_pre, false)?;
        let post_id = ctx.lower_expr_ir(&rw_post, true)?;
        let eq_id = ctx.ir.push_form(RuleForm::Eq(post_id, pre_id))?;
        neq_forms.push(ctx.ir.push_form(RuleForm::Neg(eq_id))?);
    }
    let core_neq = fold_form_disj(ctx, neq_forms)?;
    Some((core_neq, buf_sub))
}

fn lower_subscript_eq_form(env: &LowerEnv<'_>, core_neq: FormId, buf_sub: &LoweredSymBufSub, ctx: &mut LowerCtx<'_>) -> Option<FormId> {
    let core_eq = ctx.ir.push_form(RuleForm::Neg(core_neq))?;
    let mut eqs = vec![core_eq];
    match buf_sub {
        LoweredSymBufSub::None => {}
        LoweredSymBufSub::Whole => {
            let pre_b = ctx.lower_expr_ir(&env.pre_count, false)?;
            let post_b = ctx.lower_expr_ir(&env.post_count, true)?;
            eqs.push(ctx.ir.push_form(RuleForm::Eq(post_b, pre_b))?);
        }
        LoweredSymBufSub::FixedIndices(fis) => {
            let pre_b = ctx.lower_expr_ir(&env.pre_count, false)?;
            let post_b = ctx.lower_expr_ir(&env.post_count, true)?;
            for &fi in fis {
                let aid = *env.idx_dom.fixed_atom_ids.get(fi)?;
                let k1 = ctx.ir.push_expr(RuleExpr::Atom(aid))?;
                let k2 = ctx.ir.push_expr(RuleExpr::Atom(aid))?;
                let app_pre = ctx.ir.push_expr(RuleExpr::FnApp(pre_b, k1))?;
                let app_post = ctx.ir.push_expr(RuleExpr::FnApp(post_b, k2))?;
                eqs.push(ctx.ir.push_form(RuleForm::Eq(app_post, app_pre))?);
            }
        }
    }
    ctx.ir.fold_form_conj(eqs)
}

fn map_buf_sub_to_sym(sub: &BufSubKind, buf_shape: &BufShape, idx_dom: &SymDom) -> Option<LoweredSymBufSub> {
    match sub {
        BufSubKind::None => Some(LoweredSymBufSub::None),
        BufSubKind::Whole => Some(LoweredSymBufSub::Whole),
        BufSubKind::Indices(ixs) => {
            let BufShape::Indexed { idx_atoms, .. } = buf_shape else {
                return None;
            };
            let atoms_vec: Vec<&super::super::super::domain::Atom> = idx_atoms.iter().collect();
            let mut fixed_idxs = Vec::with_capacity(ixs.len());
            for &pos in ixs {
                let atom = *atoms_vec.get(pos)?;
                let fi = idx_dom.fixed_atoms.iter().position(|a| a == atom)?;
                fixed_idxs.push(fi);
            }
            Some(LoweredSymBufSub::FixedIndices(fixed_idxs))
        }
    }
}

impl LoweredSymBufSub {
    fn is_active(&self) -> bool {
        match self {
            Self::None => false,
            Self::Whole => true,
            Self::FixedIndices(ixs) => !ixs.is_empty(),
        }
    }
}

fn fold_form_disj(ctx: &mut LowerCtx<'_>, forms: Vec<FormId>) -> Option<FormId> {
    let mut it = forms.into_iter();
    let Some(first) = it.next() else {
        return ctx.ir.push_form(RuleForm::Truth(false));
    };
    let mut acc = first;
    for f in it {
        acc = ctx.ir.push_form(RuleForm::Disj(acc, f))?;
    }
    Some(acc)
}

fn lower_sym_action_spec(env: &LowerEnv<'_>, expr: &Expr, ctx: &mut LowerCtx<'_>, fresh: &mut u32) -> Option<LoweredSymAction> {
    let (action, sub_opt) = split_angle_step(expr);
    match sub_opt {
        None => {
            let rw = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), action, &env.pre_count, &env.post_count, fresh)?;
            let fid = ctx.lower_form_ir(&rw, true)?;
            Some(LoweredSymAction::Form(fid))
        }
        Some(sub) => {
            let act = lower_action_body(env, action, Some(sub), ctx, fresh)?;
            let (core_sub, buf_sub) = lower_subscript_form(env, sub, ctx, fresh)?;
            Some(LoweredSymAction::Angle { act, core_sub, buf_sub })
        }
    }
}

fn lower_temporal(env: &LowerEnv<'_>, pt: &PreparedTemporal, ctx: &mut LowerCtx<'_>, fresh: &mut u32) -> Option<LoweredTemporal> {
    let mut state_atoms = Vec::with_capacity(pt.state_atoms.len());
    for sa in &pt.state_atoms {
        let lowered = match unwrap_enabled(sa) {
            Some(inner) => {
                let rw = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), inner, &env.pre_count, &env.post_count, fresh)?;
                LoweredStateAtom::Enabled(ctx.lower_form_ir(&rw, true)?)
            }
            None => {
                let mut forms = Vec::new();
                for rem in observe::discharge_state_preds(&env.obs_ctx, sa) {
                    let rw = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), &rem, &env.pre_count, &env.post_count, fresh)?;
                    forms.push(ctx.lower_form_ir(&rw, false)?);
                }
                LoweredStateAtom::Pred(ctx.ir.fold_form_conj(forms)?)
            }
        };
        state_atoms.push(lowered);
    }

    let mut action_atoms = Vec::with_capacity(pt.action_atoms.len());
    for aa in &pt.action_atoms {
        action_atoms.push(lower_sym_action_spec(env, &aa.expr, ctx, fresh)?);
    }

    let mut fairness = Vec::with_capacity(pt.fairness.len());
    for f in &pt.fairness {
        let spec = lower_sym_action_spec(env, &f.step_expr, ctx, fresh)?;
        let enabled = if f.enabled_is_graph {
            LoweredFairEnabled::GraphStep
        } else {
            let ep = f.enabled_expr.as_ref()?;
            match unwrap_enabled(ep) {
                Some(inner) => {
                    if mentions_var(inner, env.plan.buf_var) {
                        return None;
                    }
                    LoweredFairEnabled::RawActionForm(ctx.lower_form_ir(inner, true)?)
                }
                None => {
                    let mut forms = Vec::new();
                    for rem in observe::discharge_state_preds(&env.obs_ctx, ep) {
                        let rw = rewrite_to_count_expr(env.rewrite_plan, Some(env.domains), &rem, &env.pre_count, &env.post_count, fresh)?;
                        forms.push(ctx.lower_form_ir(&rw, false)?);
                    }
                    LoweredFairEnabled::StateForm(ctx.ir.fold_form_conj(forms)?)
                }
            }
        };
        fairness.push(LoweredFair { strong: f.strong, spec, enabled });
    }

    Some(LoweredTemporal { state_atoms, action_atoms, fairness })
}
