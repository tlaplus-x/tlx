//! Lower normalized HIR branches and observations into `KeyedChooseEquivRule` IR
//! by delegating ALL pure expressions, `KSubset` quorums, `ACOp` folds, quantifiers,
//! guards, and constraints to `equiv_sym::lower::LowerCtx`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use super::hoist::{hoist_choose_in_map_step, hoist_choose_in_msg_step, hoist_choose_sites_in_expr};
use super::schema::{
    exact_sym_mask_of_shape, expr_contains_unchanged_var, extract_init_rhs, extract_map_init, extract_map_step, extract_msg_step,
    is_unchanged_of, is_var_or_var_tuple, MapInitRaw, MapStepRaw, ModelSchema, MsgStepRaw, VarRole,
};
use crate::optimize::phase::equiv_sym::lower::LowerCtx;
use crate::optimize::phase::equiv_sym::{AtomKey, GroupInfo, MovedKeys};
use crate::optimize::phase::{mentions_local, variable, Branch};
use crate::{builtins::Builtin as B, hir::*, visit, Program};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum SimpleExpr {
    Atom(usize),
    Var(usize),
    LocalVar(usize),
    FnApp(Box<SimpleExpr>, Box<SimpleExpr>),
}

impl SimpleExpr {
    pub(super) fn shift(&self, delta: usize) -> Self {
        match self {
            Self::Atom(a) => Self::Atom(*a),
            Self::Var(v) => Self::Var(*v),
            Self::LocalVar(i) => Self::LocalVar(i + delta),
            Self::FnApp(f, a) => Self::FnApp(Box::new(f.shift(delta)), Box::new(a.shift(delta))),
        }
    }

    pub(super) fn to_lean(&self) -> String {
        match self {
            Self::Atom(a) => format!("(Expr.atom {a})"),
            Self::Var(v) => format!("(Expr.var ⟨{v}, by decide⟩)"),
            Self::LocalVar(i) => format!("(Expr.localVar {i})"),
            Self::FnApp(f, a) => format!("(Expr.fnApp {} {})", f.to_lean(), a.to_lean()),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum MapInitLowered {
    Expr(String),
    ConstRec(Vec<(usize, String, Option<SimpleExpr>)>),
}

#[derive(Clone, Debug)]
pub(super) struct InitBranchLowered {
    pub bounds: Vec<String>,
    pub guard: String,
    pub map_inits: Vec<MapInitLowered>,
}

#[derive(Clone, Debug)]
pub(super) struct OneShotGuardCand {
    pub map_id: usize,
    pub guard_field: Option<usize>,
    pub fresh_atom: usize,
    pub key_exprs_lean: Vec<String>,
    pub key_exprs_simple: Vec<SimpleExpr>,
}

#[derive(Clone, Debug)]
pub(super) struct KeyAbsentFact {
    pub at_depth: usize,
    pub msid: usize,
    pub tag_field: usize,
    pub tag_atom: usize,
    pub key_fields: Vec<usize>,
    pub key_exprs: Vec<SimpleExpr>,
}

#[derive(Clone, Debug)]
pub(super) enum ChooseJust {
    Source(usize),
    Derived(usize),
}

#[derive(Clone, Debug)]
pub(super) struct PinnedField {
    pub field_id: usize,
    pub expr_lean: String,
    pub expr_under_msg_lean: String,
    pub expr_simple: Option<SimpleExpr>,
}

#[derive(Clone, Debug)]
pub(super) struct RawChooseSite {
    pub at_depth: usize,
    pub msid: usize,
    pub tag_field: usize,
    pub tag_atom: usize,
    pub pinned_fields: Vec<PinnedField>,
    pub active_neqs: Vec<(usize, usize)>,
    pub extra_pred_base: String,
    pub proj_field: usize,
    pub cond_expr: Option<(String, Option<SimpleExpr>, usize)>,
    pub fallback_expr: String,
    // Finalized by `synth.rs`:
    pub final_key_fields: Vec<usize>,
    pub final_key_exprs: Vec<String>,
    pub final_active_neq: Option<(usize, usize)>,
    pub final_extra_pred: String,
    pub just: Option<ChooseJust>,
}

#[derive(Clone, Debug)]
pub(super) enum StepItemLowered {
    BindSet(String),
    BindMsg(usize),
    LetExpr(String),
    Guard { form: String, one_shot_cand: Option<OneShotGuardCand>, promoted_one_shot: Option<(usize, Vec<String>)> },
    GuardKeyAbsent { msid: usize, tag_field: usize, tag_atom: usize, key_fields: Vec<usize>, key_exprs_lean: Vec<String> },
    GuardMsgTag { lidx: usize, tag_field: usize, tag_atom: usize },
    GuardNeqAtom { expr_lean: String, atom_id: usize },
    GuardInMapDom { map_id: usize, key_exprs_lean: Vec<String> },
    Choose(RawChooseSite),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ProvUpdateJust {
    Untouched,
    ResetSentinel,
    FromSourceMsg(usize),
}

#[derive(Clone, Debug)]
pub(super) enum MapStepLowered {
    Keep,
    SetEntry {
        key_exprs_lean: Vec<String>,
        key_exprs_simple: Option<Vec<SimpleExpr>>,
        val_expr_lean: String,
        val_expr_simple: Option<SimpleExpr>,
    },
    UpdateFields {
        key_exprs_lean: Vec<String>,
        key_exprs_simple: Option<Vec<SimpleExpr>>,
        updates: Vec<(usize, String, Option<SimpleExpr>)>,
        prov_just: ProvUpdateJust,
    },
}

#[derive(Clone, Debug)]
pub(super) enum SourceAddJust {
    DiffTag,
    ByKeyAbsent,
    ByOneShot(usize),
}

#[derive(Clone, Debug)]
pub(super) enum DerivedAddJust {
    DiffTag,
    InactiveSentinel,
    FromProvMap { pm_idx: usize, key_exprs_lean: Vec<String> },
    FromSourceMsg(usize),
}

#[derive(Clone, Debug)]
pub(super) struct RecAddLowered {
    pub fields: Vec<(usize, String, Option<SimpleExpr>)>,
    pub src_justs: Vec<SourceAddJust>,
    pub dr_justs: Vec<DerivedAddJust>,
}

#[derive(Clone, Debug)]
pub(super) struct StepBranchLowered {
    pub items: Vec<StepItemLowered>,
    pub final_depth: usize,
    pub core_form: String,
    pub map_steps: Vec<MapStepLowered>,
    pub msg_adds: Vec<Option<RecAddLowered>>,
    pub msg_locals: Vec<(usize, usize)>,
    pub msg_tags: Vec<(usize, usize, usize)>,
    pub key_absents: Vec<KeyAbsentFact>,
    pub neq_atoms: Vec<(usize, SimpleExpr, usize)>,
    pub in_map_doms: Vec<(usize, usize, Vec<SimpleExpr>)>,
}

#[derive(Clone, Debug)]
pub(super) struct ObsSpecLowered {
    pub choices: Vec<RawChooseSite>,
    pub form: String,
}

pub(super) struct LoweredModel {
    pub init_branches: Vec<InitBranchLowered>,
    pub step_branches: Vec<StepBranchLowered>,
    pub observation: ObsSpecLowered,
    pub init_observation: ObsSpecLowered,
    pub constraint_test: ObsSpecLowered,
    pub action_constraint_form: String,
    pub action_obs_form: String,
    pub constrained: bool,
    pub total_choose_sites: usize,
}

/// Fold unary integer negation `-k` (`B::Neg(Num(k))`) into `Num(-k)` so sentinel
/// integers like `-1` lower identically to `(Expr.atom id)` everywhere.
pub(super) fn fold_neg_int_literals(e: &Expr) -> Expr {
    if let ExprKind::Builtin { op: B::Neg, args } = &*e.kind {
        if args.len() == 1 {
            if let ExprKind::Num(n) = &*args[0].kind {
                if let Some(neg) = n.checked_neg() {
                    if i32::try_from(neg).is_ok() {
                        return Expr::new(ExprKind::Num(neg), e.span);
                    }
                }
            }
        }
    }
    let mut cloned = e.clone();
    visit::children_mut(&mut cloned, &mut |c| *c = fold_neg_int_literals(c));
    cloned
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_model(
    program: &Program,
    schema: &ModelSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    init_branches: &[Branch],
    step_branches: &[Branch],
    spec: crate::optimize::phase::CheckSpec<'_>,
    ctx: &mut LowerCtx<'_>,
    next_local: &mut u32,
) -> Option<LoweredModel> {
    let mut lowered_inits = Vec::with_capacity(init_branches.len());
    for ib in init_branches {
        lowered_inits.push(lower_init_branch(schema, groups, all_keys, consts, ib, ctx)?);
    }

    let mut lowered_steps = Vec::with_capacity(step_branches.len());
    let mut total_choose_sites = 0usize;
    for sb in step_branches {
        let lowered = lower_step_branch(program, schema, groups, all_keys, consts, sb, ctx, next_local)?;
        total_choose_sites += lowered.items.iter().filter(|it| matches!(it, StepItemLowered::Choose(_))).count();
        lowered_steps.push(lowered);
    }

    let observation = lower_obs_spec(schema, groups, all_keys, consts, spec.invariants, ctx, next_local)?;
    let init_observation = lower_obs_spec(schema, groups, all_keys, consts, spec.init_props, ctx, next_local)?;
    let constraint_test = lower_obs_spec(schema, groups, all_keys, consts, spec.constraints, ctx, next_local)?;
    total_choose_sites += observation.choices.len() + init_observation.choices.len() + constraint_test.choices.len();

    let action_constraint_form = lower_action_conj(ctx, spec.action_constraints)?;
    let action_obs_form = lower_action_conj(ctx, spec.action_props)?;

    Some(LoweredModel {
        init_branches: lowered_inits,
        step_branches: lowered_steps,
        observation,
        init_observation,
        constraint_test,
        action_constraint_form,
        action_obs_form,
        constrained: spec.is_constrained(),
        total_choose_sites,
    })
}

fn lower_action_conj(ctx: &mut LowerCtx<'_>, es: &[Expr]) -> Option<String> {
    let mut acc = String::from("(Form.truth true)");
    for e in es {
        let f = ctx.lower_action_pred(e)?;
        acc = if acc == "(Form.truth true)" { f } else { format!("(Form.conj {acc} {f})") };
    }
    Some(acc)
}

fn lower_init_branch(
    schema: &ModelSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    branch: &Branch,
    ctx: &mut LowerCtx<'_>,
) -> Option<InitBranchLowered> {
    let saved_env = ctx.check_env_snapshot();
    let (bounds, pushed) = ctx.lower_witness_bounds(&branch.bounds, false, None)?;
    let res = lower_init_branch_body(schema, groups, all_keys, consts, branch, ctx, bounds);
    for id in pushed.into_iter().rev() {
        ctx.pop_bound_local(id);
    }
    ctx.restore_check_env(saved_env);
    res
}

fn lower_init_branch_body(
    schema: &ModelSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    branch: &Branch,
    ctx: &mut LowerCtx<'_>,
    bounds: Vec<String>,
) -> Option<InitBranchLowered> {
    let mut map_inits = Vec::with_capacity(schema.maps.len());
    for ms in &schema.maps {
        let raw = extract_map_init(branch, ms.var, &ms.key_groups, groups, all_keys, consts)?;
        map_inits.push(lower_map_init(ms, raw, ctx)?);
    }
    for mset in &schema.msg_sets {
        let rhs = extract_init_rhs(branch, mset.var)?;
        if !matches!(&*rhs.kind, ExprKind::SetEnum(es) if es.is_empty()) {
            return None;
        }
    }
    let mut guard_forms = Vec::new();
    for term in &branch.terms {
        let is_map_or_msg_init = schema.maps.iter().any(|m| super::schema::match_var_eq(term, m.var, false).is_some())
            || schema.msg_sets.iter().any(|m| super::schema::match_var_eq(term, m.var, false).is_some());
        if is_map_or_msg_init {
            continue;
        }
        guard_forms.push(ctx.lower_form(term, false)?);
    }
    let guard = fold_conj(guard_forms);
    Some(InitBranchLowered { bounds, guard, map_inits })
}

fn lower_map_init(ms: &super::schema::MapSchema, raw: MapInitRaw, ctx: &mut LowerCtx<'_>) -> Option<MapInitLowered> {
    let key_locals = match &raw {
        MapInitRaw::Expr { key_locals, .. } | MapInitRaw::ConstRec { key_locals, .. } => key_locals,
    };
    let mut pushed = Vec::new();
    for (&lid, &mask) in key_locals.iter().zip(&ms.key_groups) {
        let gi = single_group_idx(mask);
        if let Some(g) = gi {
            ctx.push_sym_key_local(lid, g);
        } else {
            ctx.mark_group_used(mask);
            ctx.push_bound_local(lid, None);
        }
        pushed.push(lid);
    }
    let out = match raw {
        MapInitRaw::Expr { body, .. } => ctx.lower_expr(&body, false).map(MapInitLowered::Expr),
        MapInitRaw::ConstRec { fields, .. } => {
            let mut lowered = Vec::with_capacity(fields.len());
            for (fname, fexpr) in fields {
                let fid = ctx.str_atom_id_checked(&fname)?;
                let e_lean = ctx.lower_expr(&fexpr, false)?;
                let e_simple = extract_simple_expr(&fexpr, ctx);
                lowered.push((fid, e_lean, e_simple));
            }
            Some(MapInitLowered::ConstRec(lowered))
        }
    };
    for lid in pushed.into_iter().rev() {
        ctx.pop_bound_local(lid);
    }
    out
}

fn single_group_idx(mask: u16) -> Option<usize> {
    (mask.count_ones() == 1).then(|| mask.trailing_zeros() as usize)
}

#[allow(clippy::too_many_arguments)]
fn lower_step_branch(
    program: &Program,
    schema: &ModelSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    branch: &Branch,
    ctx: &mut LowerCtx<'_>,
    next_local: &mut u32,
) -> Option<StepBranchLowered> {
    let saved_env = ctx.check_env_snapshot();
    let mut pushed_locals: Vec<LocalId> = Vec::new();
    let res = lower_step_branch_inner(program, schema, groups, all_keys, consts, branch, ctx, next_local, &mut pushed_locals);
    for id in pushed_locals.into_iter().rev() {
        ctx.pop_bound_local(id);
    }
    ctx.restore_check_env(saved_env);
    res
}

#[allow(clippy::too_many_arguments)]
fn lower_step_branch_inner(
    program: &Program,
    schema: &ModelSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    branch: &Branch,
    ctx: &mut LowerCtx<'_>,
    next_local: &mut u32,
    pushed_locals: &mut Vec<LocalId>,
) -> Option<StepBranchLowered> {
    let mut items = Vec::new();
    let mut msg_locals = Vec::new();
    let mut msg_tags = Vec::new();
    let mut key_absents = Vec::new();
    let mut neq_atoms = Vec::new();
    let mut in_map_doms = Vec::new();
    let mut msg_local_ids: HashMap<LocalId, usize> = HashMap::new();

    // 1. Lower branch existential bounds into `bindMsg` / `bindSet` (+ `guardNeqAtom` from `S \ {c}`).
    lower_branch_bounds(
        &branch.bounds,
        schema,
        all_keys,
        consts,
        ctx,
        pushed_locals,
        &mut items,
        &mut msg_locals,
        &mut msg_local_ids,
        &mut neq_atoms,
    )?;

    // 2. Partition terms into: Map updates, MsgSet updates, unprimed guards, and primed Core formulas.
    let mut map_raws: Vec<(MapStepRaw, usize)> = Vec::with_capacity(schema.maps.len());
    let mut consumed_terms: BTreeSet<usize> = BTreeSet::new();
    for ms in &schema.maps {
        let (step, ti) = extract_map_step(branch, ms.var, ms.key_groups.len(), ms.record_fields.as_deref())?;
        if !is_unchanged_of(&branch.terms[ti], ms.var) {
            consumed_terms.insert(ti);
        }
        map_raws.push((step, ti));
    }
    let mut msg_raws: Vec<(MsgStepRaw, usize)> = Vec::with_capacity(schema.msg_sets.len());
    for mset in &schema.msg_sets {
        let (step, ti) = extract_msg_step(branch, mset.var)?;
        if !is_unchanged_of(&branch.terms[ti], mset.var) {
            consumed_terms.insert(ti);
        }
        msg_raws.push((step, ti));
    }

    // 3. Lower unprimed guards (recognizing `guardKeyAbsent`, `guardMsgTag`, `guardNeqAtom`,
    //    `OneShotGuardCand`, and hoisting any top-level projected `CHOOSE` sites).
    let mut core_terms: Vec<Expr> = Vec::new();
    for (ti, term) in branch.terms.iter().enumerate() {
        if consumed_terms.contains(&ti) {
            continue;
        }
        if let Some(core_unch) = filter_unchanged_core_vars(term, schema) {
            if let Some(eqs) = core_unch {
                core_terms.extend(eqs);
            }
            continue;
        }
        if mentions_any_prime(term) {
            core_terms.push(term.clone());
            continue;
        }
        let rewritten =
            hoist_choose_sites_in_expr(term, schema, groups, all_keys, consts, ctx, next_local, pushed_locals, &mut items, false)?;
        lower_unprimed_guard(
            &rewritten,
            schema,
            all_keys,
            consts,
            ctx,
            &msg_local_ids,
            &mut items,
            &mut msg_tags,
            &mut key_absents,
            &mut neq_atoms,
        )?;
        ctx.apply_positive_fact(&rewritten);
    }

    // 4. Hoist projected `CHOOSE` sites from `map_raws`, `msg_raws`, and `core_terms`, then lower them.
    let mut hoisted_maps = Vec::with_capacity(map_raws.len());
    for (raw, _) in map_raws {
        hoisted_maps.push(hoist_choose_in_map_step(raw, schema, groups, all_keys, consts, ctx, next_local, pushed_locals, &mut items)?);
    }
    let mut hoisted_msgs = Vec::with_capacity(msg_raws.len());
    for (raw, _) in msg_raws {
        hoisted_msgs.push(hoist_choose_in_msg_step(raw, schema, groups, all_keys, consts, ctx, next_local, pushed_locals, &mut items)?);
    }
    let mut hoisted_core = Vec::with_capacity(core_terms.len());
    for ct in core_terms {
        hoisted_core.push(hoist_choose_sites_in_expr(
            &ct,
            schema,
            groups,
            all_keys,
            consts,
            ctx,
            next_local,
            pushed_locals,
            &mut items,
            false,
        )?);
    }

    // 5. Collect provably valid `guardInMapDom` facts from map reads inside `msg_raws` and map updates.
    emit_in_map_dom_guards(schema, &hoisted_maps, &hoisted_msgs, ctx, &mut items, &mut in_map_doms);

    // 6. Lower `coreForm`, `mapSteps`, and `msgAdds` at `final_depth`.
    let final_depth = ctx.local_depth();
    let mut core_forms = Vec::with_capacity(hoisted_core.len());
    for ct in &hoisted_core {
        core_forms.push(ctx.lower_form(ct, true)?);
    }
    let core_form = fold_conj(core_forms);

    let mut map_steps = Vec::with_capacity(hoisted_maps.len());
    for (mid, ms) in hoisted_maps.into_iter().enumerate() {
        map_steps.push(lower_map_step(mid, ms, schema, ctx)?);
    }

    let mut msg_adds = Vec::with_capacity(hoisted_msgs.len());
    for ms in hoisted_msgs {
        msg_adds.push(lower_msg_step(ms, ctx)?);
    }

    let _ = program;
    Some(StepBranchLowered {
        items,
        final_depth,
        core_form,
        map_steps,
        msg_adds,
        msg_locals,
        msg_tags,
        key_absents,
        neq_atoms,
        in_map_doms,
    })
}

#[allow(clippy::too_many_arguments)]
fn lower_branch_bounds(
    bounds: &[Bound],
    schema: &ModelSchema,
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
    pushed_locals: &mut Vec<LocalId>,
    items: &mut Vec<StepItemLowered>,
    msg_locals: &mut Vec<(usize, usize)>,
    msg_local_ids: &mut HashMap<LocalId, usize>,
    neq_atoms: &mut Vec<(usize, SimpleExpr, usize)>,
) -> Option<()> {
    for b in bounds {
        let BoundVars::Many(ids) = &b.vars else { return None };
        for &id in ids {
            if let Some(v) = variable(&b.set, false) {
                if let Some(msid) = schema.msg_set_id(v) {
                    let bind_depth = ctx.local_depth();
                    items.push(StepItemLowered::BindMsg(msid));
                    ctx.push_bound_local(id, Some(&b.set));
                    pushed_locals.push(id);
                    msg_locals.push((bind_depth, msid));
                    msg_local_ids.insert(id, bind_depth);
                    continue;
                }
            }
            let sp = ctx.lower_set_pred(&b.set, false)?;
            items.push(StepItemLowered::BindSet(sp));
            ctx.push_bound_local(id, Some(&b.set));
            pushed_locals.push(id);
            for excluded_atom in extract_setminus_atoms(&b.set, all_keys, consts, ctx) {
                let lidx = ctx.lookup_local_index(id)?;
                let se = SimpleExpr::LocalVar(lidx);
                items.push(StepItemLowered::GuardNeqAtom { expr_lean: se.to_lean(), atom_id: excluded_atom });
                neq_atoms.push((ctx.local_depth(), se, excluded_atom));
            }
        }
    }
    Some(())
}

fn filter_unchanged_core_vars(term: &Expr, schema: &ModelSchema) -> Option<Option<Vec<Expr>>> {
    let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind else { return None };
    if args.len() != 1 || !is_var_or_var_tuple(&args[0]) {
        return None;
    }
    let mut core_eqs = Vec::new();
    for (vi, role) in schema.roles.iter().enumerate() {
        let var = VarId(vi as u32);
        if expr_contains_unchanged_var(&args[0], var) && matches!(role, VarRole::Core(_)) {
            let lhs = Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![Expr::new(ExprKind::Var(var), term.span)] }, term.span);
            let rhs = Expr::new(ExprKind::Var(var), term.span);
            core_eqs.push(Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![lhs, rhs] }, term.span));
        }
    }
    Some(if core_eqs.is_empty() { None } else { Some(core_eqs) })
}

fn mentions_any_prime(e: &Expr) -> bool {
    if matches!(&*e.kind, ExprKind::Builtin { op: B::Prime | B::Unchanged, .. }) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |c| found |= mentions_any_prime(c));
    found
}

fn extract_setminus_atoms(
    set_expr: &Expr,
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Vec<usize> {
    let ExprKind::Builtin { op: B::SetMinus, args } = &*set_expr.kind else { return vec![] };
    if args.len() != 2 {
        return vec![];
    }
    let ExprKind::SetEnum(es) = &*args[1].kind else { return vec![] };
    let mut out = Vec::new();
    for item in es {
        if let Some(aid) = extract_key_free_atom_id(item, all_keys, consts, ctx) {
            out.push(aid);
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn lower_unprimed_guard(
    term: &Expr,
    schema: &ModelSchema,
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
    msg_local_ids: &HashMap<LocalId, usize>,
    items: &mut Vec<StepItemLowered>,
    msg_tags: &mut Vec<(usize, usize, usize)>,
    key_absents: &mut Vec<KeyAbsentFact>,
    neq_atoms: &mut Vec<(usize, SimpleExpr, usize)>,
) -> Option<()> {
    // 1. `~ \E m \in msgs : m.f1 = e1 /\ ...` (strictly distinct fields, zero extra conjuncts).
    if let Some((msid, tag_field, tag_atom, key_fields, key_exprs_lean, key_exprs_simple)) =
        try_match_key_absent_guard(term, schema, all_keys, consts, ctx)
    {
        items.push(StepItemLowered::GuardKeyAbsent { msid, tag_field, tag_atom, key_fields: key_fields.clone(), key_exprs_lean });
        if let Some(simples) = key_exprs_simple {
            key_absents.push(KeyAbsentFact { at_depth: ctx.local_depth(), msid, tag_field, tag_atom, key_fields, key_exprs: simples });
        }
        return Some(());
    }

    // 2. `m.f = atom` where `m` was bound by `bindMsg` -> `guardMsgTag`.
    if let Some((lidx, bind_depth, field_atom, val_atom)) = try_match_msg_tag_guard(term, msg_local_ids, all_keys, consts, ctx) {
        items.push(StepItemLowered::GuardMsgTag { lidx, tag_field: field_atom, tag_atom: val_atom });
        msg_tags.push((bind_depth, field_atom, val_atom));
        return Some(());
    }

    // 3. `e # atom` or `~(e = atom)` -> `guardNeqAtom`.
    if let Some((expr_lean, expr_simple, atom_id)) = try_match_neq_atom_guard(term, all_keys, consts, ctx) {
        items.push(StepItemLowered::GuardNeqAtom { expr_lean, atom_id });
        if let Some(se) = expr_simple {
            neq_atoms.push((ctx.local_depth(), se, atom_id));
        }
        return Some(());
    }

    // 4. General guard (recording `OneShotGuardCand` if `map[k] = atom` or `map[k].gf = atom`).
    let one_shot_cand = try_match_one_shot_guard(term, schema, all_keys, consts, ctx);
    let form = ctx.lower_form(term, false)?;
    items.push(StepItemLowered::Guard { form, one_shot_cand, promoted_one_shot: None });
    Some(())
}

/// Strictly match `~ \E m \in msgs : m.f1 = e1 /\ ... /\ m.fk = ek` with DISTINCT fields
/// and ZERO extra conjuncts (rejecting duplicate/conflicting field pins).
#[allow(clippy::type_complexity)]
fn try_match_key_absent_guard(
    term: &Expr,
    schema: &ModelSchema,
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Option<(usize, usize, usize, Vec<usize>, Vec<String>, Option<Vec<SimpleExpr>>)> {
    let ExprKind::Builtin { op: B::Not, args } = &*term.kind else { return None };
    if args.len() != 1 {
        return None;
    }
    let ExprKind::Quant { kind: QuantKind::Exists, bounds, body } = &*args[0].kind else { return None };
    if bounds.len() != 1 {
        return None;
    }
    let BoundVars::Many(vs) = &bounds[0].vars else { return None };
    if vs.len() != 1 {
        return None;
    }
    let m_local = vs[0];
    let msid = schema.msg_set_id(variable(&bounds[0].set, false)?)?;

    let mut conjuncts = Vec::new();
    flatten_conjuncts(body, &mut conjuncts);
    if conjuncts.is_empty() {
        return None;
    }

    let mut seen_fields: BTreeSet<Arc<str>> = BTreeSet::new();
    let mut atom_pins: Vec<(Arc<str>, usize, usize, String, Option<SimpleExpr>)> = Vec::new();
    let mut other_pins: Vec<(Arc<str>, usize, String, Option<SimpleExpr>)> = Vec::new();

    for c in &conjuncts {
        let (fname, rhs) = match_local_field_eq(c, m_local)?;
        if mentions_local(rhs, m_local) {
            return None;
        }
        // Duplicate field pin (`m.bal = -1 /\ m.bal = bal`) MUST fail closed!
        if !seen_fields.insert(fname.clone()) {
            return None;
        }
        let fid = ctx.str_atom_id_checked(&fname)?;
        let rhs_lean = ctx.lower_expr(rhs, false)?;
        let rhs_simple = extract_simple_expr(rhs, ctx);
        if let Some(aid) = extract_key_free_atom_id(rhs, all_keys, consts, ctx) {
            atom_pins.push((fname, fid, aid, rhs_lean, rhs_simple));
        } else {
            other_pins.push((fname, fid, rhs_lean, rhs_simple));
        }
    }

    // Pick the tag pin: prefer a string literal atom pin if one exists, else the first atom pin.
    let tag_pos = atom_pins
        .iter()
        .position(|(_, _, aid, _, _)| matches!(ctx.atoms.get(*aid), Some(AtomKey::Str(_))))
        .or_else(|| (!atom_pins.is_empty()).then_some(0))?;
    let (_, tag_field, tag_atom, _, _) = atom_pins.remove(tag_pos);

    let mut key_fields = Vec::new();
    let mut key_exprs_lean = Vec::new();
    let mut key_exprs_simple = Some(Vec::new());
    for (_, fid, _, lean, simp) in atom_pins {
        key_fields.push(fid);
        key_exprs_lean.push(lean);
        match (&mut key_exprs_simple, simp) {
            (Some(v), Some(s)) => v.push(s),
            _ => key_exprs_simple = None,
        }
    }
    for (_, fid, lean, simp) in other_pins {
        key_fields.push(fid);
        key_exprs_lean.push(lean);
        match (&mut key_exprs_simple, simp) {
            (Some(v), Some(s)) => v.push(s),
            _ => key_exprs_simple = None,
        }
    }
    Some((msid, tag_field, tag_atom, key_fields, key_exprs_lean, key_exprs_simple))
}

fn try_match_msg_tag_guard(
    term: &Expr,
    msg_local_ids: &HashMap<LocalId, usize>,
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Option<(usize, usize, usize, usize)> {
    let ExprKind::Builtin { op: B::Eq, args } = &*term.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let check = |field_side: &Expr, atom_side: &Expr, ctx: &mut LowerCtx<'_>| -> Option<(usize, usize, usize, usize)> {
        let ExprKind::Field { record, field } = &*field_side.kind else { return None };
        let ExprKind::Local(lid) = &*record.kind else { return None };
        let &bind_depth = msg_local_ids.get(lid)?;
        let lidx = ctx.lookup_local_index(*lid)?;
        let val_atom = extract_key_free_atom_id(atom_side, all_keys, consts, ctx)?;
        let field_atom = ctx.str_atom_id_checked(field)?;
        Some((lidx, bind_depth, field_atom, val_atom))
    };
    check(&args[0], &args[1], ctx).or_else(|| check(&args[1], &args[0], ctx))
}

fn try_match_neq_atom_guard(
    term: &Expr,
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Option<(String, Option<SimpleExpr>, usize)> {
    let (lhs, rhs) = match &*term.kind {
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => (&args[0], &args[1]),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            let ExprKind::Builtin { op: B::Eq, args: eq_args } = &*args[0].kind else { return None };
            if eq_args.len() != 2 {
                return None;
            }
            (&eq_args[0], &eq_args[1])
        }
        _ => return None,
    };
    if let Some(aid) = extract_key_free_atom_id(rhs, all_keys, consts, ctx) {
        let lean = ctx.lower_expr(lhs, false)?;
        let simp = extract_simple_expr(lhs, ctx);
        return Some((lean, simp, aid));
    }
    if let Some(aid) = extract_key_free_atom_id(lhs, all_keys, consts, ctx) {
        let lean = ctx.lower_expr(rhs, false)?;
        let simp = extract_simple_expr(rhs, ctx);
        return Some((lean, simp, aid));
    }
    None
}

fn try_match_one_shot_guard(
    term: &Expr,
    schema: &ModelSchema,
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Option<OneShotGuardCand> {
    let ExprKind::Builtin { op: B::Eq, args } = &*term.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let check = |map_side: &Expr, atom_side: &Expr, ctx: &mut LowerCtx<'_>| -> Option<OneShotGuardCand> {
        let fresh_atom = extract_key_free_atom_id(atom_side, all_keys, consts, ctx)?;
        let (mid, guard_field, key_exprs) = match_map_read(map_side, schema, ctx)?;
        let mut key_exprs_lean = Vec::with_capacity(key_exprs.len());
        let mut key_exprs_simple = Vec::with_capacity(key_exprs.len());
        for ke in &key_exprs {
            key_exprs_lean.push(ctx.lower_expr(ke, false)?);
            key_exprs_simple.push(extract_simple_expr(ke, ctx)?);
        }
        Some(OneShotGuardCand { map_id: mid, guard_field, fresh_atom, key_exprs_lean, key_exprs_simple })
    };
    check(&args[0], &args[1], ctx).or_else(|| check(&args[1], &args[0], ctx))
}

pub(super) fn match_map_read(e: &Expr, schema: &ModelSchema, ctx: &mut LowerCtx<'_>) -> Option<(usize, Option<usize>, Vec<Expr>)> {
    let (inner, field_atom) = match &*e.kind {
        ExprKind::Field { record, field } => (record, Some(ctx.str_atom_id_checked(field)?)),
        _ => (e, None),
    };
    let mut cur = inner;
    let mut rev_keys = Vec::new();
    while let ExprKind::FnApp { func, args } = &*cur.kind {
        if args.len() != 1 {
            return None;
        }
        rev_keys.push(args[0].clone());
        cur = func;
    }
    let v = variable(cur, false)?;
    let mid = schema.map_id(v)?;
    if rev_keys.len() != schema.maps[mid].key_groups.len() {
        return None;
    }
    rev_keys.reverse();
    Some((mid, field_atom, rev_keys))
}

fn map_keys_in_domain(mid: usize, key_exprs: &[Expr], schema: &ModelSchema, ctx: &LowerCtx<'_>) -> bool {
    let groups = &schema.maps[mid].key_groups;
    key_exprs.len() == groups.len()
        && key_exprs
            .iter()
            .zip(groups)
            .all(|(ke, &mask)| exact_sym_mask_of_shape(&ctx.infer_expr_shape(ke)).is_some_and(|km| (km & !mask) == 0))
}

fn emit_in_map_dom_guards(
    schema: &ModelSchema,
    map_steps: &[MapStepRaw],
    msg_steps: &[MsgStepRaw],
    ctx: &mut LowerCtx<'_>,
    items: &mut Vec<StepItemLowered>,
    in_map_doms: &mut Vec<(usize, usize, Vec<SimpleExpr>)>,
) {
    let mut seen: BTreeSet<(usize, Vec<SimpleExpr>)> = BTreeSet::new();
    let mut try_add = |mid: usize, key_exprs: &[Expr], ctx: &mut LowerCtx<'_>| {
        if !map_keys_in_domain(mid, key_exprs, schema, ctx) {
            return;
        }
        let mut leans = Vec::with_capacity(key_exprs.len());
        let mut simples = Vec::with_capacity(key_exprs.len());
        for ke in key_exprs {
            let Some(l) = ctx.lower_expr(ke, false) else { return };
            let Some(s) = extract_simple_expr(ke, ctx) else { return };
            leans.push(l);
            simples.push(s);
        }
        if seen.insert((mid, simples.clone())) {
            items.push(StepItemLowered::GuardInMapDom { map_id: mid, key_exprs_lean: leans });
            in_map_doms.push((ctx.local_depth(), mid, simples));
        }
    };

    for (mid, ms) in map_steps.iter().enumerate() {
        match ms {
            MapStepRaw::Keep => {}
            MapStepRaw::SetEntry { key_exprs, .. } | MapStepRaw::UpdateFields { key_exprs, .. } => {
                try_add(mid, key_exprs, ctx);
            }
        }
    }
    for ms in msg_steps {
        if let MsgStepRaw::AddRecord(fields) = ms {
            for (_, e) in fields {
                if let Some((mid, _, key_exprs)) = match_map_read(e, schema, ctx) {
                    try_add(mid, &key_exprs, ctx);
                }
            }
        }
    }
}

fn lower_map_step(mid: usize, raw: MapStepRaw, schema: &ModelSchema, ctx: &mut LowerCtx<'_>) -> Option<MapStepLowered> {
    match raw {
        MapStepRaw::Keep => Some(MapStepLowered::Keep),
        MapStepRaw::SetEntry { key_exprs, val_expr } => {
            if !map_keys_in_domain(mid, &key_exprs, schema, ctx) {
                return None;
            }
            let mut key_exprs_lean = Vec::with_capacity(key_exprs.len());
            let mut key_exprs_simple = Some(Vec::with_capacity(key_exprs.len()));
            for ke in &key_exprs {
                key_exprs_lean.push(ctx.lower_expr(ke, false)?);
                match (&mut key_exprs_simple, extract_simple_expr(ke, ctx)) {
                    (Some(v), Some(s)) => v.push(s),
                    _ => key_exprs_simple = None,
                }
            }
            let val_expr_lean = ctx.lower_expr(&val_expr, false)?;
            let val_expr_simple = extract_simple_expr(&val_expr, ctx);
            Some(MapStepLowered::SetEntry { key_exprs_lean, key_exprs_simple, val_expr_lean, val_expr_simple })
        }
        MapStepRaw::UpdateFields { key_exprs, updates } => {
            if !map_keys_in_domain(mid, &key_exprs, schema, ctx) {
                return None;
            }
            let mut key_exprs_lean = Vec::with_capacity(key_exprs.len());
            let mut key_exprs_simple = Some(Vec::with_capacity(key_exprs.len()));
            for ke in &key_exprs {
                key_exprs_lean.push(ctx.lower_expr(ke, false)?);
                match (&mut key_exprs_simple, extract_simple_expr(ke, ctx)) {
                    (Some(v), Some(s)) => v.push(s),
                    _ => key_exprs_simple = None,
                }
            }
            let mut lowered_updates = Vec::with_capacity(updates.len());
            for (f, ue) in &updates {
                let fid = ctx.str_atom_id_checked(f)?;
                let u_lean = ctx.lower_expr(ue, false)?;
                let u_simple = extract_simple_expr(ue, ctx);
                lowered_updates.push((fid, u_lean, u_simple));
            }
            Some(MapStepLowered::UpdateFields {
                key_exprs_lean,
                key_exprs_simple,
                updates: lowered_updates,
                prov_just: ProvUpdateJust::Untouched,
            })
        }
    }
}

fn lower_msg_step(raw: MsgStepRaw, ctx: &mut LowerCtx<'_>) -> Option<Option<RecAddLowered>> {
    match raw {
        MsgStepRaw::Keep => Some(None),
        MsgStepRaw::AddRecord(fields) => {
            let mut lowered = Vec::with_capacity(fields.len());
            for (f, e) in &fields {
                let fid = ctx.str_atom_id_checked(f)?;
                let e_lean = ctx.lower_expr(e, false)?;
                let e_simple = extract_simple_expr(e, ctx);
                lowered.push((fid, e_lean, e_simple));
            }
            Some(Some(RecAddLowered { fields: lowered, src_justs: Vec::new(), dr_justs: Vec::new() }))
        }
    }
}

fn lower_obs_spec(
    schema: &ModelSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    exprs: &[Expr],
    ctx: &mut LowerCtx<'_>,
    next_local: &mut u32,
) -> Option<ObsSpecLowered> {
    let saved_env = ctx.check_env_snapshot();
    let mut pushed = Vec::new();
    let mut items = Vec::new();
    let res: Option<ObsSpecLowered> = (|| {
        let mut forms = Vec::with_capacity(exprs.len());
        for e in exprs {
            let rw = hoist_choose_sites_in_expr(e, schema, groups, all_keys, consts, ctx, next_local, &mut pushed, &mut items, true)?;
            forms.push(ctx.lower_form(&rw, false)?);
        }
        let mut choices = Vec::new();
        for it in items {
            match it {
                StepItemLowered::Choose(site) => choices.push(site),
                _ => return None,
            }
        }
        Some(ObsSpecLowered { choices, form: fold_conj(forms) })
    })();
    for id in pushed.into_iter().rev() {
        ctx.pop_bound_local(id);
    }
    ctx.restore_check_env(saved_env);
    res
}

pub(super) fn extract_simple_expr(e: &Expr, ctx: &mut LowerCtx<'_>) -> Option<SimpleExpr> {
    match &*e.kind {
        ExprKind::Num(n) => Some(SimpleExpr::Atom(ctx.atom_id_of(AtomKey::Int(*n)))),
        ExprKind::Bool(b) => Some(SimpleExpr::Atom(ctx.atom_id_of(AtomKey::Bool(*b)))),
        ExprKind::Str(s) => Some(SimpleExpr::Atom(ctx.str_atom_id_checked(s)?)),
        ExprKind::Var(v) => Some(SimpleExpr::Var(v.idx())),
        ExprKind::Local(l) => Some(SimpleExpr::LocalVar(ctx.lookup_local_index(*l)?)),
        ExprKind::Field { record, field } => {
            let r = extract_simple_expr(record, ctx)?;
            let fid = ctx.str_atom_id_checked(field)?;
            Some(SimpleExpr::FnApp(Box::new(r), Box::new(SimpleExpr::Atom(fid))))
        }
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            let f = extract_simple_expr(func, ctx)?;
            let a = extract_simple_expr(&args[0], ctx)?;
            Some(SimpleExpr::FnApp(Box::new(f), Box::new(a)))
        }
        _ => None,
    }
}

pub(super) fn extract_key_free_atom_id(
    e: &Expr,
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Option<usize> {
    match &*e.kind {
        ExprKind::Num(n) => Some(ctx.atom_id_of(AtomKey::Int(*n))),
        ExprKind::Bool(b) => Some(ctx.atom_id_of(AtomKey::Bool(*b))),
        ExprKind::Str(s) => ctx.str_atom_id_checked(s),
        ExprKind::CfgLiteral(v) => cfg_atom_id(v, all_keys, ctx),
        ExprKind::Const(cid) => cfg_atom_id(consts.get(cid)?, all_keys, ctx),
        _ => None,
    }
}

fn cfg_atom_id(v: &CfgValue, all_keys: &MovedKeys, ctx: &mut LowerCtx<'_>) -> Option<usize> {
    match v {
        CfgValue::Int(n) => Some(ctx.atom_id_of(AtomKey::Int((*n).into()))),
        CfgValue::Bool(b) => Some(ctx.atom_id_of(AtomKey::Bool(*b))),
        CfgValue::Str(s) => {
            let a: Arc<str> = Arc::from(s.as_str());
            ctx.str_atom_id_checked(&a)
        }
        CfgValue::ModelValue(m) => {
            let a: Arc<str> = Arc::from(m.as_str());
            (!all_keys.contains_model(&a)).then(|| ctx.atom_id_of(AtomKey::Model(a)))
        }
        _ => None,
    }
}

pub(super) fn match_local_field_eq<'a>(e: &'a Expr, target: LocalId) -> Option<(Arc<str>, &'a Expr)> {
    let ExprKind::Builtin { op: B::Eq, args } = &*e.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let check = |fside: &'a Expr, rside: &'a Expr| -> Option<(Arc<str>, &'a Expr)> {
        let ExprKind::Field { record, field } = &*fside.kind else { return None };
        matches!(&*record.kind, ExprKind::Local(l) if *l == target).then(|| (field.clone(), rside))
    };
    check(&args[0], &args[1]).or_else(|| check(&args[1], &args[0]))
}

pub(super) fn match_local_field_neq_atom(
    e: &Expr,
    target: LocalId,
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Option<(Arc<str>, usize)> {
    let (lhs, rhs) = match &*e.kind {
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => (&args[0], &args[1]),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            let ExprKind::Builtin { op: B::Eq, args: eq_args } = &*args[0].kind else { return None };
            if eq_args.len() != 2 {
                return None;
            }
            (&eq_args[0], &eq_args[1])
        }
        _ => return None,
    };
    let check = |fside: &Expr, aside: &Expr, ctx: &mut LowerCtx<'_>| -> Option<(Arc<str>, usize)> {
        let ExprKind::Field { record, field } = &*fside.kind else { return None };
        if !matches!(&*record.kind, ExprKind::Local(l) if *l == target) {
            return None;
        }
        let aid = extract_key_free_atom_id(aside, all_keys, consts, ctx)?;
        Some((field.clone(), aid))
    };
    check(lhs, rhs, ctx).or_else(|| check(rhs, lhs, ctx))
}

pub(super) fn flatten_conjuncts(e: &Expr, out: &mut Vec<Expr>) {
    match &*e.kind {
        ExprKind::And(es) => {
            for x in es {
                flatten_conjuncts(x, out);
            }
        }
        _ => out.push(e.clone()),
    }
}

pub(super) fn alloc_local(next_local: &mut u32) -> LocalId {
    let id = LocalId(*next_local);
    *next_local += 1;
    id
}

pub(super) fn fold_conj(forms: Vec<String>) -> String {
    let mut it = forms.into_iter();
    let Some(first) = it.next() else {
        return "(Form.truth true)".to_string();
    };
    it.fold(first, |acc, f| format!("(Form.conj {acc} {f})"))
}
