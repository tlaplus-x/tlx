//! HIR seed, step-case, witness-bound, and state/action observation lowering
//! into the composed `FieldSymRule` Lean IR.
//!
//! Shares `Reads`, `extract_seed`, `plan_step_cases`, `is_managed_assignment`,
//! `validate_liveness`, and the expression/observation/action walkers with
//! `liveness/lean/`.

use std::collections::{BTreeMap, BTreeSet};

use crate::{builtins::Builtin as B, hir::*, Program};

use super::super::super::{
    collect_unchanged_excluding,
    domain::Atom,
    equiv_sym::{
        classify_key_set_for_int_group, fold_form_conj, lower::LowerCtx, output as equiv_out, AtomKey, ConstOracle, GroupInfo, GroupMask,
        MovedKeys,
    },
    spec::ScalarsetLayout,
    sym_totality::{self, Shape},
    Branch, CheckSpec, OpenCert,
};
use super::super::lean::{
    extract_seed, is_managed_assignment,
    leaves::{
        replace_indexed_arg, walk_action_expr, walk_managed_expr, walk_obs_expr, ActionExprHandler, ManagedExprHandler, ObsLeafHandler,
    },
    plan_step_cases, validate_liveness, Reads,
};
use super::super::{Analysis, Control, ObsContext, Slot};
use super::output::{self, RenderSpec};
use super::{SeedData, StepCase};

const MAX_CASES: usize = 128;

/// Prepared `FieldSymRule.Model` stage body and metadata shared by standalone
/// `GeneratedFieldSymmetry` and `GeneratedSequentialSymmetry`.
pub(in crate::optimize::phase) struct PreparedFieldSymStage {
    pub(in crate::optimize::phase) body: String,
    pub(in crate::optimize::phase) case_branches: Vec<usize>,
    pub(in crate::optimize::phase) branch_count: usize,
    pub(in crate::optimize::phase) constrained: bool,
}

#[allow(clippy::too_many_arguments)]
pub(in crate::optimize::phase) fn prepare_field_sym_stage(
    program: &Program,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    const_bindings: &BTreeMap<ConstId, &tlx_front::cfg::CfgValue>,
    totality: &sym_totality::TotalityChecker<'_>,
    a: &Analysis<'_>,
    installed_sentinels: &BTreeMap<Slot, Expr>,
    initial: &[Branch],
    steps: &[Branch],
    spec: CheckSpec<'_>,
    orig_init: &Expr,
    oracle: Option<&dyn ConstOracle>,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> Option<PreparedFieldSymStage> {
    let fields: Vec<Slot> = a.data_slots();
    let phases: Vec<Atom> = a.phases.iter().cloned().collect();
    if fields.is_empty() || phases.is_empty() || a.keys.is_some_and(|ks| ks.len() > 256) {
        return None;
    }

    let ctrl_shape = totality.var_shapes().get(a.control.var().idx())?;
    let control_int_group = match ctrl_shape {
        Shape::Func { dom, .. } => match &**dom {
            Shape::IntKey { groups: mask } if mask.count_ones() == 1 => Some(mask.trailing_zeros() as usize),
            _ => None,
        },
        _ => None,
    };
    let phase_shape = match &a.control {
        Control::Var { .. } => match ctrl_shape {
            Shape::Func { range, .. } if a.keys.is_some() => &**range,
            other => other,
        },
        Control::RecordField { field, .. } => {
            let rec = match ctrl_shape {
                Shape::Func { range, .. } if a.keys.is_some() => &**range,
                other => other,
            };
            match rec {
                Shape::Record(fs) => fs.get(field)?,
                _ => return None,
            }
        }
    };
    if !totality.is_shape_key_free(phase_shape) {
        return None;
    }

    let mut ctx = LowerCtx::new_with_oracle(program, groups, all_keys, const_bindings, totality, oracle);

    // Phases must be key-free atoms so `phaseVal` is invariant under `GroupPerm`.
    let mut phase_atom_ids = Vec::with_capacity(phases.len());
    for p in &phases {
        let ak = AtomKey::from_key_free_atom(p, all_keys)?;
        phase_atom_ids.push(ctx.atom_id_of(ak));
    }

    // Classify the control/map key set into `(fixed_atom_ids, key_mask)`.
    let (is_keyed, fixed_atom_ids, key_mask, default_key_lean) = match a.keys {
        None => {
            let dummy_id = ctx.atom_id_of(AtomKey::Bool(false));
            (false, vec![dummy_id], 0u16, "Sum.inl ⟨0, by decide⟩".to_string())
        }
        Some(ks) => {
            let (sym_groups, fixed_atoms) = classify_key_set_for_int_group(ks, groups, all_keys, control_int_group)?;
            let mut mask: GroupMask = 0;
            for &gi in &sym_groups {
                mask |= 1u16 << gi;
            }
            let mut fixed_ids = Vec::with_capacity(fixed_atoms.len());
            for k in &fixed_atoms {
                let ak = AtomKey::from_key_free_atom(k, all_keys)?;
                fixed_ids.push(ctx.atom_id_of(ak));
            }
            if mask != 0 {
                ctx.mark_group_used(mask);
            }
            let default_key = if !fixed_ids.is_empty() {
                "Sum.inl ⟨0, by decide⟩".to_string()
            } else {
                let first_g = *sym_groups.first()?;
                format!("Sum.inr ⟨⟨⟨{first_g}, by decide⟩, ⟨0, by decide⟩⟩, by decide⟩")
            };
            (true, fixed_ids, mask, default_key)
        }
    };

    // Lower sentinel expressions as closed key-free `Expr d Empty`.
    let avoid_keys = all_keys.all_names();
    let fallback_atom_id = ctx.atom_id_of(AtomKey::Bool(false));
    let fallback_expr = format!("(Expr.atom {fallback_atom_id})");
    let mut sentinel_exprs = Vec::with_capacity(fields.len());
    for slot in &fields {
        let is_dead_somewhere = a.live.get(slot).is_some_and(|ps| ps.len() < phases.len());
        let sentinel = match installed_sentinels.get(slot) {
            Some(s) => s.clone(),
            None => a.sentinel_for_slot(slot, initial, Some(&avoid_keys), Some(&all_keys.int), orig_init.span)?,
        };
        match ctx.lower_empty_var_expr(&sentinel) {
            Some(expr) => sentinel_exprs.push(expr),
            None if !is_dead_somewhere => sentinel_exprs.push(fallback_expr.clone()),
            None => return None,
        }
    }

    // Lower Init seeds.
    let mut seeds = Vec::with_capacity(initial.len());
    for b in initial {
        seeds.push(lower_seed(&mut ctx, a, &fields, &phases, b)?);
    }

    // Lower Next step cases.
    let mut cases = Vec::new();
    for (bi, b) in steps.iter().enumerate() {
        cases.extend(lower_step_cases(&mut ctx, a, &fields, &phases, bi, b, &fallback_expr)?);
        if cases.len() > MAX_CASES {
            return None;
        }
    }
    if seeds.is_empty() || cases.is_empty() {
        return None;
    }

    // Lower observations, init props, constraints, and action checks while
    // populating the `observed` matrix through the shared `Analysis` walkers.
    let mut observed = vec![vec![false; fields.len()]; phases.len()];
    let root_ctx = ObsContext::all(a.phases, a.keys.is_some());
    let obs_form = lower_state_preds(&mut ctx, a, &fields, &phases, spec.invariants, &root_ctx, &mut observed)?;
    let init_obs_form = lower_state_preds(&mut ctx, a, &fields, &phases, spec.init_props, &root_ctx, &mut observed)?;
    let constraint_form = lower_state_preds(&mut ctx, a, &fields, &phases, spec.constraints, &root_ctx, &mut observed)?;
    let action_constraint_form = lower_action_preds(&mut ctx, a, &fields, spec.action_constraints, &mut observed)?;
    let action_obs_form = lower_action_preds(&mut ctx, a, &fields, spec.action_props, &mut observed)?;

    // Validate all four FieldRule liveness conditions before rendering Lean.
    validate_liveness(a, &fields, &phases, &cases, &observed)?;

    // Require every symmetric group in the product to be referenced by the spec.
    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    // Map `VarRole` for every program variable.
    let mut core_count = 0usize;
    let mut var_roles = Vec::with_capacity(program.vars.len());
    let ctrl_field_atom = match &a.control {
        Control::RecordField { field, .. } => {
            if all_keys.contains_str(field) {
                return None;
            }
            Some(ctx.atom_id_of(AtomKey::Str(field.clone())))
        }
        Control::Var { .. } => None,
    };
    let mut rec_field_atoms = Vec::with_capacity(fields.len());
    for s in &fields {
        match s {
            Slot::RecordField(f) => {
                if all_keys.contains_str(f) {
                    return None;
                }
                rec_field_atoms.push(ctx.atom_id_of(AtomKey::Str(f.clone())));
            }
            Slot::CompanionVar(_) => rec_field_atoms.push(0),
        }
    }
    for i in 0..program.vars.len() {
        let vid = VarId(i as u32);
        let role = match &a.control {
            Control::RecordField { var, .. } if *var == vid => {
                let cfa = ctrl_field_atom.unwrap();
                format!("VarRole.recordMap {is_keyed} {cfa} recordFieldAtom")
            }
            Control::Var { var } if *var == vid => format!("VarRole.controlVar {is_keyed}"),
            Control::Var { .. } if a.is_projected_var(vid) => {
                let fi = fields.iter().position(|s| matches!(s, Slot::CompanionVar(v) if *v == vid))?;
                format!("VarRole.companionVar {is_keyed} ⟨{fi}, by decide⟩")
            }
            _ => {
                let ci = core_count;
                core_count += 1;
                format!("VarRole.core ⟨{ci}, by decide⟩")
            }
        };
        var_roles.push(role);
    }

    let branch_count = seeds.len().max(cases.len());
    let var_sorts = equiv_out::build_var_sorts(var_layouts, &mut ctx)?;
    let case_branches: Vec<usize> = cases.iter().map(|c| c.branch).collect();
    let constrained = spec.is_constrained();
    let body = output::render_body(&RenderSpec {
        program,
        groups,
        ctx: &ctx,
        orig_init,
        analysis: a,
        fields: &fields,
        phases: &phases,
        phase_atom_ids: &phase_atom_ids,
        fixed_atom_ids: &fixed_atom_ids,
        key_mask,
        default_key_lean: &default_key_lean,
        is_keyed,
        core_count,
        var_roles: &var_roles,
        rec_field_atoms: &rec_field_atoms,
        sentinel_exprs: &sentinel_exprs,
        branch_count,
        seeds: &seeds,
        cases: &cases,
        observed: &observed,
        obs_form: &obs_form,
        init_obs_form: &init_obs_form,
        constraint_form: &constraint_form,
        action_constraint_form: &action_constraint_form,
        action_obs_form: &action_obs_form,
        fallback_expr: &fallback_expr,
        constrained,
        var_sorts: var_sorts.as_deref(),
    });
    Some(PreparedFieldSymStage { body, case_branches, branch_count, constrained })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_composed(
    program: &Program,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    const_bindings: &BTreeMap<ConstId, &tlx_front::cfg::CfgValue>,
    totality: &sym_totality::TotalityChecker<'_>,
    a: &Analysis<'_>,
    installed_sentinels: &BTreeMap<Slot, Expr>,
    initial: &[Branch],
    steps: &[Branch],
    spec: CheckSpec<'_>,
    orig_init: &Expr,
    oracle: Option<&dyn ConstOracle>,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> Option<OpenCert> {
    let stage = prepare_field_sym_stage(
        program,
        groups,
        all_keys,
        const_bindings,
        totality,
        a,
        installed_sentinels,
        initial,
        steps,
        spec,
        orig_init,
        oracle,
        var_layouts,
    )?;
    let mut out = String::from(include_str!("../../../FieldCertificate.lean"));
    out.push_str(include_str!("../../../EquivSymCertificate.lean"));
    out.push_str(include_str!("../../../OrbitQuotient.lean"));
    out.push_str(include_str!("../../../FieldSymCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedFieldSymmetry\n");
    out.push_str(
        "open TlxOptimization FieldRule EquivRule FieldSymRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );
    out.push_str(&stage.body);
    Some(OpenCert::composed(out, "GeneratedFieldSymmetry", stage.constrained, "field", "fieldProject", "(model sem).FState", "FieldOrbit"))
}

/// Preserving leaf handler for `FieldSymRule`: keeps managed AST nodes intact
/// while substituting cleaned index subexpressions back in place.
struct PreserveHandler;

impl ManagedExprHandler for PreserveHandler {
    fn fixed_domain(&mut self, e: &Expr) -> Option<Expr> {
        Some(e.clone())
    }
    fn control_read(&mut self, e: &Expr, index: Option<Expr>, _actor_read: bool) -> Option<Expr> {
        Some(replace_indexed_arg(e, index))
    }
    fn slot_read(&mut self, e: &Expr, _field: usize, index: Option<Expr>, _actor_read: bool) -> Option<Expr> {
        Some(replace_indexed_arg(e, index))
    }
    fn control_map(&mut self, e: &Expr) -> Option<Expr> {
        Some(e.clone())
    }
}

impl ObsLeafHandler for PreserveHandler {
    fn fixed_domain(&mut self, e: &Expr) -> Option<Expr> {
        Some(e.clone())
    }
    fn control_read(&mut self, e: &Expr, index: Option<Expr>) -> Option<Expr> {
        Some(replace_indexed_arg(e, index))
    }
    fn slot_read(&mut self, e: &Expr, _field: usize, index: Option<Expr>, _allowed: &BTreeSet<Atom>) -> Option<Expr> {
        Some(replace_indexed_arg(e, index))
    }
    fn bare_control_var(&mut self, e: &Expr) -> Option<Expr> {
        Some(e.clone())
    }
}

impl ActionExprHandler for PreserveHandler {
    fn slot_read(&mut self, e: &Expr, _field: Option<usize>, key: Option<Expr>, _primed: bool, _key_scope: bool) -> Option<Expr> {
        Some(replace_indexed_arg(e, key))
    }
    fn fixed_domain(&mut self, e: &Expr) -> Option<Expr> {
        Some(e.clone())
    }
    fn control_map(&mut self, e: &Expr, _ambient: bool) -> Option<Expr> {
        Some(e.clone())
    }
}

fn clean_expr(a: &Analysis<'_>, fields: &[Slot], e: &Expr, allow_managed: bool, actor: Option<LocalId>, reads: &mut Reads) -> Option<Expr> {
    walk_managed_expr(a, fields, e, allow_managed, actor, reads, &mut PreserveHandler)
}

fn clean_bounds(
    a: &Analysis<'_>,
    fields: &[Slot],
    bounds: &[Bound],
    allow_managed: bool,
    actor: Option<LocalId>,
    reads: &mut Reads,
) -> Option<Vec<Bound>> {
    let mut cleaned = Vec::with_capacity(bounds.len());
    for bd in bounds {
        let BoundVars::Many(ids) = &bd.vars else { return None };
        let only_actor = actor.is_some() && ids.iter().all(|id| Some(*id) == actor);
        let set = if only_actor { bd.set.clone() } else { clean_expr(a, fields, &bd.set, allow_managed, actor, reads)? };
        cleaned.push(Bound { vars: bd.vars.clone(), set });
    }
    Some(cleaned)
}

fn lower_seed(ctx: &mut LowerCtx<'_>, a: &Analysis<'_>, fields: &[Slot], phases: &[Atom], b: &Branch) -> Option<SeedData> {
    let mut reads = Reads::new(fields.len());
    let cleaned_bounds = clean_bounds(a, fields, &b.bounds, false, None, &mut reads)?;
    ctx.with_scope(|scope| {
        let bounds = scope.lower_witness_bounds(&cleaned_bounds, false, None)?;
        let extracted = extract_seed(a, fields, phases, b)?;
        let mut values = Vec::with_capacity(extracted.values.len());
        for fv in &extracted.values {
            let lowered = scope.with_scope(|inner| {
                if let Some((kid, kset)) = &fv.key_bound {
                    inner.bind_local(*kid, Some(kset));
                } else {
                    inner.push_temp();
                }
                inner.lower_expr(&fv.expr, false)
            })?;
            values.push(lowered);
        }

        let mut forms = Vec::new();
        for term in &b.terms {
            if is_managed_assignment(a, term, false) {
                continue;
            }
            let cleaned = clean_expr(a, fields, term, false, None, &mut reads)?;
            forms.push(scope.lower_form(&cleaned, false)?);
        }
        Some(SeedData { bounds, guard: fold_form_conj(forms), phase: extracted.phase, values })
    })
}

fn lower_step_cases(
    ctx: &mut LowerCtx<'_>,
    a: &Analysis<'_>,
    fields: &[Slot],
    phases: &[Atom],
    branch_idx: usize,
    b: &Branch,
    fallback_expr: &str,
) -> Option<Vec<StepCase>> {
    let plan = plan_step_cases(a, phases, b)?;
    // Locate the actor's bound set expression if keyed with an explicit actor.
    let actor_set = if let Some(actor_id) = plan.transfer.actor {
        let keys = a.keys?;
        let mut found = None;
        for bound in &b.bounds {
            if let BoundVars::Many(ids) = &bound.vars {
                if ids.contains(&actor_id) {
                    if a.domains.exact_set(&bound.set).as_ref() != Some(keys) {
                        return None;
                    }
                    found = Some(&bound.set);
                    break;
                }
            }
        }
        Some(found?)
    } else {
        None
    };

    let mut out = Vec::with_capacity(plan.pairs.len());
    for (source, target) in plan.pairs {
        let mut reads = Reads::new(fields.len());
        let cleaned_bounds = clean_bounds(a, fields, &b.bounds, true, plan.transfer.actor, &mut reads)?;
        let case = ctx.with_scope(|scope| {
            if let Some(actor_id) = plan.transfer.actor {
                scope.bind_local(actor_id, actor_set);
            }
            let bounds = scope.lower_witness_bounds(&cleaned_bounds, true, plan.transfer.actor)?;
            let mut guard_forms = Vec::new();
            for term in &b.terms {
                if a.guard(term, plan.transfer.actor).is_some() {
                    continue;
                }
                if is_managed_assignment(a, term, true) {
                    continue;
                }
                if let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind {
                    if args.len() != 1 {
                        return None;
                    }
                    let mut retained = Vec::new();
                    collect_unchanged_excluding(&args[0], &mut |v| a.is_control_or_projected_var(v), &mut retained)?;
                    for v_expr in retained {
                        let frame = Expr::new(ExprKind::Builtin { op: B::Unchanged, args: vec![v_expr] }, term.span);
                        guard_forms.push(scope.lower_form(&frame, true)?);
                    }
                    continue;
                }
                let cleaned = clean_expr(a, fields, term, true, plan.transfer.actor, &mut reads)?;
                guard_forms.push(scope.lower_form(&cleaned, true)?);
            }
            let mut writes = vec![false; fields.len()];
            let mut values = Vec::with_capacity(fields.len());
            for (f, slot) in fields.iter().enumerate() {
                if let Some(rhs) = plan.transfer.writes.get(slot) {
                    let cleaned = clean_expr(a, fields, rhs, true, plan.transfer.actor, &mut reads)?;
                    values.push(scope.lower_expr(&cleaned, true)?);
                    writes[f] = true;
                } else {
                    values.push(fallback_expr.to_string());
                }
            }
            Some(StepCase {
                branch: branch_idx,
                source,
                target,
                has_actor: plan.transfer.actor.is_some(),
                reads,
                writes,
                bounds,
                guard: fold_form_conj(guard_forms),
                values,
            })
        })?;
        out.push(case);
    }
    Some(out)
}

fn lower_state_preds(
    ctx: &mut LowerCtx<'_>,
    a: &Analysis<'_>,
    fields: &[Slot],
    phases: &[Atom],
    preds: &[Expr],
    root_ctx: &ObsContext,
    observed: &mut [Vec<bool>],
) -> Option<String> {
    let mut forms = Vec::with_capacity(preds.len());
    for p in preds {
        let cleaned = walk_obs_expr(a, fields, phases, p, root_ctx, observed, &mut PreserveHandler)?;
        forms.push(ctx.lower_form(&cleaned, false)?);
    }
    Some(fold_form_conj(forms))
}

fn lower_action_preds(
    ctx: &mut LowerCtx<'_>,
    a: &Analysis<'_>,
    fields: &[Slot],
    preds: &[Expr],
    observed: &mut [Vec<bool>],
) -> Option<String> {
    let mut forms = Vec::with_capacity(preds.len());
    for p in preds {
        let cleaned = walk_action_expr(a, fields, p, observed, false, &mut PreserveHandler)?;
        forms.push(ctx.lower_action_pred(&cleaned)?);
    }
    Some(fold_form_conj(forms))
}
