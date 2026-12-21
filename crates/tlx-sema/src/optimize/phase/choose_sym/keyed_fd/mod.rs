//! Keyed functional-dependency `CHOOSE` symmetry built directly over `EquivRule`
//! (`KeyedChooseEquivCertificate.lean`).
//!
//! Certifies full-product symmetry for protocols where projected `CHOOSE` witnesses
//! agree on the projected value field under a decidably checked inductive functional
//! dependency (1-key, 2-key, 3-key, ... across 1D–ND maps, one-shot guards,
//! provenance maps, and derived message tags).

mod emit;
mod hoist;
mod lower;
mod schema;
mod synth;

use std::collections::{BTreeMap, HashMap};

use tlx_front::cfg::{CfgValue, Config, EffectiveConst};

use crate::hir::*;
use crate::optimize::phase::choose_sym::domain_infer::{expr_has_choose, split_branches};
use crate::optimize::phase::equiv_sym::lower::LowerCtx;
use crate::optimize::phase::equiv_sym::{validate_typed_groups, AtomKey, GroupMask};
use crate::optimize::phase::sym_norm::SymNormalizer;
use crate::optimize::phase::sym_totality::{collect_const_info, TotalityChecker};
use crate::optimize::phase::{cfg_constants_supported, max_local, Branch, CheckSpec, SymGroup, SymGroupKind};
use crate::Program;

pub(in crate::optimize::phase::choose_sym) fn certify(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    typed_groups: &[SymGroup],
) -> Option<String> {
    if !cfg_constants_supported(program, cfg) {
        return None;
    }
    let (groups, all_keys) = validate_typed_groups(typed_groups)?;
    // `KeyedChooseEquivCertificate.lean` covers Model and opaque Str scalarsets (not Int sort-separated scalarsets).
    if groups.iter().any(|g| g.kind == SymGroupKind::Int) {
        return None;
    }

    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    let initial = lower::fold_neg_int_literals(&norm.normalize(init)?);
    let next_norm = lower::fold_neg_int_literals(&norm.normalize_with_current_state(next)?);
    let owned_spec = spec.try_map(|o| norm.normalize_with_current_state(o).map(|e| lower::fold_neg_int_literals(&e)))?;
    let norm_spec = owned_spec.as_spec();

    if norm_spec.action_constraints.iter().chain(norm_spec.action_props).any(expr_has_choose) {
        return None;
    }
    if !expr_has_choose(&initial) && !expr_has_choose(&next_norm) && !norm_spec.all_state_preds().any(expr_has_choose) {
        return None;
    }

    let init_branches = split_branches(&initial)?;
    let step_branches = split_branches(&next_norm)?;
    if init_branches.is_empty() || step_branches.is_empty() {
        return None;
    }

    let const_info = collect_const_info(program, cfg);
    let empty_folds = HashMap::new();
    let mut totality = TotalityChecker::with_const_info_and_rec_ops(
        program,
        &groups,
        &all_keys,
        const_info,
        &initial,
        &next_norm,
        Some(&empty_folds),
        norm.rec_ops.clone(),
    );
    if !totality.check_all_with_spec(&initial, &next_norm, norm_spec, &[]) {
        return None;
    }
    totality.disable_choose_folds();

    let consts = cfg_const_values(program, cfg)?;
    let schema = schema::ModelSchema::infer(program, &groups, &all_keys, &consts, totality.var_shapes(), &init_branches, &step_branches)?;

    let mut next_local = norm
        .local
        .max(init_branches.iter().map(Branch::max_local).max().unwrap_or(0))
        .max(step_branches.iter().map(Branch::max_local).max().unwrap_or(0))
        .max(norm_spec.all_exprs().map(max_local).max().unwrap_or(0))
        .checked_add(1)?;

    let mut ctx = LowerCtx::new(program, &groups, &all_keys, &consts, &totality);
    ctx.enable_choose_key_free_recheck();
    let mut lowered = lower::lower_model(
        program,
        &schema,
        &groups,
        &all_keys,
        &consts,
        &init_branches,
        &step_branches,
        norm_spec,
        &mut ctx,
        &mut next_local,
    )?;

    if ctx.atoms.iter().any(|a| matches!(a, AtomKey::Decimal(_))) {
        return None;
    }

    for ms in &schema.maps {
        for &mask in &ms.key_groups {
            ctx.mark_group_used(mask);
        }
    }
    let all_mask: GroupMask = (1u16 << groups.len()) - 1;
    if ctx.used_groups != all_mask {
        return None;
    }

    let inv = synth::synthesize_inv(&schema, &mut lowered)?;
    let cert = emit::emit_cert(program, &groups, &ctx, &initial, &schema, &lowered, &inv);
    norm.attach_const_subst(cert)
}

fn cfg_const_values<'a>(program: &Program, cfg: &'a Config) -> Option<BTreeMap<ConstId, &'a CfgValue>> {
    let mut map = BTreeMap::new();
    for (ci, c) in program.consts.iter().enumerate() {
        if let Some(EffectiveConst::Value(v)) = cfg.effective_constant(&c.name) {
            map.insert(ConstId(ci as u32), v);
        }
    }
    Some(map)
}
