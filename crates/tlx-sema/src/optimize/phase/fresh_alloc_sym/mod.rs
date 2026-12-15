//! Injective-memo fresh-slot allocator `CHOOSE` orbit symmetry and optional
//! inductively reconstructible tuple `VIEW` quotient (`FreshAllocSymCertificate.lean`).
//!
//! Reuses `EquivRule` (`LowerCtx::for_subgroup`) and `SubgroupSymRule` directly
//! with zero parallel expression/formula AST.

mod emit;
mod lower;
mod schema;
mod validate;

use std::collections::HashMap;

use tlx_front::cfg::Config;

use crate::hir::*;
use crate::optimize::phase::choose_sym::expr_has_choose;
use crate::optimize::phase::equiv_sym::lower::LowerCtx;
use crate::optimize::phase::equiv_sym::{collect_const_bindings, validate_subgroup, AtomKey, ConstOracle, GroupInfo, GroupMask, MovedKeys};
use crate::optimize::phase::sym_norm::SymNormalizer;
use crate::optimize::phase::sym_totality::{collect_const_info, TotalityChecker};
use crate::optimize::phase::{cfg_constants_supported_with_value_defs, CheckSpec, SymGroup, SymGroupKind, SymSubgroup};
use crate::Program;

fn full_sym_subgroup(groups: &[SymGroup]) -> Option<SymSubgroup> {
    if groups.is_empty() {
        return None;
    }
    let id_tables: Vec<Vec<usize>> = groups.iter().map(|g| (0..g.keys.len()).collect()).collect();
    let mut generators = Vec::new();
    for (gi, g) in groups.iter().enumerate() {
        let n = g.keys.len();
        if n < 2 {
            return None;
        }
        let mut swap = id_tables.clone();
        swap[gi].swap(0, 1);
        generators.push(swap);
        if n >= 3 {
            let mut cycle = id_tables.clone();
            let mut cyc: Vec<usize> = (1..n).collect();
            cyc.push(0);
            cycle[gi] = cyc;
            generators.push(cycle);
        }
    }
    Some(SymSubgroup { groups: groups.to_vec(), generators })
}

/// Generate a connected `GeneratedFreshAllocSymmetry` Lean certificate for a
/// full product of `Model` / `Str` permutation groups (with optional omitting
/// tuple `VIEW` given by `retained_vars`).
#[allow(clippy::too_many_arguments)]
pub fn fresh_alloc_symmetry_certificate_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    retained_vars: Option<&[VarId]>,
    oracle: Option<&dyn ConstOracle>,
) -> Option<String> {
    let sg = full_sym_subgroup(groups)?;
    fresh_alloc_subgroup_symmetry_certificate_with_spec(program, cfg, init, next, spec, &sg, retained_vars, oracle)
}

/// Generate a connected `GeneratedFreshAllocSymmetry` Lean certificate for a
/// constant-stabilizing subgroup `G <= prod_i Sym(S_i)` containing full
/// `Permutations(K)` on the allocator sort `K` (with optional omitting tuple
/// `VIEW` given by `retained_vars`).
#[allow(clippy::too_many_arguments)]
pub fn fresh_alloc_subgroup_symmetry_certificate_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    subgroup: &SymSubgroup,
    retained_vars: Option<&[VarId]>,
    oracle: Option<&dyn ConstOracle>,
) -> Option<String> {
    if !cfg_constants_supported_with_value_defs(program, cfg) {
        return None;
    }
    let (groups, all_keys, generators) = validate_subgroup(subgroup)?;
    if groups.iter().any(|g| g.kind == SymGroupKind::Int) {
        return None;
    }
    let const_bindings = collect_const_bindings(program, cfg)?;
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize_with_current_state(next)?;
    let owned_spec = spec.try_map(|e| norm.normalize_with_current_state(e))?;
    let norm_spec = owned_spec.as_spec();

    if !expr_has_choose(&next_norm) {
        return None;
    }

    let init_branches = lower::split_action_branches(&init_norm)?;
    let step_branches = lower::split_action_branches(&next_norm)?;

    let mut init_var_exprs = Vec::with_capacity(init_branches.len());
    for ib in &init_branches {
        let (inits, _) = schema::partition_init_conjuncts(&ib.conjuncts, program.vars.len())?;
        init_var_exprs.push(inits);
    }

    let candidates =
        schema::infer_candidate_schemas(program, &groups, &all_keys, &const_bindings, &generators, &init_var_exprs, retained_vars);
    if candidates.is_empty() {
        return None;
    }

    let omitted: Vec<VarId> = match retained_vars {
        None => Vec::new(),
        Some(rv) => (0..program.vars.len()).map(|i| VarId(i as u32)).filter(|v| !rv.contains(v)).collect(),
    };

    let const_info = collect_const_info(program, cfg);
    let empty_folds = HashMap::new();
    let mut totality = TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
        program,
        &groups,
        &all_keys,
        const_info,
        &init_norm,
        &next_norm,
        Some(&empty_folds),
        norm.rec_ops.clone(),
        Some(&generators),
        oracle,
    );
    if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &omitted) {
        return None;
    }
    totality.disable_choose_folds();

    for cand in &candidates {
        if let Some(cert) = try_certify_schema(
            program,
            cand,
            &groups,
            &all_keys,
            &const_bindings,
            &generators,
            &totality,
            &init_norm,
            &init_branches,
            &step_branches,
            norm_spec,
            oracle,
            norm.local,
            &norm,
        ) {
            return Some(cert);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_certify_schema(
    program: &Program,
    schema: &schema::FreshAllocSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    const_bindings: &std::collections::BTreeMap<ConstId, &tlx_front::cfg::CfgValue>,
    generators: &[Vec<Vec<usize>>],
    totality: &TotalityChecker<'_>,
    init_norm: &Expr,
    init_branches: &[lower::RawBranch],
    step_branches: &[lower::RawBranch],
    norm_spec: CheckSpec<'_>,
    oracle: Option<&dyn ConstOracle>,
    base_local: u32,
    norm: &SymNormalizer<'_>,
) -> Option<String> {
    let mut ctx = LowerCtx::for_subgroup(program, groups, all_keys, const_bindings, totality, generators, oracle);
    ctx.enable_choose_key_free_recheck();

    let lowered = lower::lower_model(
        program,
        schema,
        groups,
        all_keys,
        const_bindings,
        init_branches,
        step_branches,
        norm_spec,
        &mut ctx,
        base_local,
    )?;

    if ctx.atoms.iter().any(|a| matches!(a, AtomKey::Decimal(_))) {
        return None;
    }

    // Mark sorts used in schema so every sort in the product is genuinely referenced.
    ctx.mark_group_used(1u16 << schema.g_alloc);
    for md in &schema.map_defaults {
        if let Some(g_o) = md.outer_sort {
            ctx.mark_group_used(1u16 << g_o);
        }
    }
    for ef in &schema.elem_fixed_vars {
        if let Some(g_o) = ef.outer_sort {
            ctx.mark_group_used(1u16 << g_o);
        }
    }
    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    if !validate::validate_model(schema, groups, all_keys, const_bindings, &ctx.lowered_consts, &lowered, norm_spec) {
        return None;
    }

    let open = emit::emit_cert(program, groups, generators, &mut ctx, init_norm, schema, &lowered);
    norm.attach_const_subst(open)
}
