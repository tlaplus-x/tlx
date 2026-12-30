//! Composed Lean 4 certificate orchestration and pre-emission verification for
//! well-founded tau-confluence action prioritization × full-product or
//! constant-stabilizing subgroup symmetry (`ConfluenceSymCertificate.lean` /
//! `GeneratedConfluenceSymmetry`), covering unconstrained & constrained specs,
//! recursive 2D/3D map/record layouts, `SetUnion` + `SymMonoGuard`, and
//! sort-separated `SymGroupKind::Int` scalarsets (`CODE-08`).

mod lower;
mod output;

use std::collections::{BTreeMap, HashMap};

use tlx_front::cfg::Config;

use crate::hir::Expr;
use crate::Program;

use super::super::action_dep::{convert_action_bindings, NormalizedAction, SlotRef};
use super::super::equiv_sym::ir::{ExprId, FormId, RuleExpr, RuleForm, RuleIr};
use super::super::equiv_sym::lower::LowerCtx;
use super::super::equiv_sym::sort_check::{self, SortTy};
use super::super::equiv_sym::{self, output as sym_out, GroupInfo, GroupMask, MovedKeys};
use super::super::sym_norm::{desugar_except_at, SymNormalizer};
use super::super::sym_totality::{collect_const_info, TotalityChecker};
use super::super::{
    cfg_constants_supported_with_value_defs, CertifiedSymmetry, CheckSpec, ConstOracle, ProofCertKind, ScalarsetLayout, SymGroup,
    SymGroupKind, SymSubgroup,
};
use super::analyze::{ConfluenceAnalysis, TauNatOp};
use super::mono::SetOp;
use super::{prepare_confluence_analysis, ConfluenceActionInput, MAX_ACTIONS};

use lower::{lower_composed_model, partition_action_bindings, ComposedModel, KeyTag, MapKeyDesc, SymKey, SymMonoGuardDesc, VarLayoutDesc};

/// Certify composed well-founded tau-confluence prioritization × full-product
/// symmetry (`GeneratedConfluenceSymmetry`) for the leading `0..tau_count`
/// ground `Next` actions, supporting `Model`, `Str`, and sort-separated `Int`
/// scalarset groups on both unconstrained and constrained safety specs.
#[allow(clippy::too_many_arguments)] // mirrors the standalone symmetry + confluence certificate inputs
pub fn confluence_symmetry_certificate(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    actions: &[ConfluenceActionInput],
    tau_count: usize,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    let (group_infos, all_keys) = equiv_sym::validate_typed_groups(groups)?;
    let generators = full_product_generators(&group_infos);
    build_composed_certificate(program, cfg, init, next, actions, tau_count, spec, &group_infos, &all_keys, &generators, oracle)
}

/// Certify composed well-founded tau-confluence prioritization × constant-
/// stabilizing subgroup symmetry (`GeneratedConfluenceSymmetry`) for the leading
/// `0..tau_count` ground `Next` actions.
#[allow(clippy::too_many_arguments)] // mirrors the subgroup symmetry + confluence certificate inputs
pub fn confluence_subgroup_symmetry_certificate(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    actions: &[ConfluenceActionInput],
    tau_count: usize,
    spec: CheckSpec<'_>,
    subgroup: &SymSubgroup,
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    let (group_infos, all_keys, generators) = equiv_sym::validate_subgroup(subgroup)?;
    build_composed_certificate(program, cfg, init, next, actions, tau_count, spec, &group_infos, &all_keys, &generators, oracle)
}

fn full_product_generators(groups: &[GroupInfo]) -> Vec<Vec<Vec<usize>>> {
    let sizes: Vec<usize> = groups.iter().map(|g| g.keys.len()).collect();
    super::super::spec::full_product_generators(&sizes).expect("validated groups each have >= 2 keys")
}

#[allow(clippy::too_many_arguments)] // single shared entry point for full-product and subgroup composition
fn build_composed_certificate(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    actions: &[ConfluenceActionInput],
    tau_count: usize,
    spec: CheckSpec<'_>,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    generators: &[Vec<Vec<usize>>],
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    if tau_count == 0 || tau_count > actions.len() || actions.len() < 2 || actions.len() > MAX_ACTIONS {
        return None;
    }
    if !cfg_constants_supported_with_value_defs(program, cfg) {
        return None;
    }
    let const_bindings = equiv_sym::collect_const_bindings(program, cfg)?;

    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    norm.install_int_source_defs(groups, &const_bindings, oracle)?;
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize_with_current_state(next)?;
    let owned_spec = spec.try_map(|e| norm.normalize_with_current_state(e))?;
    let norm_spec = owned_spec.as_spec();

    let mut norm_actions = Vec::with_capacity(actions.len());
    for act in actions {
        let expr = norm.normalize_with_current_state(&act.expr)?;
        let aliases = convert_action_bindings(&act.bindings)?;
        norm_actions.push(NormalizedAction { name: act.name.clone(), expr, aliases });
    }

    let const_info = collect_const_info(program, cfg);
    let totality = TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
        program,
        groups,
        all_keys,
        const_info,
        &init_norm,
        &next_norm,
        None,
        norm.rec_ops.clone(),
        Some(generators),
        oracle,
    );
    if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &[]) {
        return None;
    }

    let has_int = groups.iter().any(|g| g.kind == SymGroupKind::Int);
    let var_layouts: Option<Vec<ScalarsetLayout>> = if has_int { Some(totality.extract_var_layouts()?) } else { None };

    let mut partitions = Vec::with_capacity(actions.len());
    for (act, norm_act) in actions.iter().zip(&norm_actions) {
        partitions.push(partition_action_bindings(&norm_act.expr, &act.bindings, groups, all_keys, var_layouts.as_deref())?);
    }

    let init_desugared = desugar_except_at(&init_norm)?;
    let next_desugared = desugar_except_at(&next_norm)?;
    let owned_spec_desugared = norm_spec.try_map(desugar_except_at)?;
    let norm_spec_desugared = owned_spec_desugared.as_spec();
    let desugared_actions: Vec<NormalizedAction> = norm_actions
        .iter()
        .map(|a| Some(NormalizedAction { name: a.name.clone(), expr: desugar_except_at(&a.expr)?, aliases: a.aliases.clone() }))
        .collect::<Option<_>>()?;

    let analysis = prepare_confluence_analysis(
        program,
        cfg,
        &init_desugared,
        &next_desugared,
        norm_spec_desugared,
        &desugared_actions,
        oracle,
        Some(all_keys),
        var_layouts.as_deref(),
    )?;
    // The installed leading `0..tau_count` actions must match the certified tau set exactly.
    if analysis.tau_original_indices.len() != tau_count || !analysis.tau_original_indices.iter().all(|&i| i < tau_count) {
        return None;
    }
    if analysis.layout.phase_count == 0 {
        return None;
    }

    let mut ctx = LowerCtx::for_subgroup(program, groups, all_keys, &const_bindings, &totality, generators, oracle);
    let model = lower_composed_model(
        &mut ctx,
        &analysis,
        &norm_actions,
        &partitions,
        &init_norm,
        norm_spec,
        groups,
        all_keys,
        var_layouts.as_deref(),
    )?;

    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }
    if !verify_composed_obligations(&ctx.ir, &analysis, &model, groups, generators) {
        return None;
    }

    // Render subgroup constant values first so every key-free atom inside
    // `ctx.lowered_consts` is interned into `ctx.atoms` before `sort_check`
    // builds its `atom_ids` map (matching `equiv_sym/output.rs`).
    let lowered_consts = ctx.lowered_consts.clone();
    let rendered_consts: Vec<String> = lowered_consts.iter().map(|c| c.to_lean(&mut |k| ctx.atom_id_of(k))).collect();
    let var_sorts = sym_out::build_var_sorts(var_layouts.as_deref(), &mut ctx)?;
    if let Some(ref vs) = var_sorts {
        if !verify_composed_model_sorts(&ctx, groups, vs, &analysis, &model) {
            return None;
        }
    }

    let open =
        output::emit_composed_lean(program, groups, generators, &mut ctx, init, &analysis, &model, &rendered_consts, var_sorts.as_deref());
    let certificate = norm.attach_const_subst(open)?;
    Some(CertifiedSymmetry { kind: ProofCertKind::ConfluenceSymmetry, certificate, var_layouts, view_layout: None })
}

// =========================================================================
// Pre-Emission Mirror of `ConfluenceSymCertificate.lean` Decidable Checks
// =========================================================================

fn invert_gen(gen: &[Vec<usize>]) -> Vec<Vec<usize>> {
    gen.iter()
        .map(|t| {
            let mut inv = vec![0usize; t.len()];
            for (src, &dst) in t.iter().enumerate() {
                inv[dst] = src;
            }
            inv
        })
        .collect()
}

fn rename_tag(p: &[Vec<usize>], tag: &KeyTag) -> KeyTag {
    (tag.0, tag.1.iter().map(|&(g, i)| (g, p[g][i])).collect())
}

fn info_is_unique(info: &[Option<KeyTag>]) -> bool {
    let mut seen: BTreeMap<&KeyTag, usize> = BTreeMap::new();
    for (idx, item) in info.iter().enumerate() {
        if let Some(tag) = item {
            if seen.insert(tag, idx).is_some() {
                return false;
            }
        }
    }
    true
}

fn info_all_sort_keys(info: &[Option<KeyTag>], groups: &[GroupInfo]) -> bool {
    let index: HashMap<&KeyTag, usize> = info.iter().enumerate().filter_map(|(i, t)| t.as_ref().map(|tag| (tag, i))).collect();
    for item in info {
        let Some((fam, ks)) = item else { continue };
        let mut tuples: Vec<Vec<SymKey>> = vec![Vec::new()];
        for &(g, _) in ks {
            let n = groups[g].keys.len();
            let mut next = Vec::with_capacity(tuples.len() * n);
            for t in &tuples {
                for ki in 0..n {
                    let mut c = t.clone();
                    c.push((g, ki));
                    next.push(c);
                }
            }
            tuples = next;
        }
        for ks_alt in tuples {
            if !index.contains_key(&(*fam, ks_alt)) {
                return false;
            }
        }
    }
    true
}

fn build_perm_map(info: &[Option<KeyTag>], p: &[Vec<usize>]) -> Option<Vec<usize>> {
    let index: HashMap<&KeyTag, usize> = info.iter().enumerate().filter_map(|(i, t)| t.as_ref().map(|tag| (tag, i))).collect();
    let mut map = Vec::with_capacity(info.len());
    for (i, item) in info.iter().enumerate() {
        match item {
            None => map.push(i),
            Some(tag) => {
                let target = rename_tag(p, tag);
                map.push(*index.get(&target)?);
            }
        }
    }
    Some(map)
}

fn ir_expr_stutter_eq(ir: &RuleIr, a: ExprId, b: ExprId) -> bool {
    match (ir.expr(a), ir.expr(b)) {
        (RuleExpr::Err, RuleExpr::Err) => true,
        (RuleExpr::Atom(i1), RuleExpr::Atom(i2)) => i1 == i2,
        (RuleExpr::Var(v1), RuleExpr::Var(v2))
        | (RuleExpr::PrimeVar(v1), RuleExpr::Var(v2))
        | (RuleExpr::Var(v1), RuleExpr::PrimeVar(v2))
        | (RuleExpr::PrimeVar(v1), RuleExpr::PrimeVar(v2)) => v1 == v2,
        (RuleExpr::LocalVar(i1), RuleExpr::LocalVar(i2)) => i1 == i2,
        (RuleExpr::GroupSet(m1), RuleExpr::GroupSet(m2)) => m1 == m2,
        (RuleExpr::SeqLit(xs1), RuleExpr::SeqLit(xs2)) | (RuleExpr::SetEnum(xs1), RuleExpr::SetEnum(xs2)) => {
            xs1.len() == xs2.len() && xs1.iter().zip(xs2).all(|(&x, &y)| ir_expr_stutter_eq(ir, x, y))
        }
        (RuleExpr::RecLit(fs1), RuleExpr::RecLit(fs2)) => {
            fs1.len() == fs2.len() && fs1.iter().zip(fs2).all(|(&(k1, e1), &(k2, e2))| k1 == k2 && ir_expr_stutter_eq(ir, e1, e2))
        }
        (RuleExpr::FnApp(f1, a1), RuleExpr::FnApp(f2, a2))
        | (RuleExpr::Cup(f1, a1), RuleExpr::Cup(f2, a2))
        | (RuleExpr::Cap(f1, a1), RuleExpr::Cap(f2, a2))
        | (RuleExpr::SetMinus(f1, a1), RuleExpr::SetMinus(f2, a2)) => ir_expr_stutter_eq(ir, *f1, *f2) && ir_expr_stutter_eq(ir, *a1, *a2),
        (RuleExpr::Domain(a1), RuleExpr::Domain(a2))
        | (RuleExpr::Card(a1), RuleExpr::Card(a2))
        | (RuleExpr::Len(a1), RuleExpr::Len(a2))
        | (RuleExpr::Head(a1), RuleExpr::Head(a2))
        | (RuleExpr::Tail(a1), RuleExpr::Tail(a2)) => ir_expr_stutter_eq(ir, *a1, *a2),
        (RuleExpr::AtomOp { id: i1, args: xs1 }, RuleExpr::AtomOp { id: i2, args: xs2 }) => {
            i1 == i2 && xs1.len() == xs2.len() && xs1.iter().zip(xs2).all(|(&x, &y)| ir_expr_stutter_eq(ir, x, y))
        }
        _ => false,
    }
}

fn ir_form_stutter_true(ir: &RuleIr, f: FormId) -> bool {
    match ir.form(f) {
        RuleForm::Truth(b) => *b,
        RuleForm::Conj(a, b) => ir_form_stutter_true(ir, *a) && ir_form_stutter_true(ir, *b),
        RuleForm::Disj(a, b) => ir_form_stutter_true(ir, *a) || ir_form_stutter_true(ir, *b),
        RuleForm::Eq(a, b) => ir_expr_stutter_eq(ir, *a, *b),
        _ => false,
    }
}

fn verify_composed_obligations(
    ir: &RuleIr,
    analysis: &ConfluenceAnalysis,
    model: &ComposedModel,
    groups: &[GroupInfo],
    generators: &[Vec<Vec<usize>>],
) -> bool {
    if !info_is_unique(&model.phase_info)
        || !info_is_unique(&model.data_info)
        || !info_is_unique(&model.nat_info)
        || !info_is_unique(&model.set_info)
        || !info_is_unique(&model.act_info)
    {
        return false;
    }
    if !info_all_sort_keys(&model.phase_info, groups)
        || !info_all_sort_keys(&model.data_info, groups)
        || !info_all_sort_keys(&model.nat_info, groups)
        || !info_all_sort_keys(&model.set_info, groups)
    {
        return false;
    }
    if !model.phase_atom_id.iter().all(|row| row.first().is_some_and(Option::is_some)) {
        return false;
    }
    let tau_count = analysis.tau_original_indices.len();
    for (t, phase_exprs) in analysis.tau_phase_exprs.iter().enumerate().take(tau_count) {
        for (i, pe) in phase_exprs.iter().enumerate() {
            if analysis.actions[t].writes_phase(i) && !pe.all_targets(&|ph| model.phase_atom_id[i].get(ph).copied().flatten().is_some()) {
                return false;
            }
        }
    }
    if !ir_form_stutter_true(ir, model.action_constraint_form.0) || !ir_form_stutter_true(ir, model.action_obs_form.0) {
        return false;
    }
    generators.iter().all(|g| check_perm_equiv(analysis, model, g))
}

struct PermMaps<'a> {
    p: &'a [Vec<usize>],
    inv: &'a [Vec<usize>],
    p_p: &'a [usize],
    p_d: &'a [usize],
    p_n: &'a [usize],
    p_s: &'a [usize],
}

fn check_var_layout_equiv(vl1: &VarLayoutDesc, vl2: &VarLayoutDesc, m: &PermMaps<'_>) -> bool {
    let perm_sr = |sr: SlotRef| match sr {
        SlotRef::Phase(i) => SlotRef::Phase(m.p_p[i]),
        SlotRef::Data(j) => SlotRef::Data(m.p_d[j]),
        SlotRef::Nat(k) => SlotRef::Nat(m.p_n[k]),
        SlotRef::Set(l) => SlotRef::Set(m.p_s[l]),
    };
    let rename_mk = |mk: MapKeyDesc, tbl: &[Vec<usize>]| match mk {
        MapKeyDesc::Key((g, i)) => MapKeyDesc::Key((g, tbl[g][i])),
        MapKeyDesc::Atom(a) => MapKeyDesc::Atom(a),
    };
    match (vl1, vl2) {
        (VarLayoutDesc::Scalar(sr1), VarLayoutDesc::Scalar(sr2)) => perm_sr(*sr1) == *sr2,
        (VarLayoutDesc::Map(es1), VarLayoutDesc::Map(es2)) => {
            es1.iter().all(|(k1, c1)| {
                let k1p = rename_mk(*k1, m.p);
                es2.iter().any(|(k2, c2)| *k2 == k1p && check_var_layout_equiv(c1, c2, m))
            }) && es2.iter().all(|(k2, c2)| {
                let k2i = rename_mk(*k2, m.inv);
                es1.iter().any(|(k1, c1)| *k1 == k2i && check_var_layout_equiv(c1, c2, m))
            })
        }
        _ => false,
    }
}

fn check_perm_equiv(analysis: &ConfluenceAnalysis, model: &ComposedModel, p: &[Vec<usize>]) -> bool {
    let inv = invert_gen(p);
    let (Some(p_p), Some(p_d), Some(p_n), Some(p_s), Some(p_a)) = (
        build_perm_map(&model.phase_info, p),
        build_perm_map(&model.data_info, p),
        build_perm_map(&model.nat_info, p),
        build_perm_map(&model.set_info, p),
        build_perm_map(&model.act_info, p),
    ) else {
        return false;
    };
    if build_perm_map(&model.act_info, &inv).is_none() {
        return false;
    }

    let maps = PermMaps { p, inv: &inv, p_p: &p_p, p_d: &p_d, p_n: &p_n, p_s: &p_s };
    if !model.var_layout.iter().all(|vl| check_var_layout_equiv(vl, vl, &maps)) {
        return false;
    }
    if !check_slots_equiv(analysis, model, &maps) {
        return false;
    }
    check_actions_and_tau_equiv(analysis, model, &maps, &p_a)
}

fn check_slots_equiv(analysis: &ConfluenceAnalysis, model: &ComposedModel, m: &PermMaps<'_>) -> bool {
    for (i, &i2) in m.p_p.iter().enumerate() {
        if model.phase_atom_id[i2] != model.phase_atom_id[i]
            || analysis.phase_rank[i2] != analysis.phase_rank[i]
            || analysis.obs.phase_class[i2] != analysis.obs.phase_class[i]
            || analysis.cons.phase_class[i2] != analysis.cons.phase_class[i]
            || analysis.act_cons.phase_class[i2] != analysis.act_cons.phase_class[i]
            || analysis.act_safe.phase_class[i2] != analysis.act_safe.phase_class[i]
        {
            return false;
        }
    }
    for (j, &j2) in m.p_d.iter().enumerate() {
        if analysis.obs.data[j2] != analysis.obs.data[j]
            || analysis.cons.data[j2] != analysis.cons.data[j]
            || analysis.act_cons.data[j2] != analysis.act_cons.data[j]
            || analysis.act_safe.data[j2] != analysis.act_safe.data[j]
        {
            return false;
        }
    }
    for (k, &k2) in m.p_n.iter().enumerate() {
        if analysis.nat_measure_kind[k2] != analysis.nat_measure_kind[k]
            || analysis.obs.nat[k2] != analysis.obs.nat[k]
            || analysis.cons.nat[k2] != analysis.cons.nat[k]
            || analysis.act_cons.nat[k2] != analysis.act_cons.nat[k]
            || analysis.act_safe.nat[k2] != analysis.act_safe.nat[k]
        {
            return false;
        }
    }
    for (l, &l2) in m.p_s.iter().enumerate() {
        if analysis.obs.set[l2] != analysis.obs.set[l]
            || analysis.obs.anti_mono_set[l2] != analysis.obs.anti_mono_set[l]
            || model.obs_set_elem_id[l2] != model.obs_set_elem_id[l]
            || analysis.cons.set[l2] != analysis.cons.set[l]
            || analysis.act_cons.set[l2] != analysis.act_cons.set[l]
            || analysis.act_safe.set[l2] != analysis.act_safe.set[l]
        {
            return false;
        }
    }
    true
}

fn check_actions_and_tau_equiv(analysis: &ConfluenceAnalysis, model: &ComposedModel, m: &PermMaps<'_>, p_a: &[usize]) -> bool {
    let tau_count = analysis.tau_original_indices.len();
    for (a, &a2) in p_a.iter().enumerate() {
        if (a2 < tau_count) != (a < tau_count)
            || model.act_witness_arity[a2] != model.act_witness_arity[a]
            || model.act_form_id[a2] != model.act_form_id[a]
            || model.act_mono_guard[a].perm(m.p_s) != model.act_mono_guard[a2]
        {
            return false;
        }
        let (rw, rw2) = (&analysis.actions[a], &analysis.actions[a2]);
        let (gs, gs2) = (&analysis.guard_summaries[a], &analysis.guard_summaries[a2]);
        let (si, si2) = (&analysis.set_infos[a], &analysis.set_infos[a2]);
        for (i, &i2) in m.p_p.iter().enumerate() {
            if rw2.reads_phase[i2] != rw.reads_phase[i]
                || rw2.writes_phase(i2) != rw.writes_phase(i)
                || rw2.phase_eq_guard(i2) != rw.phase_eq_guard(i)
                || gs2.phase_allow[i2] != gs.phase_allow[i]
            {
                return false;
            }
        }
        for (j, &j2) in m.p_d.iter().enumerate() {
            if rw2.reads_data[j2] != rw.reads_data[j] || rw2.writes_data(j2) != rw.writes_data(j) {
                return false;
            }
        }
        for (k, &k2) in m.p_n.iter().enumerate() {
            if rw2.reads_nat[k2] != rw.reads_nat[k]
                || rw2.writes_nat(k2) != rw.writes_nat(k)
                || gs2.nat_lo[k2] != gs.nat_lo[k]
                || gs2.nat_hi[k2] != gs.nat_hi[k]
            {
                return false;
            }
        }
        for (l, &l2) in m.p_s.iter().enumerate() {
            if si2.reads_set[l2] != si.reads_set[l] || si2.mono_reads_set[l2] != si.mono_reads_set[l] || si2.set_ops[l2] != si.set_ops[l] {
                return false;
            }
        }
    }
    for (t, &t2) in p_a.iter().enumerate().take(tau_count) {
        if t2 >= tau_count
            || model.tau_guard_id[t2] != model.tau_guard_id[t]
            || model.tau_mono_guard[t].perm(m.p_s) != model.tau_mono_guard[t2]
        {
            return false;
        }
        for (i, &i2) in m.p_p.iter().enumerate() {
            if analysis.tau_phase_exprs[t2][i2] != analysis.tau_phase_exprs[t][i] {
                return false;
            }
            let conds_ok = analysis.tau_phase_exprs[t][i].all_cond_ids(&|cid| {
                model.tau_cond_id[t2].get(&cid).copied().unwrap_or(0) == model.tau_cond_id[t].get(&cid).copied().unwrap_or(0)
            });
            if !conds_ok {
                return false;
            }
        }
        for (j, &j2) in m.p_d.iter().enumerate() {
            if analysis.actions[t].writes_data(j) && model.tau_data_id[t2][j2] != model.tau_data_id[t][j] {
                return false;
            }
        }
        for (k, &k2) in m.p_n.iter().enumerate() {
            if analysis.tau_nat_ops[t2][k2] != analysis.tau_nat_ops[t][k] {
                return false;
            }
            if analysis.actions[t].writes_nat(k)
                && analysis.tau_nat_ops[t][k] == TauNatOp::Other
                && model.tau_nat_id[t2][k2] != model.tau_nat_id[t][k]
            {
                return false;
            }
        }
        for (l, &l2) in m.p_s.iter().enumerate() {
            match analysis.set_infos[t].set_ops[l] {
                SetOp::Keep => {}
                SetOp::Union => {
                    if model.tau_set_add_id[t2][l2] != model.tau_set_add_id[t][l] {
                        return false;
                    }
                }
                SetOp::Other => {
                    if model.tau_set_other_id[t2][l2] != model.tau_set_other_id[t][l] {
                        return false;
                    }
                }
            }
        }
    }
    true
}

// =========================================================================
// Exact Rust Mirror of `checkConfluenceSymModelSorts` (`SymGroupKind::Int`)
// =========================================================================

fn key_sorts_of(tag: &Option<KeyTag>) -> Vec<SortTy> {
    match tag {
        None => Vec::new(),
        Some((_, ks)) => ks.iter().map(|&(g, _)| SortTy::Key(g)).collect(),
    }
}

fn check_mono_guard_sort(
    ctx: &LowerCtx<'_>,
    groups: &[GroupInfo],
    var_sorts: &[SortTy],
    model: &ComposedModel,
    env: &[SortTy],
    g: &SymMonoGuardDesc,
) -> bool {
    let consts = Some(ctx.lowered_consts.as_slice());
    match g {
        SymMonoGuardDesc::Truth => true,
        SymMonoGuardDesc::Mem { expr_id, .. } => {
            sort_check::check_expr_sort(&ctx.ir, groups, &ctx.atoms, var_sorts, consts, env, model.mono_exprs.ids[*expr_id])
        }
        SymMonoGuardDesc::Some { slot, form_id } | SymMonoGuardDesc::CardGe { slot, form_id, .. } => {
            let mut inner = Vec::with_capacity(1 + env.len());
            inner.push(model.set_elem_sorts[*slot].clone());
            inner.extend_from_slice(env);
            sort_check::check_form_sort(&ctx.ir, groups, &ctx.atoms, var_sorts, consts, &inner, model.mono_forms.ids[*form_id])
        }
        SymMonoGuardDesc::Subset { set_pred_id, .. } => {
            sort_check::check_set_pred_sort(&ctx.ir, groups, &ctx.atoms, var_sorts, consts, env, model.mono_set_preds.ids[*set_pred_id])
        }
        SymMonoGuardDesc::Conj(a, b) | SymMonoGuardDesc::Disj(a, b) => {
            check_mono_guard_sort(ctx, groups, var_sorts, model, env, a) && check_mono_guard_sort(ctx, groups, var_sorts, model, env, b)
        }
    }
}

fn verify_composed_model_sorts(
    ctx: &LowerCtx<'_>,
    groups: &[GroupInfo],
    var_sorts: &[SortTy],
    analysis: &ConfluenceAnalysis,
    model: &ComposedModel,
) -> bool {
    let consts = Some(ctx.lowered_consts.as_slice());
    let check_f = |env: &[SortTy], fid: FormId| sort_check::check_form_sort(&ctx.ir, groups, &ctx.atoms, var_sorts, consts, env, fid);
    let check_e = |env: &[SortTy], eid: ExprId| sort_check::check_expr_sort(&ctx.ir, groups, &ctx.atoms, var_sorts, consts, env, eid);

    for fid in [
        model.init_form.0,
        model.obs_form.0,
        model.init_obs_form.0,
        model.constraint_form.0,
        model.action_constraint_form.0,
        model.action_obs_form.0,
    ] {
        if !check_f(&[], fid) {
            return false;
        }
    }

    for a in 0..analysis.actions.len() {
        let mut env = model.act_witness_sorts[a].clone();
        env.extend(key_sorts_of(&model.act_info[a]));
        if !check_f(&env, model.act_forms.ids[model.act_form_id[a]])
            || !check_mono_guard_sort(ctx, groups, var_sorts, model, &env, &model.act_mono_guard[a])
        {
            return false;
        }
    }

    let tau_count = analysis.tau_original_indices.len();
    for t in 0..tau_count {
        let env = key_sorts_of(&model.act_info[t]);
        if !check_f(&env, model.tau_guard_forms.ids[model.tau_guard_id[t]])
            || !check_mono_guard_sort(ctx, groups, var_sorts, model, &env, &model.tau_mono_guard[t])
        {
            return false;
        }
        for (i, pe) in analysis.tau_phase_exprs[t].iter().enumerate() {
            if analysis.actions[t].writes_phase(i) {
                let ok = pe.all_cond_ids(&|cid| {
                    let fid_idx = model.tau_cond_id[t].get(&cid).copied().unwrap_or(0);
                    model.tau_cond_forms.ids.get(fid_idx).is_none_or(|&fid| check_f(&env, fid))
                });
                if !ok {
                    return false;
                }
            }
        }
        for j in 0..analysis.layout.data_count {
            if analysis.actions[t].writes_data(j) && !check_e(&env, model.tau_data_exprs.ids[model.tau_data_id[t][j]]) {
                return false;
            }
        }
        for k in 0..analysis.layout.nat_count {
            if analysis.actions[t].writes_nat(k)
                && analysis.tau_nat_ops[t][k] == TauNatOp::Other
                && !check_e(&env, model.tau_nat_exprs.ids[model.tau_nat_id[t][k]])
            {
                return false;
            }
        }
        for l in 0..analysis.layout.set_count {
            match analysis.set_infos[t].set_ops[l] {
                SetOp::Keep => {}
                SetOp::Union => {
                    if !check_e(&env, model.tau_set_add_exprs.ids[model.tau_set_add_id[t][l]]) {
                        return false;
                    }
                }
                SetOp::Other => {
                    if !check_e(&env, model.tau_set_other_exprs.ids[model.tau_set_other_id[t][l]]) {
                        return false;
                    }
                }
            }
        }
    }

    for l in 0..analysis.layout.set_count {
        if analysis.obs.anti_mono_set[l] {
            let mut env = vec![model.set_elem_sorts[l].clone()];
            env.extend(key_sorts_of(&model.set_info[l]));
            if !check_f(&env, model.obs_set_elem_forms.ids[model.obs_set_elem_id[l]]) {
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::{ExprKind, LocalId, OpRef, RootSymbol, Span};
    use crate::optimize::phase::equiv_sym::validate_typed_groups;
    use tlx_front::cfg::{parse_cfg, CfgValue};

    fn build_csc_actions(prog: &Program, group: &SymGroup) -> Vec<ConfluenceActionInput> {
        let def_call = |name: &str, args: Vec<Expr>| {
            let RootSymbol::Def(did) = prog.lookup_resolved_root(name).unwrap() else { unreachable!() };
            Expr::new(ExprKind::Apply { op: OpRef::Def(did), args }, Span::default())
        };
        let vals: Vec<CfgValue> = if group.kind == SymGroupKind::Model {
            group.keys.iter().map(|k| CfgValue::ModelValue(k.to_string())).collect()
        } else {
            group.keys.iter().map(|k| CfgValue::Int(k.parse().unwrap())).collect()
        };
        let lp = LocalId(900);
        let lq = LocalId(901);
        let ep = Expr::new(ExprKind::Local(lp), Span::default());
        let eq = Expr::new(ExprKind::Local(lq), Span::default());
        let mut actions = Vec::new();
        for p in &vals {
            for q in &vals {
                actions.push(ConfluenceActionInput {
                    name: "DeliverAck".into(),
                    expr: def_call("DeliverAck", vec![ep.clone(), eq.clone()]),
                    bindings: vec![(lp, p.clone()), (lq, q.clone())],
                });
            }
        }
        for p in &vals {
            actions.push(ConfluenceActionInput {
                name: "Enter".into(),
                expr: def_call("Enter", vec![ep.clone()]),
                bindings: vec![(lp, p.clone())],
            });
        }
        for p in &vals {
            actions.push(ConfluenceActionInput {
                name: "Request".into(),
                expr: def_call("Request", vec![ep.clone()]),
                bindings: vec![(lp, p.clone())],
            });
            actions.push(ConfluenceActionInput {
                name: "Exit".into(),
                expr: def_call("Exit", vec![ep.clone()]),
                bindings: vec![(lp, p.clone())],
            });
        }
        actions
    }

    fn assert_csc_stage_certifies(tag: &str, tla: &str, cfg_src: &str, group: SymGroup) {
        let dir = tlx_testkit::TempDir::with_spec(tag, tla, cfg_src);
        let prog = Program::load(&dir.join("ConstrainedSetClock.tla"), &[]).unwrap();
        let cfg = parse_cfg(cfg_src).unwrap();
        let def_call = |name: &str| {
            let RootSymbol::Def(did) = prog.lookup_resolved_root(name).unwrap() else { unreachable!() };
            Expr::new(ExprKind::Apply { op: OpRef::Def(did), args: vec![] }, Span::default())
        };
        let init = def_call("Init");
        let next = def_call("Next");
        let type_ok = def_call("TypeOK");
        let clock_bounded = def_call("ClockBounded");
        let clock_con = def_call("ClockConstraint");
        let step_con = def_call("StepConstraint");
        let spec = CheckSpec {
            invariants: &[type_ok, clock_bounded],
            init_props: &[],
            constraints: &[clock_con],
            action_constraints: &[step_con],
            action_props: &[],
        };
        let actions = build_csc_actions(&prog, &group);

        let (group_infos, all_keys) = validate_typed_groups(std::slice::from_ref(&group)).expect("validate_typed_groups");
        let generators = full_product_generators(&group_infos);
        let const_bindings = equiv_sym::collect_const_bindings(&prog, &cfg).expect("const_bindings");
        let mut norm = SymNormalizer::for_equiv_with_config(&prog, &cfg);
        norm.install_int_source_defs(&group_infos, &const_bindings, None).expect("install_int_source_defs");
        let init_norm = norm.normalize(&init).expect("init_norm");
        let next_norm = norm.normalize_with_current_state(&next).expect("next_norm");
        let owned_spec = spec.try_map(|e| norm.normalize_with_current_state(e)).expect("owned_spec");
        let norm_spec = owned_spec.as_spec();
        let norm_actions: Vec<_> = actions
            .iter()
            .map(|act| NormalizedAction {
                name: act.name.clone(),
                expr: norm.normalize_with_current_state(&act.expr).expect("act_norm"),
                aliases: convert_action_bindings(&act.bindings).expect("aliases"),
            })
            .collect();
        let const_info = collect_const_info(&prog, &cfg);
        let totality = TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
            &prog,
            &group_infos,
            &all_keys,
            const_info,
            &init_norm,
            &next_norm,
            None,
            norm.rec_ops.clone(),
            Some(&generators),
            None,
        );
        assert!(totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &[]), "{tag}: totality");
        let var_layouts = (group.kind == SymGroupKind::Int).then(|| totality.extract_var_layouts().expect("var_layouts"));
        let partitions: Vec<_> = actions
            .iter()
            .zip(&norm_actions)
            .map(|(act, na)| {
                partition_action_bindings(&na.expr, &act.bindings, &group_infos, &all_keys, var_layouts.as_deref()).expect("partition")
            })
            .collect();
        let init_d = desugar_except_at(&init_norm).expect("init_desugared");
        let next_d = desugar_except_at(&next_norm).expect("next_desugared");
        let owned_spec_d = norm_spec.try_map(desugar_except_at).expect("spec_d");
        let desugared_actions: Vec<_> = norm_actions
            .iter()
            .map(|a| NormalizedAction {
                name: a.name.clone(),
                expr: desugar_except_at(&a.expr).expect("act_d"),
                aliases: a.aliases.clone(),
            })
            .collect();
        let analysis = prepare_confluence_analysis(
            &prog,
            &cfg,
            &init_d,
            &next_d,
            owned_spec_d.as_spec(),
            &desugared_actions,
            None,
            Some(&all_keys),
            var_layouts.as_deref(),
        )
        .expect("prepare_confluence_analysis");
        assert_eq!(analysis.tau_original_indices.len(), 12, "{tag}: tau count");
        let mut ctx = LowerCtx::for_subgroup(&prog, &group_infos, &all_keys, &const_bindings, &totality, &generators, None);
        let model = lower_composed_model(
            &mut ctx,
            &analysis,
            &norm_actions,
            &partitions,
            &init_norm,
            norm_spec,
            &group_infos,
            &all_keys,
            var_layouts.as_deref(),
        )
        .expect("lower_composed_model");
        assert_eq!(ctx.used_groups, 1, "{tag}: used_groups");
        assert!(verify_composed_obligations(&ctx.ir, &analysis, &model, &group_infos, &generators), "{tag}: verify_composed_obligations");
        let lowered_consts = ctx.lowered_consts.clone();
        let _: Vec<String> = lowered_consts.iter().map(|c| c.to_lean(&mut |k| ctx.atom_id_of(k))).collect();
        let var_sorts = sym_out::build_var_sorts(var_layouts.as_deref(), &mut ctx).expect("build_var_sorts");
        if let Some(ref vs) = var_sorts {
            assert!(verify_composed_model_sorts(&ctx, &group_infos, vs, &analysis, &model), "{tag}: verify_composed_model_sorts");
        }
        assert!(
            confluence_symmetry_certificate(&prog, &cfg, &init, &next, &actions, 12, spec, &[group], None).is_some(),
            "{tag}: full certificate"
        );
    }

    #[test]
    fn constrained_set_clock_stages_certify_for_model_and_int_groups() {
        let tla = include_str!("../../../../../../../proofs/confluence/ConstrainedSetClock.tla");
        let mk_cfg = |proc_set: &str| {
            format!(
                "CONSTANTS\n  Proc = {proc_set}\n  MaxClock = 1\nINIT Init\nNEXT Next\nCONSTRAINT ClockConstraint\nACTION_CONSTRAINT StepConstraint\nPROPERTY StepProp\nINVARIANTS\n  TypeOK\n  ClockBounded\nCHECK_DEADLOCK FALSE\n"
            )
        };
        for (tag, proc_set, group) in [
            ("csc-model", "{p1, p2, p3}", SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()])),
            ("csc-int-1based", "{1, 2, 3}", SymGroup::int(vec![1, 2, 3])),
            ("csc-int-0based", "{0, 1, 2}", SymGroup::int(vec![0, 1, 2])),
            ("csc-int-10based", "{10, 11, 12}", SymGroup::int(vec![10, 11, 12])),
        ] {
            assert_csc_stage_certifies(tag, tla, &mk_cfg(proc_set), group);
        }
    }
}
