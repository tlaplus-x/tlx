//! Composed Lean 4 certificate emitter for well-founded tau-confluence action
//! prioritization × full-product or constant-stabilizing subgroup symmetry
//! (`ConfluenceSymCertificate.lean` / `GeneratedConfluenceSymmetry`).
//!
//! Full-product (`SymGroup[]`) and subgroup (`SymSubgroup`) composition share
//! this single owner by generating swap + cycle generators for the full product
//! and delegating slot analysis, table emission, and formula lowering to the
//! existing `confluence` and `equiv_sym` owners (`CODE-08`).

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

use tlx_front::cfg::{CfgValue, Config};

use crate::hir::{Expr, ExprKind, LocalId};
use crate::{visit, Program};

use super::super::domain::{cfg_atom, Atom};
use super::super::equiv_sym::{self, lower::LowerCtx, output as sym_out, AtomKey, GroupInfo, GroupMask, MovedKeys};
use super::super::sym_norm::SymNormalizer;
use super::super::sym_totality::{collect_const_info, TotalityChecker};
use super::super::{cfg_constants_supported_with_value_defs, CheckSpec, ConstOracle, OpenCert, SymGroup, SymGroupKind, SymSubgroup};
use super::analyze::{ConfluenceAnalysis, NormalizedAction, SlotRef, TauNatOp, VarSlots};
use super::output::{emit_slot_spec, emit_slot_tables};
use super::{prepare_confluence_analysis, ConfluenceActionInput, MAX_ACTIONS};
use crate::optimize::lean::literal;

type SymKey = (usize, usize);
type KeyTag = (usize, Vec<SymKey>);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum MapKeyDesc {
    Key(SymKey),
    Atom(usize),
}

enum VarLayoutDesc {
    Scalar(SlotRef),
    Map(Vec<(MapKeyDesc, SlotRef)>),
}

struct ActionPartition {
    moved: Vec<(LocalId, SymKey)>,
    fixed: HashMap<LocalId, Expr>,
}

struct ComposedModel {
    phase_info: Vec<Option<KeyTag>>,
    data_info: Vec<Option<KeyTag>>,
    nat_info: Vec<Option<KeyTag>>,
    act_info: Vec<Option<KeyTag>>,
    var_layout: Vec<VarLayoutDesc>,
    phase_atom_id: Vec<Vec<Option<usize>>>,
    init_form: String,
    obs_form: String,
    act_form_id: Vec<usize>,
    act_forms: Vec<String>,
    tau_guard_id: Vec<usize>,
    tau_guard_forms: Vec<String>,
    tau_cond_id: Vec<BTreeMap<usize, usize>>,
    tau_cond_forms: Vec<String>,
    tau_data_id: Vec<Vec<usize>>,
    tau_data_exprs: Vec<String>,
    tau_nat_id: Vec<Vec<usize>>,
    tau_nat_exprs: Vec<String>,
}

/// Certify composed well-founded tau-confluence prioritization × full-product
/// symmetry (`GeneratedConfluenceSymmetry`) for the leading `0..tau_count`
/// ground `Next` actions. Fails closed (`None`) on any asymmetric prioritization,
/// constrained spec, `Int` scalarset, or unsupported construct.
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
) -> Option<String> {
    if groups.iter().any(|g| g.kind == SymGroupKind::Int) {
        return None;
    }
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
) -> Option<String> {
    if subgroup.groups.iter().any(|g| g.kind == SymGroupKind::Int) {
        return None;
    }
    let (group_infos, all_keys, generators) = equiv_sym::validate_subgroup(subgroup)?;
    build_composed_certificate(program, cfg, init, next, actions, tau_count, spec, &group_infos, &all_keys, &generators, oracle)
}

/// Generate a compact generating set (adjacent transposition `(0 1)` plus full
/// `n`-cycle when `n >= 3`, per sort) for the full direct product `∏_i S_{n_i}`.
fn full_product_generators(groups: &[GroupInfo]) -> Vec<Vec<Vec<usize>>> {
    let identity: Vec<Vec<usize>> = groups.iter().map(|g| (0..g.keys.len()).collect()).collect();
    let mut gens = Vec::new();
    for (gi, g) in groups.iter().enumerate() {
        let n = g.keys.len();
        debug_assert!(n >= 2);
        let mut swap = identity.clone();
        swap[gi].swap(0, 1);
        gens.push(swap);
        if n >= 3 {
            let mut cycle = identity.clone();
            for (i, slot) in cycle[gi].iter_mut().enumerate() {
                *slot = (i + 1) % n;
            }
            gens.push(cycle);
        }
    }
    gens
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
) -> Option<String> {
    if spec.is_constrained() || tau_count == 0 || tau_count > actions.len() || actions.len() < 2 || actions.len() > MAX_ACTIONS {
        return None;
    }
    if !cfg_constants_supported_with_value_defs(program, cfg) {
        return None;
    }
    let const_bindings = equiv_sym::collect_const_bindings(program, cfg)?;

    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize_with_current_state(next)?;
    let owned_spec = spec.try_map(|e| norm.normalize_with_current_state(e))?;
    let norm_spec = owned_spec.as_spec();

    let mut norm_actions = Vec::with_capacity(actions.len());
    let mut partitions = Vec::with_capacity(actions.len());
    for act in actions {
        let expr = norm.normalize_with_current_state(&act.expr)?;
        let mut aliases = BTreeMap::new();
        for (lid, val) in &act.bindings {
            aliases.insert(*lid, cfg_atom(val)?);
        }
        partitions.push(partition_action_bindings(&act.bindings, groups, all_keys)?);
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

    let analysis =
        prepare_confluence_analysis(program, cfg, &init_norm, &next_norm, norm_spec.invariants, &norm_actions, oracle, Some(all_keys))?;
    // The installed leading `0..tau_count` actions must match the certified tau set exactly.
    if analysis.tau_original_indices.len() != tau_count || !analysis.tau_original_indices.iter().all(|&i| i < tau_count) {
        return None;
    }
    if analysis.layout.phase_count == 0 {
        return None;
    }

    let mut ctx = LowerCtx::for_subgroup(program, groups, all_keys, &const_bindings, &totality, generators, oracle);
    let model = lower_composed_model(&mut ctx, &analysis, &norm_actions, &partitions, &init_norm, norm_spec.invariants, groups, all_keys)?;

    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }
    if !verify_composed_obligations(&analysis, &model, groups, generators) {
        return None;
    }

    let open = emit_composed_lean(program, groups, generators, &mut ctx, init, &analysis, &model);
    norm.attach_const_subst(open)
}

fn lookup_sym_key(atom: &Atom, groups: &[GroupInfo]) -> Option<SymKey> {
    for (gi, g) in groups.iter().enumerate() {
        let key_str = match (g.kind, atom) {
            (SymGroupKind::Model, Atom::Model(m)) => m.as_ref(),
            (SymGroupKind::Str, Atom::Str(s)) => s.as_ref(),
            _ => continue,
        };
        if let Some(ki) = g.keys.iter().position(|k| k.as_ref() == key_str) {
            return Some((gi, ki));
        }
    }
    None
}

fn partition_action_bindings(bindings: &[(LocalId, CfgValue)], groups: &[GroupInfo], all_keys: &MovedKeys) -> Option<ActionPartition> {
    let mut moved: Vec<(LocalId, SymKey)> = Vec::new();
    let mut fixed: HashMap<LocalId, Expr> = HashMap::new();
    for (lid, val) in bindings {
        let atom = cfg_atom(val)?;
        if let Some(sk) = lookup_sym_key(&atom, groups) {
            moved.push((*lid, sk));
        } else {
            AtomKey::from_key_free_atom(&atom, all_keys)?;
            fixed.insert(*lid, Expr::new(ExprKind::CfgLiteral(std::sync::Arc::new(val.clone())), Default::default()));
        }
    }
    moved.sort_by_key(|(lid, _)| *lid);
    Some(ActionPartition { moved, fixed })
}

fn subst_fixed(expr: &Expr, fixed: &HashMap<LocalId, Expr>) -> Expr {
    if fixed.is_empty() {
        return expr.clone();
    }
    let mut cloned = expr.clone();
    visit::subst_locals(&mut cloned, fixed);
    cloned
}

fn intern_str(table: &mut Vec<String>, ids: &mut HashMap<String, usize>, s: String) -> usize {
    if let Some(&id) = ids.get(&s) {
        return id;
    }
    let id = table.len();
    table.push(s.clone());
    ids.insert(s, id);
    id
}

struct SlotLayoutTags {
    phase_info: Vec<Option<KeyTag>>,
    data_info: Vec<Option<KeyTag>>,
    nat_info: Vec<Option<KeyTag>>,
    var_layout: Vec<VarLayoutDesc>,
    phase_atom_id: Vec<Vec<Option<usize>>>,
}

fn build_slot_layout_tags(
    ctx: &mut LowerCtx<'_>,
    analysis: &ConfluenceAnalysis,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
) -> Option<SlotLayoutTags> {
    let layout = &analysis.layout;
    let p_count = layout.phase_slot_count();
    let mut phase_info: Vec<Option<KeyTag>> = vec![None; p_count];
    let mut data_info: Vec<Option<KeyTag>> = vec![None; layout.data_count];
    let mut nat_info: Vec<Option<KeyTag>> = vec![None; layout.nat_count];
    let mut var_layout = Vec::with_capacity(layout.var_slots.len());

    for (v_idx, vs) in layout.var_slots.iter().enumerate() {
        match vs {
            VarSlots::Scalar(sr) => var_layout.push(VarLayoutDesc::Scalar(*sr)),
            VarSlots::Map(entries) => {
                let mut pairs = Vec::with_capacity(entries.len());
                for (k_atom, &sr) in entries {
                    let mk = if let Some(sk) = lookup_sym_key(k_atom, groups) {
                        ctx.mark_group_used(1u16 << sk.0);
                        let tag = Some((v_idx, vec![sk]));
                        match sr {
                            SlotRef::Phase(i) => phase_info[i] = tag,
                            SlotRef::Data(j) => data_info[j] = tag,
                            SlotRef::Nat(k) => nat_info[k] = tag,
                        }
                        MapKeyDesc::Key(sk)
                    } else {
                        let ak = AtomKey::from_key_free_atom(k_atom, all_keys)?;
                        MapKeyDesc::Atom(ctx.atom_id_of(ak))
                    };
                    pairs.push((mk, sr));
                }
                var_layout.push(VarLayoutDesc::Map(pairs));
            }
        }
    }

    let mut phase_atom_id = vec![vec![None; layout.phase_count]; p_count];
    for (p_idx, dom) in layout.phase_domains.iter().enumerate() {
        for (ph, atom) in dom.iter().enumerate() {
            let ak = AtomKey::from_key_free_atom(atom, all_keys)?;
            phase_atom_id[p_idx][ph] = Some(ctx.atom_id_of(ak));
        }
    }
    Some(SlotLayoutTags { phase_info, data_info, nat_info, var_layout, phase_atom_id })
}

#[allow(clippy::too_many_arguments)] // assembles the composed Lean IR model from analysis + lowerer
fn lower_composed_model(
    ctx: &mut LowerCtx<'_>,
    analysis: &ConfluenceAnalysis,
    norm_actions: &[NormalizedAction],
    partitions: &[ActionPartition],
    init_norm: &Expr,
    invs_norm: &[Expr],
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
) -> Option<ComposedModel> {
    let layout = &analysis.layout;
    let d_count = layout.data_count;
    let n_count = layout.nat_count;
    let act_count = analysis.actions.len();
    let tau_count = analysis.tau_original_indices.len();

    let SlotLayoutTags { phase_info, data_info, nat_info, var_layout, phase_atom_id } =
        build_slot_layout_tags(ctx, analysis, groups, all_keys)?;

    let init_form = ctx.lower_form(init_norm, false)?;
    let obs_form = equiv_sym::lower_form_conj(ctx, invs_norm, false)?;

    let mut act_forms = Vec::new();
    let mut act_form_ids = HashMap::new();
    let mut act_form_id = vec![0usize; act_count];

    let mut tau_guard_forms = Vec::new();
    let mut tau_guard_ids = HashMap::new();
    let mut tau_guard_id = vec![0usize; tau_count];

    let mut tau_cond_forms = Vec::new();
    let mut tau_cond_ids = HashMap::new();
    let mut tau_cond_id = vec![BTreeMap::new(); tau_count];

    let mut tau_data_exprs = Vec::new();
    let mut tau_data_ids = HashMap::new();
    let mut tau_data_id = vec![vec![0usize; d_count]; tau_count];

    let mut tau_nat_exprs = Vec::new();
    let mut tau_nat_ids = HashMap::new();
    let mut tau_nat_id = vec![vec![0usize; n_count]; tau_count];

    let mut act_info: Vec<Option<KeyTag>> = vec![None; act_count];
    let mut act_fam_ids: HashMap<(bool, usize, Vec<usize>, Option<usize>), usize> = HashMap::new();

    for (a_idx, &orig_idx) in analysis.action_order.iter().enumerate() {
        let part = &partitions[orig_idx];
        for &(lid, (gi, _)) in part.moved.iter().rev() {
            ctx.push_sym_key_local(lid, gi);
        }
        let res = (|| -> Option<()> {
            let act_e = subst_fixed(&norm_actions[orig_idx].expr, &part.fixed);
            let f = ctx.lower_form(&act_e, true)?;
            act_form_id[a_idx] = intern_str(&mut act_forms, &mut act_form_ids, f);

            if a_idx < tau_count {
                let g_e = subst_fixed(&analysis.tau_guard_exprs[a_idx], &part.fixed);
                let gf = ctx.lower_form(&g_e, false)?;
                tau_guard_id[a_idx] = intern_str(&mut tau_guard_forms, &mut tau_guard_ids, gf);

                for (&cid, ce) in &analysis.tau_cond_exprs[a_idx] {
                    let c_e = subst_fixed(ce, &part.fixed);
                    let cf = ctx.lower_form(&c_e, false)?;
                    let cf_id = intern_str(&mut tau_cond_forms, &mut tau_cond_ids, cf);
                    tau_cond_id[a_idx].insert(cid, cf_id);
                }
                for (j, slot) in tau_data_id[a_idx].iter_mut().enumerate() {
                    if analysis.actions[a_idx].writes_data[j] {
                        let rhs = analysis.tau_data_exprs[a_idx][j].as_ref()?;
                        let d_e = subst_fixed(rhs, &part.fixed);
                        let de = ctx.lower_expr(&d_e, false)?;
                        *slot = intern_str(&mut tau_data_exprs, &mut tau_data_ids, de);
                    }
                }
                for (k, slot) in tau_nat_id[a_idx].iter_mut().enumerate() {
                    if analysis.actions[a_idx].writes_nat[k] && analysis.tau_nat_ops[a_idx][k] == TauNatOp::Other {
                        let rhs = analysis.tau_nat_exprs[a_idx][k].as_ref()?;
                        let n_e = subst_fixed(rhs, &part.fixed);
                        let ne = ctx.lower_expr(&n_e, false)?;
                        *slot = intern_str(&mut tau_nat_exprs, &mut tau_nat_ids, ne);
                    }
                }
            }
            Some(())
        })();
        for &(lid, _) in &part.moved {
            ctx.pop_bound_local(lid);
        }
        res?;

        if !part.moved.is_empty() {
            let ks: Vec<SymKey> = part.moved.iter().map(|&(_, sk)| sk).collect();
            let sorts: Vec<usize> = ks.iter().map(|&(g, _)| g).collect();
            let tg = (a_idx < tau_count).then(|| tau_guard_id[a_idx]);
            let fam_key = (a_idx < tau_count, act_form_id[a_idx], sorts, tg);
            let next_fam = act_fam_ids.len();
            let fam = *act_fam_ids.entry(fam_key).or_insert(next_fam);
            act_info[a_idx] = Some((fam, ks));
        }
    }

    Some(ComposedModel {
        phase_info,
        data_info,
        nat_info,
        act_info,
        var_layout,
        phase_atom_id,
        init_form,
        obs_form,
        act_form_id,
        act_forms,
        tau_guard_id,
        tau_guard_forms,
        tau_cond_id,
        tau_cond_forms,
        tau_data_id,
        tau_data_exprs,
        tau_nat_id,
        tau_nat_exprs,
    })
}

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

fn verify_composed_obligations(
    analysis: &ConfluenceAnalysis,
    model: &ComposedModel,
    groups: &[GroupInfo],
    generators: &[Vec<Vec<usize>>],
) -> bool {
    if !info_is_unique(&model.phase_info)
        || !info_is_unique(&model.data_info)
        || !info_is_unique(&model.nat_info)
        || !info_is_unique(&model.act_info)
    {
        return false;
    }
    if !info_all_sort_keys(&model.phase_info, groups)
        || !info_all_sort_keys(&model.data_info, groups)
        || !info_all_sort_keys(&model.nat_info, groups)
    {
        return false;
    }
    for vl in &model.var_layout {
        if let VarLayoutDesc::Scalar(sr) = vl {
            let unkeyed = match *sr {
                SlotRef::Phase(i) => model.phase_info[i].is_none(),
                SlotRef::Data(j) => model.data_info[j].is_none(),
                SlotRef::Nat(k) => model.nat_info[k].is_none(),
            };
            if !unkeyed {
                return false;
            }
        }
    }
    if !model.phase_atom_id.iter().all(|row| row.first().is_some_and(Option::is_some)) {
        return false;
    }
    let tau_count = analysis.tau_original_indices.len();
    for (t, phase_exprs) in analysis.tau_phase_exprs.iter().enumerate().take(tau_count) {
        for (i, pe) in phase_exprs.iter().enumerate() {
            if analysis.actions[t].writes_phase[i] && !pe.all_targets(&|ph| model.phase_atom_id[i].get(ph).copied().flatten().is_some()) {
                return false;
            }
        }
    }
    generators.iter().all(|g| check_perm_equiv(analysis, model, g))
}

fn check_layout_closed(vl: &VarLayoutDesc, p: &[Vec<usize>], p_p: &[usize], p_d: &[usize], p_n: &[usize]) -> bool {
    let perm_sr = |sr: SlotRef| match sr {
        SlotRef::Phase(i) => SlotRef::Phase(p_p[i]),
        SlotRef::Data(j) => SlotRef::Data(p_d[j]),
        SlotRef::Nat(k) => SlotRef::Nat(p_n[k]),
    };
    match vl {
        VarLayoutDesc::Scalar(_) => true,
        VarLayoutDesc::Map(entries) => entries.iter().all(|&(mk, sr)| {
            let mk2 = match mk {
                MapKeyDesc::Key((g, i)) => MapKeyDesc::Key((g, p[g][i])),
                MapKeyDesc::Atom(a) => MapKeyDesc::Atom(a),
            };
            let sr2 = perm_sr(sr);
            entries.contains(&(mk2, sr2))
        }),
    }
}

fn check_perm_equiv(analysis: &ConfluenceAnalysis, model: &ComposedModel, p: &[Vec<usize>]) -> bool {
    let inv = invert_gen(p);
    let (Some(p_p), Some(p_d), Some(p_n), Some(p_a)) = (
        build_perm_map(&model.phase_info, p),
        build_perm_map(&model.data_info, p),
        build_perm_map(&model.nat_info, p),
        build_perm_map(&model.act_info, p),
    ) else {
        return false;
    };
    let (Some(i_p), Some(i_d), Some(i_n), Some(_)) = (
        build_perm_map(&model.phase_info, &inv),
        build_perm_map(&model.data_info, &inv),
        build_perm_map(&model.nat_info, &inv),
        build_perm_map(&model.act_info, &inv),
    ) else {
        return false;
    };

    for vl in &model.var_layout {
        if !check_layout_closed(vl, p, &p_p, &p_d, &p_n) || !check_layout_closed(vl, &inv, &i_p, &i_d, &i_n) {
            return false;
        }
    }

    let tau_count = analysis.tau_original_indices.len();

    for (i, &i2) in p_p.iter().enumerate() {
        if model.phase_atom_id[i2] != model.phase_atom_id[i]
            || analysis.phase_rank[i2] != analysis.phase_rank[i]
            || analysis.obs_phase_class[i2] != analysis.obs_phase_class[i]
        {
            return false;
        }
    }
    for (j, &j2) in p_d.iter().enumerate() {
        if analysis.obs_data[j2] != analysis.obs_data[j] {
            return false;
        }
    }
    for (k, &k2) in p_n.iter().enumerate() {
        if analysis.nat_measure_kind[k2] != analysis.nat_measure_kind[k] || analysis.obs_nat[k2] != analysis.obs_nat[k] {
            return false;
        }
    }
    for (a, &a2) in p_a.iter().enumerate() {
        if (a2 < tau_count) != (a < tau_count) || model.act_form_id[a2] != model.act_form_id[a] {
            return false;
        }
        let rw = &analysis.actions[a];
        let rw2 = &analysis.actions[a2];
        for (i, &i2) in p_p.iter().enumerate() {
            if rw2.reads_phase[i2] != rw.reads_phase[i]
                || rw2.writes_phase[i2] != rw.writes_phase[i]
                || rw2.guard_phase[i2] != rw.guard_phase[i]
            {
                return false;
            }
        }
        for (j, &j2) in p_d.iter().enumerate() {
            if rw2.reads_data[j2] != rw.reads_data[j] || rw2.writes_data[j2] != rw.writes_data[j] {
                return false;
            }
        }
        for (k, &k2) in p_n.iter().enumerate() {
            if rw2.reads_nat[k2] != rw.reads_nat[k] || rw2.writes_nat[k2] != rw.writes_nat[k] {
                return false;
            }
        }
    }
    for (t, &t2) in p_a.iter().enumerate().take(tau_count) {
        if t2 >= tau_count || model.tau_guard_id[t2] != model.tau_guard_id[t] {
            return false;
        }
        for (i, &i2) in p_p.iter().enumerate() {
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
        for (j, &j2) in p_d.iter().enumerate() {
            if analysis.actions[t].writes_data[j] && model.tau_data_id[t2][j2] != model.tau_data_id[t][j] {
                return false;
            }
        }
        for (k, &k2) in p_n.iter().enumerate() {
            if analysis.tau_nat_ops[t2][k2] != analysis.tau_nat_ops[t][k] {
                return false;
            }
            if analysis.actions[t].writes_nat[k]
                && analysis.tau_nat_ops[t][k] == TauNatOp::Other
                && model.tau_nat_id[t2][k2] != model.tau_nat_id[t][k]
            {
                return false;
            }
        }
    }
    true
}

fn emit_composed_lean(
    program: &Program,
    groups: &[GroupInfo],
    generators: &[Vec<Vec<usize>>],
    ctx: &mut LowerCtx<'_>,
    initial: &Expr,
    analysis: &ConfluenceAnalysis,
    model: &ComposedModel,
) -> OpenCert {
    let lowered_consts = ctx.lowered_consts.clone();
    let rendered_consts: Vec<String> = lowered_consts.iter().map(|c| c.to_lean(&mut |k| ctx.atom_id_of(k))).collect();

    let mut out = String::from(include_str!("../../ConfluenceCertificate.lean"));
    out.push_str(include_str!("../../EquivSymCertificate.lean"));
    out.push_str(include_str!("../../OrbitQuotient.lean"));
    out.push_str(include_str!("../../SubgroupSymCertificate.lean"));
    out.push_str(include_str!("../../ConfluenceSymCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedConfluenceSymmetry\n");
    out.push_str(
        "open TlxOptimization ConfluenceRule EquivRule SubgroupSymRule ConfluenceSymRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );

    sym_out::write_common_header(&mut out, groups, program.vars.len(), ctx, initial);
    writeln!(
        out,
        "def composedLayout : String := {}",
        literal(&format!(
            "Composed well-founded tau-confluence prioritization ({} tau / {} total actions) x symmetry ({} sort(s), {} generator(s), {} invariant constant(s))",
            analysis.tau_original_indices.len(),
            analysis.actions.len(),
            groups.len(),
            generators.len(),
            rendered_consts.len(),
        ))
    )
    .unwrap();
    out.push_str("abbrev Semantics (A : Type) := EquivRule.AtomOps A\n");
    sym_out::write_subgroup_consts_and_generators(&mut out, &rendered_consts, generators);

    emit_slot_tables(&mut out, analysis);
    emit_slot_spec(&mut out);
    emit_key_info_tables(&mut out, model);
    emit_layout_and_form_tables(&mut out, analysis, model);
    emit_model_and_obligations(&mut out, program.vars.len());

    let tail = build_composed_theorem_tail(program.vars.len());
    OpenCert::new_confluence(out, &tail, "GeneratedConfluenceSymmetry")
}

fn emit_info_fn(out: &mut String, name: &str, count_ty: &str, info: &[Option<KeyTag>]) {
    writeln!(out, "def {name} (i : Fin {count_ty}) : Option (KeyTag groupSizes) :=\n  match i.val with").unwrap();
    for (idx, item) in info.iter().enumerate() {
        if let Some((fam, ks)) = item {
            let ks_str: Vec<String> = ks.iter().map(|&(g, k)| format!("⟨⟨{g}, by decide⟩, ⟨{k}, by decide⟩⟩")).collect();
            writeln!(out, "  | {idx} => some ({fam}, [{}])", ks_str.join(", ")).unwrap();
        }
    }
    out.push_str("  | _ => none\n");
}

fn emit_key_info_tables(out: &mut String, model: &ComposedModel) {
    emit_info_fn(out, "phaseInfo", "PCount", &model.phase_info);
    emit_info_fn(out, "dataInfo", "DCount", &model.data_info);
    emit_info_fn(out, "natInfo", "NCount", &model.nat_info);
    emit_info_fn(out, "actInfo", "ActCount", &model.act_info);
}

fn fmt_slot_ref(sr: SlotRef) -> String {
    match sr {
        SlotRef::Phase(i) => format!("(.phase ⟨{i}, by decide⟩)"),
        SlotRef::Data(j) => format!("(.data ⟨{j}, by decide⟩)"),
        SlotRef::Nat(k) => format!("(.nat ⟨{k}, by decide⟩)"),
    }
}

fn emit_layout_and_form_tables(out: &mut String, analysis: &ConfluenceAnalysis, model: &ComposedModel) {
    out.push_str("def varLayout (v : VarId) : VarLayout groupSizes PCount DCount NCount :=\n  match v.val with\n");
    for (v_idx, vl) in model.var_layout.iter().enumerate() {
        match vl {
            VarLayoutDesc::Scalar(sr) => writeln!(out, "  | {v_idx} => .scalar {}", fmt_slot_ref(*sr)).unwrap(),
            VarLayoutDesc::Map(entries) => {
                let items: Vec<String> = entries
                    .iter()
                    .map(|&(mk, sr)| {
                        let mks = match mk {
                            MapKeyDesc::Key((g, i)) => format!("(.key ⟨⟨{g}, by decide⟩, ⟨{i}, by decide⟩⟩)"),
                            MapKeyDesc::Atom(a) => format!("(.atom (ConstAtom.id {a}))"),
                        };
                        format!("({mks}, {})", fmt_slot_ref(sr))
                    })
                    .collect();
                writeln!(out, "  | {v_idx} => .map [{}]", items.join(", ")).unwrap();
            }
        }
    }
    out.push_str("  | _ => .map []\n");

    out.push_str("def phaseAtomId (i : Fin PCount) (ph : Fin PhaseCount) : Option Nat :=\n  match i.val, ph.val with\n");
    for (p_idx, row) in model.phase_atom_id.iter().enumerate() {
        for (ph, aid) in row.iter().enumerate() {
            if let Some(id) = aid {
                writeln!(out, "  | {p_idx}, {ph} => some {id}").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => none\n");

    writeln!(out, "def initForm : EquivRule.Form GroupCount ExtVar := {}", model.init_form).unwrap();
    writeln!(out, "def obsForm : EquivRule.Form GroupCount ExtVar := {}", model.obs_form).unwrap();

    emit_nat_vec(out, "actFormId", "ActCount", &model.act_form_id);
    emit_form_table(out, "actForms", &model.act_forms);
    emit_nat_vec(out, "tauGuardId", "TauCount", &model.tau_guard_id);
    emit_form_table(out, "tauGuardForms", &model.tau_guard_forms);

    out.push_str("def tauCondId (t : Fin TauCount) (cid : Nat) : Nat :=\n  match t.val, cid with\n");
    for (t_idx, map) in model.tau_cond_id.iter().enumerate() {
        for (&cid, &fid) in map {
            if fid != 0 {
                writeln!(out, "  | {t_idx}, {cid} => {fid}").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => 0\n");
    emit_form_table(out, "tauCondForms", &model.tau_cond_forms);

    out.push_str("def tauDataId (t : Fin TauCount) (j : Fin DCount) : Nat :=\n  match t.val, j.val with\n");
    for (t_idx, row) in model.tau_data_id.iter().enumerate() {
        for (j, &eid) in row.iter().enumerate() {
            if analysis.actions[t_idx].writes_data[j] && eid != 0 {
                writeln!(out, "  | {t_idx}, {j} => {eid}").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => 0\n");
    emit_expr_table(out, "tauDataExprs", &model.tau_data_exprs);

    out.push_str("def tauNatId (t : Fin TauCount) (k : Fin NCount) : Nat :=\n  match t.val, k.val with\n");
    for (t_idx, row) in model.tau_nat_id.iter().enumerate() {
        for (k, &eid) in row.iter().enumerate() {
            if analysis.actions[t_idx].writes_nat[k] && analysis.tau_nat_ops[t_idx][k] == TauNatOp::Other && eid != 0 {
                writeln!(out, "  | {t_idx}, {k} => {eid}").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => 0\n");
    emit_expr_table(out, "tauNatExprs", &model.tau_nat_exprs);
}

fn emit_nat_vec(out: &mut String, name: &str, count_ty: &str, vals: &[usize]) {
    writeln!(out, "def {name} (i : Fin {count_ty}) : Nat :=\n  match i.val with").unwrap();
    for (idx, &v) in vals.iter().enumerate() {
        if v != 0 {
            writeln!(out, "  | {idx} => {v}").unwrap();
        }
    }
    out.push_str("  | _ => 0\n");
}

fn emit_form_table(out: &mut String, name: &str, forms: &[String]) {
    writeln!(out, "def {name} (id : Nat) : EquivRule.Form GroupCount ExtVar :=\n  match id with").unwrap();
    for (idx, f) in forms.iter().enumerate() {
        writeln!(out, "  | {idx} => {f}").unwrap();
    }
    out.push_str("  | _ => Form.truth true\n");
}

fn emit_expr_table(out: &mut String, name: &str, exprs: &[String]) {
    writeln!(out, "def {name} (id : Nat) : EquivRule.Expr GroupCount ExtVar :=\n  match id with").unwrap();
    for (idx, e) in exprs.iter().enumerate() {
        writeln!(out, "  | {idx} => {e}").unwrap();
    }
    out.push_str("  | _ => Expr.err\n");
}

fn emit_model_and_obligations(out: &mut String, var_count: usize) {
    writeln!(
        out,
        "theorem generators_valid : generatorsValid consts generators = true := by decide\n\
         theorem generated_subgroup_sound :\n\
         \x20 ∀ p, GeneratedMem generators p → fixesConsts consts p = true :=\n\
         \x20 fun _ hp => generatedMem_fixesConsts generators_valid hp\n\
         theorem infos_unique :\n\
         \x20 (infoUnique phaseInfo && infoUnique dataInfo && infoUnique natInfo && infoUnique actInfo) = true := by decide\n\
         theorem slots_sort_complete :\n\
         \x20 (infoAllSortKeys phaseInfo && infoAllSortKeys dataInfo && infoAllSortKeys natInfo) = true := by decide\n\
         theorem scalar_layouts_unkeyed :\n\
         \x20 finAll {var_count} (fun v =>\n\
         \x20   match varLayout v with\n\
         \x20   | .scalar (.phase i) => (phaseInfo i).isNone\n\
         \x20   | .scalar (.data j) => (dataInfo j).isNone\n\
         \x20   | .scalar (.nat k) => (natInfo k).isNone\n\
         \x20   | .map _ => true) = true := by decide\n\
         theorem phase_slots_valid : phaseSlotsValidOk slotSpec phaseAtomId = true := by decide\n\
         theorem gens_equiv :\n\
         \x20 allGensEquiv slotSpec generators phaseInfo dataInfo natInfo actInfo varLayout phaseAtomId\n\
         \x20   actFormId tauGuardId tauCondId tauDataId tauNatId = true := by decide\n\
         variable {{A : Type}} [HasNatAtom A] (sem : Semantics A)\n\
         def model : ConfluenceSymRule.Model GroupCount groupSizes {var_count} A consts PCount PhaseCount DCount NCount ActCount TauCount where\n\
         \x20 spec := slotSpec\n\
         \x20 ops := sem\n\
         \x20 gens := generators\n\
         \x20 phaseInfo := phaseInfo\n\
         \x20 dataInfo := dataInfo\n\
         \x20 natInfo := natInfo\n\
         \x20 actInfo := actInfo\n\
         \x20 varLayout := varLayout\n\
         \x20 phaseAtomId := phaseAtomId\n\
         \x20 initForm := initForm\n\
         \x20 obsForm := obsForm\n\
         \x20 actFormId := actFormId\n\
         \x20 actForms := actForms\n\
         \x20 tauGuardId := tauGuardId\n\
         \x20 tauGuardForms := tauGuardForms\n\
         \x20 tauCondId := tauCondId\n\
         \x20 tauCondForms := tauCondForms\n\
         \x20 tauDataId := tauDataId\n\
         \x20 tauDataExprs := tauDataExprs\n\
         \x20 tauNatId := tauNatId\n\
         \x20 tauNatExprs := tauNatExprs\n\
         \x20 gensValid := generators_valid\n\
         \x20 infosUnique := infos_unique\n\
         \x20 slotsSortComplete := slots_sort_complete\n\
         \x20 scalarLayoutsUnkeyed := scalar_layouts_unkeyed\n\
         \x20 phaseSlotsValid := phase_slots_valid\n\
         \x20 gensEquiv := gens_equiv"
    )
    .unwrap();
}

fn build_composed_theorem_tail(_var_count: usize) -> String {
    let mut tail = String::new();
    tail.push_str(
        "def before := (model sem).concrete\n\
         def quotient := (model sem).quotient\n\
         def project := (model sem).project\n\
         def tauAll := (model sem).tauAll\n\
         def tauPrio := (model sem).tauPrio\n\
         def measure := (model sem).measure\n\
         def tauAllQ := (model sem).tauAllQ\n\
         def tauPrioQ (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount) :=\n\
         \x20 (model sem).tauPrioQ rep\n\
         def measureQ := (model sem).measureQ\n\
         def after (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount) :=\n\
         \x20 (model sem).reduced rep\n\
         theorem symmetry_certificate : Certificate (before sem) (quotient sem) (project sem) :=\n\
         \x20 (model sem).symmetry_certificate\n\
         theorem certificate : ConfluenceCert (before sem) (tauAll sem) (tauPrio sem) (measure sem) :=\n\
         \x20 (model sem).confluence_certificate\n\
         theorem quotient_confluence_certificate\n\
         \x20 (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount)\n\
         \x20 (hRep : ∀ q, project sem (rep q) = q) :\n\
         \x20 ConfluenceCert (quotient sem) (tauAllQ sem) (tauPrioQ sem rep) (measureQ sem) :=\n\
         \x20 (model sem).quotient_confluence_certificate rep hRep\n\
         theorem optimization_correct\n\
         \x20 (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount)\n\
         \x20 (hRep : ∀ q, project sem (rep q) = q) :\n\
         \x20 (∀ s, Reachable (before sem) s → (before sem).safe s) ↔\n\
         \x20 (∀ q, Reachable (after sem rep) q → (after sem rep).safe q) :=\n\
         \x20 (model sem).optimization_correct rep hRep\n\
         theorem specification_correct\n\
         \x20 (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount)\n\
         \x20 (hRep : ∀ q, project sem (rep q) = q) :\n\
         \x20 (∀ s, Reachable (withStuttering (before sem)) s → (before sem).safe s) ↔\n\
         \x20 (∀ q, Reachable (withStuttering (after sem rep)) q → (after sem rep).safe q) :=\n\
         \x20 (model sem).specification_correct rep hRep\n\
         theorem counterexample_lifts\n\
         \x20 (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount)\n\
         \x20 (hRep : ∀ q, project sem (rep q) = q)\n\
         \x20 {q : Quotient (model sem).orbitQuotient.setoid}\n\
         \x20 (hr : Reachable (after sem rep) q) (bad : ¬ (after sem rep).safe q) :\n\
         \x20 ∃ s, Reachable (before sem) s ∧ project sem s = q ∧ ¬ (before sem).safe s :=\n\
         \x20 (model sem).counterexample_lifts rep hRep hr bad\n\
         theorem deadlock_preserved\n\
         \x20 (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount)\n\
         \x20 (hRep : ∀ q, project sem (rep q) = q) :\n\
         \x20 (∃ s, Reachable (before sem) s ∧ ¬ ∃ t, (before sem).next s t) ↔\n\
         \x20 (∃ q, Reachable (after sem rep) q ∧ ¬ ∃ r, (after sem rep).next q r) :=\n\
         \x20 (model sem).deadlock_preserved rep hRep\n\
         theorem orbit_key_equivalent (s t : SlotState groupSizes A PCount PhaseCount DCount NCount) :\n\
         \x20 project sem s = project sem t ↔ (model sem).SlotOrbit s t :=\n\
         \x20 (model sem).orbit_key_equivalent s t\n",
    );
    for thm in [
        "generators_valid",
        "generated_subgroup_sound",
        "symmetry_certificate",
        "certificate",
        "quotient_confluence_certificate",
        "optimization_correct",
        "specification_correct",
        "counterexample_lifts",
        "deadlock_preserved",
        "orbit_key_equivalent",
    ] {
        writeln!(tail, "#print axioms {thm}").unwrap();
    }
    tail
}
