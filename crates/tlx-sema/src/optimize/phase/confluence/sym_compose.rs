//! Certified sequential composition of `tau-confluence-prioritization` with
//! equivariant or constant-stabilizing subgroup symmetry (`ConfluenceSymCertificate.lean`).
//!
//! Unifies full-product (`SymGroup[]`) and subgroup (`SymSubgroup`) symmetry
//! through a single `ConfluenceSymRule.Model` certificate proving:
//!   1. `before -> intermediate` (`OrbitQuotient` under `generatedSubgroup gens`)
//!   2. `intermediate -> after rep` (`ConfluenceCert` lifted onto the quotient
//!      for any orbit-representative selector `rep`).
//!
//! Asymmetric tau prioritizations (e.g., prioritizing only one process `l1`
//! under `Permutations(L)`) fail closed both in the Rust generator-closure
//! check and in Lean's `by decide` `genSymOk` kernel check.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config};

use crate::hir::*;
use crate::Program;

use super::super::domain::Atom;
use super::super::equiv_sym::{
    collect_const_bindings, lower::LowerCtx, output as equiv_out, validate_subgroup, AtomKey, ConstOracle, GroupInfo, MovedKeys,
};
use super::super::normalize::Normalizer;
use super::super::spec::{CheckSpec, SymGroup, SymGroupKind, SymSubgroup};
use super::super::sym_groups::{subst_local, GroupMask};
use super::super::sym_norm::SymNormalizer;
use super::super::sym_totality;
use super::super::{cfg_constants_supported_with_value_defs, expr_alpha_eq, OpenCert};
use super::analyze::{ConfluenceAnalysis, PhaseExpr, SlotRef, VarSlots};
use super::output::{emit_slot_spec, emit_slot_tables};
use super::{prepare_confluence_analysis, ConfluenceActionInput, MAX_ACTIONS};

/// Build standard swap+cycle index generators for a full symmetric group `S_n` (`n >= 2`).
fn full_sym_index_gens(n: usize) -> Vec<Vec<usize>> {
    let mut swap: Vec<usize> = (0..n).collect();
    swap.swap(0, 1);
    if n == 2 {
        return vec![swap];
    }
    let mut cycle: Vec<usize> = (1..n).collect();
    cycle.push(0);
    vec![swap, cycle]
}

/// Build a [`SymSubgroup`] generating the full product `prod_i Sym(groups[i])`.
fn full_product_subgroup(groups: &[SymGroup]) -> Option<SymSubgroup> {
    if groups.is_empty() {
        return None;
    }
    let id_tables: Vec<Vec<usize>> = groups.iter().map(|g| (0..g.keys.len()).collect()).collect();
    let mut generators = Vec::new();
    for (gi, g) in groups.iter().enumerate() {
        if g.keys.len() < 2 {
            return None;
        }
        for perm in full_sym_index_gens(g.keys.len()) {
            let mut full = id_tables.clone();
            full[gi] = perm;
            generators.push(full);
        }
    }
    Some(SymSubgroup { groups: groups.to_vec(), generators })
}

/// Certify `tau-confluence-prioritization` composed with a disjoint product of
/// full key permutation groups (`GeneratedConfluenceSymmetry`).
///
/// `actions` must be in the model's exact prioritized order, with `0..tau_count`
/// being the installed `tau` actions.
#[allow(clippy::too_many_arguments)]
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
    let subgroup = full_product_subgroup(groups)?;
    confluence_subgroup_symmetry_certificate(program, cfg, init, next, actions, tau_count, spec, &subgroup, oracle)
}

/// Certify `tau-confluence-prioritization` composed with a constant-stabilizing
/// permutation subgroup (`GeneratedConfluenceSymmetry`).
///
/// `actions` must be in the model's exact prioritized order, with `0..tau_count`
/// being the installed `tau` actions.
#[allow(clippy::too_many_arguments)]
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
    if spec.is_constrained()
        || tau_count == 0
        || tau_count > actions.len()
        || actions.len() < 2
        || actions.len() > MAX_ACTIONS
        || !cfg_constants_supported_with_value_defs(program, cfg)
    {
        return None;
    }
    if subgroup.groups.iter().any(|g| g.kind == SymGroupKind::Int) {
        return None;
    }
    let (groups, all_keys, generators) = validate_subgroup(subgroup)?;
    let const_bindings = collect_const_bindings(program, cfg)?;

    // 1. Run the shared confluence preparation & analysis pipeline on the exact
    //    prioritized `actions` slice and verify the certified tau prefix matches
    //    `0..tau_count` identically.
    let mut conf_norm = Normalizer::with_config(program, cfg);
    let analysis = prepare_confluence_analysis(program, cfg, &mut conf_norm, init, next, actions, spec, oracle)?;
    if analysis.tau_original_indices.len() != tau_count || !analysis.tau_original_indices.iter().enumerate().all(|(idx, &orig)| idx == orig)
    {
        return None;
    }
    if analysis.layout.phase_count == 0 {
        return None;
    }

    // 2. Normalize Init, Next, Invariants, and every action expression via
    //    `SymNormalizer::for_equiv_with_config`, and run totality checks.
    let mut sym_norm = SymNormalizer::for_equiv_with_config(program, cfg);
    let init_norm = sym_norm.normalize(init)?;
    let next_norm = sym_norm.normalize_with_current_state(next)?;
    let owned_spec = spec.try_map(|e| sym_norm.normalize_with_current_state(e))?;
    let norm_spec = owned_spec.as_spec();

    let const_info = sym_totality::collect_const_info(program, cfg);
    let totality = sym_totality::TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
        program,
        &groups,
        &all_keys,
        const_info,
        &init_norm,
        &next_norm,
        None,
        sym_norm.rec_ops.clone(),
        Some(&generators),
        oracle,
    );
    if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &[]) {
        return None;
    }

    let mut ctx = LowerCtx::for_subgroup(program, &groups, &all_keys, &const_bindings, &totality, &generators, oracle);

    // 3. Map `SlotLayout` onto symmetric / fixed slot metadata and verify
    //    every symmetric map block is complete and key-free phase atoms exist.
    let slot_meta = build_slot_meta(&analysis, &groups, &all_keys, &mut ctx)?;

    // 4. Partition reordered actions (`analysis.action_order`) into families
    //    `(act_fam, act_args)` and lower each family's `EquivRule` ASTs.
    let fams = build_action_families(actions, &analysis, &groups, &all_keys, &slot_meta, &mut sym_norm, &mut ctx)?;

    // 5. Lower `Init` and `Obs` (`Invariants`) into `EquivRule.Form`.
    let init_form = ctx.lower_form(&init_norm, false)?;
    let obs_form = super::super::equiv_sym::lower_form_conj(&mut ctx, norm_spec.invariants, false)?;

    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    // 6. Fast Rust pre-check of every `genSymOk` invariant (rejects asymmetric
    //    tau prioritization or non-equivariant footprints before Lean emission).
    if !verify_generator_invariance(&analysis, &slot_meta, &fams, &generators) {
        return None;
    }

    let open = emit_certificate(program, &groups, &generators, &mut ctx, init, &analysis, &slot_meta, &fams, &init_form, &obs_form)?;
    sym_norm.attach_const_subst(open)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SlotKeyMeta {
    Fixed(usize),
    Sym(usize, usize),
}

struct SlotMeta {
    /// `Option<(block_id, (group_idx, key_idx))>` per phase/data/nat slot.
    slot_key_p: Vec<Option<(usize, (usize, usize))>>,
    slot_key_d: Vec<Option<(usize, (usize, usize))>>,
    slot_key_n: Vec<Option<(usize, (usize, usize))>>,
    slot_block_d: Vec<usize>,
    slot_block_n: Vec<usize>,
    /// `phase_atom[p][ph]` = interned `AtomKey` ID in `LowerCtx`.
    phase_atom: Vec<Vec<usize>>,
    /// Per-variable layout (`None` -> scalar `SlotRef`; `Some` -> map entries).
    var_layout: Vec<VarLayoutMeta>,
}

enum VarLayoutMeta {
    Scalar(SlotRef),
    Map(Vec<(SlotKeyMeta, SlotRef)>),
}

fn atom_sym_key(atom: &Atom, groups: &[GroupInfo]) -> Option<(usize, usize)> {
    for (gi, g) in groups.iter().enumerate() {
        match (g.kind, atom) {
            (SymGroupKind::Model, Atom::Model(s)) | (SymGroupKind::Str, Atom::Str(s)) => {
                if let Some(ki) = g.keys.iter().position(|k| k == s) {
                    return Some((gi, ki));
                }
            }
            _ => {}
        }
    }
    None
}

fn cfg_val_sym_key(val: &CfgValue, groups: &[GroupInfo]) -> Option<(usize, usize)> {
    match val {
        CfgValue::ModelValue(s) => {
            for (gi, g) in groups.iter().enumerate() {
                if g.kind == SymGroupKind::Model {
                    if let Some(ki) = g.keys.iter().position(|k| k.as_ref() == s.as_str()) {
                        return Some((gi, ki));
                    }
                }
            }
            None
        }
        CfgValue::Str(s) => {
            for (gi, g) in groups.iter().enumerate() {
                if g.kind == SymGroupKind::Str {
                    if let Some(ki) = g.keys.iter().position(|k| k.as_ref() == s.as_str()) {
                        return Some((gi, ki));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn build_slot_meta(analysis: &ConfluenceAnalysis, groups: &[GroupInfo], all_keys: &MovedKeys, ctx: &mut LowerCtx<'_>) -> Option<SlotMeta> {
    let layout = &analysis.layout;
    let p_count = layout.phase_slot_count();
    let d_count = layout.data_count;
    let n_count = layout.nat_count;

    let mut slot_key_p = vec![None; p_count];
    let mut slot_key_d = vec![None; d_count];
    let mut slot_key_n = vec![None; n_count];
    let mut slot_block_d = vec![0usize; d_count];
    let mut slot_block_n = vec![0usize; n_count];
    let mut next_block_id = 0usize;
    let mut var_layout = Vec::with_capacity(layout.var_slots.len());

    for vs in &layout.var_slots {
        match vs {
            VarSlots::Scalar(sr) => {
                let blk = next_block_id;
                next_block_id += 1;
                match *sr {
                    SlotRef::Data(j) => slot_block_d[j] = blk,
                    SlotRef::Nat(k) => slot_block_n[k] = blk,
                    SlotRef::Phase(_) => {}
                }
                var_layout.push(VarLayoutMeta::Scalar(*sr));
            }
            VarSlots::Map(entries) => {
                // Separate map entries by `(sort_idx, SlotRef kind)` so each
                // symmetric sort forms a complete block with a distinct `block_id`.
                let mut sym_blocks: BTreeMap<(usize, u8), (usize, BTreeSet<usize>)> = BTreeMap::new();
                let mut layout_entries = Vec::with_capacity(entries.len());
                for (atom, &sr) in entries {
                    if let Some((gi, ki)) = atom_sym_key(atom, groups) {
                        ctx.mark_group_used(1u16 << gi);
                        let kind_tag = match sr {
                            SlotRef::Phase(_) => 0,
                            SlotRef::Data(_) => 1,
                            SlotRef::Nat(_) => 2,
                        };
                        let (blk, seen) = sym_blocks.entry((gi, kind_tag)).or_insert_with(|| {
                            let id = next_block_id;
                            next_block_id += 1;
                            (id, BTreeSet::new())
                        });
                        if !seen.insert(ki) {
                            return None;
                        }
                        match sr {
                            SlotRef::Phase(i) => slot_key_p[i] = Some((*blk, (gi, ki))),
                            SlotRef::Data(j) => {
                                slot_key_d[j] = Some((*blk, (gi, ki)));
                                slot_block_d[j] = *blk;
                            }
                            SlotRef::Nat(k) => {
                                slot_key_n[k] = Some((*blk, (gi, ki)));
                                slot_block_n[k] = *blk;
                            }
                        }
                        layout_entries.push((SlotKeyMeta::Sym(gi, ki), sr));
                    } else {
                        let ak = AtomKey::from_key_free_atom(atom, all_keys)?;
                        let aid = ctx.atom_id_of(ak);
                        let blk = next_block_id;
                        next_block_id += 1;
                        match sr {
                            SlotRef::Data(j) => slot_block_d[j] = blk,
                            SlotRef::Nat(k) => slot_block_n[k] = blk,
                            SlotRef::Phase(_) => {}
                        }
                        layout_entries.push((SlotKeyMeta::Fixed(aid), sr));
                    }
                }
                // Every symmetric sort block must cover ALL elements of its sort
                // (required by `infoAllSortKeys` in `ConfluenceSymCertificate.lean`).
                for ((gi, _), (_, seen)) in &sym_blocks {
                    if seen.len() != groups[*gi].keys.len() {
                        return None;
                    }
                }
                var_layout.push(VarLayoutMeta::Map(layout_entries));
            }
        }
    }

    // Intern key-free phase atoms for every phase slot & phase index.
    let mut phase_atom = vec![vec![0usize; layout.phase_count]; p_count];
    for (i, dom) in layout.phase_domains.iter().enumerate() {
        for (ph, atom) in dom.iter().enumerate() {
            let ak = AtomKey::from_key_free_atom(atom, all_keys)?;
            phase_atom[i][ph] = ctx.atom_id_of(ak);
        }
    }

    Some(SlotMeta { slot_key_p, slot_key_d, slot_key_n, slot_block_d, slot_block_n, phase_atom, var_layout })
}

struct ActionFamilyData {
    act_fam: Vec<usize>,
    act_args: Vec<Vec<(usize, usize)>>,
    fam_count: usize,
    tau_guard_forms: Vec<String>,
    tau_cond_forms: Vec<BTreeMap<usize, String>>,
    tau_data_exprs: Vec<BTreeMap<usize, String>>,
    tau_nat_other_exprs: Vec<BTreeMap<usize, String>>,
    act_forms: Vec<String>,
}

struct RawFamily {
    is_tau: bool,
    template_expr: Expr,
    arg_locals: Vec<(LocalId, usize)>,
    tau_guard: Option<Expr>,
    tau_conds: BTreeMap<usize, Expr>,
    tau_data: BTreeMap<usize, Expr>,
    tau_nat_other: BTreeMap<usize, Expr>,
}

fn subst_key_free_bindings(expr: &Expr, bindings: &[(LocalId, CfgValue)], groups: &[GroupInfo]) -> (Expr, Vec<(LocalId, usize, usize)>) {
    let mut cur = expr.clone();
    let mut sym_args = Vec::new();
    for (lid, val) in bindings {
        if let Some((gi, ki)) = cfg_val_sym_key(val, groups) {
            sym_args.push((*lid, gi, ki));
        } else {
            let lit = Expr::new(ExprKind::CfgLiteral(Arc::new(val.clone())), cur.span);
            cur = subst_local(&cur, *lid, &lit);
        }
    }
    (cur, sym_args)
}

fn expr_map_alpha_eq(a: &BTreeMap<usize, Expr>, b: &BTreeMap<usize, Expr>) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|((ka, ea), (kb, eb))| ka == kb && expr_alpha_eq(ea, eb))
}

#[allow(clippy::too_many_arguments)]
fn build_action_families(
    actions: &[ConfluenceActionInput],
    analysis: &ConfluenceAnalysis,
    groups: &[GroupInfo],
    _all_keys: &MovedKeys,
    slot_meta: &SlotMeta,
    sym_norm: &mut SymNormalizer<'_>,
    ctx: &mut LowerCtx<'_>,
) -> Option<ActionFamilyData> {
    let tau_count = analysis.tau_original_indices.len();
    let act_count = analysis.action_order.len();
    let mut families: Vec<RawFamily> = Vec::new();
    let mut act_fam = Vec::with_capacity(act_count);
    let mut act_args = Vec::with_capacity(act_count);

    for (reordered_idx, &orig_idx) in analysis.action_order.iter().enumerate() {
        let inp = &actions[orig_idx];
        let is_tau = reordered_idx < tau_count;
        let (expr_kf, sym_bindings) = subst_key_free_bindings(&inp.expr, &inp.bindings, groups);
        let norm_expr = sym_norm.normalize_with_current_state(&expr_kf)?;
        let arg_locals: Vec<(LocalId, usize)> = sym_bindings.iter().map(|&(l, g, _)| (l, g)).collect();
        let arg_keys: Vec<(usize, usize)> = sym_bindings.iter().map(|&(_, g, k)| (g, k)).collect();

        let (tau_guard, tau_conds, tau_data, tau_nat_other) = if is_tau {
            let (tg, _) = subst_key_free_bindings(&analysis.tau_guard_exprs[reordered_idx], &inp.bindings, groups);
            let tg_norm = sym_norm.normalize_with_current_state(&tg)?;
            let mut tc_map = BTreeMap::new();
            for (&cid, ce) in &analysis.tau_cond_exprs[reordered_idx] {
                let (ce_kf, _) = subst_key_free_bindings(ce, &inp.bindings, groups);
                tc_map.insert(cid, sym_norm.normalize_with_current_state(&ce_kf)?);
            }
            let mut td_map = BTreeMap::new();
            for (&j, de) in &analysis.tau_data_exprs[reordered_idx] {
                let blk = slot_meta.slot_block_d[j];
                let (de_kf, _) = subst_key_free_bindings(de, &inp.bindings, groups);
                let dn = sym_norm.normalize_with_current_state(&de_kf)?;
                if let Some(prev) = td_map.get(&blk) {
                    if !expr_alpha_eq(prev, &dn) {
                        return None;
                    }
                } else {
                    td_map.insert(blk, dn);
                }
            }
            let mut tn_map = BTreeMap::new();
            for (&k, ne) in &analysis.tau_nat_other_exprs[reordered_idx] {
                let blk = slot_meta.slot_block_n[k];
                let (ne_kf, _) = subst_key_free_bindings(ne, &inp.bindings, groups);
                let nn = sym_norm.normalize_with_current_state(&ne_kf)?;
                if let Some(prev) = tn_map.get(&blk) {
                    if !expr_alpha_eq(prev, &nn) {
                        return None;
                    }
                } else {
                    tn_map.insert(blk, nn);
                }
            }
            (Some(tg_norm), tc_map, td_map, tn_map)
        } else {
            (None, BTreeMap::new(), BTreeMap::new(), BTreeMap::new())
        };

        let existing = families.iter().position(|f| {
            f.is_tau == is_tau
                && f.arg_locals == arg_locals
                && expr_alpha_eq(&f.template_expr, &norm_expr)
                && match (&f.tau_guard, &tau_guard) {
                    (Some(a), Some(b)) => expr_alpha_eq(a, b),
                    (None, None) => true,
                    _ => false,
                }
                && expr_map_alpha_eq(&f.tau_conds, &tau_conds)
                && expr_map_alpha_eq(&f.tau_data, &tau_data)
                && expr_map_alpha_eq(&f.tau_nat_other, &tau_nat_other)
        });
        let fid = match existing {
            Some(id) => id,
            None => {
                let id = families.len();
                families.push(RawFamily { is_tau, template_expr: norm_expr, arg_locals, tau_guard, tau_conds, tau_data, tau_nat_other });
                id
            }
        };
        act_fam.push(fid);
        act_args.push(arg_keys);
    }

    lower_action_families(&families, act_fam, act_args, ctx)
}

fn lower_action_families(
    families: &[RawFamily],
    act_fam: Vec<usize>,
    act_args: Vec<Vec<(usize, usize)>>,
    ctx: &mut LowerCtx<'_>,
) -> Option<ActionFamilyData> {
    // Lower each family's `EquivRule` ASTs with its symmetric locals bound in reverse
    // so de Bruijn indices `0, 1, ...` match `argsEnv (actArgs a)`.
    let mut tau_guard_forms = Vec::with_capacity(families.len());
    let mut tau_cond_forms = Vec::with_capacity(families.len());
    let mut tau_data_exprs = Vec::with_capacity(families.len());
    let mut tau_nat_other_exprs = Vec::with_capacity(families.len());
    let mut act_forms = Vec::with_capacity(families.len());

    for fam in families {
        for &(lid, gi) in fam.arg_locals.iter().rev() {
            ctx.push_sym_key_local(lid, gi);
        }
        let res = (|| -> Option<()> {
            if fam.is_tau {
                let tg = ctx.lower_form(fam.tau_guard.as_ref()?, false)?;
                let mut tcs = BTreeMap::new();
                for (&cid, ce) in &fam.tau_conds {
                    tcs.insert(cid, ctx.lower_form(ce, false)?);
                }
                let mut tds = BTreeMap::new();
                for (&blk, de) in &fam.tau_data {
                    tds.insert(blk, ctx.lower_expr(de, false)?);
                }
                let mut tns = BTreeMap::new();
                for (&blk, ne) in &fam.tau_nat_other {
                    tns.insert(blk, ctx.lower_expr(ne, false)?);
                }
                tau_guard_forms.push(tg);
                tau_cond_forms.push(tcs);
                tau_data_exprs.push(tds);
                tau_nat_other_exprs.push(tns);
                act_forms.push("Form.truth true".to_owned());
            } else {
                let af = ctx.lower_form(&fam.template_expr, true)?;
                tau_guard_forms.push("Form.truth false".to_owned());
                tau_cond_forms.push(BTreeMap::new());
                tau_data_exprs.push(BTreeMap::new());
                tau_nat_other_exprs.push(BTreeMap::new());
                act_forms.push(af);
            }
            Some(())
        })();
        for &(lid, _) in &fam.arg_locals {
            ctx.pop_bound_local(lid);
        }
        res?;
    }

    Some(ActionFamilyData {
        act_fam,
        act_args,
        fam_count: families.len(),
        tau_guard_forms,
        tau_cond_forms,
        tau_data_exprs,
        tau_nat_other_exprs,
        act_forms,
    })
}

fn phase_expr_eq(a: &PhaseExpr, b: &PhaseExpr) -> bool {
    match (a, b) {
        (PhaseExpr::Const(x), PhaseExpr::Const(y)) => x == y,
        (PhaseExpr::Ite { cond_id: c1, yes: y1, no: n1 }, PhaseExpr::Ite { cond_id: c2, yes: y2, no: n2 }) => {
            c1 == c2 && phase_expr_eq(y1, y2) && phase_expr_eq(n1, n2)
        }
        _ => false,
    }
}

fn perm_slot(slot_keys: &[Option<(usize, (usize, usize))>], gen: &[Vec<usize>], idx: usize) -> Option<usize> {
    let Some((blk, (g, k))) = slot_keys[idx] else {
        return Some(idx);
    };
    let k2 = gen[g][k];
    slot_keys.iter().position(|e| *e == Some((blk, (g, k2))))
}

fn perm_act(act_fam: &[usize], act_args: &[Vec<(usize, usize)>], gen: &[Vec<usize>], a: usize) -> Option<usize> {
    let fam = act_fam[a];
    let img: Vec<(usize, usize)> = act_args[a].iter().map(|&(g, k)| (g, gen[g][k])).collect();
    act_fam.iter().zip(act_args.iter()).position(|(&f, args)| f == fam && *args == img)
}

fn verify_generator_invariance(
    analysis: &ConfluenceAnalysis,
    meta: &SlotMeta,
    fams: &ActionFamilyData,
    generators: &[Vec<Vec<usize>>],
) -> bool {
    let p_count = analysis.layout.phase_slot_count();
    let d_count = analysis.layout.data_count;
    let n_count = analysis.layout.nat_count;
    let act_count = analysis.actions.len();
    let tau_count = analysis.tau_original_indices.len();

    // Verify action `(fam, args)` uniqueness.
    for a in 0..act_count {
        for b in (a + 1)..act_count {
            if fams.act_fam[a] == fams.act_fam[b] && fams.act_args[a] == fams.act_args[b] {
                return false;
            }
        }
    }

    for gen in generators {
        let Some(p_map) = (0..p_count).map(|i| perm_slot(&meta.slot_key_p, gen, i)).collect::<Option<Vec<_>>>() else {
            return false;
        };
        let Some(d_map) = (0..d_count).map(|j| perm_slot(&meta.slot_key_d, gen, j)).collect::<Option<Vec<_>>>() else {
            return false;
        };
        let Some(n_map) = (0..n_count).map(|k| perm_slot(&meta.slot_key_n, gen, k)).collect::<Option<Vec<_>>>() else {
            return false;
        };
        let Some(a_map) = (0..act_count).map(|a| perm_act(&fams.act_fam, &fams.act_args, gen, a)).collect::<Option<Vec<_>>>() else {
            return false;
        };

        for (i, &i2) in p_map.iter().enumerate() {
            if analysis.phase_rank[i2] != analysis.phase_rank[i]
                || analysis.obs_phase_class[i2] != analysis.obs_phase_class[i]
                || meta.phase_atom[i2] != meta.phase_atom[i]
            {
                return false;
            }
        }
        for (j, &j2) in d_map.iter().enumerate() {
            if analysis.obs_data[j2] != analysis.obs_data[j] || meta.slot_block_d[j2] != meta.slot_block_d[j] {
                return false;
            }
        }
        for (k, &k2) in n_map.iter().enumerate() {
            if analysis.nat_measure_kind[k2] != analysis.nat_measure_kind[k]
                || analysis.obs_nat[k2] != analysis.obs_nat[k]
                || meta.slot_block_n[k2] != meta.slot_block_n[k]
            {
                return false;
            }
        }
        for (a, &a2) in a_map.iter().enumerate() {
            if fams.act_fam[a2] != fams.act_fam[a] || (a2 < tau_count) != (a < tau_count) {
                return false;
            }
            let rw = &analysis.actions[a];
            let rw2 = &analysis.actions[a2];
            for (i, &i2) in p_map.iter().enumerate() {
                if rw2.reads_phase[i2] != rw.reads_phase[i]
                    || rw2.writes_phase[i2] != rw.writes_phase[i]
                    || rw2.guard_phase[i2] != rw.guard_phase[i]
                {
                    return false;
                }
            }
            for (j, &j2) in d_map.iter().enumerate() {
                if rw2.reads_data[j2] != rw.reads_data[j] || rw2.writes_data[j2] != rw.writes_data[j] {
                    return false;
                }
            }
            for (k, &k2) in n_map.iter().enumerate() {
                if rw2.reads_nat[k2] != rw.reads_nat[k] || rw2.writes_nat[k2] != rw.writes_nat[k] {
                    return false;
                }
            }
        }
        for (t, &t2) in a_map.iter().enumerate().take(tau_count) {
            if t2 >= tau_count {
                return false;
            }
            for (i, &i2) in p_map.iter().enumerate() {
                if !phase_expr_eq(&analysis.tau_phase_exprs[t2][i2], &analysis.tau_phase_exprs[t][i]) {
                    return false;
                }
            }
            for (k, &k2) in n_map.iter().enumerate() {
                if analysis.tau_nat_ops[t2][k2] != analysis.tau_nat_ops[t][k] {
                    return false;
                }
            }
        }
    }
    true
}

fn fmt_key(g: usize, k: usize) -> String {
    format!("⟨⟨{g}, by decide⟩, ⟨{k}, by decide⟩⟩")
}

fn fmt_slot_ref(sr: SlotRef) -> String {
    match sr {
        SlotRef::Phase(i) => format!(".phase ⟨{i}, by decide⟩"),
        SlotRef::Data(j) => format!(".data ⟨{j}, by decide⟩"),
        SlotRef::Nat(k) => format!(".nat ⟨{k}, by decide⟩"),
    }
}

fn emit_slot_keys(out: &mut String, name: &str, count_ty: &str, keys: &[Option<(usize, (usize, usize))>]) {
    writeln!(out, "def {name} (i : Fin {count_ty}) : Option (Nat × List (Key groupSizes)) :=").unwrap();
    writeln!(out, "  match i.val with").unwrap();
    for (idx, entry) in keys.iter().enumerate() {
        if let Some((blk, (g, k))) = entry {
            writeln!(out, "  | {idx} => some ({blk}, [{}])", fmt_key(*g, *k)).unwrap();
        }
    }
    writeln!(out, "  | _ => none\n").unwrap();
}

fn emit_nat_vec(out: &mut String, name: &str, count_ty: &str, vals: &[usize]) {
    writeln!(out, "def {name} (i : Fin {count_ty}) : Nat :=").unwrap();
    writeln!(out, "  match i.val with").unwrap();
    for (idx, &v) in vals.iter().enumerate() {
        if v > 0 {
            writeln!(out, "  | {idx} => {v}").unwrap();
        }
    }
    writeln!(out, "  | _ => 0\n").unwrap();
}

#[allow(clippy::too_many_arguments)]
fn emit_certificate(
    program: &Program,
    groups: &[GroupInfo],
    generators: &[Vec<Vec<usize>>],
    ctx: &mut LowerCtx<'_>,
    initial: &Expr,
    analysis: &ConfluenceAnalysis,
    meta: &SlotMeta,
    fams: &ActionFamilyData,
    init_form: &str,
    obs_form: &str,
) -> Option<OpenCert> {
    // Render constant values before `write_common_header` so any key-free atoms
    // inside them are interned into `ctx.atoms`.
    let lowered_consts = ctx.lowered_consts.clone();
    let rendered_consts: Vec<String> = lowered_consts.iter().map(|c| c.to_lean(&mut |k| ctx.atom_id_of(k))).collect();

    let mut out = String::new();
    out.push_str(include_str!("../../EquivSymCertificate.lean"));
    out.push_str(include_str!("../../OrbitQuotient.lean"));
    out.push_str(include_str!("../../SubgroupSymCertificate.lean"));
    out.push_str(include_str!("../../ConfluenceCertificate.lean"));
    out.push_str(include_str!("../../ConfluenceSymCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedConfluenceSymmetry\n");
    out.push_str(
        "open TlxOptimization EquivRule SubgroupSymRule ConfluenceRule ConfluenceSymRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n\n",
    );

    equiv_out::write_common_header(&mut out, groups, program.vars.len(), ctx, initial);
    equiv_out::write_subgroup_consts_and_generators(&mut out, &rendered_consts, generators);
    writeln!(out, "abbrev VarCount : Nat := {}", program.vars.len()).unwrap();
    writeln!(out, "abbrev FamCount : Nat := {}", fams.fam_count).unwrap();
    emit_slot_tables(&mut out, analysis);

    emit_sym_slot_tables(&mut out, meta);
    emit_family_tables(&mut out, fams, init_form, obs_form);
    emit_slot_spec(&mut out);

    out.push_str(
        "structure Semantics (A : Type) [HasNatAtom A] where\n\
         \x20 ops : AtomOps A\n\n\
         variable {A : Type} [HasNatAtom A] (sem : Semantics A)\n\n\
         theorem generators_valid : generatorsValid consts generators = true := by decide\n\n\
         def model : ConfluenceSymRule.Model GroupCount groupSizes VarCount PCount PhaseCount DCount NCount ActCount TauCount FamCount consts generators A where\n\
         \x20 toSlotSpec := slotSpec\n\
         \x20 ops := sem.ops\n\
         \x20 slotKeyP := slotKeyP\n\
         \x20 slotKeyD := slotKeyD\n\
         \x20 slotKeyN := slotKeyN\n\
         \x20 slotBlockD := slotBlockD\n\
         \x20 slotBlockN := slotBlockN\n\
         \x20 phaseAtom := phaseAtom\n\
         \x20 varLayout := varLayout\n\
         \x20 actFam := actFam\n\
         \x20 actArgs := actArgs\n\
         \x20 initForm := initForm\n\
         \x20 obsForm := obsForm\n\
         \x20 tauGuardForm := tauGuardForm\n\
         \x20 tauCondForm := tauCondForm\n\
         \x20 tauDataExpr := tauDataExpr\n\
         \x20 tauNatOtherExpr := tauNatOtherExpr\n\
         \x20 actForm := actForm\n\
         \x20 generatorsValidOk := generators_valid\n\
         \x20 slotPUnique := by decide\n\
         \x20 slotDUnique := by decide\n\
         \x20 slotNUnique := by decide\n\
         \x20 slotPFull := by decide\n\
         \x20 slotDFull := by decide\n\
         \x20 slotNFull := by decide\n\
         \x20 actUnique := by decide\n\
         \x20 genSymOk := by decide\n\n",
    );

    let tail = build_theorem_tail();
    Some(OpenCert::new_confluence(out, &tail, "GeneratedConfluenceSymmetry"))
}

fn emit_sym_slot_tables(out: &mut String, meta: &SlotMeta) {
    emit_slot_keys(out, "slotKeyP", "PCount", &meta.slot_key_p);
    emit_slot_keys(out, "slotKeyD", "DCount", &meta.slot_key_d);
    emit_slot_keys(out, "slotKeyN", "NCount", &meta.slot_key_n);
    emit_nat_vec(out, "slotBlockD", "DCount", &meta.slot_block_d);
    emit_nat_vec(out, "slotBlockN", "NCount", &meta.slot_block_n);

    writeln!(out, "def phaseAtom (i : Fin PCount) (p : Fin PhaseCount) : Nat :=").unwrap();
    writeln!(out, "  match i.val, p.val with").unwrap();
    for (i, row) in meta.phase_atom.iter().enumerate() {
        for (ph, &aid) in row.iter().enumerate() {
            if aid > 0 {
                writeln!(out, "  | {i}, {ph} => {aid}").unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => 0\n").unwrap();

    writeln!(out, "def varLayout (v : Fin VarCount) : VarSlotDesc groupSizes PCount DCount NCount :=").unwrap();
    writeln!(out, "  match v.val with").unwrap();
    for (vi, vl) in meta.var_layout.iter().enumerate() {
        match vl {
            VarLayoutMeta::Scalar(sr) => {
                writeln!(out, "  | {vi} => .scalar ({})", fmt_slot_ref(*sr)).unwrap();
            }
            VarLayoutMeta::Map(entries) => {
                let items: Vec<String> = entries
                    .iter()
                    .map(|(sk, sr)| {
                        let sk_s = match sk {
                            SlotKeyMeta::Fixed(aid) => format!(".fixed {aid}"),
                            SlotKeyMeta::Sym(g, k) => format!(".sym {}", fmt_key(*g, *k)),
                        };
                        format!("({sk_s}, {})", fmt_slot_ref(*sr))
                    })
                    .collect();
                writeln!(out, "  | {vi} => .map [{}]", items.join(", ")).unwrap();
            }
        }
    }
    writeln!(out, "  | _ => .map []\n").unwrap();
}

fn emit_family_tables(out: &mut String, fams: &ActionFamilyData, init_form: &str, obs_form: &str) {
    writeln!(out, "def actFam (a : Fin ActCount) : Fin FamCount :=").unwrap();
    writeln!(out, "  match a.val with").unwrap();
    for (a, &fid) in fams.act_fam.iter().enumerate() {
        writeln!(out, "  | {a} => ⟨{fid}, by decide⟩").unwrap();
    }
    writeln!(out, "  | _ => ⟨0, by decide⟩\n").unwrap();

    writeln!(out, "def actArgs (a : Fin ActCount) : List (Key groupSizes) :=").unwrap();
    writeln!(out, "  match a.val with").unwrap();
    for (a, args) in fams.act_args.iter().enumerate() {
        if !args.is_empty() {
            let items: Vec<String> = args.iter().map(|&(g, k)| fmt_key(g, k)).collect();
            writeln!(out, "  | {a} => [{}]", items.join(", ")).unwrap();
        }
    }
    writeln!(out, "  | _ => []\n").unwrap();

    writeln!(out, "def initForm : Form GroupCount ExtVar := {init_form}").unwrap();
    writeln!(out, "def obsForm : Form GroupCount ExtVar := {obs_form}\n").unwrap();

    writeln!(out, "def tauGuardForm (f : Fin FamCount) : Form GroupCount ExtVar :=").unwrap();
    writeln!(out, "  match f.val with").unwrap();
    for (fi, s) in fams.tau_guard_forms.iter().enumerate() {
        if s != "Form.truth false" {
            writeln!(out, "  | {fi} => {s}").unwrap();
        }
    }
    writeln!(out, "  | _ => Form.truth false\n").unwrap();

    writeln!(out, "def tauCondForm (f : Fin FamCount) (cid : Nat) : Form GroupCount ExtVar :=").unwrap();
    writeln!(out, "  match f.val, cid with").unwrap();
    for (fi, cs) in fams.tau_cond_forms.iter().enumerate() {
        for (&cid, s) in cs {
            writeln!(out, "  | {fi}, {cid} => {s}").unwrap();
        }
    }
    writeln!(out, "  | _, _ => Form.truth false\n").unwrap();

    writeln!(out, "def tauDataExpr (f : Fin FamCount) (blk : Nat) : Expr GroupCount ExtVar :=").unwrap();
    writeln!(out, "  match f.val, blk with").unwrap();
    for (fi, ds) in fams.tau_data_exprs.iter().enumerate() {
        for (&blk, s) in ds {
            writeln!(out, "  | {fi}, {blk} => {s}").unwrap();
        }
    }
    writeln!(out, "  | _, _ => Expr.err\n").unwrap();

    writeln!(out, "def tauNatOtherExpr (f : Fin FamCount) (blk : Nat) : Expr GroupCount ExtVar :=").unwrap();
    writeln!(out, "  match f.val, blk with").unwrap();
    for (fi, ns) in fams.tau_nat_other_exprs.iter().enumerate() {
        for (&blk, s) in ns {
            writeln!(out, "  | {fi}, {blk} => {s}").unwrap();
        }
    }
    writeln!(out, "  | _, _ => Expr.err\n").unwrap();

    writeln!(out, "def actForm (f : Fin FamCount) : Form GroupCount ExtVar :=").unwrap();
    writeln!(out, "  match f.val with").unwrap();
    for (fi, s) in fams.act_forms.iter().enumerate() {
        if s != "Form.truth true" {
            writeln!(out, "  | {fi} => {s}").unwrap();
        }
    }
    writeln!(out, "  | _ => Form.truth true\n").unwrap();
}

fn build_theorem_tail() -> String {
    let mut tail = String::new();
    tail.push_str("def before := (model sem).concrete\n");
    tail.push_str("def intermediate := (model sem).intermediate\n");
    tail.push_str("def project := (model sem).symProject\n");
    tail.push_str("def tauAll := (model sem).slotModel.tauAll\n");
    tail.push_str("def tauPrio := (model sem).slotModel.tauPrio\n");
    tail.push_str("def measure := (model sem).slotModel.measure\n");
    tail.push_str("def after (rep : Quotient (model sem).orbitQuotient.setoid → (model sem).SlotState) := (model sem).reduced rep\n");
    tail.push_str(
        "theorem certificate : ConfluenceCert (before sem) (tauAll sem) (tauPrio sem) (measure sem) := (model sem).slotModel.certificate\n",
    );
    tail.push_str(
        "theorem symmetry_certificate : Certificate (before sem) (intermediate sem) (project sem) := (model sem).symmetry_certificate\n",
    );
    tail.push_str(
        "theorem confluence_quotient_certificate\n\
         \x20 (rep : Quotient (model sem).orbitQuotient.setoid → (model sem).SlotState)\n\
         \x20 (hrep : ∀ q, project sem (rep q) = q) :\n\
         \x20 ConfluenceCert (intermediate sem)\n\
         \x20   (tauAllQ (model sem).orbitQuotient (tauAll sem))\n\
         \x20   (tauPrioQ (model sem).orbitQuotient (tauPrio sem) rep)\n\
         \x20   (measureQ (model sem).orbitQuotient (measure sem) (fun _ hp s => (model sem).measure_rename hp s)) :=\n\
         \x20 (model sem).confluence_quotient_certificate rep hrep\n",
    );
    tail.push_str(
        "theorem optimization_correct\n\
         \x20 (rep : Quotient (model sem).orbitQuotient.setoid → (model sem).SlotState)\n\
         \x20 (hrep : ∀ q, project sem (rep q) = q) :\n\
         \x20 (∀ s, Reachable (before sem) s → (before sem).safe s) ↔\n\
         \x20 (∀ q, Reachable (after sem rep) q → (after sem rep).safe q) :=\n\
         \x20 (model sem).optimization_correct rep hrep\n",
    );
    tail.push_str(
        "theorem specification_correct\n\
         \x20 (rep : Quotient (model sem).orbitQuotient.setoid → (model sem).SlotState)\n\
         \x20 (hrep : ∀ q, project sem (rep q) = q) :\n\
         \x20 (∀ s, Reachable (withStuttering (before sem)) s → (before sem).safe s) ↔\n\
         \x20 (∀ q, Reachable (withStuttering (after sem rep)) q → (after sem rep).safe q) :=\n\
         \x20 (model sem).specification_correct rep hrep\n",
    );
    tail.push_str(
        "theorem counterexample_lifts\n\
         \x20 (rep : Quotient (model sem).orbitQuotient.setoid → (model sem).SlotState)\n\
         \x20 (hrep : ∀ q, project sem (rep q) = q)\n\
         \x20 {q} (hq : Reachable (after sem rep) q) (bad : ¬ (after sem rep).safe q) :\n\
         \x20 ∃ s, Reachable (before sem) s ∧ project sem s = q ∧ ¬ (before sem).safe s :=\n\
         \x20 (model sem).counterexample_lifts rep hrep hq bad\n",
    );
    tail.push_str(
        "theorem deadlock_preserved\n\
         \x20 (rep : Quotient (model sem).orbitQuotient.setoid → (model sem).SlotState)\n\
         \x20 (hrep : ∀ q, project sem (rep q) = q) :\n\
         \x20 (∃ s, Reachable (before sem) s ∧ ¬ ∃ t, (before sem).next s t) ↔\n\
         \x20 (∃ q, Reachable (after sem rep) q ∧ ¬ ∃ r, (after sem rep).next q r) :=\n\
         \x20 (model sem).deadlock_preserved rep hrep\n",
    );
    tail.push_str(
        "theorem orbit_key_equivalent (a b : (model sem).SlotState) :\n\
         \x20 project sem a = project sem b ↔ (model sem).orbitQuotient.Orbit a b :=\n\
         \x20 (model sem).orbit_key_equivalent a b\n",
    );
    for thm in [
        "generators_valid",
        "certificate",
        "symmetry_certificate",
        "confluence_quotient_certificate",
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
