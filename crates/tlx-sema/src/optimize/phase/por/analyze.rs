//! Action independence, NES/interference table synthesis, visibility masks,
//! and symmetry orbit-equivariance verification for `StubbornPorCertificate.lean`.

use std::collections::{BTreeMap, BTreeSet};

use crate::hir::{Expr, ExprKind, LocalId};
use crate::Program;

use super::super::action_dep::{
    action_expr_stutter_accepts_total, analyze_action_footprint, atom_to_cfg, build_sym_generators, effect_can_enable, record_expr_reads,
    record_non_union_set_reads, ActionFootprint, AtomPerm, CmpOp, GuardAtom, NormalizedAction, SlotEffect, SlotLayout, SlotLayoutConfig,
    SlotPath, SlotRef, SlotStep, SymContext,
};
use super::super::domain::{cfg_atom, Atom};
use super::super::hir_util::expr_alpha_eq_strict_atoms;
use super::super::spec::{CheckSpec, SymGroupKind};
use super::super::{Branch, EvalCtx};
use super::{PorCmpOp, PorGuardAtom, PorGuardPred, PorSlotStep};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LeanNatOp {
    Keep,
    AddRange(i32, i32),
    Monotone,
    Other,
}

impl LeanNatOp {
    fn from_effect(eff: &SlotEffect) -> Self {
        match *eff {
            SlotEffect::Unchanged => Self::Keep,
            SlotEffect::NatDelta { min_delta, max_delta } => Self::AddRange(min_delta, max_delta),
            SlotEffect::NatMonotone => Self::Monotone,
            _ => Self::Other,
        }
    }

    fn is_write(self) -> bool {
        self != Self::Keep
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum LeanSetOp {
    Keep,
    Union(Option<Vec<usize>>),
    Other,
}

impl LeanSetOp {
    pub(super) fn is_keep(&self) -> bool {
        matches!(self, Self::Keep)
    }

    pub(super) fn is_union(&self) -> bool {
        matches!(self, Self::Union(_))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum LeanPorGuard {
    PhaseEq { slot: usize, phase_idx: usize },
    PhaseNe { slot: usize, phase_idx: usize },
    PhaseIn { slot: usize, mask: u64 },
    NatCmp { slot: usize, op: CmpOp, bound: i32 },
    SetNonEmpty { slot: usize },
    SetHasTag { slot: usize, tag_id: usize },
}

#[derive(Clone, Debug)]
pub(super) struct SlotReadMask {
    pub phase: Vec<bool>,
    pub data: Vec<bool>,
    pub nat: Vec<bool>,
    pub set: Vec<bool>,
}

impl SlotReadMask {
    fn empty(p: usize, d: usize, n: usize, s: usize) -> Self {
        Self { phase: vec![false; p], data: vec![false; d], nat: vec![false; n], set: vec![false; s] }
    }

    fn from_exprs(ctx: EvalCtx<'_>, layout: &SlotLayout, exprs: &[Expr]) -> Self {
        let mut fp = ActionFootprint::empty(layout);
        let empty_aliases = BTreeMap::new();
        for e in exprs {
            record_expr_reads(ctx, layout, e, &empty_aliases, &mut fp);
        }
        Self { phase: fp.reads_phase, data: fp.reads_data, nat: fp.reads_nat, set: fp.reads_set }
    }
}

/// Complete lowered POR analysis ready for `StubbornPorCertificate.lean` emission.
pub(super) struct PorAnalysis {
    pub action_names: Vec<String>,
    pub p_count: usize,
    pub phase_count: usize,
    pub d_count: usize,
    pub n_count: usize,
    pub s_count: usize,
    pub gen_count: usize,
    pub reads_phase: Vec<Vec<bool>>,
    pub writes_phase: Vec<Vec<bool>>,
    pub reads_data: Vec<Vec<bool>>,
    pub writes_data: Vec<Vec<bool>>,
    pub reads_nat: Vec<Vec<bool>>,
    pub nat_ops: Vec<Vec<LeanNatOp>>,
    pub reads_set: Vec<Vec<bool>>,
    pub set_ops: Vec<Vec<LeanSetOp>>,
    pub lean_guards: Vec<Vec<LeanPorGuard>>,
    pub runtime_guards: Vec<Vec<PorGuardAtom>>,
    pub has_constraint: bool,
    pub has_action_constraint: bool,
    pub has_action_safe: bool,
    pub obs: SlotReadMask,
    pub cons: SlotReadMask,
    pub act_cons: SlotReadMask,
    pub act_safe: SlotReadMask,
    pub independent_masks: Vec<u64>,
    pub interference_masks: Vec<u64>,
    pub nes_masks: Vec<Vec<u64>>,
    pub invisible_mask: u64,
    pub act_perm: Vec<Vec<usize>>,
    pub act_perm_inv: Vec<Vec<usize>>,
    pub has_stubborn: bool,
    pub actions_symmetry_invariant: bool,
    pub details: Vec<String>,
}

struct TagInterner {
    ids: BTreeMap<Atom, usize>,
}

impl TagInterner {
    fn new() -> Self {
        Self { ids: BTreeMap::new() }
    }

    fn intern(&mut self, atom: &Atom) -> usize {
        if let Some(&id) = self.ids.get(atom) {
            return id;
        }
        let id = self.ids.len();
        self.ids.insert(atom.clone(), id);
        id
    }
}

struct ActionSummaries {
    reads_phase: Vec<Vec<bool>>,
    writes_phase: Vec<Vec<bool>>,
    reads_data: Vec<Vec<bool>>,
    writes_data: Vec<Vec<bool>>,
    reads_nat: Vec<Vec<bool>>,
    nat_ops: Vec<Vec<LeanNatOp>>,
    reads_set: Vec<Vec<bool>>,
    set_ops: Vec<Vec<LeanSetOp>>,
    lean_guards: Vec<Vec<LeanPorGuard>>,
    runtime_guards: Vec<Vec<PorGuardAtom>>,
    source_guards: Vec<Vec<GuardAtom>>,
}

fn collect_action_summaries(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    actions: &[NormalizedAction],
    fps: &[ActionFootprint],
) -> ActionSummaries {
    let n_acts = actions.len();
    let p_count = layout.phase_slot_count();
    let d_count = layout.data_count;
    let s_count = layout.set_count;
    let slot_paths = layout.slot_paths();
    let mut tags = TagInterner::new();

    let mut reads_phase = Vec::with_capacity(n_acts);
    let mut writes_phase: Vec<Vec<bool>> = Vec::with_capacity(n_acts);
    let mut reads_data = Vec::with_capacity(n_acts);
    let mut writes_data: Vec<Vec<bool>> = Vec::with_capacity(n_acts);
    let mut reads_nat = Vec::with_capacity(n_acts);
    let mut nat_ops = Vec::with_capacity(n_acts);
    let mut reads_set = Vec::with_capacity(n_acts);
    let mut set_ops = Vec::with_capacity(n_acts);
    let mut lean_guards = Vec::with_capacity(n_acts);
    let mut runtime_guards = Vec::with_capacity(n_acts);
    let mut source_guards = Vec::with_capacity(n_acts);

    for (act, fp) in actions.iter().zip(fps) {
        let a_nat_ops: Vec<LeanNatOp> = fp.nat_effects.iter().map(LeanNatOp::from_effect).collect();
        let a_set_ops: Vec<LeanSetOp> = fp
            .set_effects
            .iter()
            .map(|eff| match eff {
                SlotEffect::Unchanged => LeanSetOp::Keep,
                SlotEffect::SetUnion { added_record_type_tags } => {
                    let t_ids = added_record_type_tags.as_ref().map(|ts| ts.iter().map(|t| tags.intern(t)).collect());
                    LeanSetOp::Union(t_ids)
                }
                _ => LeanSetOp::Other,
            })
            .collect();

        // Refine `reads_set` using `action_dep::record_non_union_set_reads` so
        // pure `S' = S \cup added` appends do not spuriously mark `S` as read (`CODE-08`).
        let is_union: Vec<bool> = a_set_ops.iter().map(LeanSetOp::is_union).collect();
        let mut refined_reads_set = if s_count == 0 {
            Vec::new()
        } else {
            let mut tmp_fp = ActionFootprint::empty(layout);
            record_non_union_set_reads(ctx, layout, &act.expr, &act.aliases, &is_union, &mut tmp_fp);
            tmp_fp.reads_set
        };

        let mut a_reads_phase = fp.reads_phase.clone();
        let mut a_reads_nat = fp.reads_nat.clone();
        let (a_lean_g, a_rt_g, a_src_g) = lower_action_guards(layout, &slot_paths, &fp.guards, &mut tags);
        for g in &a_lean_g {
            match *g {
                LeanPorGuard::PhaseEq { slot, .. } | LeanPorGuard::PhaseNe { slot, .. } | LeanPorGuard::PhaseIn { slot, .. } => {
                    a_reads_phase[slot] = true;
                }
                LeanPorGuard::NatCmp { slot, .. } => a_reads_nat[slot] = true,
                LeanPorGuard::SetNonEmpty { slot } | LeanPorGuard::SetHasTag { slot, .. } => refined_reads_set[slot] = true,
            }
        }

        reads_phase.push(a_reads_phase);
        writes_phase.push((0..p_count).map(|i| fp.writes_phase(i)).collect());
        reads_data.push(fp.reads_data.clone());
        writes_data.push((0..d_count).map(|j| fp.writes_data(j)).collect());
        reads_nat.push(a_reads_nat);
        nat_ops.push(a_nat_ops);
        reads_set.push(refined_reads_set);
        set_ops.push(a_set_ops);
        lean_guards.push(a_lean_g);
        runtime_guards.push(a_rt_g);
        source_guards.push(a_src_g);
    }

    ActionSummaries {
        reads_phase,
        writes_phase,
        reads_data,
        writes_data,
        reads_nat,
        nat_ops,
        reads_set,
        set_ops,
        lean_guards,
        runtime_guards,
        source_guards,
    }
}

#[allow(clippy::too_many_arguments)]
fn compute_independence_matrix(
    sum: &ActionSummaries,
    nes_masks: &[Vec<u64>],
    n_acts: usize,
    phase_count: usize,
    has_constraint: bool,
    has_action_constraint: bool,
    has_action_safe: bool,
    cons_pres: &[bool],
    act_cons_pres: &[bool],
    act_safe_pres: &[bool],
) -> Vec<Vec<bool>> {
    let mut indep = vec![vec![false; n_acts]; n_acts];
    for a in 0..n_acts {
        for b in (a + 1)..n_acts {
            let constrained_ok = (!has_constraint || (cons_pres[a] && cons_pres[b]))
                && (!has_action_constraint || (act_cons_pres[a] && act_cons_pres[b]))
                && (!has_action_safe || (act_safe_pres[a] && act_safe_pres[b]));
            if !constrained_ok {
                continue;
            }
            let disj = slot_disjoint_indep(
                &sum.reads_phase[a],
                &sum.writes_phase[a],
                &sum.reads_data[a],
                &sum.writes_data[a],
                &sum.reads_nat[a],
                &sum.nat_ops[a],
                &sum.reads_set[a],
                &sum.set_ops[a],
                &sum.reads_phase[b],
                &sum.writes_phase[b],
                &sum.reads_data[b],
                &sum.writes_data[b],
                &sum.reads_nat[b],
                &sum.nat_ops[b],
                &sum.reads_set[b],
                &sum.set_ops[b],
            );
            let mut_ok = !disj && mutex_indep(a, b, &sum.lean_guards[a], &sum.lean_guards[b], &nes_masks[a], &nes_masks[b], phase_count);
            if disj || mut_ok {
                indep[a][b] = true;
                indep[b][a] = true;
            }
        }
    }
    indep
}

/// Compute per-guard NES enabler bitmasks once via the single shared semantic
/// owner `action_dep::effect_can_enable` (`CODE-08`), feeding both the emitted
/// NES table and directional mutex-independence checks.
fn compute_nes_masks(source_guards: &[Vec<GuardAtom>], fps: &[ActionFootprint]) -> Vec<Vec<u64>> {
    source_guards
        .iter()
        .map(|guards| {
            guards
                .iter()
                .map(|g| {
                    let mut m = 0u64;
                    for (b, fp_b) in fps.iter().enumerate() {
                        if effect_can_enable(g, fp_b) {
                            m |= 1u64 << b;
                        }
                    }
                    m
                })
                .collect()
        })
        .collect()
}

fn action_mask_preserved(sum: &ActionSummaries, n_acts: usize, mask: &SlotReadMask) -> Vec<bool> {
    (0..n_acts).map(|a| slot_mask_preserved(&sum.writes_phase[a], &sum.writes_data[a], &sum.nat_ops[a], &sum.set_ops[a], mask)).collect()
}

fn pack_por_masks(indep: &[Vec<bool>], invisible: &[bool]) -> Option<(Vec<u64>, Vec<u64>, u64, usize, usize)> {
    let n_acts = indep.len();
    let full_mask = full_mask_for(n_acts);
    let mut independent_masks = vec![0u64; n_acts];
    let mut pair_count = 0usize;
    for (a, row) in indep.iter().enumerate() {
        let mut mask = 0u64;
        for (b, &is_indep) in row.iter().enumerate() {
            if is_indep {
                mask |= 1u64 << b;
                if a < b {
                    pair_count += 1;
                }
            }
        }
        independent_masks[a] = mask;
    }
    if pair_count == 0 {
        return None;
    }
    let interference_masks: Vec<u64> = independent_masks.iter().map(|&im| full_mask & !im).collect();
    let mut invisible_mask = 0u64;
    let mut invisible_count = 0usize;
    for (a, &inv) in invisible.iter().enumerate() {
        if inv {
            invisible_mask |= 1u64 << a;
            invisible_count += 1;
        }
    }
    Some((independent_masks, interference_masks, invisible_mask, pair_count, invisible_count))
}

pub(super) fn analyze(
    program: &Program,
    ctx: EvalCtx<'_>,
    init_branches: &[Branch],
    actions: &[NormalizedAction],
    spec: CheckSpec<'_>,
    sym: &SymContext,
) -> Option<PorAnalysis> {
    let n_acts = actions.len();
    if !(2..=super::MAX_POR_ACTIONS).contains(&n_acts) {
        return None;
    }
    let sym_gens = build_sym_generators(sym)?;
    let has_int_sym = sym.groups.iter().any(|g| g.kind == SymGroupKind::Int) || sym_gens.iter().any(AtomPerm::moves_int);
    let action_refs: Vec<(&Expr, &BTreeMap<LocalId, Atom>)> = actions.iter().map(|a| (&a.expr, &a.aliases)).collect();
    let layout = SlotLayout::build(program, ctx, init_branches, &action_refs, None, SlotLayoutConfig::multi_dim())?;
    let (p_count, phase_count, d_count, n_count, s_count) =
        (layout.phase_slot_count(), layout.phase_count.max(1), layout.data_count, layout.nat_count, layout.set_count);

    let fps: Vec<ActionFootprint> =
        actions.iter().map(|act| analyze_action_footprint(program, ctx, &layout, &act.expr, &act.aliases)).collect();

    // `StubbornPorCertificate.lean` requires stuttering-accepting `ACTION_CONSTRAINT`
    // and `ACTION_PROP` when non-empty (matching `ConfluenceCertificate.lean`).
    let has_constraint = !spec.constraints.is_empty();
    let has_action_constraint = !spec.action_constraints.is_empty();
    let has_action_safe = !spec.action_props.is_empty();
    if (has_action_constraint && !spec.action_constraints.iter().all(|e| action_expr_stutter_accepts_total(ctx, &layout, e)))
        || (has_action_safe && !spec.action_props.iter().all(|e| action_expr_stutter_accepts_total(ctx, &layout, e)))
    {
        return None;
    }

    let mask_of = |active: bool, exprs: &[Expr]| {
        if active {
            SlotReadMask::from_exprs(ctx, &layout, exprs)
        } else {
            SlotReadMask::empty(p_count, d_count, n_count, s_count)
        }
    };
    let obs = SlotReadMask::from_exprs(ctx, &layout, spec.invariants);
    let cons = mask_of(has_constraint, spec.constraints);
    let act_cons = mask_of(has_action_constraint, spec.action_constraints);
    let act_safe = mask_of(has_action_safe, spec.action_props);

    let sum = collect_action_summaries(ctx, &layout, actions, &fps);
    let (act_perm, act_perm_inv) = build_action_perms(ctx, actions, &sym_gens, sym, has_int_sym)?;
    let actions_symmetry_invariant = act_perm.iter().all(|row| row.iter().enumerate().all(|(i, &img)| img == i));

    let obs_pres = action_mask_preserved(&sum, n_acts, &obs);
    let cons_pres = action_mask_preserved(&sum, n_acts, &cons);
    let act_cons_pres = action_mask_preserved(&sum, n_acts, &act_cons);
    let act_safe_pres = action_mask_preserved(&sum, n_acts, &act_safe);
    let mut invisible: Vec<bool> = (0..n_acts).map(|a| obs_pres[a] && cons_pres[a] && act_cons_pres[a] && act_safe_pres[a]).collect();
    let nes_masks = compute_nes_masks(&sum.source_guards, &fps);
    let mut indep = compute_independence_matrix(
        &sum,
        &nes_masks,
        n_acts,
        phase_count,
        has_constraint,
        has_action_constraint,
        has_action_safe,
        &cons_pres,
        &act_cons_pres,
        &act_safe_pres,
    );
    if !act_perm.is_empty() {
        enforce_orbit_equivariance(&mut indep, &mut invisible, &act_perm);
    }

    let (independent_masks, interference_masks, invisible_mask, pair_count, invisible_count) = pack_por_masks(&indep, &invisible)?;
    let full_mask = full_mask_for(n_acts);
    let has_stubborn = (0..n_acts).any(|a| ((invisible_mask >> a) & 1 != 0) && interference_masks[a] != full_mask);
    let mode_label = if has_stubborn { format!("{invisible_count} invisible (stubborn+sleep)") } else { "sleep-sets".to_owned() };
    let details = vec![format!("{n_acts} actions"), format!("{pair_count} independent pairs"), mode_label];

    Some(PorAnalysis {
        action_names: actions.iter().map(|a| a.name.clone()).collect(),
        p_count,
        phase_count,
        d_count,
        n_count,
        s_count,
        gen_count: act_perm.len(),
        reads_phase: sum.reads_phase,
        writes_phase: sum.writes_phase,
        reads_data: sum.reads_data,
        writes_data: sum.writes_data,
        reads_nat: sum.reads_nat,
        nat_ops: sum.nat_ops,
        reads_set: sum.reads_set,
        set_ops: sum.set_ops,
        lean_guards: sum.lean_guards,
        runtime_guards: sum.runtime_guards,
        has_constraint,
        has_action_constraint,
        has_action_safe,
        obs,
        cons,
        act_cons,
        act_safe,
        independent_masks,
        interference_masks,
        nes_masks,
        invisible_mask,
        act_perm,
        act_perm_inv,
        has_stubborn,
        actions_symmetry_invariant,
        details,
    })
}

fn full_mask_for(n: usize) -> u64 {
    if n >= 64 {
        u64::MAX
    } else {
        (1u64 << n) - 1
    }
}

fn slot_mask_preserved(w_p: &[bool], w_d: &[bool], n_ops: &[LeanNatOp], s_ops: &[LeanSetOp], mask: &SlotReadMask) -> bool {
    w_p.iter().zip(&mask.phase).all(|(&w, &o)| !(w && o))
        && w_d.iter().zip(&mask.data).all(|(&w, &o)| !(w && o))
        && n_ops.iter().zip(&mask.nat).all(|(&op, &o)| !(op.is_write() && o))
        && s_ops.iter().zip(&mask.set).all(|(op, &o)| op.is_keep() || !o)
}

#[allow(clippy::too_many_arguments)]
fn slot_disjoint_indep(
    rp_a: &[bool],
    wp_a: &[bool],
    rd_a: &[bool],
    wd_a: &[bool],
    rn_a: &[bool],
    no_a: &[LeanNatOp],
    rs_a: &[bool],
    so_a: &[LeanSetOp],
    rp_b: &[bool],
    wp_b: &[bool],
    rd_b: &[bool],
    wd_b: &[bool],
    rn_b: &[bool],
    no_b: &[LeanNatOp],
    rs_b: &[bool],
    so_b: &[LeanSetOp],
) -> bool {
    let phase_ok = (0..rp_a.len()).all(|i| !((wp_a[i] && rp_b[i]) || (wp_b[i] && rp_a[i]) || (wp_a[i] && wp_b[i])));
    let data_ok = (0..rd_a.len()).all(|j| !((wd_a[j] && rd_b[j]) || (wd_b[j] && rd_a[j]) || (wd_a[j] && wd_b[j])));
    let nat_ok = (0..rn_a.len()).all(|k| {
        let wa = no_a[k].is_write();
        let wb = no_b[k].is_write();
        !((wa && rn_b[k]) || (wb && rn_a[k]) || (wa && wb))
    });
    let set_ok = (0..rs_a.len()).all(|l| {
        let sa = &so_a[l];
        let sb = &so_b[l];
        (sa.is_keep() && sb.is_keep())
            || (sa.is_keep() && !rs_a[l])
            || (sb.is_keep() && !rs_b[l])
            || (sa.is_union() && sb.is_union() && !rs_a[l] && !rs_b[l])
    });
    phase_ok && data_ok && nat_ok && set_ok
}

fn mutex_indep(a: usize, b: usize, gs_a: &[LeanPorGuard], gs_b: &[LeanPorGuard], nes_a: &[u64], nes_b: &[u64], phase_count: usize) -> bool {
    gs_a.iter().enumerate().any(|(ia, ga)| {
        ((nes_a[ia] >> b) & 1 == 0)
            && gs_b.iter().enumerate().any(|(ib, gb)| ((nes_b[ib] >> a) & 1 == 0) && lean_guards_mutex(ga, gb, phase_count))
    })
}

fn lean_guards_mutex(g1: &LeanPorGuard, g2: &LeanPorGuard, phase_count: usize) -> bool {
    match (g1, g2) {
        (LeanPorGuard::PhaseEq { slot: i1, phase_idx: p1 }, LeanPorGuard::PhaseEq { slot: i2, phase_idx: p2 }) => i1 == i2 && p1 != p2,
        (LeanPorGuard::PhaseEq { slot: i1, phase_idx: p1 }, LeanPorGuard::PhaseNe { slot: i2, phase_idx: p2 })
        | (LeanPorGuard::PhaseNe { slot: i1, phase_idx: p1 }, LeanPorGuard::PhaseEq { slot: i2, phase_idx: p2 }) => i1 == i2 && p1 == p2,
        (LeanPorGuard::PhaseEq { slot: i1, phase_idx: p1 }, LeanPorGuard::PhaseIn { slot: i2, mask: m2 })
        | (LeanPorGuard::PhaseIn { slot: i2, mask: m2 }, LeanPorGuard::PhaseEq { slot: i1, phase_idx: p1 }) => {
            i1 == i2 && ((m2 >> p1) & 1) == 0
        }
        (LeanPorGuard::PhaseIn { slot: i1, mask: m1 }, LeanPorGuard::PhaseIn { slot: i2, mask: m2 }) => {
            let phase_mask = if phase_count >= 64 { u64::MAX } else { (1u64 << phase_count) - 1 };
            i1 == i2 && (m1 & m2 & phase_mask) == 0
        }
        (LeanPorGuard::NatCmp { slot: k1, op: o1, bound: b1 }, LeanPorGuard::NatCmp { slot: k2, op: o2, bound: b2 }) => {
            k1 == k2 && nat_cmp_disjoint(*o1, *b1, *o2, *b2)
        }
        _ => false,
    }
}

fn nat_cmp_disjoint(op1: CmpOp, b1: i32, op2: CmpOp, b2: i32) -> bool {
    let (b1, b2) = (i64::from(b1), i64::from(b2));
    match (op1, op2) {
        (CmpOp::Lt, CmpOp::Gt) => b1 <= b2 + 1,
        (CmpOp::Lt, CmpOp::Ge | CmpOp::Eq) | (CmpOp::Le, CmpOp::Gt) => b1 <= b2,
        (CmpOp::Le, CmpOp::Ge | CmpOp::Eq) => b1 < b2,
        (CmpOp::Gt, CmpOp::Lt) => b2 <= b1 + 1,
        (CmpOp::Gt, CmpOp::Le | CmpOp::Eq) | (CmpOp::Ge, CmpOp::Lt) => b2 <= b1,
        (CmpOp::Ge, CmpOp::Le | CmpOp::Eq) => b2 < b1,
        (CmpOp::Eq, CmpOp::Lt) => b2 <= b1,
        (CmpOp::Eq, CmpOp::Le) => b2 < b1,
        (CmpOp::Eq, CmpOp::Gt) => b1 <= b2,
        (CmpOp::Eq, CmpOp::Ge) => b1 < b2,
        (CmpOp::Eq, CmpOp::Eq) => b1 != b2,
        (CmpOp::Eq, CmpOp::Neq) | (CmpOp::Neq, CmpOp::Eq) => b1 == b2,
        _ => false,
    }
}

fn lower_action_guards(
    layout: &SlotLayout,
    slot_paths: &BTreeMap<SlotRef, SlotPath>,
    guards: &[GuardAtom],
    tags: &mut TagInterner,
) -> (Vec<LeanPorGuard>, Vec<PorGuardAtom>, Vec<GuardAtom>) {
    let mut lean_out = Vec::new();
    let mut rt_out = Vec::new();
    let mut src_out = Vec::new();
    for g in guards {
        let Some(sp) = slot_paths.get(&g.slot()) else { continue };
        let Some(rt_path) = lower_slot_steps(&sp.steps) else { continue };
        let lowered = match g {
            GuardAtom::PhaseEq { slot, phase_idx } => {
                let Some(atom) = layout.phase_domains.get(*slot).and_then(|d| d.get(*phase_idx)) else { continue };
                let Some(cfg_v) = atom_to_cfg(atom) else { continue };
                (LeanPorGuard::PhaseEq { slot: *slot, phase_idx: *phase_idx }, PorGuardPred::InAtoms(vec![cfg_v]))
            }
            GuardAtom::PhaseNe { slot, phase_idx } => {
                let Some(atom) = layout.phase_domains.get(*slot).and_then(|d| d.get(*phase_idx)) else { continue };
                let Some(cfg_v) = atom_to_cfg(atom) else { continue };
                (LeanPorGuard::PhaseNe { slot: *slot, phase_idx: *phase_idx }, PorGuardPred::NeAtom(cfg_v))
            }
            GuardAtom::PhaseIn { slot, mask } => {
                let Some(dom) = layout.phase_domains.get(*slot) else { continue };
                let mut allowed = Vec::new();
                let mut ok = true;
                for (idx, atom) in dom.iter().enumerate() {
                    if (mask >> idx) & 1 != 0 {
                        match atom_to_cfg(atom) {
                            Some(v) => allowed.push(v),
                            None => {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
                if !ok {
                    continue;
                }
                (LeanPorGuard::PhaseIn { slot: *slot, mask: *mask }, PorGuardPred::InAtoms(allowed))
            }
            GuardAtom::NatCmp { slot, op, bound } => {
                let rt_op = match op {
                    CmpOp::Lt => PorCmpOp::Lt,
                    CmpOp::Le => PorCmpOp::Le,
                    CmpOp::Gt => PorCmpOp::Gt,
                    CmpOp::Ge => PorCmpOp::Ge,
                    CmpOp::Eq => PorCmpOp::Eq,
                    CmpOp::Neq => PorCmpOp::Neq,
                };
                (LeanPorGuard::NatCmp { slot: *slot, op: *op, bound: *bound }, PorGuardPred::IntCmp { op: rt_op, bound: i64::from(*bound) })
            }
            GuardAtom::SetNonEmpty { slot, tag_filter: None } => (LeanPorGuard::SetNonEmpty { slot: *slot }, PorGuardPred::SetNonEmpty),
            GuardAtom::SetNonEmpty { slot, tag_filter: Some(tag) } | GuardAtom::SetMemTag { slot, tag } => {
                let Some(cfg_v) = atom_to_cfg(tag) else { continue };
                let tag_id = tags.intern(tag);
                (LeanPorGuard::SetHasTag { slot: *slot, tag_id }, PorGuardPred::SetHasRecordTag(cfg_v))
            }
        };
        if !lean_out.contains(&lowered.0) {
            lean_out.push(lowered.0);
            rt_out.push(PorGuardAtom { var: sp.var, path: rt_path, pred: lowered.1 });
            src_out.push(g.clone());
        }
    }
    (lean_out, rt_out, src_out)
}

fn lower_slot_steps(steps: &[SlotStep]) -> Option<Vec<PorSlotStep>> {
    let mut out = Vec::with_capacity(steps.len());
    for s in steps {
        match s {
            SlotStep::Index(atom) => out.push(PorSlotStep::Index(atom_to_cfg(atom)?)),
            SlotStep::Field(f) => out.push(PorSlotStep::Field(f.clone())),
        }
    }
    Some(out)
}

/// Greatest-fixed-point orbit intersection so `independent` and `invisible`
/// satisfy Emerson-Jha-Peled equivariance under every generator in `act_perm`.
fn enforce_orbit_equivariance(indep: &mut [Vec<bool>], invisible: &mut [bool], act_perm: &[Vec<usize>]) {
    let n = indep.len();
    loop {
        let mut changed = false;
        for g in act_perm {
            for a in 0..n {
                let pa = g[a];
                if invisible[a] && !invisible[pa] {
                    invisible[a] = false;
                    changed = true;
                }
                for b in 0..n {
                    let pb = g[b];
                    if indep[a][b] && !indep[pa][pb] {
                        indep[a][b] = false;
                        indep[b][a] = false;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

/// Build verified action-index permutations `(act_perm, act_perm_inv)` for every
/// symmetry generator `g` in `sym_gens` by permuting action bindings and literal
/// atoms in each action expression. Returns `None` if any generator fails to map
/// the action set bijectively onto itself.
fn build_action_perms(
    ctx: EvalCtx<'_>,
    actions: &[NormalizedAction],
    sym_gens: &[AtomPerm],
    sym: &SymContext,
    has_int_sym: bool,
) -> Option<(Vec<Vec<usize>>, Vec<Vec<usize>>)> {
    if sym_gens.is_empty() {
        return Some((Vec::new(), Vec::new()));
    }
    let n = actions.len();

    // Group action expressions into typed base alpha-equivalence classes via the
    // shared strict HIR comparator (`phase::hir_util::expr_alpha_eq_strict_atoms`)
    // so `(expr_class, LocalId)` bindings identify which numeric locals range over
    // an active `Int` scalarset group without permuting plain integer literals.
    let int_group_sets: Vec<BTreeSet<Atom>> =
        sym.groups.iter().filter(|g| g.kind == SymGroupKind::Int).filter_map(|g| g.to_atoms().map(|v| v.into_iter().collect())).collect();
    let mut class_reps: Vec<usize> = Vec::new();
    let mut base_classes: Vec<usize> = Vec::with_capacity(n);
    let mut expr_class_local_vals: BTreeMap<(usize, LocalId), BTreeSet<Atom>> = BTreeMap::new();
    let mut alias_buckets: BTreeMap<Vec<(LocalId, Atom)>, Vec<usize>> = BTreeMap::new();
    let id_cmp = |x: &Expr, y: &Expr| por_atoms_match(ctx, None, false, x, y);
    for (idx, act) in actions.iter().enumerate() {
        let cid = match class_reps.iter().position(|&rep| expr_alpha_eq_strict_atoms(&act.expr, &actions[rep].expr, &id_cmp)) {
            Some(c) => c,
            None => {
                let c = class_reps.len();
                class_reps.push(idx);
                c
            }
        };
        base_classes.push(cid);
        for (&lid, atom) in &act.aliases {
            expr_class_local_vals.entry((cid, lid)).or_default().insert(atom.clone());
        }
        let alias_key: Vec<(LocalId, Atom)> = act.aliases.iter().map(|(&l, a)| (l, a.clone())).collect();
        let bucket = alias_buckets.entry(alias_key).or_default();
        if bucket.iter().any(|&prev| base_classes[prev] == cid) {
            // Duplicate identical ground actions: cannot prove a unique bijection.
            return None;
        }
        bucket.push(idx);
    }

    let local_permutes_int = |cid: usize, lid: LocalId| -> bool {
        if !has_int_sym {
            return false;
        }
        let Some(vals) = expr_class_local_vals.get(&(cid, lid)) else {
            return false;
        };
        if !vals.iter().all(|a| matches!(a, Atom::Num(_))) {
            return false;
        }
        int_group_sets.iter().any(|gs| vals == gs)
            || (!sym.extra_generators.is_empty() && sym_gens.iter().all(|g| vals.iter().all(|v| vals.contains(&g.apply(v, true)))))
    };

    let unique_match = |src: &Expr, cands: &[usize], g: &AtomPerm, inverse: bool| -> Option<usize> {
        let cmp = |x: &Expr, y: &Expr| por_atoms_match(ctx, Some(g), inverse, x, y);
        let mut found = None;
        for &j in cands {
            if expr_alpha_eq_strict_atoms(src, &actions[j].expr, &cmp) {
                if found.is_some() {
                    return None;
                }
                found = Some(j);
            }
        }
        found
    };

    let mut fwd_all = Vec::with_capacity(sym_gens.len());
    let mut inv_all = Vec::with_capacity(sym_gens.len());
    for g in sym_gens {
        let mut fwd = vec![0usize; n];
        let mut inv = vec![0usize; n];
        for (idx, act) in actions.iter().enumerate() {
            let cid = base_classes[idx];
            let perm_aliases_fwd: Vec<(LocalId, Atom)> =
                act.aliases.iter().map(|(&l, a)| (l, g.apply(a, local_permutes_int(cid, l)))).collect();
            let cands_fwd = alias_buckets.get(&perm_aliases_fwd)?;
            fwd[idx] = unique_match(&act.expr, cands_fwd, g, false)?;

            let perm_aliases_inv: Vec<(LocalId, Atom)> =
                act.aliases.iter().map(|(&l, a)| (l, g.apply_inv(a, local_permutes_int(cid, l)))).collect();
            let cands_inv = alias_buckets.get(&perm_aliases_inv)?;
            inv[idx] = unique_match(&act.expr, cands_inv, g, true)?;
        }
        for i in 0..n {
            if inv[fwd[i]] != i || fwd[inv[i]] != i {
                return None;
            }
        }
        fwd_all.push(fwd);
        inv_all.push(inv);
    }
    Some((fwd_all, inv_all))
}

/// Typed leaf comparator for `Str`, `CfgLiteral`, and configured `Const` nodes
/// under optional `Model`/`Str` atom permutation `perm` (`allow_int = false`,
/// keeping plain integer literals unpermuted).
fn por_atoms_match(ctx: EvalCtx<'_>, perm: Option<&AtomPerm>, inverse: bool, a: &Expr, b: &Expr) -> bool {
    let map_atom = |atom: &Atom| -> Atom {
        match perm {
            Some(g) if inverse => g.apply_inv(atom, false),
            Some(g) => g.apply(atom, false),
            None => atom.clone(),
        }
    };
    match (&*a.kind, &*b.kind) {
        (ExprKind::Str(s1), ExprKind::Str(s2)) => map_atom(&Atom::Str(s1.clone())) == Atom::Str(s2.clone()),
        (ExprKind::CfgLiteral(v1), ExprKind::CfgLiteral(v2)) => match (cfg_atom(v1), cfg_atom(v2)) {
            (Some(a1), Some(a2)) => map_atom(&a1) == a2,
            (None, None) => v1 == v2,
            _ => false,
        },
        (ExprKind::Const(c1), ExprKind::Const(c2)) => match (ctx.domains.atom_value(a), ctx.domains.atom_value(b)) {
            (Some(a1), Some(a2)) => map_atom(&a1) == a2,
            (None, None) => c1 == c2,
            _ => false,
        },
        _ => false,
    }
}
