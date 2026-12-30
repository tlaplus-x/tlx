//! Slot-layout orchestration, multi-view observation partitioning (invariants,
//! constraints, action constraints, action properties), anti-monotone set
//! invariants, generalized guard mutex / SetUnion / Right-Mover commutation,
//! and well-founded measure synthesis.
//!
//! Consumes [`super::super::action_dep`] directly (`CODE-08`).

use std::collections::{BTreeMap, BTreeSet};

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::Program;

use super::super::action_dep::{
    action_expr_stutter_accepts_total, analyze_action_footprint, record_expr_reads, ActionFootprint, GuardRestrictionSet, NormalizedAction,
    SlotLayout, SlotLayoutConfig, SlotRef, SlotTree, MAX_QUANT_UNROLL,
};
use super::super::domain::{atoms_mutually_comparable, Atom};
use super::super::equiv_sym::MovedKeys;
use super::super::{
    compute_dag_ranks, eval_const_atom, eval_const_exact_set, unwrap_tlc_eval, Branch, CheckSpec, EvalCtx, ScalarsetLayout,
};
use super::mono::{analyze_action_set_info, ActionSetInfo, MonoGuardAst, SetOp, DUMMY_MONO_LOCAL};
use super::tau::{extract_tau_candidate, TauCandidate, TauNatOpWithBound};

const MAX_OBS_WORK: usize = 256;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum PhaseExpr {
    Const(usize),
    Ite { cond_id: usize, yes: Box<PhaseExpr>, no: Box<PhaseExpr> },
}

impl PhaseExpr {
    fn collect_targets(&self, out: &mut BTreeSet<usize>) {
        match self {
            Self::Const(ph) => {
                out.insert(*ph);
            }
            Self::Ite { yes, no, .. } => {
                yes.collect_targets(out);
                no.collect_targets(out);
            }
        }
    }

    pub(super) fn all_targets(&self, f: &impl Fn(usize) -> bool) -> bool {
        match self {
            Self::Const(ph) => f(*ph),
            Self::Ite { yes, no, .. } => yes.all_targets(f) && no.all_targets(f),
        }
    }

    pub(super) fn all_cond_ids(&self, f: &impl Fn(usize) -> bool) -> bool {
        match self {
            Self::Const(_) => true,
            Self::Ite { cond_id, yes, no } => f(*cond_id) && yes.all_cond_ids(f) && no.all_cond_ids(f),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum NatMeasureKind {
    None,
    Direct,
    ToBound(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TauNatOp {
    Keep,
    Dec(u32),
    Inc(u32),
    Other,
}

/// Per-action leading phase-allow bitmasks and nat-bound intervals extracted
/// directly from `action_dep::GuardAtom`.
#[derive(Clone, Debug)]
pub(super) struct GuardSummary {
    pub phase_allow: Vec<Vec<bool>>,
    pub nat_lo: Vec<u32>,
    pub nat_hi: Vec<Option<u32>>,
}

/// One anti-monotone per-element predicate `∀ var ∈ S_l, pred` captured under
/// `aliases` (outer quantifier bindings from `analyze_obs_expr`).
/// `slot_key_locals` aligns each `FnApp` index expression in the matched set-slot
/// access (in outer-to-inner path order) with its `LocalId`, when the index is a
/// bare local variable, so `sym_compose` maps `setKeys(l)` unambiguously even on
/// diagonal multi-dimensional slots (`S[p][p]`).
#[derive(Clone, Debug)]
pub(super) struct AntiMonoElemPred {
    pub var: LocalId,
    pub pred: Expr,
    pub aliases: BTreeMap<LocalId, Atom>,
    pub slot_key_locals: Vec<Option<LocalId>>,
}

/// Observation partition for one predicate family (invariants, constraints,
/// action constraints, or action properties).
#[derive(Clone, Debug)]
pub(super) struct ViewTables {
    pub phase_class: Vec<Vec<usize>>,
    pub data: Vec<bool>,
    pub nat: Vec<bool>,
    pub set: Vec<bool>,
    pub anti_mono_set: Vec<bool>,
    pub anti_mono_set_preds: Vec<Vec<AntiMonoElemPred>>,
    pub plain_exprs: Vec<Expr>,
}

/// Complete, kernel-verified analysis result ready for standalone or composed
/// Lean certificate emission.
pub(super) struct ConfluenceAnalysis {
    pub layout: SlotLayout,
    pub constrained: bool,
    pub has_action_constraints: bool,
    pub has_action_props: bool,
    /// Original action indices placed in `0..tau_count` (prioritized tau actions).
    pub tau_original_indices: Vec<usize>,
    /// Reordered original action indices (`0..tau_count` are tau, `tau_count..act_count` are non-tau).
    pub action_order: Vec<usize>,
    /// Reordered action names (`0..tau_count` are tau, `tau_count..act_count` are non-tau).
    pub action_names: Vec<String>,
    /// Reordered per-action RW + guard footprints (`len == act_count`).
    pub actions: Vec<ActionFootprint>,
    /// Reordered per-action set-slot ops, refined set reads, monotone guards, and witness bindings.
    pub set_infos: Vec<ActionSetInfo>,
    /// Reordered per-action leading phase-allow / nat-bound summaries (`len == act_count`).
    pub guard_summaries: Vec<GuardSummary>,
    /// Per-tau `PhaseExpr` table (`len == tau_count`, inner `len == PCount`).
    pub tau_phase_exprs: Vec<Vec<PhaseExpr>>,
    /// Per-tau `TauNatOp` table (`len == tau_count`, inner `len == NCount`).
    pub tau_nat_ops: Vec<Vec<TauNatOp>>,
    /// Per-tau enabling guard HIR expressions (plain part, `len == tau_count`).
    pub tau_guard_exprs: Vec<Expr>,
    /// Per-tau upward-monotone set guards (`len == tau_count`).
    pub tau_mono_guards: Vec<MonoGuardAst>,
    /// Per-tau condition HIR expressions keyed by `cond_id` (`len == tau_count`).
    pub tau_cond_exprs: Vec<BTreeMap<usize, Expr>>,
    /// Per-tau written data slot RHS HIR expressions (`len == tau_count`, inner `len == DCount`).
    pub tau_data_exprs: Vec<Vec<Option<Expr>>>,
    /// Per-tau written nat slot RHS HIR expressions (`len == tau_count`, inner `len == NCount`).
    pub tau_nat_exprs: Vec<Vec<Option<Expr>>>,
    /// Per-tau `SetUnion` added-set RHS HIR expressions (`len == tau_count`, inner `len == SCount`).
    pub tau_set_add_exprs: Vec<Vec<Option<Expr>>>,
    /// Per-tau general `SetOp::Other` RHS HIR expressions (`len == tau_count`, inner `len == SCount`).
    pub tau_set_other_exprs: Vec<Vec<Option<Expr>>>,
    /// Synthesized phase ranks (`PCount × PhaseCount`).
    pub phase_rank: Vec<Vec<usize>>,
    /// Synthesized nat measure kinds (`NCount`).
    pub nat_measure_kind: Vec<NatMeasureKind>,
    /// Observation tables for invariants, state constraints, action constraints, and action properties.
    pub obs: ViewTables,
    pub cons: ViewTables,
    pub act_cons: ViewTables,
    pub act_safe: ViewTables,
}

pub(super) fn analyze(
    program: &Program,
    ctx: EvalCtx<'_>,
    init_branches: &[Branch],
    actions: &[NormalizedAction],
    spec: CheckSpec<'_>,
    avoid_phase_keys: Option<&MovedKeys>,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> Option<ConfluenceAnalysis> {
    if program.vars.is_empty() || actions.len() < 2 {
        return None;
    }

    let action_refs: Vec<(&Expr, &BTreeMap<LocalId, Atom>)> = actions.iter().map(|a| (&a.expr, &a.aliases)).collect();
    let layout = SlotLayout::build_with_var_layouts(
        program,
        ctx,
        init_branches,
        &action_refs,
        avoid_phase_keys,
        var_layouts,
        SlotLayoutConfig::multi_dim(),
    )?;
    // Every `ACTION_CONSTRAINT` and `[][A]_v` `PROPERTY` must evaluate without
    // runtime error to `TRUE` on every reachable stuttering pair `(s, s)`,
    // respecting strict left-to-right short-circuiting (`[A]_v` evaluates `A`
    // before `UNCHANGED v`; disjunctions evaluate arms before the stutter arm;
    // equality and `UNCHANGED` evaluate and compare their operands).
    if !spec.action_constraints.iter().all(|e| action_expr_stutter_accepts_total(ctx, &layout, e))
        || !spec.action_props.iter().all(|e| action_expr_stutter_accepts_total(ctx, &layout, e))
    {
        return None;
    }
    let rws: Vec<ActionFootprint> =
        actions.iter().map(|act| analyze_action_footprint(program, ctx, &layout, &act.expr, &act.aliases)).collect();
    let set_infos: Vec<ActionSetInfo> =
        actions.iter().zip(&rws).map(|(act, fp)| analyze_action_set_info(ctx, &layout, &act.expr, &act.aliases, fp, true)).collect();
    let guard_summaries: Vec<GuardSummary> = rws.iter().map(|fp| build_guard_summary(&layout, fp)).collect();

    let obs = analyze_view_tables(ctx, &layout, spec.invariants, true);
    let cons = analyze_view_tables(ctx, &layout, spec.constraints, false);
    let act_cons = analyze_view_tables(ctx, &layout, spec.action_constraints, false);
    let act_safe = analyze_view_tables(ctx, &layout, spec.action_props, false);

    let views = [&cons, &act_cons, &act_safe];
    let candidates = screen_tau_candidates(program, ctx, &layout, actions, &rws, &set_infos, &guard_summaries, &obs, &views);
    if candidates.is_empty() {
        return None;
    }

    let (active, phase_rank, nat_measure_kind) = synthesize_measure(&layout, &rws, candidates)?;
    // Require at least one certified tau action to have a non-mutex sibling so
    // purely sequential specs do not emit a no-op prioritization wrapper.
    let has_non_mutex_sibling = active.iter().any(|c| {
        rws.iter().enumerate().any(|(other_idx, other_rw)| {
            other_idx != c.orig_index
                && !is_guard_mutex(&layout, &rws[c.orig_index], &guard_summaries[c.orig_index], other_rw, &guard_summaries[other_idx])
        })
    });
    if !has_non_mutex_sibling {
        return None;
    }

    Some(build_reordered_analysis(
        layout,
        spec,
        actions,
        &rws,
        &set_infos,
        &guard_summaries,
        &active,
        phase_rank,
        nat_measure_kind,
        obs,
        cons,
        act_cons,
        act_safe,
    ))
}

fn build_guard_summary(layout: &SlotLayout, fp: &ActionFootprint) -> GuardSummary {
    let restrictions = GuardRestrictionSet::from_guards(&fp.guards);
    let p_count = layout.phase_slot_count();
    let mut phase_allow = vec![vec![true; layout.phase_count]; p_count];
    for (&slot, &r) in &restrictions.phase {
        if r.is_narrowed() {
            let dom_len = layout.phase_domains[slot].len();
            for (ph, allow) in phase_allow[slot].iter_mut().enumerate() {
                *allow = ph < dom_len && r.allows(ph);
            }
        }
    }
    let mut nat_lo = vec![0u32; layout.nat_count];
    let mut nat_hi: Vec<Option<u32>> = vec![None; layout.nat_count];
    for (&slot, r) in &restrictions.nat {
        let (lo, hi) = r.project_nat_bounds();
        nat_lo[slot] = lo;
        nat_hi[slot] = hi;
    }
    GuardSummary { phase_allow, nat_lo, nat_hi }
}

fn is_guard_mutex(layout: &SlotLayout, a: &ActionFootprint, ga: &GuardSummary, b: &ActionFootprint, gb: &GuardSummary) -> bool {
    if a.is_phase_eq_mutex(b) {
        return true;
    }
    for p in 0..layout.phase_slot_count() {
        if (0..layout.phase_count).all(|ph| !(ga.phase_allow[p][ph] && gb.phase_allow[p][ph])) {
            return true;
        }
    }
    for k in 0..layout.nat_count {
        if ga.nat_hi[k].is_some_and(|hi| hi < gb.nat_lo[k]) || gb.nat_hi[k].is_some_and(|hi| hi < ga.nat_lo[k]) {
            return true;
        }
    }
    false
}

fn actions_commute_right(
    layout: &SlotLayout,
    ta: &ActionFootprint,
    sta: &ActionSetInfo,
    gta: &GuardSummary,
    b: &ActionFootprint,
    sb: &ActionSetInfo,
    gb: &GuardSummary,
) -> bool {
    if is_guard_mutex(layout, ta, gta, b, gb) {
        return true;
    }
    let pair_disjoint =
        |tw: &[super::super::action_dep::SlotEffect], tr: &[bool], aw: &[super::super::action_dep::SlotEffect], ar: &[bool]| {
            tw.iter()
                .zip(tr.iter())
                .zip(aw.iter().zip(ar.iter()))
                .all(|((te, &tr), (ae, &ar))| !(te.is_write() && (ar || ae.is_write())) && !(ae.is_write() && tr))
        };
    if !pair_disjoint(&ta.phase_effects, &ta.reads_phase, &b.phase_effects, &b.reads_phase)
        || !pair_disjoint(&ta.data_effects, &ta.reads_data, &b.data_effects, &b.reads_data)
        || !pair_disjoint(&ta.nat_effects, &ta.reads_nat, &b.nat_effects, &b.reads_nat)
    {
        return false;
    }
    // Exact match to `ConfluenceCertificate.lean` `SlotSpec.allCommute` set-slot table.
    (0..layout.set_count).all(|l| match (sta.set_ops[l], sb.set_ops[l]) {
        (SetOp::Keep, SetOp::Keep) => true,
        (SetOp::Union, SetOp::Keep) => !sb.reads_set[l],
        (SetOp::Keep, SetOp::Union) => !sta.reads_set[l],
        (SetOp::Union, SetOp::Union) => !sb.reads_set[l] && !sta.reads_set[l],
        (SetOp::Other, SetOp::Keep) => !sb.reads_set[l] && !sb.mono_reads_set[l],
        (SetOp::Keep, SetOp::Other) => !sta.reads_set[l] && !sta.mono_reads_set[l],
        _ => false,
    })
}

#[allow(clippy::too_many_arguments)]
fn screen_tau_candidates(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    actions: &[NormalizedAction],
    rws: &[ActionFootprint],
    set_infos: &[ActionSetInfo],
    guard_summaries: &[GuardSummary],
    obs: &ViewTables,
    extra_views: &[&ViewTables],
) -> Vec<TauCandidate> {
    let mut candidates = Vec::new();
    for (idx, act) in actions.iter().enumerate() {
        if !set_infos[idx].witness_locals.is_empty() {
            continue;
        }
        let Some(cand) = extract_tau_candidate(program, ctx, layout, idx, act, &rws[idx], &set_infos[idx].set_ops) else {
            continue;
        };
        if !check_tau_nat_consistent(&rws[idx], &cand.nat_ops) {
            continue;
        }
        if !check_obs_preserved(&rws[idx], &cand.phase_exprs, &cand.set_ops, obs) {
            continue;
        }
        if !extra_views.iter().all(|v| check_view_preserved(&rws[idx], &cand.phase_exprs, &cand.set_ops, v)) {
            continue;
        }
        let commutes_with_all = rws.iter().enumerate().all(|(other_idx, other_rw)| {
            idx == other_idx
                || actions_commute_right(
                    layout,
                    &rws[idx],
                    &set_infos[idx],
                    &guard_summaries[idx],
                    other_rw,
                    &set_infos[other_idx],
                    &guard_summaries[other_idx],
                )
        });
        if commutes_with_all {
            candidates.push(cand);
        }
    }
    candidates
}

/// Fixed-point synthesis of acyclic `phaseRank` and `natMeasureKind`, pruning
/// any candidate that participates in a phase cycle or cannot strictly decrease
/// the combined measure.
fn synthesize_measure(
    layout: &SlotLayout,
    rws: &[ActionFootprint],
    mut active: Vec<TauCandidate>,
) -> Option<(Vec<TauCandidate>, Vec<Vec<usize>>, Vec<NatMeasureKind>)> {
    loop {
        if active.is_empty() {
            return None;
        }
        let nat_kinds = infer_nat_measure_kinds(layout.nat_count, &active);
        let phase_ranks = match infer_phase_ranks(layout, rws, &active) {
            Ok(ranks) => ranks,
            Err(culprit_pos) => {
                active.remove(culprit_pos);
                continue;
            }
        };
        let prev_len = active.len();
        active.retain(|c| check_measure_decrease(&rws[c.orig_index], c, &phase_ranks, &nat_kinds));
        if active.len() == prev_len {
            return Some((active, phase_ranks, nat_kinds));
        }
    }
}

fn infer_nat_measure_kinds(n_count: usize, active: &[TauCandidate]) -> Vec<NatMeasureKind> {
    let mut nat_kinds = vec![NatMeasureKind::None; n_count];
    for (k, kind) in nat_kinds.iter_mut().enumerate() {
        let mut saw_dec = false;
        let mut max_inc_bound: Option<u32> = None;
        let mut conflict = false;
        for c in active {
            match c.nat_ops[k] {
                TauNatOpWithBound::Keep => {}
                TauNatOpWithBound::Dec(d) if d > 0 => {
                    if max_inc_bound.is_some() {
                        conflict = true;
                        break;
                    }
                    saw_dec = true;
                }
                TauNatOpWithBound::Inc { delta, bound } if delta > 0 => {
                    if saw_dec {
                        conflict = true;
                        break;
                    }
                    max_inc_bound = Some(max_inc_bound.map_or(bound, |old| old.max(bound)));
                }
                _ => {
                    conflict = true;
                    break;
                }
            }
        }
        if !conflict {
            if saw_dec {
                *kind = NatMeasureKind::Direct;
            } else if let Some(b) = max_inc_bound {
                *kind = NatMeasureKind::ToBound(b);
            }
        }
    }
    nat_kinds
}

/// Computes `phaseRank` for every phase slot, returning `Err(pos)` identifying
/// the highest-index active candidate participating in a cycle if one exists.
fn infer_phase_ranks(layout: &SlotLayout, rws: &[ActionFootprint], active: &[TauCandidate]) -> Result<Vec<Vec<usize>>, usize> {
    let p_count = layout.phase_slot_count();
    let mut phase_ranks = vec![vec![0usize; layout.phase_count]; p_count];
    for (i, ranks_i) in phase_ranks.iter_mut().enumerate() {
        let dom_len = layout.phase_domains[i].len();
        let has_unguarded_write = active.iter().any(|c| rws[c.orig_index].writes_phase(i) && rws[c.orig_index].phase_eq_guard(i).is_none());
        if has_unguarded_write {
            continue;
        }
        let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); dom_len];
        let mut edge_owners: BTreeMap<(usize, usize), Vec<usize>> = BTreeMap::new();
        for (pos, c) in active.iter().enumerate() {
            if !rws[c.orig_index].writes_phase(i) {
                continue;
            }
            let Some(src) = rws[c.orig_index].phase_eq_guard(i) else {
                continue;
            };
            let mut targets = BTreeSet::new();
            c.phase_exprs[i].collect_targets(&mut targets);
            for dst in targets {
                if dst != src {
                    adj[src].insert(dst);
                    edge_owners.entry((src, dst)).or_default().push(pos);
                }
            }
        }
        match compute_dag_ranks(&adj) {
            Ok(ranks) => {
                for (ph, r) in ranks.into_iter().enumerate() {
                    ranks_i[ph] = r;
                }
            }
            Err(cycle_nodes) => {
                let mut culprit = None;
                for ((u, v), owners) in &edge_owners {
                    if cycle_nodes.contains(u) && cycle_nodes.contains(v) {
                        for &pos in owners {
                            culprit = Some(culprit.map_or(pos, |old: usize| old.max(pos)));
                        }
                    }
                }
                return Err(culprit.unwrap_or(active.len() - 1));
            }
        }
    }
    Ok(phase_ranks)
}

#[allow(clippy::too_many_arguments)]
fn build_reordered_analysis(
    layout: SlotLayout,
    spec: CheckSpec<'_>,
    actions: &[NormalizedAction],
    rws: &[ActionFootprint],
    set_infos: &[ActionSetInfo],
    guard_summaries: &[GuardSummary],
    active: &[TauCandidate],
    phase_rank: Vec<Vec<usize>>,
    nat_measure_kind: Vec<NatMeasureKind>,
    obs: ViewTables,
    cons: ViewTables,
    act_cons: ViewTables,
    act_safe: ViewTables,
) -> ConfluenceAnalysis {
    let tau_set: BTreeSet<usize> = active.iter().map(|c| c.orig_index).collect();
    let tau_original_indices: Vec<usize> = active.iter().map(|c| c.orig_index).collect();
    let mut order: Vec<usize> = tau_original_indices.clone();
    for i in 0..actions.len() {
        if !tau_set.contains(&i) {
            order.push(i);
        }
    }

    let action_names = order.iter().map(|&i| actions[i].name.clone()).collect();
    let reordered_rws = order.iter().map(|&i| rws[i].clone()).collect();
    let reordered_set_infos = order.iter().map(|&i| set_infos[i].clone()).collect();
    let reordered_guards = order.iter().map(|&i| guard_summaries[i].clone()).collect();
    let tau_phase_exprs = active.iter().map(|c| c.phase_exprs.clone()).collect();
    let tau_nat_ops = active.iter().map(|c| c.nat_ops.iter().map(|op| op.op()).collect()).collect();
    let tau_guard_exprs = active.iter().map(|c| c.guard_expr.clone()).collect();
    let tau_mono_guards = active.iter().map(|c| c.mono_guard.clone()).collect();
    let tau_cond_exprs = active.iter().map(|c| c.cond_exprs.clone()).collect();
    let tau_data_exprs = active.iter().map(|c| c.data_exprs.clone()).collect();
    let tau_nat_exprs = active.iter().map(|c| c.nat_exprs.clone()).collect();
    let tau_set_add_exprs = active.iter().map(|c| c.set_add_exprs.clone()).collect();
    let tau_set_other_exprs = active.iter().map(|c| c.set_other_exprs.clone()).collect();

    ConfluenceAnalysis {
        layout,
        constrained: spec.is_constrained(),
        has_action_constraints: !spec.action_constraints.is_empty(),
        has_action_props: !spec.action_props.is_empty(),
        tau_original_indices,
        action_order: order,
        action_names,
        actions: reordered_rws,
        set_infos: reordered_set_infos,
        guard_summaries: reordered_guards,
        tau_phase_exprs,
        tau_nat_ops,
        tau_guard_exprs,
        tau_mono_guards,
        tau_cond_exprs,
        tau_data_exprs,
        tau_nat_exprs,
        tau_set_add_exprs,
        tau_set_other_exprs,
        phase_rank,
        nat_measure_kind,
        obs,
        cons,
        act_cons,
        act_safe,
    }
}

// =========================================================================
// Multi-View Observation Partitioning + Anti-Monotone Set Invariants
// =========================================================================

fn analyze_view_tables(ctx: EvalCtx<'_>, layout: &SlotLayout, exprs: &[Expr], allow_anti_mono: bool) -> ViewTables {
    let mut budget = MAX_OBS_WORK;
    analyze_view_tables_bounded(ctx, layout, exprs, allow_anti_mono, &mut budget)
}

fn analyze_view_tables_bounded(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    exprs: &[Expr],
    allow_anti_mono: bool,
    budget: &mut usize,
) -> ViewTables {
    let mut obs = ViewTables {
        phase_class: vec![vec![0usize; layout.phase_count]; layout.phase_slot_count()],
        data: vec![false; layout.data_count],
        nat: vec![false; layout.nat_count],
        set: vec![false; layout.set_count],
        anti_mono_set: vec![false; layout.set_count],
        anti_mono_set_preds: vec![Vec::new(); layout.set_count],
        plain_exprs: Vec::new(),
    };
    let empty_aliases = BTreeMap::new();

    for e in exprs {
        analyze_top_obs_expr(ctx, layout, e, &empty_aliases, &mut obs, allow_anti_mono, budget, 0);
    }
    obs
}

fn refine_phase_class(classes: &mut [usize], dom_len: usize, pred: impl Fn(usize) -> bool) {
    let mut mapping: BTreeMap<(usize, bool), usize> = BTreeMap::new();
    let mut next_id = 0usize;
    for (ph, cls) in classes.iter_mut().enumerate().take(dom_len) {
        let key = (*cls, pred(ph));
        let id = *mapping.entry(key).or_insert_with(|| {
            let cur = next_id;
            next_id += 1;
            cur
        });
        *cls = id;
    }
}

fn mark_phase_all_distinct(classes: &mut [usize]) {
    for (ph, cls) in classes.iter_mut().enumerate() {
        *cls = ph;
    }
}

fn mark_all_observed(obs: &mut ViewTables) {
    for cls in &mut obs.phase_class {
        mark_phase_all_distinct(cls);
    }
    obs.data.fill(true);
    obs.nat.fill(true);
    obs.set.fill(true);
}

fn record_fallback_reads(ctx: EvalCtx<'_>, layout: &SlotLayout, e: &Expr, aliases: &BTreeMap<LocalId, Atom>, obs: &mut ViewTables) {
    let mut rw = ActionFootprint::empty(layout);
    record_expr_reads(ctx, layout, e, aliases, &mut rw);
    for (p, &r) in rw.reads_phase.iter().enumerate() {
        if r {
            mark_phase_all_distinct(&mut obs.phase_class[p]);
        }
    }
    for (d, &r) in rw.reads_data.iter().enumerate() {
        if r {
            obs.data[d] = true;
        }
    }
    for (n, &r) in rw.reads_nat.iter().enumerate() {
        if r {
            obs.nat[n] = true;
        }
    }
    for (s, &r) in rw.reads_set.iter().enumerate() {
        if r {
            obs.set[s] = true;
        }
    }
}

/// Top-level positive-polarity walk (through `And` and constant-domain `\A`)
/// so anti-monotone set invariants can be absorbed cleanly into
/// `obs.anti_mono_set_preds` while all remaining conjuncts stay in `obs.plain_exprs`.
#[allow(clippy::too_many_arguments)]
fn analyze_top_obs_expr(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    obs: &mut ViewTables,
    allow_anti_mono: bool,
    budget: &mut usize,
    depth: usize,
) {
    let e_u = unwrap_tlc_eval(e);
    if depth < 32 && *budget > 0 {
        if let ExprKind::And(es) = &*e_u.kind {
            *budget -= 1;
            for x in es {
                analyze_top_obs_expr(ctx, layout, x, aliases, obs, allow_anti_mono, budget, depth + 1);
            }
            return;
        }
        if allow_anti_mono {
            let mut trial = obs.clone();
            let mut trial_budget = *budget;
            if try_absorb_anti_mono_top(ctx, layout, e_u, aliases, &mut trial, &mut trial_budget, depth) {
                *budget = trial_budget;
                *obs = trial;
                return;
            }
        }
    }
    if aliases.is_empty() {
        obs.plain_exprs.push(e.clone());
    }
    analyze_obs_expr(ctx, layout, e_u, aliases, obs, budget, depth);
}

/// Recursively absorb a positive-polarity anti-monotone set formula through
/// `And` and constant-domain `\A` ONLY when every leaf conjunct is cleanly
/// absorbed into `obs.anti_mono_set_preds` (failing closed so callers keep
/// the original un-unrolled quantifier in `obs.plain_exprs`).
fn try_absorb_anti_mono_top(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    obs: &mut ViewTables,
    budget: &mut usize,
    depth: usize,
) -> bool {
    if depth >= 32 || *budget == 0 {
        return false;
    }
    let e = unwrap_tlc_eval(e);
    if let ExprKind::And(es) = &*e.kind {
        *budget -= 1;
        return es.iter().all(|x| try_absorb_anti_mono_top(ctx, layout, x, aliases, obs, budget, depth + 1));
    }
    if try_absorb_anti_mono_set_conjunct(ctx, layout, e, aliases, obs) == Some(true) {
        return true;
    }
    if let ExprKind::Quant { kind: QuantKind::Forall, bounds, body } = &*e.kind {
        let limit = MAX_QUANT_UNROLL.min(*budget);
        if limit == 0 {
            return false;
        }
        let Some(unrolled) = unroll_quant_bounds(ctx, bounds, aliases, limit) else {
            return false;
        };
        *budget = budget.saturating_sub(unrolled.len());
        return unrolled.iter().all(|inner| try_absorb_anti_mono_top(ctx, layout, body, inner, obs, budget, depth + 1));
    }
    false
}

fn tree_has_set_leaf(tree: &SlotTree) -> bool {
    match tree {
        SlotTree::Scalar(SlotRef::Set(_)) => true,
        SlotTree::Scalar(_) => false,
        SlotTree::Map(entries) => entries.values().any(tree_has_set_leaf),
        SlotTree::Record(fields) => fields.values().any(tree_has_set_leaf),
    }
}

/// Extract outer-to-inner `FnApp` index `LocalId`s along a slot access expression
/// (skipping fixed `Field` steps so the returned vector aligns 1-to-1 with the
/// map-index levels of `SlotTree::Map` along the path).
fn extract_slot_key_locals(e: &Expr) -> Vec<Option<LocalId>> {
    let mut rev = Vec::new();
    let mut cur = unwrap_tlc_eval(e);
    loop {
        match &*cur.kind {
            ExprKind::FnApp { func, args } if args.len() == 1 => {
                let lid = match &*unwrap_tlc_eval(&args[0]).kind {
                    ExprKind::Local(l) => Some(*l),
                    _ => None,
                };
                rev.push(lid);
                cur = unwrap_tlc_eval(func);
            }
            ExprKind::Field { record, .. } => {
                cur = unwrap_tlc_eval(record);
            }
            _ => break,
        }
    }
    rev.reverse();
    rev
}

/// Attempt to absorb a single positive-polarity anti-monotone set conjunct
/// (`S_l \in SUBSET T`, `S_l \subseteq T`, `\A x \in S_l : P(x)`, `e \notin S_l`,
/// `~(e \in S_l)`, `S_l = {}`, or recursive map/record `v \in [K -> ... SUBSET T]`)
/// into `obs.anti_mono_set` + `obs.anti_mono_set_preds`, recording all non-`S_l`
/// side reads into `obs`.
fn try_absorb_anti_mono_set_conjunct(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    obs: &mut ViewTables,
) -> Option<bool> {
    let e = unwrap_tlc_eval(e);
    let sp = e.span;
    let reads_slot = |expr: &Expr, al: &BTreeMap<LocalId, Atom>, target: usize| -> bool {
        let mut rw = ActionFootprint::empty(layout);
        record_expr_reads(ctx, layout, expr, al, &mut rw);
        rw.reads_set[target]
    };
    let push_pred = |obs: &mut ViewTables, slot: usize, var: LocalId, pred: Expr, al: &BTreeMap<LocalId, Atom>, slot_expr: &Expr| {
        obs.anti_mono_set[slot] = true;
        obs.anti_mono_set_preds[slot].push(AntiMonoElemPred {
            var,
            pred,
            aliases: al.clone(),
            slot_key_locals: extract_slot_key_locals(slot_expr),
        });
    };

    match &*e.kind {
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            // Whole-tree `v \in [K -> [K2 -> SUBSET T]]` or `v \in [f: SUBSET T, ...]`,
            // only absorbing here when the subtree actually contains at least one `Set` leaf
            // (plain phase/nat `TypeOK` conjuncts remain in `obs.plain_exprs`).
            if let Some(root) = resolve_var_or_subtree(ctx, layout, &args[0], aliases) {
                if tree_has_set_leaf(root) {
                    let mut trial = obs.clone();
                    if check_tree_membership(ctx, layout, root, &args[1], aliases, &mut trial, true) {
                        *obs = trial;
                        return Some(true);
                    }
                }
            }
            // Single set slot `S_l \in SUBSET T`.
            if let Some(SlotRef::Set(l)) = layout.resolve_leaf_slot(ctx, &args[0], aliases) {
                if let ExprKind::Builtin { op: B::Subset, args: sub_args } = &*unwrap_tlc_eval(&args[1]).kind {
                    if sub_args.len() == 1 && !reads_slot(&sub_args[0], aliases, l) {
                        record_fallback_reads(ctx, layout, &sub_args[0], aliases, obs);
                        let elem = DUMMY_MONO_LOCAL;
                        let pred = Expr::new(
                            ExprKind::Builtin { op: B::In, args: vec![Expr::new(ExprKind::Local(elem), sp), sub_args[0].clone()] },
                            sp,
                        );
                        push_pred(obs, l, elem, pred, aliases, &args[0]);
                        return Some(true);
                    }
                }
            }
            Some(false)
        }
        ExprKind::Builtin { op: B::SubsetEq, args } if args.len() == 2 => {
            let Some(SlotRef::Set(l)) = layout.resolve_leaf_slot(ctx, &args[0], aliases) else {
                return Some(false);
            };
            if reads_slot(&args[1], aliases, l) {
                return Some(false);
            }
            record_fallback_reads(ctx, layout, &args[1], aliases, obs);
            let elem = DUMMY_MONO_LOCAL;
            let pred = Expr::new(ExprKind::Builtin { op: B::In, args: vec![Expr::new(ExprKind::Local(elem), sp), args[1].clone()] }, sp);
            push_pred(obs, l, elem, pred, aliases, &args[0]);
            Some(true)
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } if bounds.len() == 1 => {
            let BoundVars::Many(ids) = &bounds[0].vars else { return Some(false) };
            if ids.len() != 1 {
                return Some(false);
            }
            let Some(SlotRef::Set(l)) = layout.resolve_leaf_slot(ctx, &bounds[0].set, aliases) else {
                return Some(false);
            };
            let mut inner = aliases.clone();
            inner.remove(&ids[0]);
            if reads_slot(body, &inner, l) {
                return Some(false);
            }
            record_fallback_reads(ctx, layout, body, &inner, obs);
            push_pred(obs, l, ids[0], body.clone(), aliases, &bounds[0].set);
            Some(true)
        }
        ExprKind::Builtin { op: B::NotIn, args } if args.len() == 2 => {
            let Some(SlotRef::Set(l)) = layout.resolve_leaf_slot(ctx, &args[1], aliases) else {
                return Some(false);
            };
            if reads_slot(&args[0], aliases, l) {
                return Some(false);
            }
            record_fallback_reads(ctx, layout, &args[0], aliases, obs);
            let elem = DUMMY_MONO_LOCAL;
            let pred = Expr::new(ExprKind::Builtin { op: B::Neq, args: vec![Expr::new(ExprKind::Local(elem), sp), args[0].clone()] }, sp);
            push_pred(obs, l, elem, pred, aliases, &args[1]);
            Some(true)
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            let inner = unwrap_tlc_eval(&args[0]);
            if let ExprKind::Builtin { op: B::In, args: in_args } = &*inner.kind {
                if in_args.len() == 2 {
                    if let Some(SlotRef::Set(l)) = layout.resolve_leaf_slot(ctx, &in_args[1], aliases) {
                        if !reads_slot(&in_args[0], aliases, l) {
                            record_fallback_reads(ctx, layout, &in_args[0], aliases, obs);
                            let elem = DUMMY_MONO_LOCAL;
                            let pred = Expr::new(
                                ExprKind::Builtin { op: B::Neq, args: vec![Expr::new(ExprKind::Local(elem), sp), in_args[0].clone()] },
                                sp,
                            );
                            push_pred(obs, l, elem, pred, aliases, &in_args[1]);
                            return Some(true);
                        }
                    }
                }
            }
            Some(false)
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                if matches!(&*unwrap_tlc_eval(rhs).kind, ExprKind::SetEnum(xs) if xs.is_empty()) {
                    if let Some(SlotRef::Set(l)) = layout.resolve_leaf_slot(ctx, lhs, aliases) {
                        push_pred(obs, l, DUMMY_MONO_LOCAL, Expr::new(ExprKind::Bool(false), sp), aliases, lhs);
                        return Some(true);
                    }
                }
            }
            Some(false)
        }
        _ => Some(false),
    }
}

fn resolve_var_or_subtree<'a>(
    ctx: EvalCtx<'_>,
    layout: &'a SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<&'a SlotTree> {
    let e = unwrap_tlc_eval(e);
    if let ExprKind::Var(v) = &*e.kind {
        return layout.var_slots.get(v.idx());
    }
    match layout.resolve_expr_slot(ctx, e, aliases)? {
        super::super::action_dep::SlotTarget::Subtree(sub) => Some(sub),
        super::super::action_dep::SlotTarget::Leaf(_) => None,
    }
}

fn check_tree_membership(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    tree: &SlotTree,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    obs: &mut ViewTables,
    allow_anti_mono: bool,
) -> bool {
    let rhs = unwrap_tlc_eval(rhs);
    match (tree, &*rhs.kind) {
        (SlotTree::Map(entries), ExprKind::FnSet { domain: dom_e, range: rng_e }) => {
            let Some(dom_keys) = eval_const_exact_set(ctx, dom_e, aliases) else {
                return false;
            };
            let map_keys: BTreeSet<Atom> = entries.keys().cloned().collect();
            dom_keys == map_keys
                && entries.values().all(|child| check_tree_membership(ctx, layout, child, rng_e, aliases, obs, allow_anti_mono))
        }
        (SlotTree::Record(fields), ExprKind::RecordSet(r_fields)) => {
            if r_fields.len() != fields.len() {
                return false;
            }
            r_fields.iter().all(|(fname, fset)| {
                fields.get(fname).is_some_and(|child| check_tree_membership(ctx, layout, child, fset, aliases, obs, allow_anti_mono))
            })
        }
        (SlotTree::Scalar(SlotRef::Phase(p)), _) => {
            let Some(rng_set) = eval_const_exact_set(ctx, rhs, aliases) else {
                return false;
            };
            let mut u = rng_set.clone();
            u.extend(layout.phase_domains[*p].iter().cloned());
            atoms_mutually_comparable(&u) && layout.phase_domains[*p].iter().all(|a| rng_set.contains(a))
        }
        (SlotTree::Scalar(SlotRef::Nat(_)), ExprKind::Builtin { op: B::Nat, args }) if args.is_empty() => true,
        (SlotTree::Scalar(SlotRef::Set(l)), ExprKind::Builtin { op: B::Subset, args }) if allow_anti_mono && args.len() == 1 => {
            let mut rw = ActionFootprint::empty(layout);
            record_expr_reads(ctx, layout, &args[0], aliases, &mut rw);
            if rw.reads_set[*l] {
                return false;
            }
            record_fallback_reads(ctx, layout, &args[0], aliases, obs);
            let elem = DUMMY_MONO_LOCAL;
            let sp = rhs.span;
            let pred = Expr::new(ExprKind::Builtin { op: B::In, args: vec![Expr::new(ExprKind::Local(elem), sp), args[0].clone()] }, sp);
            obs.anti_mono_set[*l] = true;
            obs.anti_mono_set_preds[*l].push(AntiMonoElemPred { var: elem, pred, aliases: aliases.clone(), slot_key_locals: Vec::new() });
            true
        }
        _ => false,
    }
}

fn analyze_obs_expr(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    obs: &mut ViewTables,
    budget: &mut usize,
    depth: usize,
) {
    if depth >= 64 {
        mark_all_observed(obs);
        return;
    }
    let e = unwrap_tlc_eval(e);
    if *budget > 0 {
        *budget -= 1;
        match &*e.kind {
            ExprKind::And(es) | ExprKind::Or(es) => {
                for x in es {
                    analyze_obs_expr(ctx, layout, x, aliases, obs, budget, depth + 1);
                }
                return;
            }
            ExprKind::BoxAction { action, sub } => {
                analyze_obs_expr(ctx, layout, action, aliases, obs, budget, depth + 1);
                record_fallback_reads(ctx, layout, sub, aliases, obs);
                return;
            }
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
                analyze_obs_expr(ctx, layout, &args[0], aliases, obs, budget, depth + 1);
                return;
            }
            ExprKind::Builtin { op: B::Implies | B::Equiv, args } if args.len() == 2 => {
                analyze_obs_expr(ctx, layout, &args[0], aliases, obs, budget, depth + 1);
                analyze_obs_expr(ctx, layout, &args[1], aliases, obs, budget, depth + 1);
                return;
            }
            ExprKind::If { cond, then, els } => {
                analyze_obs_expr(ctx, layout, cond, aliases, obs, budget, depth + 1);
                analyze_obs_expr(ctx, layout, then, aliases, obs, budget, depth + 1);
                analyze_obs_expr(ctx, layout, els, aliases, obs, budget, depth + 1);
                return;
            }
            ExprKind::Quant { bounds, body, .. } => {
                let limit = MAX_QUANT_UNROLL.min(*budget);
                if limit > 0 {
                    if let Some(unrolled) = unroll_quant_bounds(ctx, bounds, aliases, limit) {
                        let mut exhausted = false;
                        for inner in unrolled {
                            if *budget == 0 {
                                exhausted = true;
                                break;
                            }
                            analyze_obs_expr(ctx, layout, body, &inner, obs, budget, depth + 1);
                        }
                        if !exhausted {
                            return;
                        }
                    }
                }
            }
            ExprKind::Builtin { op: B::Eq | B::Neq, args } if args.len() == 2 => {
                for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                    if let Some(SlotRef::Phase(p)) = layout.resolve_leaf_slot(ctx, lhs, aliases) {
                        if let Some(atom) = eval_const_atom(ctx, rhs, aliases) {
                            let mut u: BTreeSet<Atom> = layout.phase_domains[p].iter().cloned().collect();
                            u.insert(atom.clone());
                            if atoms_mutually_comparable(&u) {
                                if let Some(idx) = layout.atom_index(p, &atom) {
                                    let dom_len = layout.phase_domains[p].len();
                                    refine_phase_class(&mut obs.phase_class[p], dom_len, |ph| ph == idx);
                                }
                                return;
                            }
                        }
                    }
                }
            }
            ExprKind::Builtin { op: op @ (B::In | B::NotIn), args } if args.len() == 2 => {
                if analyze_obs_membership(ctx, layout, *op, &args[0], &args[1], aliases, obs) {
                    return;
                }
            }
            _ => {}
        }
    }

    record_fallback_reads(ctx, layout, e, aliases, obs);
}

fn analyze_obs_membership(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    op: B,
    lhs: &Expr,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    obs: &mut ViewTables,
) -> bool {
    if op == B::In {
        if let Some(root) = resolve_var_or_subtree(ctx, layout, lhs, aliases) {
            let mut trial = obs.clone();
            if check_tree_membership(ctx, layout, root, rhs, aliases, &mut trial, false) {
                *obs = trial;
                return true;
            }
        }
    }
    if let Some(slot) = layout.resolve_leaf_slot(ctx, lhs, aliases) {
        match slot {
            SlotRef::Phase(p) => {
                if let Some(set) = eval_const_exact_set(ctx, rhs, aliases) {
                    let mut u = set.clone();
                    u.extend(layout.phase_domains[p].iter().cloned());
                    if atoms_mutually_comparable(&u) {
                        let dom_len = layout.phase_domains[p].len();
                        refine_phase_class(&mut obs.phase_class[p], dom_len, |ph| set.contains(&layout.phase_domains[p][ph]));
                        return true;
                    }
                }
            }
            SlotRef::Nat(_) if op == B::In => {
                if matches!(&*unwrap_tlc_eval(rhs).kind, ExprKind::Builtin { op: B::Nat, args } if args.is_empty()) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn unroll_quant_bounds(
    ctx: EvalCtx<'_>,
    bounds: &[Bound],
    aliases: &BTreeMap<LocalId, Atom>,
    max_instances: usize,
) -> Option<Vec<BTreeMap<LocalId, Atom>>> {
    let mut envs = vec![aliases.clone()];
    for b in bounds {
        let BoundVars::Many(ids) = &b.vars else { return None };
        let set = eval_const_exact_set(ctx, &b.set, aliases)?;
        if set.len() > max_instances {
            return None;
        }
        for &lid in ids {
            if envs.len().saturating_mul(set.len()) > max_instances {
                return None;
            }
            let mut next = Vec::with_capacity(envs.len() * set.len());
            for env in &envs {
                for atom in &set {
                    let mut e = env.clone();
                    e.insert(lid, atom.clone());
                    next.push(e);
                }
            }
            envs = next;
        }
    }
    Some(envs)
}

// =========================================================================
// Obligation Checkers
// =========================================================================

fn check_tau_nat_consistent(rw: &ActionFootprint, nat_ops: &[TauNatOpWithBound]) -> bool {
    for (k, op) in nat_ops.iter().enumerate() {
        let ok = match op {
            TauNatOpWithBound::Keep => !rw.writes_nat(k),
            TauNatOpWithBound::Dec(_) | TauNatOpWithBound::Inc { .. } => rw.writes_nat(k) && rw.reads_nat[k],
            TauNatOpWithBound::Other => rw.writes_nat(k),
        };
        if !ok {
            return false;
        }
    }
    true
}

fn check_phase_data_nat_preserved(rw: &ActionFootprint, phase_exprs: &[PhaseExpr], view: &ViewTables) -> bool {
    for (i, phase_expr) in phase_exprs.iter().enumerate() {
        if !rw.writes_phase(i) {
            continue;
        }
        let c0 = view.phase_class[i][0];
        if view.phase_class[i].iter().all(|&c| c == c0) {
            continue;
        }
        let Some(src) = rw.phase_eq_guard(i) else {
            return false;
        };
        let src_cls = view.phase_class[i][src];
        if !phase_expr.all_targets(&|dst| view.phase_class[i][dst] == src_cls) {
            return false;
        }
    }
    for (j, &obs_d) in view.data.iter().enumerate() {
        if rw.writes_data(j) && obs_d {
            return false;
        }
    }
    for (k, &obs_n) in view.nat.iter().enumerate() {
        if rw.writes_nat(k) && obs_n {
            return false;
        }
    }
    true
}

fn check_obs_preserved(rw: &ActionFootprint, phase_exprs: &[PhaseExpr], set_ops: &[SetOp], obs: &ViewTables) -> bool {
    if !check_phase_data_nat_preserved(rw, phase_exprs, obs) {
        return false;
    }
    for (l, &op) in set_ops.iter().enumerate() {
        let ok = match op {
            SetOp::Keep => true,
            SetOp::Union => !obs.set[l],
            SetOp::Other => !obs.set[l] && !obs.anti_mono_set[l],
        };
        if !ok {
            return false;
        }
    }
    true
}

fn check_view_preserved(rw: &ActionFootprint, phase_exprs: &[PhaseExpr], set_ops: &[SetOp], view: &ViewTables) -> bool {
    if !check_phase_data_nat_preserved(rw, phase_exprs, view) {
        return false;
    }
    set_ops.iter().enumerate().all(|(l, &op)| !(op.is_write() && view.set[l]))
}

fn check_measure_decrease(rw: &ActionFootprint, cand: &TauCandidate, phase_rank: &[Vec<usize>], nat_kind: &[NatMeasureKind]) -> bool {
    let mut phase_strict = false;
    for (i, ranks) in phase_rank.iter().enumerate() {
        if !rw.writes_phase(i) {
            continue;
        }
        if !ranks.iter().all(|&r| r == 0) {
            let Some(src) = rw.phase_eq_guard(i) else {
                return false;
            };
            let src_rank = ranks[src];
            if !cand.phase_exprs[i].all_targets(&|dst| ranks[dst] <= src_rank) {
                return false;
            }
            if cand.phase_exprs[i].all_targets(&|dst| ranks[dst] < src_rank) {
                phase_strict = true;
            }
        }
    }
    let mut nat_strict = false;
    for (k, &kind) in nat_kind.iter().enumerate() {
        if !rw.writes_nat(k) {
            continue;
        }
        match (kind, cand.nat_ops[k]) {
            (NatMeasureKind::None, _) => {}
            (NatMeasureKind::Direct, TauNatOpWithBound::Dec(d)) => {
                if d > 0 {
                    nat_strict = true;
                }
            }
            (NatMeasureKind::ToBound(_), TauNatOpWithBound::Inc { delta, .. }) => {
                if delta > 0 {
                    nat_strict = true;
                }
            }
            _ => return false,
        }
    }
    phase_strict || nat_strict
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::optimize::phase::action_dep::{extract_leading_guards_bounded, SlotTree, MAX_GUARD_WORK};
    use crate::optimize::phase::domain::Domains;
    use tlx_front::cfg::Config;

    fn nested_quant(kind: QuantKind, depth: usize, body: Expr) -> Expr {
        let sp = Span::default();
        let dom = Expr::new(
            ExprKind::Builtin { op: B::DotDot, args: vec![Expr::new(ExprKind::Num(1), sp), Expr::new(ExprKind::Num(32), sp)] },
            sp,
        );
        let mut cur = body;
        for idx in (0..depth).rev() {
            cur = Expr::new(
                ExprKind::Quant {
                    kind,
                    bounds: vec![Bound { vars: BoundVars::Many(vec![LocalId(idx as u32)]), set: dom.clone() }],
                    body: cur,
                },
                sp,
            );
        }
        cur
    }

    #[test]
    fn nested_quantifiers_bound_obs_and_guard_work_conservatively() {
        let sp = Span::default();
        let spec = "---- MODULE BoundTest ----\nEXTENDS Naturals\nVARIABLES pc, shared\nInit == pc = \"prep\" /\\ shared = 0\nNext == UNCHANGED <<pc, shared>>\n====\n";
        let cfg_text = "INIT Init\nNEXT Next\n";
        let dir = tlx_testkit::TempDir::with_spec("conf-bound-test", spec, cfg_text);
        let prog = Program::load(&dir.join("BoundTest.tla"), &[]).expect("load BoundTest");
        let cfg = Config::default();
        let domains = Domains::infer(&prog, &cfg, &[], &[]).expect("infer domains");
        let ctx = EvalCtx::new(&domains, None);
        let layout = SlotLayout {
            var_slots: vec![SlotTree::Scalar(SlotRef::Phase(0)), SlotTree::Scalar(SlotRef::Nat(0))],
            phase_domains: vec![vec![Atom::Str("prep".into()), Atom::Str("ready".into())]],
            set_domains: vec![],
            phase_count: 2,
            data_count: 0,
            nat_count: 1,
            set_count: 0,
        };

        let shared_pred = Expr::new(
            ExprKind::Builtin { op: B::Lt, args: vec![Expr::new(ExprKind::Var(VarId(1)), sp), Expr::new(ExprKind::Num(3), sp)] },
            sp,
        );
        let obs_no_pc = nested_quant(QuantKind::Exists, 5, shared_pred);
        let mut obs_budget = MAX_OBS_WORK;
        let tables_no_pc = analyze_view_tables_bounded(ctx, &layout, &[obs_no_pc], true, &mut obs_budget);
        assert_eq!(obs_budget, 0, "nested 32^5 quantifier should hit cumulative obs budget rather than unrolling 32^5 times");
        assert_eq!(tables_no_pc.phase_class[0], vec![0, 0], "unreferenced phase slot stays unobserved");
        assert_eq!(tables_no_pc.nat, vec![true], "referenced nat slot is conservatively observed");

        let pc_eq = Expr::new(
            ExprKind::Builtin {
                op: B::Eq,
                args: vec![Expr::new(ExprKind::Var(VarId(0)), sp), Expr::new(ExprKind::Str("prep".into()), sp)],
            },
            sp,
        );
        let obs_with_pc = nested_quant(QuantKind::Exists, 5, pc_eq.clone());
        let mut obs_budget2 = MAX_OBS_WORK;
        let tables_with_pc = analyze_view_tables_bounded(ctx, &layout, &[obs_with_pc], true, &mut obs_budget2);
        assert_eq!(obs_budget2, 0);
        assert_eq!(tables_with_pc.phase_class[0], vec![0, 1], "referenced phase slot must fall back to fully observed");

        let guard_nested = nested_quant(QuantKind::Forall, 5, pc_eq);
        let mut guard_budget = MAX_GUARD_WORK;
        let guards = extract_leading_guards_bounded(ctx, &layout, &guard_nested, &BTreeMap::new(), &mut guard_budget);
        assert!(guard_budget < MAX_GUARD_WORK, "guard budget should be charged");
        assert!(guards.is_empty(), "unproved guard under exhausted nested \\A must be discarded");
    }
}
