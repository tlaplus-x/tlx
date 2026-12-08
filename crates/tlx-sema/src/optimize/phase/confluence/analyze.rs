//! Slot layout, observation partitioning, and well-founded measure synthesis
//! orchestrating [`super::footprint`] and [`super::tau`].

use std::collections::{BTreeMap, BTreeSet};

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::Program;

use super::super::domain::{atoms_mutually_comparable, Atom, Domain};
use super::super::equiv_sym::MovedKeys;
use super::super::{
    compute_dag_ranks, detect_nat_counter_vars, eval_const_atom, eval_const_exact_set, is_inductively_nonneg, unwrap_tlc_eval, Branch,
    EvalCtx,
};
use super::footprint::{collect_action_rw, extract_leading_guards, record_expr_reads, resolve_slot_read, MAX_QUANT_UNROLL};
use super::tau::{extract_tau_candidate, TauCandidate, TauNatOpWithBound};

const MAX_MAP_KEYS: usize = 32;
const MAX_PHASES: usize = 32;
const MAX_TOTAL_SLOTS: usize = 96;
const MAX_OBS_WORK: usize = 256;

#[derive(Clone, Debug)]
pub(super) struct NormalizedAction {
    pub name: String,
    pub expr: Expr,
    pub aliases: BTreeMap<LocalId, Atom>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum SlotRef {
    Phase(usize),
    Data(usize),
    Nat(usize),
}

#[derive(Clone, Debug)]
pub(super) enum VarSlots {
    Scalar(SlotRef),
    Map(BTreeMap<Atom, SlotRef>),
}

impl VarSlots {
    fn all_slots(&self) -> Vec<SlotRef> {
        match self {
            Self::Scalar(s) => vec![*s],
            Self::Map(m) => m.values().copied().collect(),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct SlotLayout {
    pub(super) var_slots: Vec<VarSlots>,
    pub phase_domains: Vec<Vec<Atom>>,
    pub phase_count: usize,
    pub data_count: usize,
    pub nat_count: usize,
}

impl SlotLayout {
    pub fn phase_slot_count(&self) -> usize {
        self.phase_domains.len()
    }

    pub(super) fn all_slots_of(&self, v: VarId) -> Vec<SlotRef> {
        self.var_slots[v.idx()].all_slots()
    }

    pub(super) fn atom_index(&self, p: usize, atom: &Atom) -> Option<usize> {
        self.phase_domains[p].iter().position(|a| a == atom)
    }
}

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

#[derive(Clone, Debug)]
pub(super) struct ActionRw {
    pub reads_phase: Vec<bool>,
    pub writes_phase: Vec<bool>,
    pub reads_data: Vec<bool>,
    pub writes_data: Vec<bool>,
    pub reads_nat: Vec<bool>,
    pub writes_nat: Vec<bool>,
    pub guard_phase: Vec<Option<usize>>,
}

impl ActionRw {
    pub(super) fn empty(layout: &SlotLayout) -> Self {
        Self {
            reads_phase: vec![false; layout.phase_slot_count()],
            writes_phase: vec![false; layout.phase_slot_count()],
            reads_data: vec![false; layout.data_count],
            writes_data: vec![false; layout.data_count],
            reads_nat: vec![false; layout.nat_count],
            writes_nat: vec![false; layout.nat_count],
            guard_phase: vec![None; layout.phase_slot_count()],
        }
    }

    pub(super) fn mark_read(&mut self, slot: SlotRef) {
        match slot {
            SlotRef::Phase(i) => self.reads_phase[i] = true,
            SlotRef::Data(j) => self.reads_data[j] = true,
            SlotRef::Nat(k) => self.reads_nat[k] = true,
        }
    }

    pub(super) fn mark_write(&mut self, slot: SlotRef) {
        match slot {
            SlotRef::Phase(i) => self.writes_phase[i] = true,
            SlotRef::Data(j) => self.writes_data[j] = true,
            SlotRef::Nat(k) => self.writes_nat[k] = true,
        }
    }

    pub(super) fn mark_all_read(&mut self, layout: &SlotLayout, v: VarId) {
        for s in layout.all_slots_of(v) {
            self.mark_read(s);
        }
    }

    pub(super) fn mark_all_write(&mut self, layout: &SlotLayout, v: VarId) {
        for s in layout.all_slots_of(v) {
            self.mark_write(s);
        }
    }
}

/// Complete, kernel-verified analysis result ready for Lean certificate emission.
pub(super) struct ConfluenceAnalysis {
    pub layout: SlotLayout,
    /// Original action indices placed in `0..tau_count` (prioritized tau actions).
    pub tau_original_indices: Vec<usize>,
    /// Reordered original action indices (`0..tau_count` are tau, `tau_count..act_count` are non-tau).
    pub action_order: Vec<usize>,
    /// Reordered action names (`0..tau_count` are tau, `tau_count..act_count` are non-tau).
    pub action_names: Vec<String>,
    /// Reordered per-action RW + guard tables (`len == act_count`).
    pub actions: Vec<ActionRw>,
    /// Per-tau `PhaseExpr` table (`len == tau_count`, inner `len == PCount`).
    pub tau_phase_exprs: Vec<Vec<PhaseExpr>>,
    /// Per-tau `TauNatOp` table (`len == tau_count`, inner `len == NCount`).
    pub tau_nat_ops: Vec<Vec<TauNatOp>>,
    /// Per-tau enabling guard HIR expressions (`len == tau_count`).
    pub tau_guard_exprs: Vec<Expr>,
    /// Per-tau condition HIR expressions keyed by `cond_id` (`len == tau_count`).
    pub tau_cond_exprs: Vec<BTreeMap<usize, Expr>>,
    /// Per-tau written data slot RHS HIR expressions (`len == tau_count`, inner `len == DCount`).
    pub tau_data_exprs: Vec<Vec<Option<Expr>>>,
    /// Per-tau written nat slot RHS HIR expressions (`len == tau_count`, inner `len == NCount`).
    pub tau_nat_exprs: Vec<Vec<Option<Expr>>>,
    /// Synthesized phase ranks (`PCount × PhaseCount`).
    pub phase_rank: Vec<Vec<usize>>,
    /// Synthesized nat measure kinds (`NCount`).
    pub nat_measure_kind: Vec<NatMeasureKind>,
    /// Observation equivalence classes (`PCount × PhaseCount`).
    pub obs_phase_class: Vec<Vec<usize>>,
    /// Data observation mask (`DCount`).
    pub obs_data: Vec<bool>,
    /// Nat observation mask (`NCount`).
    pub obs_nat: Vec<bool>,
}

struct ObsTables {
    phase_class: Vec<Vec<usize>>,
    data: Vec<bool>,
    nat: Vec<bool>,
}

pub(super) fn analyze(
    program: &Program,
    ctx: EvalCtx<'_>,
    init_branches: &[Branch],
    actions: &[NormalizedAction],
    invariants: &[Expr],
    avoid_phase_keys: Option<&MovedKeys>,
) -> Option<ConfluenceAnalysis> {
    if program.vars.is_empty() || actions.len() < 2 {
        return None;
    }

    let layout = build_slot_layout(program, ctx, init_branches, actions, avoid_phase_keys)?;
    let rws = extract_action_footprints(program, ctx, &layout, actions);
    let obs = analyze_observations(ctx, &layout, invariants);
    let candidates = screen_tau_candidates(program, ctx, &layout, actions, &rws, &obs);
    if candidates.is_empty() {
        return None;
    }

    let (active, phase_rank, nat_measure_kind) = synthesize_measure(&layout, &rws, candidates)?;
    // Require at least one certified tau action to have a non-mutex (disjoint) sibling
    // so purely sequential specs do not emit a no-op prioritization wrapper.
    let has_disjoint_sibling = active
        .iter()
        .any(|c| rws.iter().enumerate().any(|(other_idx, other_rw)| other_idx != c.orig_index && !is_mutex(&rws[c.orig_index], other_rw)));
    if !has_disjoint_sibling {
        return None;
    }

    Some(build_reordered_analysis(layout, actions, &rws, &active, phase_rank, nat_measure_kind, obs))
}

fn extract_action_footprints(program: &Program, ctx: EvalCtx<'_>, layout: &SlotLayout, actions: &[NormalizedAction]) -> Vec<ActionRw> {
    let mut rws = Vec::with_capacity(actions.len());
    for act in actions {
        let mut rw = collect_action_rw(program, ctx, layout, &act.expr, &act.aliases);
        let guards = extract_leading_guards(ctx, layout, &act.expr, &act.aliases);
        for (i, g) in guards.into_iter().enumerate() {
            if let Some(ph) = g {
                rw.guard_phase[i] = Some(ph);
                // Guard reads slot `i`; ensure `guardReadsOk`.
                rw.reads_phase[i] = true;
            }
        }
        rws.push(rw);
    }
    rws
}

fn screen_tau_candidates(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    actions: &[NormalizedAction],
    rws: &[ActionRw],
    obs: &ObsTables,
) -> Vec<TauCandidate> {
    let mut candidates = Vec::new();
    for (idx, act) in actions.iter().enumerate() {
        let Some(cand) = extract_tau_candidate(program, ctx, layout, idx, act, &rws[idx]) else {
            continue;
        };
        if !check_tau_nat_consistent(&rws[idx], &cand.nat_ops) {
            continue;
        }
        if !check_obs_preserved(&rws[idx], &cand.phase_exprs, obs) {
            continue;
        }
        let commutes_with_all = rws
            .iter()
            .enumerate()
            .all(|(other_idx, other_rw)| idx == other_idx || is_mutex(&rws[idx], other_rw) || is_disjoint(&rws[idx], other_rw));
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
    rws: &[ActionRw],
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
fn infer_phase_ranks(layout: &SlotLayout, rws: &[ActionRw], active: &[TauCandidate]) -> Result<Vec<Vec<usize>>, usize> {
    let p_count = layout.phase_slot_count();
    let mut phase_ranks = vec![vec![0usize; layout.phase_count]; p_count];
    for (i, ranks_i) in phase_ranks.iter_mut().enumerate() {
        let dom_len = layout.phase_domains[i].len();
        let has_unguarded_write = active.iter().any(|c| rws[c.orig_index].writes_phase[i] && rws[c.orig_index].guard_phase[i].is_none());
        if has_unguarded_write {
            // Must keep rank all-zero on slot `i` so `phaseNonInc` holds.
            continue;
        }
        let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); dom_len];
        let mut edge_owners: BTreeMap<(usize, usize), Vec<usize>> = BTreeMap::new();
        for (pos, c) in active.iter().enumerate() {
            if !rws[c.orig_index].writes_phase[i] {
                continue;
            }
            let Some(src) = rws[c.orig_index].guard_phase[i] else {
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

fn build_reordered_analysis(
    layout: SlotLayout,
    actions: &[NormalizedAction],
    rws: &[ActionRw],
    active: &[TauCandidate],
    phase_rank: Vec<Vec<usize>>,
    nat_measure_kind: Vec<NatMeasureKind>,
    obs: ObsTables,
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
    let tau_phase_exprs = active.iter().map(|c| c.phase_exprs.clone()).collect();
    let tau_nat_ops = active.iter().map(|c| c.nat_ops.iter().map(|op| op.op()).collect()).collect();
    let tau_guard_exprs = active.iter().map(|c| c.guard_expr.clone()).collect();
    let tau_cond_exprs = active.iter().map(|c| c.cond_exprs.clone()).collect();
    let tau_data_exprs = active.iter().map(|c| c.data_exprs.clone()).collect();
    let tau_nat_exprs = active.iter().map(|c| c.nat_exprs.clone()).collect();

    ConfluenceAnalysis {
        layout,
        tau_original_indices,
        action_order: order,
        action_names,
        actions: reordered_rws,
        tau_phase_exprs,
        tau_nat_ops,
        tau_guard_exprs,
        tau_cond_exprs,
        tau_data_exprs,
        tau_nat_exprs,
        phase_rank,
        nat_measure_kind,
        obs_phase_class: obs.phase_class,
        obs_data: obs.data,
        obs_nat: obs.nat,
    }
}

fn atom_is_moved_key(atom: &Atom, moved: &MovedKeys) -> bool {
    match atom {
        Atom::Model(m) => moved.contains_model(m),
        Atom::Str(s) => moved.contains_str(s),
        Atom::Num(n) => i32::try_from(*n).is_ok_and(|k| moved.int.contains(&k)),
        Atom::Bool(_) => false,
    }
}

fn build_slot_layout(
    program: &Program,
    ctx: EvalCtx<'_>,
    init_branches: &[Branch],
    actions: &[NormalizedAction],
    avoid_phase_keys: Option<&MovedKeys>,
) -> Option<SlotLayout> {
    // First decide scalar vs per-key map expansion for each state variable.
    let mut raw_entries: Vec<(VarId, Option<Atom>, Domain)> = Vec::new();
    let mut var_is_map: Vec<Option<Vec<Atom>>> = Vec::with_capacity(program.vars.len());
    for (idx, dom) in ctx.domains.vars.iter().enumerate() {
        let vid = VarId(idx as u32);
        match dom {
            Domain::Function(keys, range)
                if !keys.is_empty()
                    && keys.len() <= MAX_MAP_KEYS
                    && atoms_mutually_comparable(keys)
                    && raw_entries.len() + keys.len() <= MAX_TOTAL_SLOTS =>
            {
                let ks: Vec<Atom> = keys.iter().cloned().collect();
                for k in &ks {
                    raw_entries.push((vid, Some(k.clone()), (**range).clone()));
                }
                var_is_map.push(Some(ks));
            }
            _ => {
                if raw_entries.len() + 1 > MAX_TOTAL_SLOTS {
                    return None;
                }
                raw_entries.push((vid, None, dom.clone()));
                var_is_map.push(None);
            }
        }
    }

    // Detect variables/slots updated via constant `+/- d` arithmetic so bounded
    // `0..N` integer counters and guarded decrementing counters (`n > 0 /\ n' = n - 1`)
    // are classified as `NatSlot` when proved inductively non-negative.
    let nat_counter_vars = detect_nat_counter_vars(ctx, actions.iter().map(|a| (&a.expr, &a.aliases)));

    let mut phase_domains: Vec<Vec<Atom>> = Vec::new();
    let mut data_count = 0usize;
    let mut nat_count = 0usize;
    let mut slot_refs: Vec<SlotRef> = Vec::with_capacity(raw_entries.len());

    for (vid, key, dom) in &raw_entries {
        let phase_atoms_ok = |atoms: &BTreeSet<Atom>| {
            !atoms.is_empty()
                && atoms.len() <= MAX_PHASES
                && atoms_mutually_comparable(atoms)
                && avoid_phase_keys.is_none_or(|moved| atoms.iter().all(|a| !atom_is_moved_key(a, moved)))
        };
        let is_small_atoms = matches!(dom, Domain::Atoms(atoms) if phase_atoms_ok(atoms));
        let is_nonneg_int = dom.is_nonneg_int()
            || (dom.integer_min().is_some()
                && nat_counter_vars.contains(vid)
                && is_inductively_nonneg(ctx, init_branches, actions.iter().map(|a| (&a.expr, &a.aliases)), *vid, key.as_ref()));
        if is_nonneg_int && (!is_small_atoms || nat_counter_vars.contains(vid)) {
            let id = nat_count;
            nat_count += 1;
            slot_refs.push(SlotRef::Nat(id));
        } else if let Domain::Atoms(atoms) = dom {
            if phase_atoms_ok(atoms) {
                let id = phase_domains.len();
                phase_domains.push(atoms.iter().cloned().collect());
                slot_refs.push(SlotRef::Phase(id));
            } else {
                let id = data_count;
                data_count += 1;
                slot_refs.push(SlotRef::Data(id));
            }
        } else {
            let id = data_count;
            data_count += 1;
            slot_refs.push(SlotRef::Data(id));
        }
    }

    let mut var_slots = Vec::with_capacity(program.vars.len());
    let mut cursor = 0usize;
    for keys in var_is_map {
        match keys {
            Some(ks) => {
                let mut map = BTreeMap::new();
                for k in ks {
                    map.insert(k, slot_refs[cursor]);
                    cursor += 1;
                }
                var_slots.push(VarSlots::Map(map));
            }
            None => {
                var_slots.push(VarSlots::Scalar(slot_refs[cursor]));
                cursor += 1;
            }
        }
    }

    let phase_count = phase_domains.iter().map(Vec::len).max().unwrap_or(1);
    Some(SlotLayout { var_slots, phase_domains, phase_count, data_count, nat_count })
}

// =========================================================================
// Observation Partitioning (`obsPhaseClass`, `obsData`, `obsNat`)
// =========================================================================

fn analyze_observations(ctx: EvalCtx<'_>, layout: &SlotLayout, invariants: &[Expr]) -> ObsTables {
    let mut budget = MAX_OBS_WORK;
    analyze_observations_bounded(ctx, layout, invariants, &mut budget)
}

fn analyze_observations_bounded(ctx: EvalCtx<'_>, layout: &SlotLayout, invariants: &[Expr], budget: &mut usize) -> ObsTables {
    let mut obs = ObsTables {
        phase_class: vec![vec![0usize; layout.phase_count]; layout.phase_slot_count()],
        data: vec![false; layout.data_count],
        nat: vec![false; layout.nat_count],
    };
    let empty_aliases = BTreeMap::new();

    for inv in invariants {
        analyze_obs_expr(ctx, layout, inv, &empty_aliases, &mut obs, budget, 0);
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

fn analyze_obs_expr(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    obs: &mut ObsTables,
    budget: &mut usize,
    depth: usize,
) {
    if depth >= 64 {
        for cls in &mut obs.phase_class {
            mark_phase_all_distinct(cls);
        }
        obs.data.fill(true);
        obs.nat.fill(true);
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
                // Bound cumulative quantifier unrolling across nested quantifiers (`CODE-15`).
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
                    if let Some(SlotRef::Phase(p)) = resolve_slot_read(ctx, layout, lhs, aliases) {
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

    // Conservative fallback for any general or over-budget expression: mark every
    // referenced slot as fully observed (all phase values distinct, data/nat observed).
    let mut rw = ActionRw::empty(layout);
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
}

fn analyze_obs_membership(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    op: B,
    lhs: &Expr,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    obs: &mut ObsTables,
) -> bool {
    // 1. Whole-map tautological typing check: `v \in [K -> R]`.
    if op == B::In {
        if let (ExprKind::Var(v), ExprKind::FnSet { domain: dom_e, range: rng_e }) =
            (&*unwrap_tlc_eval(lhs).kind, &*unwrap_tlc_eval(rhs).kind)
        {
            if let VarSlots::Map(map) = &layout.var_slots[v.idx()] {
                if let Some(dom_keys) = eval_const_exact_set(ctx, dom_e, aliases) {
                    let map_keys: BTreeSet<Atom> = map.keys().cloned().collect();
                    if dom_keys == map_keys {
                        if let Some(rng_set) = eval_const_exact_set(ctx, rng_e, aliases) {
                            let all_covered = map.values().all(|slot| match *slot {
                                SlotRef::Phase(p) => {
                                    let mut u = rng_set.clone();
                                    u.extend(layout.phase_domains[p].iter().cloned());
                                    atoms_mutually_comparable(&u) && layout.phase_domains[p].iter().all(|a| rng_set.contains(a))
                                }
                                _ => false,
                            });
                            if all_covered {
                                return true;
                            }
                        }
                        if matches!(&*unwrap_tlc_eval(rng_e).kind, ExprKind::Builtin { op: B::Nat, args } if args.is_empty())
                            && map.values().all(|slot| matches!(slot, SlotRef::Nat(_)))
                        {
                            return true;
                        }
                    }
                }
            }
        }
    }
    // 2. Single-slot membership check: `slot \in S` or `slot \notin S`.
    if let Some(slot) = resolve_slot_read(ctx, layout, lhs, aliases) {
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
// Obligation Checkers & DAG Rank Synthesis
// =========================================================================

fn check_tau_nat_consistent(rw: &ActionRw, nat_ops: &[TauNatOpWithBound]) -> bool {
    for (k, op) in nat_ops.iter().enumerate() {
        let ok = match op {
            TauNatOpWithBound::Keep => !rw.writes_nat[k],
            TauNatOpWithBound::Dec(_) | TauNatOpWithBound::Inc { .. } => rw.writes_nat[k] && rw.reads_nat[k],
            TauNatOpWithBound::Other => rw.writes_nat[k],
        };
        if !ok {
            return false;
        }
    }
    true
}

fn check_obs_preserved(rw: &ActionRw, phase_exprs: &[PhaseExpr], obs: &ObsTables) -> bool {
    for (i, &w) in rw.writes_phase.iter().enumerate() {
        if !w {
            continue;
        }
        let c0 = obs.phase_class[i][0];
        if obs.phase_class[i].iter().all(|&c| c == c0) {
            continue;
        }
        let Some(src) = rw.guard_phase[i] else {
            return false;
        };
        let src_cls = obs.phase_class[i][src];
        if !phase_exprs[i].all_targets(&|dst| obs.phase_class[i][dst] == src_cls) {
            return false;
        }
    }
    for (j, &w) in rw.writes_data.iter().enumerate() {
        if w && obs.data[j] {
            return false;
        }
    }
    for (k, &w) in rw.writes_nat.iter().enumerate() {
        if w && obs.nat[k] {
            return false;
        }
    }
    true
}

fn is_mutex(a: &ActionRw, b: &ActionRw) -> bool {
    a.guard_phase.iter().zip(b.guard_phase.iter()).any(|(g1, g2)| matches!((g1, g2), (Some(p1), Some(p2)) if p1 != p2))
}

fn is_disjoint(t: &ActionRw, a: &ActionRw) -> bool {
    let pair_disjoint = |tw: &[bool], tr: &[bool], aw: &[bool], ar: &[bool]| {
        tw.iter().zip(tr.iter()).zip(aw.iter().zip(ar.iter())).all(|((&tw, &tr), (&aw, &ar))| !(tw && (ar || aw)) && !(aw && tr))
    };
    pair_disjoint(&t.writes_phase, &t.reads_phase, &a.writes_phase, &a.reads_phase)
        && pair_disjoint(&t.writes_data, &t.reads_data, &a.writes_data, &a.reads_data)
        && pair_disjoint(&t.writes_nat, &t.reads_nat, &a.writes_nat, &a.reads_nat)
}

fn check_measure_decrease(rw: &ActionRw, cand: &TauCandidate, phase_rank: &[Vec<usize>], nat_kind: &[NatMeasureKind]) -> bool {
    let mut phase_strict = false;
    for (i, &w) in rw.writes_phase.iter().enumerate() {
        if !w {
            continue;
        }
        if !phase_rank[i].iter().all(|&r| r == 0) {
            let Some(src) = rw.guard_phase[i] else {
                return false;
            };
            let src_rank = phase_rank[i][src];
            if !cand.phase_exprs[i].all_targets(&|dst| phase_rank[i][dst] <= src_rank) {
                return false;
            }
            if cand.phase_exprs[i].all_targets(&|dst| phase_rank[i][dst] < src_rank) {
                phase_strict = true;
            }
        }
    }
    let mut nat_strict = false;
    for (k, &w) in rw.writes_nat.iter().enumerate() {
        if !w {
            continue;
        }
        match (nat_kind[k], cand.nat_ops[k]) {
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
    use crate::optimize::phase::confluence::footprint::{extract_leading_guards_bounded, MAX_GUARD_WORK};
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
            var_slots: vec![VarSlots::Scalar(SlotRef::Phase(0)), VarSlots::Scalar(SlotRef::Nat(0))],
            phase_domains: vec![vec![Atom::Str("prep".into()), Atom::Str("ready".into())]],
            phase_count: 2,
            data_count: 0,
            nat_count: 1,
        };

        // 1. Five nested `\E i \in 1..32` (`32^5 = 33,554,432` tuples) that do NOT reference `pc`:
        //    cumulative budget caps work at `MAX_OBS_WORK`, leaving `pc` unobserved while observing `shared`.
        let shared_pred = Expr::new(
            ExprKind::Builtin { op: B::Lt, args: vec![Expr::new(ExprKind::Var(VarId(1)), sp), Expr::new(ExprKind::Num(3), sp)] },
            sp,
        );
        let obs_no_pc = nested_quant(QuantKind::Exists, 5, shared_pred);
        let mut obs_budget = MAX_OBS_WORK;
        let tables_no_pc = analyze_observations_bounded(ctx, &layout, &[obs_no_pc], &mut obs_budget);
        assert_eq!(obs_budget, 0, "nested 32^5 quantifier should hit cumulative obs budget rather than unrolling 32^5 times");
        assert_eq!(tables_no_pc.phase_class[0], vec![0, 0], "unreferenced phase slot stays unobserved");
        assert_eq!(tables_no_pc.nat, vec![true], "referenced nat slot is conservatively observed");

        // 2. Same five nested quantifiers referencing `pc`: falls back conservatively so all phases are distinct.
        let pc_eq = Expr::new(
            ExprKind::Builtin {
                op: B::Eq,
                args: vec![Expr::new(ExprKind::Var(VarId(0)), sp), Expr::new(ExprKind::Str("prep".into()), sp)],
            },
            sp,
        );
        let obs_with_pc = nested_quant(QuantKind::Exists, 5, pc_eq.clone());
        let mut obs_budget2 = MAX_OBS_WORK;
        let tables_with_pc = analyze_observations_bounded(ctx, &layout, &[obs_with_pc], &mut obs_budget2);
        assert_eq!(obs_budget2, 0);
        assert_eq!(tables_with_pc.phase_class[0], vec![0, 1], "referenced phase slot must fall back to fully observed");

        // 3. Five nested `\A i \in 1..32` in a leading guard: hits cumulative guard budget and discards unproved guard.
        let guard_nested = nested_quant(QuantKind::Forall, 5, pc_eq);
        let mut guard_budget = MAX_GUARD_WORK;
        let guards = extract_leading_guards_bounded(ctx, &layout, &guard_nested, &BTreeMap::new(), &mut guard_budget);
        assert!(guard_budget < MAX_GUARD_WORK, "guard budget should be charged");
        assert_eq!(guards, vec![None], "unproved guard under exhausted nested \\A must be discarded");
    }
}
