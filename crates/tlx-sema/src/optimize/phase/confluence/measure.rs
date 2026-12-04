//! Composite lexicographic natural measure synthesis over phase ranks,
//! bounded natural counters, and finite-set cardinalities.

use std::collections::{BTreeMap, BTreeSet};

use super::super::compute_dag_ranks;
use super::layout::{ActionRw, NatMeasureKind, SlotLayout};
use super::tau::{TauCandidate, TauNatOpWithBound, TauSetOpWithBound};

const MAX_TIERS: usize = 16;

/// Synthesized composite lexicographic measure tables matching `SlotModel`.
pub(super) struct CompositeMeasure {
    pub tier_count: usize,
    pub phase_tier: Vec<usize>,
    pub phase_rank: Vec<Vec<usize>>,
    pub nat_tier: Vec<usize>,
    pub nat_measure_kind: Vec<NatMeasureKind>,
    pub set_tier: Vec<usize>,
    pub set_measure_kind: Vec<NatMeasureKind>,
    pub tau_strict_tier: Vec<usize>,
}

/// Fixed-point lexicographic measure synthesis: iteratively peels tiers of
/// non-increasing phase/nat/set components that strictly decrease a subset of
/// remaining tau actions. If a remaining subset cannot be strictly decreased
/// (e.g., due to a phase cycle or non-monotonic write), drops one culprit
/// candidate and retries until a valid composite measure is found or no tau
/// candidates remain.
pub(super) fn synthesize_composite_measure(
    layout: &SlotLayout,
    rws: &[ActionRw],
    mut active: Vec<TauCandidate>,
) -> Option<(Vec<TauCandidate>, CompositeMeasure)> {
    loop {
        if active.is_empty() {
            return None;
        }
        match try_synthesize_lex(layout, rws, &active) {
            Ok(measure) => {
                debug_assert!(active.iter().enumerate().all(|(pos, c)| check_measure_decrease(
                    &rws[c.orig_index],
                    c,
                    measure.tau_strict_tier[pos],
                    &measure
                )));
                return Some((active, measure));
            }
            Err(culprit_pos) => {
                active.remove(culprit_pos);
            }
        }
    }
}

/// Attempt to build a lexicographic ranking covering all `active` candidates.
/// Returns `Err(culprit_pos)` identifying a candidate to drop if progress stalls.
fn try_synthesize_lex(layout: &SlotLayout, rws: &[ActionRw], active: &[TauCandidate]) -> Result<CompositeMeasure, usize> {
    let p_count = layout.phase_slot_count();
    let n_count = layout.nat_count;
    let s_count = layout.set_count;

    let mut phase_assigned = vec![false; p_count];
    let mut nat_assigned = vec![false; n_count];
    let mut set_assigned = vec![false; s_count];

    let mut phase_tier = vec![0usize; p_count];
    let mut phase_rank = vec![vec![0usize; layout.phase_count]; p_count];
    let mut nat_tier = vec![0usize; n_count];
    let mut nat_kind = vec![NatMeasureKind::None; n_count];
    let mut set_tier = vec![0usize; s_count];
    let mut set_kind = vec![NatMeasureKind::None; s_count];
    let mut tau_strict_tier = vec![0usize; active.len()];

    let mut remaining: Vec<usize> = (0..active.len()).collect();
    let mut current_tier = 0usize;

    while !remaining.is_empty() {
        if current_tier >= MAX_TIERS {
            return Err(*remaining.last().unwrap());
        }
        let mut tier_strict_positions: BTreeSet<usize> = BTreeSet::new();
        let mut cycle_culprit: Option<usize> = None;

        // 1. Collect all unassigned phase slots that are non-increasing on all `remaining`
        //    and strictly decrease at least one `remaining` candidate.
        for i in 0..p_count {
            if phase_assigned[i] {
                continue;
            }
            match infer_slot_phase_rank(layout, rws, active, &remaining, i) {
                Ok(Some((ranks, strict_pos))) => {
                    phase_assigned[i] = true;
                    phase_tier[i] = current_tier;
                    for (ph, r) in ranks.into_iter().enumerate() {
                        phase_rank[i][ph] = r;
                    }
                    tier_strict_positions.extend(strict_pos);
                }
                Ok(None) => {}
                Err(culprit) => {
                    cycle_culprit = Some(cycle_culprit.map_or(culprit, |old| old.max(culprit)));
                }
            }
        }

        // 2. Collect all unassigned Nat slots that are non-increasing on all `remaining`
        //    and strictly decrease at least one `remaining` candidate.
        for k in 0..n_count {
            if nat_assigned[k] {
                continue;
            }
            if let Some((kind, strict_pos)) = infer_slot_nat_kind(rws, active, &remaining, k) {
                nat_assigned[k] = true;
                nat_tier[k] = current_tier;
                nat_kind[k] = kind;
                tier_strict_positions.extend(strict_pos);
            }
        }

        // 3. Collect all unassigned finite-Set slots that are non-increasing on all `remaining`
        //    and strictly decrease at least one `remaining` candidate.
        for c in 0..s_count {
            if set_assigned[c] {
                continue;
            }
            if let Some((kind, strict_pos)) = infer_slot_set_kind(rws, active, &remaining, c) {
                set_assigned[c] = true;
                set_tier[c] = current_tier;
                set_kind[c] = kind;
                tier_strict_positions.extend(strict_pos);
            }
        }

        if tier_strict_positions.is_empty() {
            return Err(cycle_culprit.unwrap_or_else(|| *remaining.last().unwrap()));
        }

        for &pos in &tier_strict_positions {
            tau_strict_tier[pos] = current_tier;
        }
        remaining.retain(|pos| !tier_strict_positions.contains(pos));
        current_tier += 1;
    }

    let tier_count = current_tier.max(1);
    Ok(CompositeMeasure {
        tier_count,
        phase_tier,
        phase_rank,
        nat_tier,
        nat_measure_kind: nat_kind,
        set_tier,
        set_measure_kind: set_kind,
        tau_strict_tier,
    })
}

/// Attempt to rank phase slot `i` over `remaining` candidates.
/// - `Ok(Some((ranks, strict_positions)))` if acyclic and strictly decreases >= 1 candidate.
/// - `Ok(None)` if unguarded writes exist or no candidate strictly changes `i`.
/// - `Err(culprit_pos)` if a cycle exists among `remaining` candidates on slot `i`.
fn infer_slot_phase_rank(
    layout: &SlotLayout,
    rws: &[ActionRw],
    active: &[TauCandidate],
    remaining: &[usize],
    i: usize,
) -> Result<Option<(Vec<usize>, Vec<usize>)>, usize> {
    let has_unguarded_write = remaining.iter().any(|&pos| {
        let rw = &rws[active[pos].orig_index];
        rw.writes_phase[i] && rw.guard_phase[i].is_none()
    });
    if has_unguarded_write {
        return Ok(None);
    }

    let dom_len = layout.phase_domains[i].len();
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); dom_len];
    let mut edge_owners: BTreeMap<(usize, usize), Vec<usize>> = BTreeMap::new();
    for &pos in remaining {
        let c = &active[pos];
        let rw = &rws[c.orig_index];
        if !rw.writes_phase[i] {
            continue;
        }
        let Some(src) = rw.guard_phase[i] else { continue };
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
            let mut strict = Vec::new();
            for &pos in remaining {
                let c = &active[pos];
                let rw = &rws[c.orig_index];
                if !rw.writes_phase[i] {
                    continue;
                }
                let Some(src) = rw.guard_phase[i] else { continue };
                let src_rank = ranks[src];
                if c.phase_exprs[i].all_targets(&|dst| ranks[dst] < src_rank) {
                    strict.push(pos);
                }
            }
            if strict.is_empty() {
                Ok(None)
            } else {
                Ok(Some((ranks, strict)))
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
            Err(culprit.unwrap_or_else(|| *remaining.last().unwrap()))
        }
    }
}

fn infer_slot_nat_kind(rws: &[ActionRw], active: &[TauCandidate], remaining: &[usize], k: usize) -> Option<(NatMeasureKind, Vec<usize>)> {
    let mut saw_dec = false;
    let mut max_inc_bound: Option<u32> = None;
    let mut strict = Vec::new();
    for &pos in remaining {
        let c = &active[pos];
        if !rws[c.orig_index].writes_nat[k] {
            continue;
        }
        match c.nat_ops[k] {
            TauNatOpWithBound::Keep => {}
            TauNatOpWithBound::Dec(d) if d > 0 => {
                if max_inc_bound.is_some() {
                    return None;
                }
                saw_dec = true;
                strict.push(pos);
            }
            TauNatOpWithBound::Inc { delta, bound } if delta > 0 => {
                if saw_dec {
                    return None;
                }
                max_inc_bound = Some(max_inc_bound.map_or(bound, |old| old.max(bound)));
                strict.push(pos);
            }
            _ => return None,
        }
    }
    if strict.is_empty() {
        return None;
    }
    let kind = if saw_dec {
        NatMeasureKind::Direct
    } else if let Some(b) = max_inc_bound {
        NatMeasureKind::ToBound(b)
    } else {
        return None;
    };
    Some((kind, strict))
}

fn infer_slot_set_kind(
    rws: &[ActionRw],
    active: &[TauCandidate],
    remaining: &[usize],
    c_idx: usize,
) -> Option<(NatMeasureKind, Vec<usize>)> {
    let mut saw_drain = false;
    let mut max_inc_bound: Option<u32> = None;
    let mut strict = Vec::new();
    for &pos in remaining {
        let cand = &active[pos];
        if !rws[cand.orig_index].writes_set[c_idx] {
            continue;
        }
        match cand.set_ops[c_idx] {
            TauSetOpWithBound::Keep => {}
            TauSetOpWithBound::Erase | TauSetOpWithBound::Clear => {
                if max_inc_bound.is_some() {
                    return None;
                }
                saw_drain = true;
                strict.push(pos);
            }
            TauSetOpWithBound::Insert { bound } => {
                if saw_drain {
                    return None;
                }
                max_inc_bound = Some(max_inc_bound.map_or(bound, |old| old.max(bound)));
                strict.push(pos);
            }
            TauSetOpWithBound::ConstCard(_) | TauSetOpWithBound::Other => return None,
        }
    }
    if strict.is_empty() {
        return None;
    }
    let kind = if saw_drain {
        NatMeasureKind::Direct
    } else if let Some(b) = max_inc_bound {
        NatMeasureKind::ToBound(b)
    } else {
        return None;
    };
    Some((kind, strict))
}

/// Mirror of `SlotModel.allMeasureDecrease` in `ConfluenceCertificate.lean`.
pub(super) fn check_measure_decrease(rw: &ActionRw, cand: &TauCandidate, r: usize, m: &CompositeMeasure) -> bool {
    let mut phase_strict = false;
    for (i, &w) in rw.writes_phase.iter().enumerate() {
        if !w || m.phase_tier[i] > r {
            continue;
        }
        if !m.phase_rank[i].iter().all(|&rk| rk == 0) {
            let Some(src) = rw.guard_phase[i] else { return false };
            let src_rank = m.phase_rank[i][src];
            if !cand.phase_exprs[i].all_targets(&|dst| m.phase_rank[i][dst] <= src_rank) {
                return false;
            }
            if m.phase_tier[i] == r && cand.phase_exprs[i].all_targets(&|dst| m.phase_rank[i][dst] < src_rank) {
                phase_strict = true;
            }
        }
    }
    let mut nat_strict = false;
    for (k, &w) in rw.writes_nat.iter().enumerate() {
        if !w || m.nat_tier[k] > r {
            continue;
        }
        match (m.nat_measure_kind[k], cand.nat_ops[k]) {
            (NatMeasureKind::None, _) => {}
            (NatMeasureKind::Direct, TauNatOpWithBound::Dec(d)) => {
                if m.nat_tier[k] == r && d > 0 {
                    nat_strict = true;
                }
            }
            (NatMeasureKind::ToBound(_), TauNatOpWithBound::Inc { delta, .. }) => {
                if m.nat_tier[k] == r && delta > 0 {
                    nat_strict = true;
                }
            }
            _ => return false,
        }
    }
    let mut set_strict = false;
    for (c, &w) in rw.writes_set.iter().enumerate() {
        if !w || m.set_tier[c] > r {
            continue;
        }
        match (m.set_measure_kind[c], cand.set_ops[c]) {
            (NatMeasureKind::None, _) => {}
            (NatMeasureKind::Direct, TauSetOpWithBound::Erase | TauSetOpWithBound::Clear) => {
                if m.set_tier[c] == r {
                    set_strict = true;
                }
            }
            (NatMeasureKind::ToBound(_), TauSetOpWithBound::Insert { .. }) => {
                if m.set_tier[c] == r {
                    set_strict = true;
                }
            }
            _ => return false,
        }
    }
    phase_strict || nat_strict || set_strict
}
