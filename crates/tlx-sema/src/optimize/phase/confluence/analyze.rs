//! Confluence analysis coordinator connecting slot layout, read/write
//! footprints, constrained observation/action-property checks, and composite
//! lexicographic measure synthesis.

use std::collections::BTreeSet;

use crate::Program;

use super::super::{Branch, CheckSpec, EvalCtx};
use super::footprint::{collect_action_rw, extract_leading_guards};
use super::layout::{build_slot_layout, ActionRw, NatMeasureKind, NormalizedAction, PhaseExpr, SlotLayout, TauNatOp, TauSetOp};
use super::measure::{synthesize_composite_measure, CompositeMeasure};
use super::observe::{
    analyze_action_props, analyze_constraints, analyze_observations, check_cons_preserved, check_view_preserved, ConsTables, ObsTables,
};
use super::tau::{extract_tau_candidate, TauCandidate, TauNatOpWithBound, TauSetOpWithBound};

/// Complete, kernel-verified analysis result ready for Lean certificate emission.
pub(super) struct ConfluenceAnalysis {
    pub layout: SlotLayout,
    pub constrained: bool,
    pub tier_count: usize,
    /// Original action indices placed in `0..tau_count` (prioritized tau actions).
    pub tau_original_indices: Vec<usize>,
    /// Reordered action names (`0..tau_count` are tau, `tau_count..act_count` are non-tau).
    pub action_names: Vec<String>,
    /// Reordered per-action RW + guard tables (`len == act_count`).
    pub actions: Vec<ActionRw>,
    /// Per-tau `PhaseExpr` table (`len == tau_count`, inner `len == PCount`).
    pub tau_phase_exprs: Vec<Vec<PhaseExpr>>,
    /// Per-tau `TauNatOp` table (`len == tau_count`, inner `len == NCount`).
    pub tau_nat_ops: Vec<Vec<TauNatOp>>,
    /// Per-tau `TauSetOp` table (`len == tau_count`, inner `len == SCount`).
    pub tau_set_ops: Vec<Vec<TauSetOp>>,
    /// Composite measure tables.
    pub phase_tier: Vec<usize>,
    pub phase_rank: Vec<Vec<usize>>,
    pub nat_tier: Vec<usize>,
    pub nat_measure_kind: Vec<NatMeasureKind>,
    pub set_tier: Vec<usize>,
    pub set_measure_kind: Vec<NatMeasureKind>,
    pub tau_strict_tier: Vec<usize>,
    /// Observation equivalence classes (`safe`).
    pub obs: ObsTables,
    /// State-constraint equivalence classes & upper bounds (`CONSTRAINT`).
    pub cons: ConsTables,
    /// Diamond-invariant action-property equivalence classes (`[][A]_sub`).
    pub act_obs: ObsTables,
}

pub(super) fn analyze(
    program: &Program,
    ctx: EvalCtx<'_>,
    init_branches: &[Branch],
    actions: &[NormalizedAction],
    spec: CheckSpec<'_>,
) -> Option<ConfluenceAnalysis> {
    if program.vars.is_empty() || actions.len() < 2 {
        return None;
    }

    let layout = build_slot_layout(program, ctx, init_branches, actions)?;
    let rws = extract_action_footprints(program, ctx, &layout, actions);
    let obs = analyze_observations(ctx, &layout, spec.invariants);
    let cons = analyze_constraints(ctx, &layout, spec.constraints);
    let act_obs = analyze_action_props(ctx, &layout, spec.action_props)?;

    let candidates = screen_tau_candidates(program, ctx, &layout, actions, &rws, &obs, &cons, &act_obs);
    if candidates.is_empty() {
        return None;
    }

    let (active, measure) = synthesize_composite_measure(&layout, &rws, candidates)?;
    // Require at least one certified tau action to have a non-mutex (disjoint) sibling
    // so purely sequential specs do not emit a no-op prioritization wrapper.
    let has_disjoint_sibling = active
        .iter()
        .any(|c| rws.iter().enumerate().any(|(other_idx, other_rw)| other_idx != c.orig_index && !is_mutex(&rws[c.orig_index], other_rw)));
    if !has_disjoint_sibling {
        return None;
    }

    Some(build_reordered_analysis(layout, spec.is_constrained(), actions, &rws, &active, measure, obs, cons, act_obs))
}

fn extract_action_footprints(program: &Program, ctx: EvalCtx<'_>, layout: &SlotLayout, actions: &[NormalizedAction]) -> Vec<ActionRw> {
    let mut rws = Vec::with_capacity(actions.len());
    for act in actions {
        let mut rw = collect_action_rw(program, ctx, layout, &act.expr, &act.aliases);
        let guards = extract_leading_guards(ctx, layout, &act.expr, &act.aliases);
        for (i, g) in guards.phase.into_iter().enumerate() {
            if let Some(ph) = g {
                rw.guard_phase[i] = Some(ph);
                rw.reads_phase[i] = true;
            }
        }
        for (k, g) in guards.nat.into_iter().enumerate() {
            if g.is_constrained() {
                rw.guard_nat[k] = g;
                rw.reads_nat[k] = true;
            }
        }
        for (c, g) in guards.set.into_iter().enumerate() {
            if g.is_constrained() {
                rw.guard_set[c] = g;
                rw.reads_set[c] = true;
            }
        }
        rws.push(rw);
    }
    rws
}

#[allow(clippy::too_many_arguments)]
fn screen_tau_candidates(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    actions: &[NormalizedAction],
    rws: &[ActionRw],
    obs: &ObsTables,
    cons: &ConsTables,
    act_obs: &ObsTables,
) -> Vec<TauCandidate> {
    let mut candidates = Vec::new();
    for (idx, act) in actions.iter().enumerate() {
        let Some(cand) = extract_tau_candidate(program, ctx, layout, idx, act, &rws[idx]) else {
            continue;
        };
        if !check_tau_nat_consistent(&rws[idx], &cand.nat_ops) || !check_tau_set_consistent(&rws[idx], &cand.set_ops) {
            continue;
        }
        if !check_view_preserved(&rws[idx], &cand.phase_exprs, obs) {
            continue;
        }
        if !check_cons_preserved(&rws[idx], &cand.phase_exprs, &cand.nat_ops, &cand.set_ops, cons) {
            continue;
        }
        if !check_view_preserved(&rws[idx], &cand.phase_exprs, act_obs) {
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

#[allow(clippy::too_many_arguments)]
fn build_reordered_analysis(
    layout: SlotLayout,
    constrained: bool,
    actions: &[NormalizedAction],
    rws: &[ActionRw],
    active: &[TauCandidate],
    measure: CompositeMeasure,
    obs: ObsTables,
    cons: ConsTables,
    act_obs: ObsTables,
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
    let tau_set_ops = active.iter().map(|c| c.set_ops.iter().map(|op| op.op()).collect()).collect();

    ConfluenceAnalysis {
        layout,
        constrained,
        tier_count: measure.tier_count,
        tau_original_indices,
        action_names,
        actions: reordered_rws,
        tau_phase_exprs,
        tau_nat_ops,
        tau_set_ops,
        phase_tier: measure.phase_tier,
        phase_rank: measure.phase_rank,
        nat_tier: measure.nat_tier,
        nat_measure_kind: measure.nat_measure_kind,
        set_tier: measure.set_tier,
        set_measure_kind: measure.set_measure_kind,
        tau_strict_tier: measure.tau_strict_tier,
        obs,
        cons,
        act_obs,
    }
}

fn check_tau_nat_consistent(rw: &ActionRw, nat_ops: &[TauNatOpWithBound]) -> bool {
    for (k, op) in nat_ops.iter().enumerate() {
        let ok = match op {
            TauNatOpWithBound::Keep => !rw.writes_nat[k],
            TauNatOpWithBound::Dec(_) | TauNatOpWithBound::Inc { .. } => rw.writes_nat[k] && rw.reads_nat[k],
            TauNatOpWithBound::SetConst(_) | TauNatOpWithBound::Other => rw.writes_nat[k],
        };
        if !ok {
            return false;
        }
    }
    true
}

fn check_tau_set_consistent(rw: &ActionRw, set_ops: &[TauSetOpWithBound]) -> bool {
    for (c, op) in set_ops.iter().enumerate() {
        let ok = match op {
            TauSetOpWithBound::Keep => !rw.writes_set[c],
            TauSetOpWithBound::Erase | TauSetOpWithBound::Clear | TauSetOpWithBound::Insert { .. } => rw.writes_set[c] && rw.reads_set[c],
            TauSetOpWithBound::ConstCard(_) | TauSetOpWithBound::Other => rw.writes_set[c],
        };
        if !ok {
            return false;
        }
    }
    true
}

fn is_mutex(a: &ActionRw, b: &ActionRw) -> bool {
    a.guard_phase.iter().zip(b.guard_phase.iter()).any(|(g1, g2)| matches!((g1, g2), (Some(p1), Some(p2)) if p1 != p2))
        || a.guard_nat.iter().zip(b.guard_nat.iter()).any(|(g1, g2)| g1.mutex(*g2))
        || a.guard_set.iter().zip(b.guard_set.iter()).any(|(g1, g2)| g1.mutex(*g2))
}

fn is_disjoint(t: &ActionRw, a: &ActionRw) -> bool {
    let pair_disjoint = |tw: &[bool], tr: &[bool], aw: &[bool], ar: &[bool]| {
        tw.iter().zip(tr.iter()).zip(aw.iter().zip(ar.iter())).all(|((&tw, &tr), (&aw, &ar))| !(tw && (ar || aw)) && !(aw && tr))
    };
    pair_disjoint(&t.writes_phase, &t.reads_phase, &a.writes_phase, &a.reads_phase)
        && pair_disjoint(&t.writes_data, &t.reads_data, &a.writes_data, &a.reads_data)
        && pair_disjoint(&t.writes_nat, &t.reads_nat, &a.writes_nat, &a.reads_nat)
        && pair_disjoint(&t.writes_set, &t.reads_set, &a.writes_set, &a.reads_set)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use crate::builtins::Builtin as B;
    use crate::hir::*;
    use crate::optimize::phase::confluence::footprint::{extract_leading_guards_bounded, MAX_GUARD_WORK};
    use crate::optimize::phase::confluence::layout::{SlotLayout, SlotRef, VarSlots};
    use crate::optimize::phase::confluence::observe::{analyze_observations_bounded, MAX_OBS_WORK};
    use crate::optimize::phase::domain::{Atom, Domains};
    use crate::optimize::phase::EvalCtx;
    use crate::Program;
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
            set_count: 0,
            set_elem_atoms: Vec::new(),
        };

        let shared_pred = Expr::new(
            ExprKind::Builtin { op: B::Lt, args: vec![Expr::new(ExprKind::Var(VarId(1)), sp), Expr::new(ExprKind::Num(3), sp)] },
            sp,
        );
        let obs_no_pc = nested_quant(QuantKind::Exists, 5, shared_pred);
        let mut obs_budget = MAX_OBS_WORK;
        let tables_no_pc = analyze_observations_bounded(ctx, &layout, &[obs_no_pc], false, &mut obs_budget);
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
        let tables_with_pc = analyze_observations_bounded(ctx, &layout, &[obs_with_pc], false, &mut obs_budget2);
        assert_eq!(obs_budget2, 0);
        assert_eq!(tables_with_pc.phase_class[0], vec![0, 1], "referenced phase slot must fall back to fully observed");

        let guard_nested = nested_quant(QuantKind::Forall, 5, pc_eq);
        let mut guard_budget = MAX_GUARD_WORK;
        let guards = extract_leading_guards_bounded(ctx, &layout, &guard_nested, &BTreeMap::new(), &mut guard_budget);
        assert!(guard_budget < MAX_GUARD_WORK, "guard budget should be charged");
        assert_eq!(guards.phase, vec![None], "unproved guard under exhausted nested \\A must be discarded");
    }
}
