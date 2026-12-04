//! Observation, state-constraint, and action-property partitioning for
//! well-founded tau-confluence (`obsView`, `consView`, `actObsView`, and
//! monotone upper-bound constraints).

use std::collections::{BTreeMap, BTreeSet};

use crate::builtins::Builtin as B;
use crate::hir::*;

use super::super::domain::{atoms_mutually_comparable, Atom};
use super::super::{eval_const_atom, eval_const_exact_set, unwrap_tlc_eval, EvalCtx};
use super::footprint::{decode_metric_comparison, record_expr_reads, resolve_slot_read_ex, MetricCmpOp, MAX_QUANT_UNROLL};
use super::layout::{ActionRw, PhaseExpr, SlotLayout, SlotRef, TauSetOp, VarSlots};
use super::tau::{TauNatOpWithBound, TauSetOpWithBound};

pub(super) const MAX_OBS_WORK: usize = 256;

#[derive(Clone, Debug)]
pub(super) struct ObsTables {
    pub phase_class: Vec<Vec<usize>>,
    pub data: Vec<bool>,
    pub nat: Vec<bool>,
    pub set: Vec<bool>,
}

impl ObsTables {
    pub(super) fn empty(layout: &SlotLayout) -> Self {
        Self {
            phase_class: vec![vec![0usize; layout.phase_count]; layout.phase_slot_count()],
            data: vec![false; layout.data_count],
            nat: vec![false; layout.nat_count],
            set: vec![false; layout.set_count],
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct ConsTables {
    pub view: ObsTables,
    pub nat_upper: Vec<Option<u32>>,
    pub set_upper: Vec<Option<u32>>,
}

impl ConsTables {
    pub(super) fn empty(layout: &SlotLayout) -> Self {
        Self { view: ObsTables::empty(layout), nat_upper: vec![None; layout.nat_count], set_upper: vec![None; layout.set_count] }
    }
}

/// Partition state invariants into equivalence classes (`obsPhaseClass`, `obsData`, `obsNat`, `obsSet`).
pub(super) fn analyze_observations(ctx: EvalCtx<'_>, layout: &SlotLayout, invariants: &[Expr]) -> ObsTables {
    let mut budget = MAX_OBS_WORK;
    analyze_observations_bounded(ctx, layout, invariants, false, &mut budget)
}

pub(super) fn analyze_observations_bounded(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    exprs: &[Expr],
    allow_prime: bool,
    budget: &mut usize,
) -> ObsTables {
    let mut obs = ObsTables::empty(layout);
    let empty_aliases = BTreeMap::new();
    for expr in exprs {
        analyze_obs_expr(ctx, layout, expr, &empty_aliases, allow_prime, &mut obs, budget, 0);
    }
    obs
}

/// Analyze state `CONSTRAINT` predicates, extracting top-level monotone upper bounds
/// (`n <= C`, `n < C`, `Cardinality(s) <= C`, `Cardinality(s) < C`) into `nat_upper` /
/// `set_upper` so decreasing tau steps preserve them, and partitioning all remaining
/// conjuncts into `view`.
pub(super) fn analyze_constraints(ctx: EvalCtx<'_>, layout: &SlotLayout, constraints: &[Expr]) -> ConsTables {
    let mut cons = ConsTables::empty(layout);
    if constraints.is_empty() {
        return cons;
    }
    let mut budget = MAX_OBS_WORK;
    let empty_aliases = BTreeMap::new();
    for c in constraints {
        analyze_constraint_conj(ctx, layout, c, &empty_aliases, &mut cons, &mut budget, 0);
    }
    cons
}

fn analyze_constraint_conj(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    cons: &mut ConsTables,
    budget: &mut usize,
    depth: usize,
) {
    if depth >= 64 {
        mark_all_observed(&mut cons.view);
        return;
    }
    let e = unwrap_tlc_eval(e);
    if *budget > 0 {
        if let ExprKind::And(es) = &*e.kind {
            *budget -= 1;
            for x in es {
                analyze_constraint_conj(ctx, layout, x, aliases, cons, budget, depth + 1);
            }
            return;
        }
        if let ExprKind::Quant { kind: QuantKind::Forall, bounds, body } = &*e.kind {
            let limit = MAX_QUANT_UNROLL.min(*budget);
            if limit > 0 {
                if let Some(unrolled) = unroll_quant_bounds(ctx, bounds, aliases, limit) {
                    *budget = budget.saturating_sub(1);
                    let mut exhausted = false;
                    for inner in unrolled {
                        if *budget == 0 {
                            exhausted = true;
                            break;
                        }
                        analyze_constraint_conj(ctx, layout, body, &inner, cons, budget, depth + 1);
                    }
                    if !exhausted {
                        return;
                    }
                }
            }
        }
        if let Some((slot, bound)) = match_upper_bound_conjunct(ctx, layout, e, aliases) {
            *budget -= 1;
            match slot {
                SlotRef::Nat(k) => {
                    cons.nat_upper[k] = Some(cons.nat_upper[k].map_or(bound, |old| old.min(bound)));
                }
                SlotRef::Set(c) => {
                    cons.set_upper[c] = Some(cons.set_upper[c].map_or(bound, |old| old.min(bound)));
                }
                _ => {}
            }
            return;
        }
    }
    analyze_obs_expr(ctx, layout, e, aliases, false, &mut cons.view, budget, depth);
}

fn match_upper_bound_conjunct(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<(SlotRef, u32)> {
    let cmp = decode_metric_comparison(ctx, layout, e, aliases)?;
    let max_val = match cmp.op {
        MetricCmpOp::Le => cmp.rhs,
        MetricCmpOp::Lt => cmp.rhs.checked_sub(1)?,
        _ => return None,
    };
    if max_val < 0 || max_val > i128::from(i32::MAX) {
        return None;
    }
    Some((cmp.slot, max_val as u32))
}

/// Analyze `[][A]_sub` action properties into `actObs` tables.
/// Fails closed (`None`) if any property is not a (possibly `\A`-quantified,
/// conjunctive) `BoxAction { action, sub }`.
pub(super) fn analyze_action_props(ctx: EvalCtx<'_>, layout: &SlotLayout, action_props: &[Expr]) -> Option<ObsTables> {
    let mut obs = ObsTables::empty(layout);
    if action_props.is_empty() {
        return Some(obs);
    }
    let mut budget = MAX_OBS_WORK;
    let empty_aliases = BTreeMap::new();
    for prop in action_props {
        analyze_action_prop_expr(ctx, layout, prop, &empty_aliases, &mut obs, &mut budget, 0)?;
    }
    Some(obs)
}

fn analyze_action_prop_expr(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    obs: &mut ObsTables,
    budget: &mut usize,
    depth: usize,
) -> Option<()> {
    if depth >= 64 {
        return None;
    }
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::And(es) => {
            for x in es {
                analyze_action_prop_expr(ctx, layout, x, aliases, obs, budget, depth + 1)?;
            }
            Some(())
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } => {
            let limit = MAX_QUANT_UNROLL.min(*budget);
            if limit > 0 {
                if let Some(unrolled) = unroll_quant_bounds(ctx, bounds, aliases, limit) {
                    *budget = budget.saturating_sub(1);
                    for inner in unrolled {
                        if *budget == 0 {
                            if !is_box_action_shape(body, depth + 1) {
                                return None;
                            }
                            // Over budget: conservatively mark every slot read in the quantifier body/bounds.
                            record_obs_fallback(ctx, layout, e, aliases, obs);
                            return Some(());
                        }
                        analyze_action_prop_expr(ctx, layout, body, &inner, obs, budget, depth + 1)?;
                    }
                    return Some(());
                }
            }
            // Still verify the body is a BoxAction, then conservatively mark all reads observed.
            if !is_box_action_shape(body, depth + 1) {
                return None;
            }
            record_obs_fallback(ctx, layout, e, aliases, obs);
            Some(())
        }
        ExprKind::BoxAction { action, sub } => {
            // `sub` must be evaluated identically on `s` and `u` for stuttering invariance
            // (`sub(u) = sub(s)`), so every slot read by `sub` is conservatively observed.
            record_obs_fallback(ctx, layout, sub, aliases, obs);
            // `action` may reference both unprimed and primed slots; partition every read.
            analyze_obs_expr(ctx, layout, action, aliases, true, obs, budget, depth + 1);
            Some(())
        }
        _ => None,
    }
}

fn is_box_action_shape(e: &Expr, depth: usize) -> bool {
    if depth >= 64 {
        return false;
    }
    match &*unwrap_tlc_eval(e).kind {
        ExprKind::BoxAction { .. } => true,
        ExprKind::And(es) => es.iter().all(|x| is_box_action_shape(x, depth + 1)),
        ExprKind::Quant { kind: QuantKind::Forall, body, .. } => is_box_action_shape(body, depth + 1),
        _ => false,
    }
}

fn mark_all_observed(obs: &mut ObsTables) {
    for cls in &mut obs.phase_class {
        mark_phase_all_distinct(cls);
    }
    obs.data.fill(true);
    obs.nat.fill(true);
    obs.set.fill(true);
}

fn record_obs_fallback(ctx: EvalCtx<'_>, layout: &SlotLayout, e: &Expr, aliases: &BTreeMap<LocalId, Atom>, obs: &mut ObsTables) {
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
    for (c, &r) in rw.reads_set.iter().enumerate() {
        if r {
            obs.set[c] = true;
        }
    }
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

#[allow(clippy::too_many_arguments)] // recursive walker carries shared context and budget
fn analyze_obs_expr(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    allow_prime: bool,
    obs: &mut ObsTables,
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
                    analyze_obs_expr(ctx, layout, x, aliases, allow_prime, obs, budget, depth + 1);
                }
                return;
            }
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
                analyze_obs_expr(ctx, layout, &args[0], aliases, allow_prime, obs, budget, depth + 1);
                return;
            }
            ExprKind::Builtin { op: B::Implies | B::Equiv, args } if args.len() == 2 => {
                analyze_obs_expr(ctx, layout, &args[0], aliases, allow_prime, obs, budget, depth + 1);
                analyze_obs_expr(ctx, layout, &args[1], aliases, allow_prime, obs, budget, depth + 1);
                return;
            }
            ExprKind::If { cond, then, els } => {
                analyze_obs_expr(ctx, layout, cond, aliases, allow_prime, obs, budget, depth + 1);
                analyze_obs_expr(ctx, layout, then, aliases, allow_prime, obs, budget, depth + 1);
                analyze_obs_expr(ctx, layout, els, aliases, allow_prime, obs, budget, depth + 1);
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
                            analyze_obs_expr(ctx, layout, body, &inner, allow_prime, obs, budget, depth + 1);
                        }
                        if !exhausted {
                            return;
                        }
                    }
                }
            }
            ExprKind::Builtin { op: B::Eq | B::Neq, args } if args.len() == 2 => {
                for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                    if let Some(SlotRef::Phase(p)) = resolve_slot_read_ex(ctx, layout, lhs, aliases, allow_prime) {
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
                if analyze_obs_membership(ctx, layout, *op, &args[0], &args[1], aliases, allow_prime, obs) {
                    return;
                }
            }
            _ => {}
        }
    }
    record_obs_fallback(ctx, layout, e, aliases, obs);
}

#[allow(clippy::too_many_arguments)]
fn analyze_obs_membership(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    op: B,
    lhs: &Expr,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    allow_prime: bool,
    obs: &mut ObsTables,
) -> bool {
    // 1. Whole-map tautological typing check: `v \in [K -> R]` (or `v' \in [K -> R]`).
    if op == B::In {
        let lhs_var = match &*unwrap_tlc_eval(lhs).kind {
            ExprKind::Var(v) => Some(*v),
            ExprKind::Builtin { op: B::Prime, args } if allow_prime && args.len() == 1 => {
                if let ExprKind::Var(v) = &*unwrap_tlc_eval(&args[0]).kind {
                    Some(*v)
                } else {
                    None
                }
            }
            _ => None,
        };
        if let (Some(v), ExprKind::FnSet { domain: dom_e, range: rng_e }) = (lhs_var, &*unwrap_tlc_eval(rhs).kind) {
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
                        if let ExprKind::Builtin { op: B::Subset, args: sa } = &*unwrap_tlc_eval(rng_e).kind {
                            if sa.len() == 1 {
                                if let Some(univ) = eval_const_exact_set(ctx, &sa[0], aliases) {
                                    let all_covered = map.values().all(|slot| match *slot {
                                        SlotRef::Set(c) => layout.set_elem_atoms[c].as_ref().is_some_and(|atoms| {
                                            let mut u = univ.clone();
                                            u.extend(atoms.iter().cloned());
                                            atoms_mutually_comparable(&u) && atoms.is_subset(&univ)
                                        }),
                                        _ => false,
                                    });
                                    if all_covered {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // 2. Single-slot membership check: `slot \in S` or `slot \notin S`.
    if let Some(slot) = resolve_slot_read_ex(ctx, layout, lhs, aliases, allow_prime) {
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
            SlotRef::Set(c) if op == B::In => {
                if let ExprKind::Builtin { op: B::Subset, args: sa } = &*unwrap_tlc_eval(rhs).kind {
                    if sa.len() == 1 {
                        if let Some(univ) = eval_const_exact_set(ctx, &sa[0], aliases) {
                            if layout.set_elem_atoms[c].as_ref().is_some_and(|atoms| {
                                let mut u = univ.clone();
                                u.extend(atoms.iter().cloned());
                                atoms_mutually_comparable(&u) && atoms.is_subset(&univ)
                            }) {
                                return true;
                            }
                        }
                    }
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
// View & Upper-Bound Preservation Checkers
// =========================================================================

pub(super) fn check_view_preserved(rw: &ActionRw, phase_exprs: &[PhaseExpr], obs: &ObsTables) -> bool {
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
    for (c, &w) in rw.writes_set.iter().enumerate() {
        if w && obs.set[c] {
            return false;
        }
    }
    true
}

pub(super) fn check_cons_preserved(
    rw: &ActionRw,
    phase_exprs: &[PhaseExpr],
    nat_ops: &[TauNatOpWithBound],
    set_ops: &[TauSetOpWithBound],
    cons: &ConsTables,
) -> bool {
    if !check_view_preserved(rw, phase_exprs, &cons.view) {
        return false;
    }
    for (k, upper) in cons.nat_upper.iter().enumerate() {
        if let Some(b) = *upper {
            if rw.writes_nat[k] {
                let ok = match nat_ops[k] {
                    TauNatOpWithBound::Dec(_) => true,
                    TauNatOpWithBound::SetConst(v) => v <= b,
                    _ => false,
                };
                if !ok {
                    return false;
                }
            }
        }
    }
    for (c, upper) in cons.set_upper.iter().enumerate() {
        if let Some(b) = *upper {
            if rw.writes_set[c] {
                let ok = match set_ops[c].op() {
                    TauSetOp::Erase | TauSetOp::Clear => true,
                    TauSetOp::ConstCard(k) => k <= b,
                    _ => false,
                };
                if !ok {
                    return false;
                }
            }
        }
    }
    true
}
