//! Phase-indexed variable shape correlation analysis (`Init` + `Next` only).
//!
//! For any scalar control/phase variable `p` taking values in a small finite
//! set of unmoved literals (`Model`, `Str`, `Int`, or `Bool`), computes a sound
//! inductive table `p = lit => v : Shape` across all state variables `v` via
//! forward fixed-point iteration over `Init` and `Next` branches.
//!
//! Strictly conservative: derived exclusively from `Init` and `Next` (never
//! from checked invariants), with explicit post-fixpoint closure verification.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::super::progress::branches::{collect_action_branches, ActionBranch, VarUpdate};
use super::super::progress::dag::{collect_dag_rhs_lits, extract_finite_lit_domain, narrow_lit_set_from_guards, LitVal};
use super::super::progress::extract_init_lits;
use super::super::shape::*;
use super::super::{CheckEnv, Shape, TotalityChecker};
use crate::{builtins::Builtin as B, hir::*};

/// Sound `Init`+`Next`-only inductive mapping `(phase_var, lit) -> [(var, shape)]`.
pub(in crate::optimize::phase::sym_totality) type PhaseShapeMap = BTreeMap<(VarId, LitVal), Vec<(VarId, Shape)>>;

const MAX_PHASE_SHAPE_ROUNDS: usize = 24;
const WIDEN_PHASE_SHAPE_ROUND: usize = 12;
const MAX_PHASE_STEPS: usize = 40_000;

/// Infer sound phase-indexed variable shapes `(p_var = lit => v : shape)` from
/// `Init` and `Next` alone.
pub(super) fn infer_phase_var_shapes(checker: &TotalityChecker<'_>, init: &Expr, next: &Expr, cur_shapes: &[Shape]) -> PhaseShapeMap {
    let mut out = PhaseShapeMap::new();
    let n = checker.program.vars.len();
    if n < 2 {
        return out;
    }
    let Some(init_shapes) = checker.run_init_fixpoint(init, n) else {
        return out;
    };
    let mut candidates = Vec::new();
    for p_var in 0..n {
        let Some(p_values) = extract_finite_lit_domain(&cur_shapes[p_var]) else { continue };
        let Some(init_lits) = extract_init_lits(&init_shapes[p_var]) else { continue };
        if init_lits.is_subset(&p_values) {
            candidates.push((p_var, p_values, init_lits));
        }
    }
    if candidates.is_empty() {
        return out;
    }
    let Some(branches) = collect_action_branches(checker, next, cur_shapes) else {
        return out;
    };
    if branches.is_empty() {
        return out;
    }
    for (p_var, p_values, init_lits) in candidates {
        if let Some(table) = solve_phase_shapes(checker, p_var, &p_values, &init_lits, &init_shapes, cur_shapes, &branches) {
            record_tight_phase_shapes(p_var, &table, cur_shapes, &mut out);
        }
    }
    out
}

fn solve_phase_shapes(
    checker: &TotalityChecker<'_>,
    p_var: usize,
    p_values: &BTreeSet<LitVal>,
    init_lits: &BTreeSet<LitVal>,
    init_shapes: &[Shape],
    cur_shapes: &[Shape],
    branches: &[ActionBranch],
) -> Option<BTreeMap<LitVal, Option<Vec<Shape>>>> {
    let n = init_shapes.len();
    let mut table: BTreeMap<LitVal, Option<Vec<Shape>>> = p_values
        .iter()
        .map(|lv| {
            let entry = init_lits.contains(lv).then(|| {
                let mut row = init_shapes.to_vec();
                row[p_var] = lit_to_shape(lv);
                row
            });
            (lv.clone(), entry)
        })
        .collect();

    for round in 0..MAX_PHASE_SHAPE_ROUNDS {
        let mut next = table.clone();
        for branch in branches {
            step_phase_branch(checker, p_var, p_values, cur_shapes, branch, &table, &mut next)?;
        }
        if round >= WIDEN_PHASE_SHAPE_ROUND {
            widen_phase_table(&table, &mut next, n);
        }
        if next == table {
            if verify_phase_post_fixpoint(checker, p_var, p_values, cur_shapes, branches, &table) {
                return Some(table);
            }
            return None;
        }
        table = next;
    }
    None
}

fn verify_phase_post_fixpoint(
    checker: &TotalityChecker<'_>,
    p_var: usize,
    p_values: &BTreeSet<LitVal>,
    cur_shapes: &[Shape],
    branches: &[ActionBranch],
    table: &BTreeMap<LitVal, Option<Vec<Shape>>>,
) -> bool {
    let mut next = table.clone();
    for branch in branches {
        if step_phase_branch(checker, p_var, p_values, cur_shapes, branch, table, &mut next).is_none() {
            return false;
        }
    }
    next == *table
}

fn widen_phase_table(old_table: &BTreeMap<LitVal, Option<Vec<Shape>>>, new_table: &mut BTreeMap<LitVal, Option<Vec<Shape>>>, n: usize) {
    for (lv, new_opt) in new_table.iter_mut() {
        if let (Some(old_row), Some(new_row)) = (&old_table[lv], new_opt.as_mut()) {
            for i in 0..n {
                if old_row[i] != new_row[i] {
                    new_row[i] = cap_shape(widen_diff(&old_row[i], &new_row[i]));
                }
            }
        }
    }
}

fn step_phase_branch(
    checker: &TotalityChecker<'_>,
    p_var: usize,
    p_values: &BTreeSet<LitVal>,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
    table: &BTreeMap<LitVal, Option<Vec<Shape>>>,
    next: &mut BTreeMap<LitVal, Option<Vec<Shape>>>,
) -> Option<()> {
    let place = Expr::new(ExprKind::Var(VarId(p_var as u32)), Span::default());
    let pre_phases = narrow_lit_set_from_guards(checker, &place, p_values, &branch.guards);
    if pre_phases.is_empty() {
        return Some(());
    }
    for pre in &pre_phases {
        let Some(pre_row) = table.get(pre).and_then(Option::as_ref) else { continue };
        let mut base_env = CheckEnv::default();
        let mut steps = MAX_PHASE_STEPS;
        let _scope = checker.inference_work.enter(steps);
        for (id, elem_set, sh) in &branch.locals {
            let inferred = elem_set
                .as_ref()
                .map(|s| checker.infer_set_elem(s, false, pre_row, &base_env, &mut steps))
                .filter(|s| !matches!(s, Shape::Top | Shape::Bottom))
                .unwrap_or_else(|| sh.clone());
            if checker.inference_work.exceeded() {
                return None;
            }
            base_env.bind_local(*id, inferred, None);
        }
        for g in &branch.guards {
            checker.apply_fact_with_vars(g, true, false, pre_row, &mut base_env);
            if checker.inference_work.exceeded() {
                return None;
            }
        }
        if base_env.unreachable {
            continue;
        }
        let sub_cases = split_phase_update_cases(checker, p_var, pre, &place, branch, p_values)?;
        for (post_lits, extra_guard) in sub_cases {
            let mut case_env = base_env.clone();
            let mut case_guards = branch.guards.clone();
            if let Some((cond, pos)) = extra_guard {
                checker.apply_fact_with_vars(&cond, pos, false, pre_row, &mut case_env);
                if checker.inference_work.exceeded() {
                    return None;
                }
                if case_env.unreachable {
                    continue;
                }
                case_guards.push(if pos { cond } else { Expr::new(ExprKind::Builtin { op: B::Not, args: vec![cond] }, Span::default()) });
            }
            let mut post_row = Vec::with_capacity(pre_row.len());
            for (vi, pre_sh) in pre_row.iter().enumerate() {
                let sh = match &branch.updates[vi] {
                    Some(VarUpdate::Unchanged) => {
                        case_env.var_overrides.get(&(VarId(vi as u32), false)).cloned().unwrap_or_else(|| pre_sh.clone())
                    }
                    Some(VarUpdate::Expr(rhs)) => {
                        let resolved = resolve_guarded_if(checker, &case_guards, rhs);
                        let s = checker.infer_expr(resolved, false, pre_row, &case_env, &mut steps);
                        if steps == 0 || checker.inference_work.exceeded() {
                            return None;
                        }
                        s
                    }
                    Some(VarUpdate::Other) | None => cur_shapes[vi].clone(),
                };
                post_row.push(cap_shape(sh));
            }
            for post in post_lits {
                let mut target_row = post_row.clone();
                target_row[p_var] = lit_to_shape(&post);
                merge_phase_row(next.get_mut(&post)?, &target_row);
            }
        }
    }
    Some(())
}

/// Split a top-level `IF cond THEN p1 ELSE p2` update on `p_var` into two
/// correlated sub-cases `(post_lits, Some((cond, true/false)))` so sibling
/// updates guarded by the same `cond` stay correlated with the post-phase.
fn split_phase_update_cases(
    checker: &TotalityChecker<'_>,
    p_var: usize,
    pre: &LitVal,
    place: &Expr,
    branch: &ActionBranch,
    p_values: &BTreeSet<LitVal>,
) -> Option<Vec<(BTreeSet<LitVal>, Option<(Expr, bool)>)>> {
    match &branch.updates[p_var] {
        Some(VarUpdate::Unchanged) => Some(vec![(BTreeSet::from([pre.clone()]), None)]),
        Some(VarUpdate::Expr(rhs)) => {
            if let ExprKind::If { cond, then, els } = &*rhs.kind {
                let t_lits = collect_post_lits(checker, &branch.guards, then, place, pre, p_values)?;
                let e_lits = collect_post_lits(checker, &branch.guards, els, place, pre, p_values)?;
                return Some(vec![(t_lits, Some((cond.clone(), true))), (e_lits, Some((cond.clone(), false)))]);
            }
            let lits = collect_post_lits(checker, &branch.guards, rhs, place, pre, p_values)?;
            Some(vec![(lits, None)])
        }
        Some(VarUpdate::Other) | None => Some(vec![(p_values.clone(), None)]),
    }
}

fn collect_post_lits(
    checker: &TotalityChecker<'_>,
    guards: &[Expr],
    rhs: &Expr,
    place: &Expr,
    pre: &LitVal,
    p_values: &BTreeSet<LitVal>,
) -> Option<BTreeSet<LitVal>> {
    let mut out = BTreeSet::new();
    let mut may_unch = false;
    if !collect_dag_rhs_lits(checker, guards, rhs, place, false, &mut out, &mut may_unch) {
        return None;
    }
    if may_unch {
        out.insert(pre.clone());
    }
    if out.iter().all(|lv| p_values.contains(lv)) && !out.is_empty() {
        Some(out)
    } else {
        None
    }
}

fn resolve_guarded_if<'a>(checker: &TotalityChecker<'_>, guards: &[Expr], mut e: &'a Expr) -> &'a Expr {
    loop {
        match &*e.kind {
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => e = &args[0],
            ExprKind::If { cond, then, els } => {
                let neg = Expr::new(ExprKind::Builtin { op: B::Not, args: vec![cond.clone()] }, cond.span);
                if guards.iter().any(|g| expr_alpha_eq(g, false, cond, false)) {
                    e = then;
                } else if guards.iter().any(|g| expr_alpha_eq(g, false, &neg, false)) {
                    e = els;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    let _ = checker;
    e
}

fn merge_phase_row(slot: &mut Option<Vec<Shape>>, incoming: &[Shape]) {
    match slot {
        None => *slot = Some(incoming.to_vec()),
        Some(cur) => {
            for (c, inc) in cur.iter_mut().zip(incoming) {
                *c = cap_shape(join_shape(c, inc));
            }
        }
    }
}

fn record_tight_phase_shapes(p_var: usize, table: &BTreeMap<LitVal, Option<Vec<Shape>>>, cur_shapes: &[Shape], out: &mut PhaseShapeMap) {
    let n = cur_shapes.len();
    let mut overall = vec![Shape::Bottom; n];
    for row in table.values().flatten() {
        for i in 0..n {
            overall[i] = cap_shape(join_shape(&overall[i], &row[i]));
        }
    }
    for (lit, row_opt) in table {
        let Some(row) = row_opt else { continue };
        for (vi, sh) in row.iter().enumerate() {
            if vi == p_var || matches!(sh, Shape::Top | Shape::Bottom) {
                continue;
            }
            if *sh != overall[vi] || matches!(cur_shapes[vi], Shape::Top) || *sh != cur_shapes[vi] {
                out.entry((VarId(p_var as u32), lit.clone())).or_default().push((VarId(vi as u32), sh.clone()));
            }
        }
    }
}

fn lit_to_shape(lv: &LitVal) -> Shape {
    match lv {
        LitVal::Bool(_) => Shape::Bool,
        LitVal::Int(n) => Shape::Int(Some((*n, *n))),
        LitVal::Str(s) => Shape::str_unmoved(BTreeSet::from([s.clone()])),
        LitVal::Model(m) => {
            Shape::Model { groups: 0, mv_type: super::super::MvType::of_name(m), unmoved: Some(Arc::new(BTreeSet::from([m.clone()]))) }
        }
    }
}
