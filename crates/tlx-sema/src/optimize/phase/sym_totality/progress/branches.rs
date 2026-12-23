//! Action branch decomposition, branch-scoped `IF` case splitting, and pre-state guard queries.

use std::collections::BTreeSet;

use super::super::super::{ordinary_unchanged, subst_primed_var};
use super::super::narrow::{guard_proves_nonempty_set, is_empty_set_lit};
use super::super::shape::*;
use super::super::{CheckEnv, Shape, TotalityChecker};
use super::dag::{extract_finite_lit_domain, extract_lit};
use super::MAX_DOM_SIZE;
use crate::{builtins::Builtin as B, hir::*};

const MAX_BRANCHES: usize = 128;

#[derive(Clone)]
pub(in crate::optimize::phase::sym_totality) enum VarUpdate {
    Unchanged,
    Expr(Expr),
    Other,
}

#[derive(Clone)]
pub(in crate::optimize::phase::sym_totality) struct ActionBranch {
    /// Bound existential locals `(id, elem_set, shape)`. `elem_set` is `Some(set)`
    /// only for direct `BoundVars::Many` binders (`id \in set`), and `None` for
    /// destructured `BoundVars::Tuple` components (whose domain is the tuple set,
    /// not a scalar set containing `id`).
    pub(in crate::optimize::phase::sym_totality) locals: Vec<(LocalId, Option<Expr>, Shape)>,
    pub(in crate::optimize::phase::sym_totality) guards: Vec<Expr>,
    pub(in crate::optimize::phase::sym_totality) updates: Vec<Option<VarUpdate>>,
}

// ---- Constant & branch-guard boolean evaluation ----

pub(super) fn eval_const_bool(checker: &TotalityChecker<'_>, e: &Expr) -> Option<bool> {
    match &*e.kind {
        ExprKind::Bool(b) => Some(*b),
        ExprKind::Const(c) => match checker.consts.get(c) {
            Some(super::super::ConstInfo::Value(tlx_front::cfg::CfgValue::Bool(b))) => Some(*b),
            Some(super::super::ConstInfo::Subst(did)) => match &checker.program.defs[did.idx()].kind {
                DefKind::Op(body) => eval_const_bool(checker, body),
                _ => None,
            },
            _ => None,
        },
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => eval_const_bool(checker, &args[0]),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => eval_const_bool(checker, &args[0]).map(|b| !b),
        ExprKind::And(es) => {
            let mut all_true = true;
            for item in es {
                match eval_const_bool(checker, item) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => all_true = false,
                }
            }
            all_true.then_some(true)
        }
        ExprKind::Or(es) => {
            let mut all_false = true;
            for item in es {
                match eval_const_bool(checker, item) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => all_false = false,
                }
            }
            all_false.then_some(false)
        }
        ExprKind::Builtin { op: op @ (B::Eq | B::Neq), args } if args.len() == 2 => {
            let eq = match (extract_lit(checker, &args[0]), extract_lit(checker, &args[1])) {
                (Some(a), Some(b)) => a == b,
                _ => return None,
            };
            Some(if *op == B::Eq { eq } else { !eq })
        }
        _ => None,
    }
}

fn negate_expr(e: &Expr) -> Expr {
    match &*e.kind {
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => args[0].clone(),
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => Expr::new(ExprKind::Builtin { op: B::Neq, args: args.clone() }, e.span),
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => Expr::new(ExprKind::Builtin { op: B::Eq, args: args.clone() }, e.span),
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            Expr::new(ExprKind::Builtin { op: B::NotIn, args: args.clone() }, e.span)
        }
        ExprKind::Builtin { op: B::NotIn, args } if args.len() == 2 => {
            Expr::new(ExprKind::Builtin { op: B::In, args: args.clone() }, e.span)
        }
        _ => Expr::new(ExprKind::Builtin { op: B::Not, args: vec![e.clone()] }, e.span),
    }
}

/// Normalize and append a guard with truth polarity `positive` (`true` = `g`, `false` = `~g`),
/// folding constant operands and splitting propositional conjunctions / De Morgan duals.
/// Returns `false` if the guard is statically contradictory.
fn push_guard_pol(checker: &TotalityChecker<'_>, branch: &mut ActionBranch, g: Expr, positive: bool) -> bool {
    if let Some(val) = eval_const_bool(checker, &g) {
        return val == positive;
    }
    match &*g.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => push_guard_pol(checker, branch, args[0].clone(), positive),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => push_guard_pol(checker, branch, args[0].clone(), !positive),
        ExprKind::And(es) if positive => es.iter().all(|item| push_guard_pol(checker, branch, item.clone(), true)),
        ExprKind::Or(es) if !positive => es.iter().all(|item| push_guard_pol(checker, branch, item.clone(), false)),
        // Symmetric constant-operand pruning for `Or` (positive) and `~And` (negative):
        ExprKind::Or(es) if positive => {
            let mut rem = Vec::new();
            for item in es {
                match eval_const_bool(checker, item) {
                    Some(true) => return true,
                    Some(false) => {}
                    None => rem.push(item),
                }
            }
            match rem.as_slice() {
                [] => false,
                [only] => push_guard_pol(checker, branch, (*only).clone(), true),
                _ => {
                    branch.guards.push(g);
                    true
                }
            }
        }
        ExprKind::And(es) if !positive => {
            let mut rem = Vec::new();
            for item in es {
                match eval_const_bool(checker, item) {
                    Some(false) => return true,
                    Some(true) => {}
                    None => rem.push(item),
                }
            }
            match rem.as_slice() {
                [] => false,
                [only] => push_guard_pol(checker, branch, (*only).clone(), false),
                _ => {
                    branch.guards.push(negate_expr(&g));
                    true
                }
            }
        }
        ExprKind::Builtin { op: B::Implies, args } if !positive && args.len() == 2 => {
            push_guard_pol(checker, branch, args[0].clone(), true) && push_guard_pol(checker, branch, args[1].clone(), false)
        }
        _ => {
            branch.guards.push(if positive { g } else { negate_expr(&g) });
            true
        }
    }
}

/// Evaluate a boolean expression against constant values and pre-state `guards`.
pub(super) fn eval_branch_bool(checker: &TotalityChecker<'_>, guards: &[Expr], expr: &Expr) -> Option<bool> {
    eval_branch_bool_rec(checker, guards, expr, 0)
}

fn eval_branch_bool_rec(checker: &TotalityChecker<'_>, guards: &[Expr], expr: &Expr, depth: usize) -> Option<bool> {
    if depth >= 16 {
        return None;
    }
    if let Some(b) = eval_const_bool(checker, expr) {
        return Some(b);
    }
    if let Some(direct) = guards_match_expr(guards, expr) {
        return Some(direct);
    }
    match &*expr.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => eval_branch_bool_rec(checker, guards, &args[0], depth + 1),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => eval_branch_bool_rec(checker, guards, &args[0], depth + 1).map(|b| !b),
        ExprKind::And(es) => {
            let mut all_true = true;
            for item in es {
                match eval_branch_bool_rec(checker, guards, item, depth + 1) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => all_true = false,
                }
            }
            all_true.then_some(true)
        }
        ExprKind::Or(es) => {
            let mut all_false = true;
            for item in es {
                match eval_branch_bool_rec(checker, guards, item, depth + 1) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => all_false = false,
                }
            }
            all_false.then_some(false)
        }
        ExprKind::Builtin { op: B::Implies, args } if args.len() == 2 => match eval_branch_bool_rec(checker, guards, &args[0], depth + 1) {
            Some(false) => Some(true),
            Some(true) => eval_branch_bool_rec(checker, guards, &args[1], depth + 1),
            None => (eval_branch_bool_rec(checker, guards, &args[1], depth + 1) == Some(true)).then_some(true),
        },
        ExprKind::Builtin { op: op @ (B::Eq | B::Neq), args } if args.len() == 2 => {
            let eq_val = eval_eq_with_guards(checker, guards, &args[0], &args[1])?;
            Some(if *op == B::Eq { eq_val } else { !eq_val })
        }
        ExprKind::Builtin { op: op @ (B::In | B::NotIn), args } if args.len() == 2 => {
            if guards_prove_in(guards, &args[0], &args[1]) {
                Some(*op == B::In)
            } else if guards_prove_not_in(guards, &args[0], &args[1]) {
                Some(*op == B::NotIn)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Peel `TLCEval` wrappers and resolve `IF` conditions whose truth value is
/// established by constants or `guards`.
pub(in crate::optimize::phase::sym_totality) fn unwrap_branch_if<'a>(
    checker: &TotalityChecker<'_>,
    guards: &[Expr],
    mut e: &'a Expr,
) -> &'a Expr {
    loop {
        match &*e.kind {
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => e = &args[0],
            ExprKind::If { cond, then, els } => match eval_branch_bool(checker, guards, cond) {
                Some(true) => e = then,
                Some(false) => e = els,
                None => break,
            },
            _ => break,
        }
    }
    e
}

fn guards_match_expr(guards: &[Expr], expr: &Expr) -> Option<bool> {
    let neg = negate_expr(expr);
    for g in guards {
        if expr_alpha_eq(g, false, expr, false) {
            return Some(true);
        }
        if expr_alpha_eq(g, false, &neg, false) {
            return Some(false);
        }
    }
    None
}

fn eval_eq_with_guards(checker: &TotalityChecker<'_>, guards: &[Expr], a: &Expr, b: &Expr) -> Option<bool> {
    let pair_matches = |x: &Expr, y: &Expr| {
        (expr_alpha_eq(x, false, a, false) && expr_alpha_eq(y, false, b, false))
            || (expr_alpha_eq(x, false, b, false) && expr_alpha_eq(y, false, a, false))
    };
    for g in guards {
        match &*g.kind {
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 && pair_matches(&args[0], &args[1]) => return Some(true),
            ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 && pair_matches(&args[0], &args[1]) => return Some(false),
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => match &*args[0].kind {
                ExprKind::Builtin { op: B::Eq, args: ea } if ea.len() == 2 && pair_matches(&ea[0], &ea[1]) => return Some(false),
                ExprKind::Builtin { op: B::Neq, args: ea } if ea.len() == 2 && pair_matches(&ea[0], &ea[1]) => return Some(true),
                _ => {}
            },
            _ => {}
        }
    }
    let set_side = if is_empty_set_lit(b) {
        Some(a)
    } else if is_empty_set_lit(a) {
        Some(b)
    } else {
        None
    };
    if let Some(s) = set_side {
        if expr_is_provably_empty_set(guards, s) {
            return Some(true);
        }
        if guards_prove_nonempty_set(checker, guards, s) {
            return Some(false);
        }
    }
    None
}

/// True iff `set` is statically guaranteed empty under `guards`
/// (recursively propagating emptiness through `SetMinus`, `Cap`, `SetFilter`, `TLCEval`).
fn expr_is_provably_empty_set(guards: &[Expr], set: &Expr) -> bool {
    if is_empty_set_lit(set) || guards_prove_empty_set(guards, set) {
        return true;
    }
    match &*set.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => expr_is_provably_empty_set(guards, &args[0]),
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => expr_is_provably_empty_set(guards, &args[0]),
        ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => {
            expr_is_provably_empty_set(guards, &args[0]) || expr_is_provably_empty_set(guards, &args[1])
        }
        ExprKind::SetFilter { bound, .. } => expr_is_provably_empty_set(guards, &bound.set),
        _ => false,
    }
}

fn guards_prove_empty_set(guards: &[Expr], set: &Expr) -> bool {
    guards.iter().any(|g| {
        matches!(
            &*g.kind,
            ExprKind::Builtin { op: B::Eq, args }
                if args.len() == 2
                    && ((expr_alpha_eq(&args[0], false, set, false) && is_empty_set_lit(&args[1]))
                        || (expr_alpha_eq(&args[1], false, set, false) && is_empty_set_lit(&args[0])))
        )
    })
}

// ---- Action branch decomposition ----

pub(in crate::optimize::phase::sym_totality) fn collect_action_branches(
    checker: &TotalityChecker<'_>,
    next: &Expr,
    cur_shapes: &[Shape],
) -> Option<Vec<ActionBranch>> {
    let n = checker.program.vars.len();
    let seed = ActionBranch { locals: Vec::new(), guards: Vec::new(), updates: vec![None; n] };
    let mut out = Vec::new();
    split_action(checker, next, seed, cur_shapes, &mut out)?;
    // Note: branches leaving some variable `v` unassigned (`None`) are kept so
    // unaffected variables still converge; every consumer treats `None` on `v`
    // conservatively as unrecognized, and `check_all_with_spec` still requires
    // every live branch to bind all variables.
    Some(out)
}

fn apply_unchanged_frame(sub: &Expr, branch: &mut ActionBranch) -> Option<()> {
    if !ordinary_unchanged(sub) {
        return None;
    }
    let mut frame = BTreeSet::new();
    collect_var_frame(sub, &mut frame);
    for v in frame {
        if branch.updates[v.idx()].is_none() {
            branch.updates[v.idx()] = Some(VarUpdate::Unchanged);
        }
    }
    Some(())
}

fn split_action(
    checker: &TotalityChecker<'_>,
    e: &Expr,
    mut branch: ActionBranch,
    cur_shapes: &[Shape],
    out: &mut Vec<ActionBranch>,
) -> Option<()> {
    if out.len() >= MAX_BRANCHES {
        return None;
    }
    match &*e.kind {
        ExprKind::Bool(true) => {
            out.push(branch);
            Some(())
        }
        ExprKind::Bool(false) => Some(()),
        ExprKind::Or(es) => {
            for item in es {
                split_action(checker, item, branch.clone(), cur_shapes, out)?;
            }
            Some(())
        }
        ExprKind::And(es) => {
            let mut active = vec![branch];
            for item in es {
                let mut next_active = Vec::new();
                for b in active {
                    split_action(checker, item, b, cur_shapes, &mut next_active)?;
                    if next_active.len() > MAX_BRANCHES {
                        return None;
                    }
                }
                active = next_active;
                if active.is_empty() {
                    break;
                }
            }
            if out.len() + active.len() > MAX_BRANCHES {
                return None;
            }
            out.extend(active);
            Some(())
        }
        ExprKind::If { cond, then, els } => {
            match eval_branch_bool(checker, &branch.guards, cond) {
                Some(true) => return split_action(checker, then, branch, cur_shapes, out),
                Some(false) => return split_action(checker, els, branch, cur_shapes, out),
                None => {}
            }
            let mut t_branch = branch.clone();
            if push_guard_pol(checker, &mut t_branch, cond.clone(), true) {
                split_action(checker, then, t_branch, cur_shapes, out)?;
            }
            if push_guard_pol(checker, &mut branch, cond.clone(), false) {
                split_action(checker, els, branch, cur_shapes, out)?;
            }
            Some(())
        }
        ExprKind::Case { arms, other } => {
            for (cond, body) in arms {
                let mut arm_branch = branch.clone();
                if push_guard_pol(checker, &mut arm_branch, cond.clone(), true) {
                    split_action(checker, body, arm_branch, cur_shapes, out)?;
                }
            }
            if let Some(o) = other {
                split_action(checker, o, branch, cur_shapes, out)?;
            }
            Some(())
        }
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => split_exists_bounds(checker, bounds, body, branch, cur_shapes, out),
        ExprKind::BoxAction { action, sub } => {
            split_action(checker, action, branch.clone(), cur_shapes, out)?;
            apply_unchanged_frame(sub, &mut branch)?;
            out.push(branch);
            Some(())
        }
        ExprKind::AngleAction { action, .. } => split_action(checker, action, branch, cur_shapes, out),
        ExprKind::Builtin { op: B::Unchanged, args } if args.len() == 1 => {
            apply_unchanged_frame(&args[0], &mut branch)?;
            out.push(branch);
            Some(())
        }
        ExprKind::Builtin { op: B::Eq | B::In | B::SubsetEq, .. } => split_action_leaf_assign(checker, e, branch, out),
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => split_action(checker, &args[0], branch, cur_shapes, out),
        _ => {
            let mut resolved = e.clone();
            if expr_mentions_prime(&resolved) {
                subst_branch_primes(&mut resolved, &branch.updates);
            }
            if expr_mentions_prime(&resolved) {
                return None;
            }
            if push_guard_pol(checker, &mut branch, resolved, true) {
                out.push(branch);
            }
            Some(())
        }
    }
}

fn subst_branch_primes(e: &mut Expr, updates: &[Option<VarUpdate>]) {
    for (idx, upd) in updates.iter().enumerate() {
        match upd {
            Some(VarUpdate::Expr(rhs)) => subst_primed_var(e, VarId(idx as u32), rhs),
            Some(VarUpdate::Unchanged) => {
                let var_e = Expr::new(ExprKind::Var(VarId(idx as u32)), e.span);
                subst_primed_var(e, VarId(idx as u32), &var_e);
            }
            _ => {}
        }
    }
}

fn split_action_leaf_assign(checker: &TotalityChecker<'_>, e: &Expr, mut branch: ActionBranch, out: &mut Vec<ActionBranch>) -> Option<()> {
    let ExprKind::Builtin { op, args } = &*e.kind else { return None };
    if args.len() == 2 {
        if let Some(v) = target_var(&args[0], true) {
            let mut rhs = args[1].clone();
            if expr_mentions_prime(&rhs) {
                subst_branch_primes(&mut rhs, &branch.updates);
            }
            if branch.updates[v.idx()].is_none() {
                match op {
                    B::Eq => {
                        branch.updates[v.idx()] = Some(if expr_mentions_prime(&rhs) { VarUpdate::Other } else { VarUpdate::Expr(rhs) });
                        out.push(branch);
                        return Some(());
                    }
                    B::In | B::SubsetEq => {
                        if expr_mentions_prime(&rhs) {
                            return None;
                        }
                        branch.updates[v.idx()] = Some(VarUpdate::Other);
                        out.push(branch);
                        return Some(());
                    }
                    _ => {}
                }
            } else if !expr_mentions_prime(&rhs) {
                // Additional predicate on an already-assigned primed variable `v'`
                // only restricts the branch's transitions, so retaining the first
                // assignment over-approximates every feasible transition soundly.
                if *op == B::Eq {
                    if let Some(VarUpdate::Expr(first)) = branch.updates[v.idx()].clone() {
                        let eq_guard = Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![first, rhs] }, e.span);
                        if !push_guard_pol(checker, &mut branch, eq_guard, true) {
                            return Some(());
                        }
                    }
                }
                out.push(branch);
                return Some(());
            }
        } else if *op == B::Eq {
            if let Some(v) = target_var(&args[1], true) {
                let mut lhs = args[0].clone();
                if expr_mentions_prime(&lhs) {
                    subst_branch_primes(&mut lhs, &branch.updates);
                }
                if branch.updates[v.idx()].is_some() && !expr_mentions_prime(&lhs) {
                    if let Some(VarUpdate::Expr(first)) = branch.updates[v.idx()].clone() {
                        let eq_guard = Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![first, lhs] }, e.span);
                        if !push_guard_pol(checker, &mut branch, eq_guard, true) {
                            return Some(());
                        }
                    }
                    out.push(branch);
                    return Some(());
                }
            }
        }
    }
    let mut resolved = e.clone();
    if expr_mentions_prime(&resolved) {
        subst_branch_primes(&mut resolved, &branch.updates);
    }
    if expr_mentions_prime(&resolved) {
        return None;
    }
    if push_guard_pol(checker, &mut branch, resolved, true) {
        out.push(branch);
    }
    Some(())
}

fn split_exists_bounds(
    checker: &TotalityChecker<'_>,
    bounds: &[Bound],
    body: &Expr,
    branch: ActionBranch,
    cur_shapes: &[Shape],
    out: &mut Vec<ActionBranch>,
) -> Option<()> {
    if bounds.is_empty() {
        return split_action(checker, body, branch, cur_shapes, out);
    }
    let b = &bounds[0];
    let rest = &bounds[1..];
    split_bound_set_ifs(checker, &b.vars, &b.set, rest, body, branch, cur_shapes, out)
}

#[allow(clippy::too_many_arguments)]
fn split_bound_set_ifs(
    checker: &TotalityChecker<'_>,
    vars: &BoundVars,
    set: &Expr,
    rest: &[Bound],
    body: &Expr,
    mut branch: ActionBranch,
    cur_shapes: &[Shape],
    out: &mut Vec<ActionBranch>,
) -> Option<()> {
    if let ExprKind::If { cond, then, els } = &*set.kind {
        match eval_branch_bool(checker, &branch.guards, cond) {
            Some(true) => return split_bound_set_ifs(checker, vars, then, rest, body, branch, cur_shapes, out),
            Some(false) => return split_bound_set_ifs(checker, vars, els, rest, body, branch, cur_shapes, out),
            None => {}
        }
        let mut t_branch = branch.clone();
        if push_guard_pol(checker, &mut t_branch, cond.clone(), true) {
            split_bound_set_ifs(checker, vars, then, rest, body, t_branch, cur_shapes, out)?;
        }
        if push_guard_pol(checker, &mut branch, cond.clone(), false) {
            split_bound_set_ifs(checker, vars, els, rest, body, branch, cur_shapes, out)?;
        }
        return Some(());
    }
    let mut env = CheckEnv::default();
    for (id, _, sh) in &branch.locals {
        env.bind_local(*id, sh.clone(), None);
    }
    let mut steps = 2000;
    let elem = checker.infer_set_info(set, false, cur_shapes, &env, &mut steps).0;
    match vars {
        BoundVars::Many(ids) => {
            for &id in ids {
                branch.locals.push((id, Some(set.clone()), elem.clone()));
            }
        }
        BoundVars::Tuple(ids) => {
            if let Some(parts) = extract_exact_tuple_arity(&elem, ids.len()) {
                for (&id, p) in ids.iter().zip(parts) {
                    branch.locals.push((id, None, p));
                }
            } else {
                for &id in ids {
                    branch.locals.push((id, None, Shape::Top));
                }
            }
        }
    }
    split_exists_bounds(checker, rest, body, branch, cur_shapes, out)
}

fn expr_mentions_prime(e: &Expr) -> bool {
    if matches!(&*e.kind, ExprKind::Builtin { op: B::Prime | B::Unchanged, .. } | ExprKind::BoxAction { .. } | ExprKind::AngleAction { .. })
    {
        return true;
    }
    let mut found = false;
    crate::visit::children(e, &mut |c| {
        if !found {
            found = expr_mentions_prime(c);
        }
    });
    found
}

// ---- General branch-scoped IF case splitting (guard-only, zero AST mutation) ----

pub(super) fn refine_branches_on_shared_ifs(
    checker: &TotalityChecker<'_>,
    branches: &[ActionBranch],
    cur_shapes: &[Shape],
    cand_vars: &[usize],
) -> Vec<ActionBranch> {
    let mut out = Vec::new();
    for (branch_idx, b) in branches.iter().enumerate() {
        let remaining = branches.len() - 1 - branch_idx;
        let branch_locals: Vec<LocalId> = b.locals.iter().map(|(id, _, _)| *id).collect();
        // Collect distinct branch-scoped `IF` conditions across all potential and candidate-variable updates,
        // counting how many distinct updates reference each condition so shared conditions split first
        // within the `MAX_BRANCHES` budget.
        let mut conds: Vec<(Expr, usize)> = Vec::new();
        for (vi, upd) in b.updates.iter().enumerate() {
            let Some(VarUpdate::Expr(rhs)) = upd else { continue };
            if !cand_vars.contains(&vi) && !is_potential_candidate_shape(&cur_shapes[vi]) {
                continue;
            }
            let mut per_var: Vec<Expr> = Vec::new();
            collect_branch_scoped_if_conds(checker, rhs, &branch_locals, &mut per_var);
            for c in per_var {
                if let Some((_, count)) = conds.iter_mut().find(|(existing, _)| expr_alpha_eq(existing, false, &c, false)) {
                    *count += 1;
                } else {
                    conds.push((c, 1));
                }
            }
        }
        if conds.is_empty() {
            out.push(b.clone());
            continue;
        }
        // Prioritize conditions shared across multiple candidate updates (stable sort preserves encounter order).
        conds.sort_by(|a, b| b.1.cmp(&a.1));

        let mut active = vec![b.clone()];
        for (c, _) in conds {
            let mut next = Vec::new();
            let mut budget_hit = false;
            for (idx, ab) in active.iter().enumerate() {
                if eval_branch_bool(checker, &ab.guards, &c).is_some() {
                    next.push(ab.clone());
                    continue;
                }
                let untouched = active.len() - 1 - idx;
                if out.len() + next.len() + remaining + untouched + 2 > MAX_BRANCHES {
                    budget_hit = true;
                    break;
                }
                let mut tb = ab.clone();
                if push_guard_pol(checker, &mut tb, c.clone(), true) {
                    next.push(tb);
                }
                let mut fb = ab.clone();
                if push_guard_pol(checker, &mut fb, c.clone(), false) {
                    next.push(fb);
                }
            }
            if budget_hit {
                break;
            }
            active = next;
            if active.is_empty() {
                break;
            }
        }
        out.extend(active);
    }
    out
}

fn is_potential_candidate_shape(s: &Shape) -> bool {
    extract_finite_lit_domain(s).is_some()
        || matches!(s, Shape::Set { finite: true, .. })
        || matches!(
            s,
            Shape::Func { exact_dom: true, range, max_dom: Some(d), .. }
                if *d <= MAX_DOM_SIZE
                    && (extract_finite_lit_domain(range).is_some()
                        || matches!(&**range, Shape::Set { finite: true, .. })
                        || matches!(&**range, Shape::Record(fs) if fs.values().any(|v| matches!(v, Shape::Set { finite: true, .. }))))
        )
}

fn push_bound_locals(vars: &BoundVars, bound: &mut Vec<LocalId>) {
    match vars {
        BoundVars::Many(ids) | BoundVars::Tuple(ids) => bound.extend(ids.iter().copied()),
    }
}

/// True iff `e` evaluates identically anywhere in the action branch (contains no `EXCEPT`-scoped
/// `@`, no primed expressions, and no free local outside `branch_locals`).
fn expr_is_branch_scoped(e: &Expr, branch_locals: &[LocalId]) -> bool {
    let mut bound = Vec::new();
    expr_is_branch_scoped_rec(e, branch_locals, &mut bound)
}

fn expr_is_branch_scoped_rec(e: &Expr, branch_locals: &[LocalId], bound: &mut Vec<LocalId>) -> bool {
    match &*e.kind {
        ExprKind::At => false,
        ExprKind::Local(l) => bound.contains(l) || branch_locals.contains(l),
        ExprKind::Builtin { op: B::Prime | B::Unchanged, .. } | ExprKind::BoxAction { .. } | ExprKind::AngleAction { .. } => false,
        ExprKind::Lambda { params, body } => {
            let saved = bound.len();
            bound.extend(params.iter().copied());
            let ok = expr_is_branch_scoped_rec(body, branch_locals, bound);
            bound.truncate(saved);
            ok
        }
        ExprKind::SetFilter { bound: b, pred } => {
            if !expr_is_branch_scoped_rec(&b.set, branch_locals, bound) {
                return false;
            }
            let saved = bound.len();
            push_bound_locals(&b.vars, bound);
            let ok = expr_is_branch_scoped_rec(pred, branch_locals, bound);
            bound.truncate(saved);
            ok
        }
        ExprKind::SetMap { expr, bounds } | ExprKind::FnConstruct { bounds, body: expr } => {
            let saved = bound.len();
            for b in bounds {
                if !expr_is_branch_scoped_rec(&b.set, branch_locals, bound) {
                    bound.truncate(saved);
                    return false;
                }
                push_bound_locals(&b.vars, bound);
            }
            let ok = expr_is_branch_scoped_rec(expr, branch_locals, bound);
            bound.truncate(saved);
            ok
        }
        ExprKind::Quant { bounds, body, .. } => {
            let saved = bound.len();
            for b in bounds {
                if !expr_is_branch_scoped_rec(&b.set, branch_locals, bound) {
                    bound.truncate(saved);
                    return false;
                }
                push_bound_locals(&b.vars, bound);
            }
            let ok = expr_is_branch_scoped_rec(body, branch_locals, bound);
            bound.truncate(saved);
            ok
        }
        ExprKind::Choose { vars, set, body } => {
            if let Some(s) = set {
                if !expr_is_branch_scoped_rec(s, branch_locals, bound) {
                    return false;
                }
            }
            let saved = bound.len();
            push_bound_locals(vars, bound);
            let ok = expr_is_branch_scoped_rec(body, branch_locals, bound);
            bound.truncate(saved);
            ok
        }
        _ => {
            let mut ok = true;
            crate::visit::children(e, &mut |child| {
                if ok {
                    ok = expr_is_branch_scoped_rec(child, branch_locals, bound);
                }
            });
            ok
        }
    }
}

/// Recursively collect all distinct branch-scoped `IF` conditions appearing inside an update RHS.
fn collect_branch_scoped_if_conds(checker: &TotalityChecker<'_>, e: &Expr, branch_locals: &[LocalId], out: &mut Vec<Expr>) {
    let mut budget = 256usize;
    collect_if_conds_rec(checker, e, branch_locals, out, &mut budget);
}

fn collect_if_conds_rec(checker: &TotalityChecker<'_>, e: &Expr, branch_locals: &[LocalId], out: &mut Vec<Expr>, budget: &mut usize) {
    if *budget == 0 {
        return;
    }
    *budget -= 1;
    if let ExprKind::If { cond, then, els } = &*e.kind {
        if eval_const_bool(checker, cond).is_none()
            && expr_is_branch_scoped(cond, branch_locals)
            && !out.iter().any(|x| expr_alpha_eq(x, false, cond, false))
        {
            out.push(cond.clone());
        }
        collect_if_conds_rec(checker, then, branch_locals, out, budget);
        collect_if_conds_rec(checker, els, branch_locals, out, budget);
        return;
    }
    crate::visit::children(e, &mut |child| {
        collect_if_conds_rec(checker, child, branch_locals, out, budget);
    });
}

// ---- Pre-state guard queries ----

pub(super) fn guards_prove_nonempty_set(checker: &TotalityChecker<'_>, guards: &[Expr], set: &Expr) -> bool {
    guards.iter().any(|g| guard_proves_nonempty_set(checker, g, true, set, false, false))
}

pub(super) fn key_in_exact_dom(
    checker: &TotalityChecker<'_>,
    key: &Expr,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
    dom: &Shape,
) -> bool {
    let mut env = CheckEnv::default();
    for (id, _, sh) in &branch.locals {
        env.bind_local(*id, sh.clone(), None);
    }
    let mut steps = 2000;
    let ks = checker.infer_expr(key, false, cur_shapes, &env, &mut steps);
    !matches!(ks, Shape::Bottom | Shape::Top) && shape_in_exact_domain(&ks, dom)
}

pub(super) fn guards_prove_not_in(guards: &[Expr], elem: &Expr, set: &Expr) -> bool {
    guards.iter().any(|g| match &*g.kind {
        ExprKind::Builtin { op: B::NotIn, args } if args.len() == 2 => {
            expr_alpha_eq(&args[0], false, elem, false) && expr_alpha_eq(&args[1], false, set, false)
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => matches!(
            &*args[0].kind,
            ExprKind::Builtin { op: B::In, args: ia }
                if ia.len() == 2 && expr_alpha_eq(&ia[0], false, elem, false) && expr_alpha_eq(&ia[1], false, set, false)
        ),
        _ => false,
    })
}

pub(super) fn guards_prove_in(guards: &[Expr], elem: &Expr, set: &Expr) -> bool {
    guards.iter().any(|g| {
        matches!(
            &*g.kind,
            ExprKind::Builtin { op: B::In, args }
                if args.len() == 2 && expr_alpha_eq(&args[0], false, elem, false) && expr_alpha_eq(&args[1], false, set, false)
        )
    })
}

pub(super) fn syntactic_subset_matches(sub: &Expr, target: &Expr, mut on_filter: impl FnMut(&Bound, &Expr) -> bool) -> bool {
    fn rec(sub: &Expr, target: &Expr, on_filter: &mut impl FnMut(&Bound, &Expr) -> bool) -> bool {
        if expr_alpha_eq(sub, false, target, false) {
            return true;
        }
        match &*sub.kind {
            ExprKind::SetFilter { bound, pred } => on_filter(bound, pred) || rec(&bound.set, target, on_filter),
            ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => rec(&args[0], target, on_filter),
            ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => {
                rec(&args[0], target, on_filter) || rec(&args[1], target, on_filter)
            }
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => rec(&args[0], target, on_filter),
            _ => false,
        }
    }
    rec(sub, target, &mut on_filter)
}

pub(super) fn is_syntactic_subset_of(sub: &Expr, target: &Expr) -> bool {
    syntactic_subset_matches(sub, target, |_, _| false)
}

pub(super) fn branch_proves_in(branch: &ActionBranch, elem: &Expr, set: &Expr) -> bool {
    if guards_prove_in(&branch.guards, elem, set) {
        return true;
    }
    if let ExprKind::Local(l) = &*elem.kind {
        if let Some((_, Some(bound_set), _)) = branch.locals.iter().rev().find(|(id, _, _)| id == l) {
            if is_syntactic_subset_of(bound_set, set) {
                return true;
            }
        }
    }
    false
}
