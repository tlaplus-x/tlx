//! Deterministic prime-assignment `ENABLED A` normalization for `NormMode::Equiv`
//! and `NormMode::Choose`.
//!
//! When every branch of a normalized action `A` consists solely of prime-free
//! state guards plus deterministic prime assignments (`v' = E` with prime-free
//! `E`, plus ordinary `UNCHANGED` variable frames), `ENABLED A` (`∃ s'. A(s, s')`)
//! is rewritten into an equivalent prime-free state predicate:
//! - the first assignment `v' = E` along a conjunctive path becomes `E = E` in
//!   place (preserving short-circuit guard order, totality error checks, and
//!   equivariance checks on `E`);
//! - a subsequent `v' = E2` or `E2 = v'` on the same conjunctive path becomes
//!   `E1 = E2` (or `E2 = E1`), while an unassigned RHS `E = v'` fails closed to
//!   match TLC's `Enumerator::assign_eq`;
//! - ordinary `UNCHANGED v` / `UNCHANGED <<v1, ...>>` acts like `v' = v` in order.
//!
//! Any relational/nondeterministic priming (`v' \in S`, `v' \subseteq S`),
//! prime-dependent RHS (`v' = v' + 1`), arbitrary predicate over primes, nested
//! `ENABLED`, or temporal/unexpanded construct fails closed (`None`).

use std::collections::BTreeMap;

use super::super::ordinary_unchanged;
use crate::{builtins::Builtin as B, hir::*, visit};

const MAX_ENABLED_DEPTH: usize = 128;
const MAX_ENABLED_NODES: usize = 100_000;

#[derive(Clone)]
enum AssignedVal {
    /// Deterministically assigned to a prime-free expression along the current
    /// conjunctive path.
    Exact(Expr),
    /// Assigned inside an earlier branching construct (`Or`, `Exists`, `If`,
    /// `Case`, `Implies`); any subsequent assignment or read of `v'` fails closed.
    BranchOpaque,
}

/// Post-expansion pass that eliminates deterministic `ENABLED A` nodes ONLY at
/// positions guaranteed to evaluate against a complete unprimed current state
/// (`cx.s0 = Some(s0)`, `cx.primed = false`).
///
/// Must ONLY be invoked after `SymNormalizer::expand` has finished expanding all
/// `Apply`/`Let`/`Lambda`/`OpArg` constructs, and ONLY on root formulas that run
/// with a complete current state (`Next`, invariants, state/action constraints,
/// init/action properties — NEVER `Init`). Stops before entering `B::Prime`,
/// `B::Unchanged`, `B::Compose`, `BoxAction::sub`, `AngleAction::sub`, nested
/// `B::Enabled`, or temporal operators because under a prime `ENABLED` evaluates
/// over the next state `s1` rather than `s0`, and `Init`/nested contexts may
/// run over partial states.
pub(super) fn eliminate_deterministic_enabled(e: &Expr) -> Expr {
    eliminate_rec(e, 0)
}

fn eliminate_rec(e: &Expr, depth: usize) -> Expr {
    if depth >= MAX_ENABLED_DEPTH {
        return e.clone();
    }
    match &*e.kind {
        ExprKind::Builtin { op: B::Prime | B::Unchanged | B::Compose | B::Always | B::Eventually | B::LeadsTo, .. }
        | ExprKind::Fairness { .. }
        | ExprKind::TemporalQuant { .. } => e.clone(),
        ExprKind::BoxAction { action, sub } => {
            Expr::new(ExprKind::BoxAction { action: eliminate_rec(action, depth + 1), sub: sub.clone() }, e.span)
        }
        ExprKind::AngleAction { action, sub } => {
            Expr::new(ExprKind::AngleAction { action: eliminate_rec(action, depth + 1), sub: sub.clone() }, e.span)
        }
        ExprKind::Builtin { op: B::Enabled, args } if args.len() == 1 => {
            rewrite_deterministic_enabled(&args[0]).unwrap_or_else(|| e.clone())
        }
        _ => {
            let mut out = Expr::new((*e.kind).clone(), e.span);
            visit::children_mut(&mut out, &mut |c| {
                *c = eliminate_rec(c, depth + 1);
            });
            out
        }
    }
}

/// Attempt to eliminate `ENABLED action` into a logically and error-semantically
/// equivalent prime-free state predicate. Returns `None` if `action` contains any
/// non-deterministic, prime-dependent, or unsupported construct.
fn rewrite_deterministic_enabled(action: &Expr) -> Option<Expr> {
    let mut assigned = BTreeMap::new();
    let mut budget = MAX_ENABLED_NODES;
    rewrite_action(action, &mut assigned, 0, &mut budget)
}

fn mentions_prime_or_action(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Apply { .. }
        | ExprKind::Let { .. }
        | ExprKind::InstVar { .. }
        | ExprKind::OpArg(_)
        | ExprKind::QuantUnbounded { .. }
        | ExprKind::TemporalQuant { .. }
        | ExprKind::BoxAction { .. }
        | ExprKind::AngleAction { .. }
        | ExprKind::Fairness { .. } => return true,
        ExprKind::Builtin { op: B::Prime | B::Unchanged | B::Enabled | B::Compose | B::Always | B::Eventually | B::LeadsTo, .. } => {
            return true
        }
        _ => {}
    }
    let mut found = false;
    visit::children(e, &mut |c| {
        if !found {
            found = mentions_prime_or_action(c);
        }
    });
    found
}

/// Match a bare syntactic `v'` target (`Prime(Var(v))`), strictly rejecting
/// `TLCEval`-wrapped non-targets (`block_non_target`) so `Enumerator::assign_eq`
/// target semantics are preserved exactly.
fn bare_primed_var(e: &Expr) -> Option<VarId> {
    match &*e.kind {
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => match &*args[0].kind {
            ExprKind::Var(v) => Some(*v),
            _ => None,
        },
        _ => None,
    }
}

fn collect_unchanged_vars(e: &Expr, out: &mut Vec<VarId>) -> bool {
    match &*e.kind {
        ExprKind::Var(v) => {
            out.push(*v);
            true
        }
        ExprKind::Tuple(es) if !es.is_empty() => es.iter().all(|x| collect_unchanged_vars(x, out)),
        _ => false,
    }
}

fn charge_expr(e: &Expr, budget: &mut usize) -> Option<()> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    let mut ok = true;
    visit::children(e, &mut |c| {
        if ok && charge_expr(c, budget).is_none() {
            ok = false;
        }
    });
    ok.then_some(())
}

fn merge_branch_assignments(outer: &mut BTreeMap<VarId, AssignedVal>, branch: &BTreeMap<VarId, AssignedVal>) {
    for &v in branch.keys() {
        outer.entry(v).or_insert(AssignedVal::BranchOpaque);
    }
}

fn eq_expr(lhs: Expr, rhs: Expr, span: Span) -> Expr {
    Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![lhs, rhs] }, span)
}

fn rewrite_action(e: &Expr, assigned: &mut BTreeMap<VarId, AssignedVal>, depth: usize, budget: &mut usize) -> Option<Expr> {
    if depth >= MAX_ENABLED_DEPTH || *budget == 0 {
        return None;
    }
    *budget -= 1;
    if !mentions_prime_or_action(e) {
        return Some(e.clone());
    }
    match &*e.kind {
        ExprKind::And(es) => {
            let mut out = Vec::with_capacity(es.len());
            for item in es {
                out.push(rewrite_action(item, assigned, depth + 1, budget)?);
            }
            Some(Expr::new(ExprKind::And(out), e.span))
        }
        ExprKind::Or(es) => {
            let mut out = Vec::with_capacity(es.len());
            let mut branch_maps = Vec::with_capacity(es.len());
            for item in es {
                let mut b_assigned = assigned.clone();
                out.push(rewrite_action(item, &mut b_assigned, depth + 1, budget)?);
                branch_maps.push(b_assigned);
            }
            for bm in &branch_maps {
                merge_branch_assignments(assigned, bm);
            }
            Some(Expr::new(ExprKind::Or(out), e.span))
        }
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => {
            if bounds.iter().any(|b| mentions_prime_or_action(&b.set)) {
                return None;
            }
            let mut b_assigned = assigned.clone();
            let new_body = rewrite_action(body, &mut b_assigned, depth + 1, budget)?;
            merge_branch_assignments(assigned, &b_assigned);
            Some(Expr::new(ExprKind::Quant { kind: QuantKind::Exists, bounds: bounds.clone(), body: new_body }, e.span))
        }
        ExprKind::If { cond, then, els } => {
            if mentions_prime_or_action(cond) {
                return None;
            }
            let mut t_assigned = assigned.clone();
            let new_then = rewrite_action(then, &mut t_assigned, depth + 1, budget)?;
            let mut e_assigned = assigned.clone();
            let new_els = rewrite_action(els, &mut e_assigned, depth + 1, budget)?;
            merge_branch_assignments(assigned, &t_assigned);
            merge_branch_assignments(assigned, &e_assigned);
            Some(Expr::new(ExprKind::If { cond: cond.clone(), then: new_then, els: new_els }, e.span))
        }
        ExprKind::Case { arms, other } => {
            let mut out_arms = Vec::with_capacity(arms.len());
            let mut branch_maps = Vec::with_capacity(arms.len() + usize::from(other.is_some()));
            for (c, b) in arms {
                if mentions_prime_or_action(c) {
                    return None;
                }
                let mut b_assigned = assigned.clone();
                let nb = rewrite_action(b, &mut b_assigned, depth + 1, budget)?;
                out_arms.push((c.clone(), nb));
                branch_maps.push(b_assigned);
            }
            let out_other = match other {
                Some(o) => {
                    let mut o_assigned = assigned.clone();
                    let no = rewrite_action(o, &mut o_assigned, depth + 1, budget)?;
                    branch_maps.push(o_assigned);
                    Some(no)
                }
                None => None,
            };
            for bm in &branch_maps {
                merge_branch_assignments(assigned, bm);
            }
            Some(Expr::new(ExprKind::Case { arms: out_arms, other: out_other }, e.span))
        }
        ExprKind::Builtin { op: B::Implies, args } if args.len() == 2 => {
            if mentions_prime_or_action(&args[0]) {
                return None;
            }
            let mut q_assigned = assigned.clone();
            let new_rhs = rewrite_action(&args[1], &mut q_assigned, depth + 1, budget)?;
            merge_branch_assignments(assigned, &q_assigned);
            Some(Expr::new(ExprKind::Builtin { op: B::Implies, args: vec![args[0].clone(), new_rhs] }, e.span))
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            if let Some(v) = bare_primed_var(&args[0]) {
                if mentions_prime_or_action(&args[1]) {
                    return None;
                }
                match assigned.get(&v) {
                    None => {
                        charge_expr(&args[1], budget)?;
                        assigned.insert(v, AssignedVal::Exact(args[1].clone()));
                        return Some(eq_expr(args[1].clone(), args[1].clone(), e.span));
                    }
                    Some(AssignedVal::Exact(prev)) => {
                        charge_expr(prev, budget)?;
                        return Some(eq_expr(prev.clone(), args[1].clone(), e.span));
                    }
                    Some(AssignedVal::BranchOpaque) => return None,
                }
            }
            if let Some(v) = bare_primed_var(&args[1]) {
                if mentions_prime_or_action(&args[0]) {
                    return None;
                }
                // Only an already-assigned `v'` may appear on the RHS (`E = v'`);
                // reading an unassigned `v'` on the RHS errors in TLC/tlx.
                if let Some(AssignedVal::Exact(prev)) = assigned.get(&v) {
                    charge_expr(prev, budget)?;
                    return Some(eq_expr(args[0].clone(), prev.clone(), e.span));
                }
            }
            None
        }
        ExprKind::Builtin { op: B::Unchanged, args } if args.len() == 1 => {
            if !ordinary_unchanged(&args[0]) {
                return None;
            }
            let mut vars = Vec::new();
            if !collect_unchanged_vars(&args[0], &mut vars) || vars.is_empty() {
                return None;
            }
            let mut conjuncts = Vec::with_capacity(vars.len());
            for v in vars {
                let v_expr = Expr::new(ExprKind::Var(v), args[0].span);
                match assigned.get(&v) {
                    None => {
                        // Assigning `v' := s0[v]` is infallible and equivariant on a complete
                        // current state `s0`; record `v` in `assigned` so any subsequent
                        // assignment/check on `v'` still compares against `v`.
                        assigned.insert(v, AssignedVal::Exact(v_expr));
                        conjuncts.push(Expr::new(ExprKind::Bool(true), e.span));
                    }
                    Some(AssignedVal::Exact(prev)) => {
                        charge_expr(prev, budget)?;
                        conjuncts.push(eq_expr(prev.clone(), v_expr, e.span));
                    }
                    Some(AssignedVal::BranchOpaque) => return None,
                }
            }
            if conjuncts.len() == 1 {
                Some(conjuncts.pop().unwrap())
            } else {
                Some(Expr::new(ExprKind::And(conjuncts), e.span))
            }
        }
        _ => None,
    }
}
