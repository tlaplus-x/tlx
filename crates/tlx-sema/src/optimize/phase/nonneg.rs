//! Reusable `Init` + `Next` inductive non-negativity (`>= 0`) and counter
//! guard/update analysis for scalar and fixed-key map slots across
//! `optimize::phase` passes.

use std::collections::{BTreeMap, BTreeSet};

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::visit;

use super::action_dep::SlotStep;
use super::const_eval::{eval_const_atom, matches_slot_expr, EvalCtx};
use super::domain::{Atom, Domain, Domains};
use super::{
    collect_unchanged_vars, mentions_prime_or_unchanged, ordinary_unchanged, split_aliased_branches, unwrap_tlc_eval, variable,
    AliasedBranch, Branch, BranchBindings,
};

/// Detect variables updated via constant `+ d` or `- d` arithmetic (`d >= 1`)
/// either as a scalar variable or as a constant-key `EXCEPT` update on a map.
pub(in crate::optimize::phase) fn detect_nat_counter_vars<'a>(
    ctx: EvalCtx<'_>,
    actions: impl IntoIterator<Item = (&'a Expr, &'a BTreeMap<LocalId, Atom>)>,
) -> BTreeSet<VarId> {
    let mut out = BTreeSet::new();
    for (expr, aliases) in actions {
        scan_nat_counter_updates(ctx, expr, aliases, &mut out, 0);
    }
    out
}

/// Proves inductively from `Init` and `Next` (never assuming invariants) that
/// slot `(vid, key)` is always a non-negative integer (`>= 0`) in every reachable
/// state, handling guarded decrementing counters (`n > 0 /\ n' = n - 1`) whose
/// unguarded abstract domain widens to `Integer(i32::MIN)`.
pub(in crate::optimize::phase) fn is_inductively_nonneg<'a>(
    ctx: EvalCtx<'_>,
    init_branches: &[Branch],
    actions: impl IntoIterator<Item = (&'a Expr, &'a BTreeMap<LocalId, Atom>)>,
    vid: VarId,
    key: Option<&Atom>,
) -> bool {
    init_establishes_nonneg(ctx.domains, init_branches, vid, key.is_some()) && actions_preserve_nonneg(ctx, actions, vid, key)
}

/// Whether every `Init` branch establishes a non-negative integer value (`>= 0`)
/// for scalar variable `vid` (`is_map_slot == false`) or every key of map
/// variable `vid` (`is_map_slot == true`).
pub(in crate::optimize::phase) fn init_establishes_nonneg(
    domains: &Domains,
    init_branches: &[Branch],
    vid: VarId,
    is_map_slot: bool,
) -> bool {
    let path: &[SlotStep] = if is_map_slot { &[SlotStep::Index(Atom::Num(0))] } else { &[] };
    init_establishes_nonneg_path(domains, init_branches, vid, path)
}

/// Whether every `Init` branch establishes a non-negative integer value (`>= 0`)
/// at the structural `path` inside variable `vid` (supporting scalars, 1D/2D
/// maps, records, and maps of records).
pub(in crate::optimize::phase) fn init_establishes_nonneg_path(
    domains: &Domains,
    init_branches: &[Branch],
    vid: VarId,
    path: &[SlotStep],
) -> bool {
    if init_branches.is_empty() {
        return false;
    }
    for b in init_branches {
        let binds = BranchBindings::new(b, false);
        let locals = domains.locals(&b.bounds);
        let ok = if let Some(rhs) = binds.get_or_reversed(vid) {
            domain_at_path(&domains.value(&rhs, &locals), path).is_some_and(Domain::is_nonneg_int)
        } else {
            b.terms.iter().any(|t| init_membership_nonneg_path(domains, t, vid, path))
        };
        if !ok {
            return false;
        }
    }
    true
}

/// Whether every `Init` branch initializes `vid` to a finite function, record,
/// tuple, sequence, or bag (guaranteeing `DOMAIN vid` is well-defined).
pub(in crate::optimize::phase) fn init_establishes_func(domains: &Domains, init_branches: &[Branch], vid: VarId) -> bool {
    if init_branches.is_empty() {
        return false;
    }
    for b in init_branches {
        let binds = BranchBindings::new(b, false);
        let locals = domains.locals(&b.bounds);
        let ok = if let Some(rhs) = binds.get_or_reversed(vid) {
            let rhs = unwrap_tlc_eval(&rhs);
            is_func_domain(&domains.value(rhs, &locals)) || is_syntactic_func_expr(rhs)
        } else {
            b.terms.iter().any(|t| {
                let ExprKind::Builtin { op: B::In, args } = &*unwrap_tlc_eval(t).kind else {
                    return false;
                };
                args.len() == 2
                    && variable(&args[0], false) == Some(vid)
                    && matches!(&*unwrap_tlc_eval(&args[1]).kind, ExprKind::FnSet { .. } | ExprKind::RecordSet(_))
            })
        };
        if !ok {
            return false;
        }
    }
    true
}

fn is_func_domain(dom: &Domain) -> bool {
    matches!(dom, Domain::Function(_, _) | Domain::Mapping(_) | Domain::Record(_) | Domain::Records(_) | Domain::Seq(_))
}

fn is_syntactic_func_expr(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::FnConstruct { .. } | ExprKind::Record(_) | ExprKind::Tuple(_) => true,
        ExprKind::Builtin { op: B::EmptyBag | B::SetToBag | B::ColonGt | B::AtAt | B::BagCup | B::BagUnion, .. } => true,
        ExprKind::If { then, els, .. } => is_syntactic_func_expr(unwrap_tlc_eval(then)) && is_syntactic_func_expr(unwrap_tlc_eval(els)),
        _ => false,
    }
}

fn domain_at_path<'a>(mut dom: &'a Domain, path: &[SlotStep]) -> Option<&'a Domain> {
    for step in path {
        dom = match (dom, step) {
            (Domain::Function(_, range) | Domain::Mapping(range), SlotStep::Index(_)) => range.as_ref(),
            (Domain::Record(fields), SlotStep::Field(f)) => fields.get(f)?,
            (Domain::Record(fields), SlotStep::Index(Atom::Str(f))) => fields.get(f)?,
            _ => return None,
        };
    }
    Some(dom)
}

fn init_membership_nonneg_path(domains: &Domains, term: &Expr, vid: VarId, path: &[SlotStep]) -> bool {
    let ExprKind::Builtin { op: B::In, args } = &*unwrap_tlc_eval(term).kind else {
        return false;
    };
    if args.len() != 2 || variable(&args[0], false) != Some(vid) {
        return false;
    }
    let mut set = unwrap_tlc_eval(&args[1]);
    for step in path {
        set = match (&*set.kind, step) {
            (ExprKind::FnSet { range, .. }, SlotStep::Index(_)) => unwrap_tlc_eval(range),
            (ExprKind::RecordSet(fields), SlotStep::Field(f)) => {
                let Some((_, fset)) = fields.iter().find(|(k, _)| k == f) else {
                    return false;
                };
                unwrap_tlc_eval(fset)
            }
            (ExprKind::RecordSet(fields), SlotStep::Index(Atom::Str(f))) => {
                let Some((_, fset)) = fields.iter().find(|(k, _)| k == f) else {
                    return false;
                };
                unwrap_tlc_eval(fset)
            }
            _ => return false,
        };
    }
    matches!(&*set.kind, ExprKind::Builtin { op: B::Nat, args } if args.is_empty())
        || domains.exact_set(set).is_some_and(|atoms| !atoms.is_empty() && atoms.iter().all(|a| matches!(a, Atom::Num(n) if *n >= 0)))
}

fn actions_preserve_nonneg<'a>(
    ctx: EvalCtx<'_>,
    actions: impl IntoIterator<Item = (&'a Expr, &'a BTreeMap<LocalId, Atom>)>,
    vid: VarId,
    key: Option<&Atom>,
) -> bool {
    for (expr, aliases) in actions {
        let mut branches = Vec::new();
        if split_aliased_branches(expr, aliases, 0, &mut branches).is_none() || branches.is_empty() {
            return false;
        }
        if !branches.iter().all(|br| branch_preserves_nonneg(ctx, br, vid, key)) {
            return false;
        }
    }
    true
}

fn branch_preserves_nonneg(ctx: EvalCtx<'_>, br: &AliasedBranch, vid: VarId, key: Option<&Atom>) -> bool {
    let guards: Vec<&Expr> = br.terms.iter().filter(|t| !mentions_prime_or_unchanged(t)).collect();
    for term in &br.terms {
        let term = unwrap_tlc_eval(term);
        if let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind {
            if args.len() == 1 && ordinary_unchanged(&args[0]) {
                let mut vars = Vec::new();
                collect_unchanged_vars(&args[0], &mut vars);
                if vars.contains(&vid) {
                    return true;
                }
            }
        }
        let ExprKind::Builtin { op: B::Eq, args } = &*term.kind else { continue };
        if args.len() != 2 {
            continue;
        }
        let target = match (variable(&args[0], true), variable(&args[1], true)) {
            (Some(v), None) if v == vid => Some(&args[1]),
            (None, Some(v)) if v == vid => Some(&args[0]),
            _ => None,
        };
        let Some(rhs) = target else { continue };
        let rhs = unwrap_tlc_eval(rhs);
        if matches!(&*rhs.kind, ExprKind::Var(rv) if *rv == vid) {
            return true;
        }
        match key {
            None => {
                if rhs_preserves_nonneg(ctx, rhs, vid, None, &guards, &br.aliases) {
                    return true;
                }
            }
            Some(k) => {
                if except_preserves_nonneg(ctx, rhs, vid, k, &guards, &br.aliases) {
                    return true;
                }
            }
        }
    }
    false
}

fn except_preserves_nonneg(
    ctx: EvalCtx<'_>,
    rhs: &Expr,
    vid: VarId,
    key: &Atom,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
) -> bool {
    let ExprKind::Except { base, updates } = &*rhs.kind else { return false };
    if !matches!(&*unwrap_tlc_eval(base).kind, ExprKind::Var(bv) if *bv == vid) {
        return false;
    }
    updates.iter().all(|(path, val)| {
        let [ExceptKey::Index(ixs)] = path.as_slice() else { return false };
        if ixs.len() != 1 {
            return false;
        }
        let Some(uk) = eval_const_atom(ctx, &ixs[0], aliases) else { return false };
        &uk != key || rhs_preserves_nonneg(ctx, val, vid, Some(key), guards, aliases)
    })
}

fn rhs_preserves_nonneg(
    ctx: EvalCtx<'_>,
    rhs: &Expr,
    vid: VarId,
    key: Option<&Atom>,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
) -> bool {
    let rhs = unwrap_tlc_eval(rhs);
    if matches!(eval_const_atom(ctx, rhs, aliases), Some(Atom::Num(n)) if n >= 0) {
        return true;
    }
    if matches_slot_expr(ctx, rhs, vid, key, aliases) {
        return true;
    }
    if let Some((is_inc, delta)) = is_scalar_add_sub(ctx, vid, key, rhs, aliases) {
        return is_inc || guards_imply_ge(ctx, vid, key, delta, guards, aliases);
    }
    false
}

fn scan_nat_counter_updates(ctx: EvalCtx<'_>, e: &Expr, aliases: &BTreeMap<LocalId, Atom>, out: &mut BTreeSet<VarId>, depth: usize) {
    if depth >= 64 {
        return;
    }
    if let ExprKind::Builtin { op: B::Eq, args } = &*e.kind {
        if args.len() == 2 {
            for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                if let Some(v) = variable(lhs, true) {
                    if is_scalar_add_sub(ctx, v, None, rhs, aliases).is_some() {
                        out.insert(v);
                    } else if let ExprKind::Except { base, updates } = &*rhs.kind {
                        if matches!(&*unwrap_tlc_eval(base).kind, ExprKind::Var(bv) if *bv == v) {
                            for (path, val) in updates {
                                if is_at_add_sub(ctx, val, aliases) {
                                    out.insert(v);
                                } else if let [ExceptKey::Index(ixs)] = path.as_slice() {
                                    if ixs.len() == 1 {
                                        if let Some(k) = eval_const_atom(ctx, &ixs[0], aliases) {
                                            if is_scalar_add_sub(ctx, v, Some(&k), val, aliases).is_some() {
                                                out.insert(v);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    visit::children(e, &mut |c| scan_nat_counter_updates(ctx, c, aliases, out, depth + 1));
}

fn is_at_add_sub(ctx: EvalCtx<'_>, rhs: &Expr, aliases: &BTreeMap<LocalId, Atom>) -> bool {
    let rhs = unwrap_tlc_eval(rhs);
    let ExprKind::Builtin { op: op @ (B::Plus | B::Minus), args } = &*rhs.kind else {
        return false;
    };
    if args.len() != 2 {
        return false;
    }
    let check_delta = |e: &Expr| matches!(eval_const_atom(ctx, e, aliases), Some(Atom::Num(d)) if d >= 1 && d <= i128::from(i32::MAX));
    if matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::At) && check_delta(&args[1]) {
        return true;
    }
    *op == B::Plus && matches!(&*unwrap_tlc_eval(&args[1]).kind, ExprKind::At) && check_delta(&args[0])
}

/// Returns `Some((is_inc, delta))` if `rhs` is `slot + delta` (`is_inc = true`)
/// or `slot - delta` (`is_inc = false`) with constant `delta in 1..=i32::MAX`,
/// matching the target slot via `matches_slot`.
pub(in crate::optimize::phase) fn is_scalar_add_sub_matching(
    ctx: EvalCtx<'_>,
    matches_slot: impl Fn(&Expr) -> bool,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<(bool, u32)> {
    let rhs = unwrap_tlc_eval(rhs);
    let ExprKind::Builtin { op: op @ (B::Plus | B::Minus), args } = &*rhs.kind else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let check_delta = |e: &Expr| -> Option<u32> {
        let Atom::Num(d) = eval_const_atom(ctx, e, aliases)? else { return None };
        (d >= 1 && d <= i128::from(i32::MAX)).then_some(d as u32)
    };
    if matches_slot(&args[0]) {
        let d = check_delta(&args[1])?;
        return Some((*op == B::Plus, d));
    }
    if *op == B::Plus && matches_slot(&args[1]) {
        let d = check_delta(&args[0])?;
        return Some((true, d));
    }
    None
}

/// Returns `Some((is_inc, delta))` if `rhs` is `slot + delta` (`is_inc = true`)
/// or `slot - delta` (`is_inc = false`) with constant `delta in 1..=i32::MAX`.
pub(in crate::optimize::phase) fn is_scalar_add_sub(
    ctx: EvalCtx<'_>,
    v: VarId,
    key: Option<&Atom>,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<(bool, u32)> {
    is_scalar_add_sub_matching(ctx, |e| matches_slot_expr(ctx, e, v, key, aliases), rhs, aliases)
}

/// Checks whether any top-level guard proves `slot >= delta` (assuming
/// `slot >= 0` already holds inductively), matching `slot` via `matches_slot`.
pub(in crate::optimize::phase) fn guards_imply_ge_matching(
    ctx: EvalCtx<'_>,
    matches_slot: impl Fn(&Expr) -> bool,
    delta: u32,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
) -> bool {
    let delta = i128::from(delta);
    for g in guards {
        let g = unwrap_tlc_eval(g);
        let ExprKind::Builtin { op, args } = &*g.kind else { continue };
        if args.len() != 2 {
            continue;
        }
        let is_slot_0 = matches_slot(&args[0]);
        let is_slot_1 = matches_slot(&args[1]);
        match op {
            B::Ge if is_slot_0 => {
                if let Some(Atom::Num(c)) = eval_const_atom(ctx, &args[1], aliases) {
                    if c >= delta {
                        return true;
                    }
                }
            }
            B::Gt if is_slot_0 => {
                if let Some(Atom::Num(c)) = eval_const_atom(ctx, &args[1], aliases) {
                    if c + 1 >= delta {
                        return true;
                    }
                }
            }
            B::Le if is_slot_1 => {
                if let Some(Atom::Num(c)) = eval_const_atom(ctx, &args[0], aliases) {
                    if c >= delta {
                        return true;
                    }
                }
            }
            B::Lt if is_slot_1 => {
                if let Some(Atom::Num(c)) = eval_const_atom(ctx, &args[0], aliases) {
                    if c + 1 >= delta {
                        return true;
                    }
                }
            }
            B::Neq if delta == 1 && (is_slot_0 || is_slot_1) => {
                let other = if is_slot_0 { &args[1] } else { &args[0] };
                if matches!(eval_const_atom(ctx, other, aliases), Some(Atom::Num(0))) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Checks whether any top-level guard proves `slot >= delta` (assuming
/// `slot >= 0` already holds inductively).
pub(in crate::optimize::phase) fn guards_imply_ge(
    ctx: EvalCtx<'_>,
    vid: VarId,
    key: Option<&Atom>,
    delta: u32,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
) -> bool {
    guards_imply_ge_matching(ctx, |e| matches_slot_expr(ctx, e, vid, key, aliases), delta, guards, aliases)
}

/// Checks whether any top-level guard proves `slot + delta <= B` for some
/// constant `B <= i32::MAX`, matching `slot` via `matches_slot`.
pub(in crate::optimize::phase) fn guards_imply_upper_bound_matching(
    ctx: EvalCtx<'_>,
    matches_slot: impl Fn(&Expr) -> bool,
    delta: u32,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<u32> {
    let delta = i128::from(delta);
    let max_i32 = i128::from(i32::MAX);
    let mut best: Option<u32> = None;
    for g in guards {
        let g = unwrap_tlc_eval(g);
        let ExprKind::Builtin { op, args } = &*g.kind else { continue };
        if args.len() != 2 {
            continue;
        }
        let is_slot_0 = matches_slot(&args[0]);
        let is_slot_1 = matches_slot(&args[1]);
        let candidate = match op {
            B::Lt if is_slot_0 => eval_const_atom(ctx, &args[1], aliases).and_then(|a| match a {
                Atom::Num(c) if c >= 1 && c - 1 + delta <= max_i32 => Some((c - 1 + delta) as u32),
                _ => None,
            }),
            B::Le if is_slot_0 => eval_const_atom(ctx, &args[1], aliases).and_then(|a| match a {
                Atom::Num(c) if c >= 0 && c + delta <= max_i32 => Some((c + delta) as u32),
                _ => None,
            }),
            B::Gt if is_slot_1 => eval_const_atom(ctx, &args[0], aliases).and_then(|a| match a {
                Atom::Num(c) if c >= 1 && c - 1 + delta <= max_i32 => Some((c - 1 + delta) as u32),
                _ => None,
            }),
            B::Ge if is_slot_1 => eval_const_atom(ctx, &args[0], aliases).and_then(|a| match a {
                Atom::Num(c) if c >= 0 && c + delta <= max_i32 => Some((c + delta) as u32),
                _ => None,
            }),
            _ => None,
        };
        if let Some(b) = candidate {
            best = Some(best.map_or(b, |old| old.min(b)));
        }
    }
    best
}
