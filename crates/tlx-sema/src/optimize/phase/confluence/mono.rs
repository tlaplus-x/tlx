//! Algebraic set-slot effects (`SetOp`), upward-monotone set-guard extraction
//! (`MonoGuardAst`), non-tau existential witness hoisting, and refined set-read
//! footprint computation for generalized tau-confluence (`ConfluenceCertificate.lean`
//! and `ConfluenceSymCertificate.lean`).
//!
//! Consumes `action_dep`'s `SlotLayout`, `SlotEffect`, `extract_static_set_union_added`,
//! and `record_expr_reads` directly (`CODE-08`).

use std::collections::BTreeMap;

use crate::builtins::Builtin as B;
use crate::hir::*;

use super::super::action_dep::{
    extract_static_set_union_added, is_total_guard_expr_with_locals, record_action_reads_with_leaf_hook, record_expr_reads,
    record_expr_reads_scoped, ActionFootprint, SlotEffect, SlotLayout, SlotRef,
};
use super::super::domain::{Atom, Domain};
use super::super::{eval_const_atom, mentions_prime_or_unchanged, unwrap_tlc_eval, EvalCtx};

/// Sentinel `LocalId` used only when a monotone guard (`S /= {}`, `Cardinality(S) >= k`)
/// has a vacuous predicate `Bool(true)` that never references the bound variable.
pub(super) const DUMMY_MONO_LOCAL: LocalId = LocalId(u32::MAX);

/// Per-action set-slot update classification matching `ConfluenceCertificate.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SetOp {
    Keep,
    Union,
    Other,
}

impl SetOp {
    pub(super) fn from_slot_effect(eff: &SlotEffect) -> Self {
        match eff {
            SlotEffect::Unchanged => Self::Keep,
            SlotEffect::SetUnion { .. } => Self::Union,
            _ => Self::Other,
        }
    }

    pub(super) fn is_write(self) -> bool {
        self != Self::Keep
    }
}

/// Upward-monotone set guard AST mirroring `ConfluenceCertificate.lean`'s
/// `MonoGuard` and `ConfluenceSymCertificate.lean`'s `SymMonoGuard`.
#[derive(Clone, Debug)]
pub(super) enum MonoGuardAst {
    Truth,
    Mem { slot: usize, elem: Expr },
    Some { slot: usize, var: LocalId, pred: Expr },
    Subset { set_expr: Expr, slot: usize },
    CardGe { slot: usize, var: LocalId, pred: Expr, min_card: usize },
    Conj(Box<MonoGuardAst>, Box<MonoGuardAst>),
    Disj(Box<MonoGuardAst>, Box<MonoGuardAst>),
}

impl MonoGuardAst {
    pub(super) fn conj(a: Self, b: Self) -> Self {
        match (a, b) {
            (Self::Truth, x) | (x, Self::Truth) => x,
            (x, y) => Self::Conj(Box::new(x), Box::new(y)),
        }
    }

    pub(super) fn collect_slots(&self, out: &mut [bool]) {
        match self {
            Self::Truth => {}
            Self::Mem { slot, .. } | Self::Some { slot, .. } | Self::Subset { slot, .. } | Self::CardGe { slot, .. } => {
                out[*slot] = true;
            }
            Self::Conj(a, b) | Self::Disj(a, b) => {
                a.collect_slots(out);
                b.collect_slots(out);
            }
        }
    }

    /// Record all slot reads performed by subexpressions inside this monotone
    /// guard (excluding the upward-monotonically tested target set slot itself).
    pub(super) fn record_side_reads(
        &self,
        ctx: EvalCtx<'_>,
        layout: &SlotLayout,
        aliases: &BTreeMap<LocalId, Atom>,
        fp: &mut ActionFootprint,
    ) {
        match self {
            Self::Truth => {}
            Self::Mem { elem, .. } => {
                record_expr_reads(ctx, layout, elem, aliases, fp);
            }
            Self::Some { var, pred, .. } | Self::CardGe { var, pred, .. } => {
                let mut inner = aliases.clone();
                inner.remove(var);
                record_expr_reads(ctx, layout, pred, &inner, fp);
            }
            Self::Subset { set_expr, .. } => {
                record_expr_reads(ctx, layout, set_expr, aliases, fp);
            }
            Self::Conj(a, b) | Self::Disj(a, b) => {
                a.record_side_reads(ctx, layout, aliases, fp);
                b.record_side_reads(ctx, layout, aliases, fp);
            }
        }
    }
}

/// Refined set-slot read/write and monotone-guard summary for one action.
#[derive(Clone, Debug)]
pub(super) struct ActionSetInfo {
    pub set_ops: Vec<SetOp>,
    pub reads_set: Vec<bool>,
    pub mono_reads_set: Vec<bool>,
    /// Hoisted top-level existential set-membership witnesses for non-tau actions:
    /// `(local_id, set_slot, set_expr)`.
    pub witness_locals: Vec<(LocalId, usize, Expr)>,
    /// Action expression with extracted monotone guards and hoisted existential
    /// binders stripped so `actForms` evaluates faithfully under `maskState`.
    pub stripped_action_expr: Expr,
    /// Extracted upward-monotone set guard (conjoined with hoisted witness memberships).
    pub mono_guard: MonoGuardAst,
}

/// Analyze set-slot operations, upward-monotone set guards, non-tau existential
/// set-membership witness hoisting, and refined non-monotone `reads_set` masks
/// for one ground action.
pub(super) fn analyze_action_set_info(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    fp: &ActionFootprint,
    hoist_witnesses: bool,
) -> ActionSetInfo {
    let s_count = layout.set_count;
    let set_ops: Vec<SetOp> = fp.set_effects.iter().map(SetOp::from_slot_effect).collect();
    if s_count == 0 {
        return ActionSetInfo {
            set_ops,
            reads_set: Vec::new(),
            mono_reads_set: Vec::new(),
            witness_locals: Vec::new(),
            stripped_action_expr: expr.clone(),
            mono_guard: MonoGuardAst::Truth,
        };
    }

    let mut mono_guard = MonoGuardAst::Truth;
    let mut witness_locals: Vec<(LocalId, usize, Expr)> = Vec::new();
    let stripped_action_expr =
        strip_set_guards_and_witnesses(ctx, layout, expr, aliases, hoist_witnesses, &mut mono_guard, &mut witness_locals, 0);

    let mut mono_reads_set = vec![false; s_count];
    mono_guard.collect_slots(&mut mono_reads_set);

    let mut tmp_fp = ActionFootprint::empty(layout);
    let mut side_aliases = aliases.clone();
    for &(lid, _, _) in &witness_locals {
        side_aliases.remove(&lid);
    }
    mono_guard.record_side_reads(ctx, layout, &side_aliases, &mut tmp_fp);
    record_stripped_action_set_reads(ctx, layout, &stripped_action_expr, &side_aliases, &set_ops, &mut tmp_fp);

    ActionSetInfo { set_ops, reads_set: tmp_fp.reads_set, mono_reads_set, witness_locals, stripped_action_expr, mono_guard }
}

/// Partition an unprimed guard expression into `(plain_guard, mono_guard)`,
/// moving upward-monotone set conjuncts into `mono_guard` while keeping all
/// remaining conjuncts in `plain_guard`.
pub(super) fn split_tau_guard_mono(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    guard_expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> (Expr, MonoGuardAst) {
    if layout.set_count == 0 {
        return (guard_expr.clone(), MonoGuardAst::Truth);
    }
    let mut mono = MonoGuardAst::Truth;
    let mut dummy_w = Vec::new();
    let plain = strip_set_guards_and_witnesses(ctx, layout, guard_expr, aliases, false, &mut mono, &mut dummy_w, 0);
    (plain, mono)
}

#[allow(clippy::too_many_arguments)]
fn strip_set_guards_and_witnesses(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    hoist_witnesses: bool,
    mono_out: &mut MonoGuardAst,
    witnesses_out: &mut Vec<(LocalId, usize, Expr)>,
    depth: usize,
) -> Expr {
    if depth >= 32 {
        return expr.clone();
    }
    let unwrapped_tlc = matches!(&*expr.kind, ExprKind::Builtin { op: B::TLCEval, .. });
    let e = unwrap_tlc_eval(expr);
    if !mentions_prime_or_unchanged(e) {
        if let Some(mg) = extract_mono_guard(ctx, layout, e, aliases, 0) {
            let prev = std::mem::replace(mono_out, MonoGuardAst::Truth);
            *mono_out = MonoGuardAst::conj(prev, mg);
            return Expr::new(ExprKind::Bool(true), e.span);
        }
    }
    let allow_hoist = hoist_witnesses && !unwrapped_tlc;
    match &*e.kind {
        ExprKind::And(es) => {
            let mut kept = Vec::with_capacity(es.len());
            for item in es {
                let s = strip_set_guards_and_witnesses(ctx, layout, item, aliases, allow_hoist, mono_out, witnesses_out, depth + 1);
                if !matches!(&*s.kind, ExprKind::Bool(true)) {
                    kept.push(s);
                }
            }
            match kept.len() {
                0 => Expr::new(ExprKind::Bool(true), e.span),
                1 => kept.pop().unwrap(),
                _ => Expr::new(ExprKind::And(kept), e.span),
            }
        }
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body }
            if allow_hoist && !bounds.is_empty() && mentions_prime_or_unchanged(body) =>
        {
            // Hoist any leading prefix of single-variable bounds ranging over a
            // `SlotRef::Set(l)` leaf slot into `witnesses_out` + `MonoGuardAst::Mem`.
            let mut hoisted: Vec<(LocalId, usize, Expr)> = Vec::new();
            let mut remaining_bounds: Vec<Bound> = Vec::new();
            let mut inner_aliases = aliases.clone();
            let mut hoisting = true;
            for b in bounds {
                if hoisting {
                    if let BoundVars::Many(ids) = &b.vars {
                        if let Some(SlotRef::Set(l)) = layout.resolve_leaf_slot(ctx, &b.set, &inner_aliases) {
                            let all_fresh = ids
                                .iter()
                                .all(|lid| !witnesses_out.iter().any(|(w, _, _)| w == lid) && !hoisted.iter().any(|(w, _, _)| w == lid));
                            if !ids.is_empty() && all_fresh {
                                for &lid in ids {
                                    inner_aliases.remove(&lid);
                                    hoisted.push((lid, l, b.set.clone()));
                                }
                                continue;
                            }
                        }
                    }
                    hoisting = false;
                }
                for &lid in b.vars.locals() {
                    inner_aliases.remove(&lid);
                }
                remaining_bounds.push(b.clone());
            }
            if hoisted.is_empty() {
                return e.clone();
            }
            for (lid, slot, set_e) in hoisted {
                let prev = std::mem::replace(mono_out, MonoGuardAst::Truth);
                let mem = MonoGuardAst::Mem { slot, elem: Expr::new(ExprKind::Local(lid), e.span) };
                *mono_out = MonoGuardAst::conj(prev, mem);
                witnesses_out.push((lid, slot, set_e));
            }
            if remaining_bounds.is_empty() {
                strip_set_guards_and_witnesses(ctx, layout, body, &inner_aliases, true, mono_out, witnesses_out, depth + 1)
            } else {
                Expr::new(ExprKind::Quant { kind: QuantKind::Exists, bounds: remaining_bounds, body: body.clone() }, e.span)
            }
        }
        _ => e.clone(),
    }
}

/// Verify that a set-element predicate `pred(var)` over `SlotRef::Set(slot)`
/// cannot raise a runtime evaluation error (overflow, div-by-zero, missing
/// record field, incomparable comparison) on any element of `slot`. Required
/// whenever relaxing a set read into a short-circuiting upward-monotone guard
/// (`\E x \in S : P(x)`, streaming `Cardinality({x \in S : P(x)}) >= k`, etc.),
/// because adding an earlier witness via `SetUnion` can skip later elements.
fn set_elem_pred_is_total(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    slot: usize,
    var: LocalId,
    pred: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> bool {
    if var == DUMMY_MONO_LOCAL {
        return matches!(&*unwrap_tlc_eval(pred).kind, ExprKind::Bool(_));
    }
    let Some(Domain::Set(elem_dom)) = layout.set_domains.get(slot) else {
        return false;
    };
    let mut inner_aliases = aliases.clone();
    inner_aliases.remove(&var);
    let mut local_doms = BTreeMap::new();
    local_doms.insert(var, (**elem_dom).clone());
    is_total_guard_expr_with_locals(ctx, layout, pred, &inner_aliases, &local_doms)
}

/// Extract an upward-monotone set guard AST from an unprimed boolean expression
/// over `SlotRef::Set` slots, returning `None` unless the entire expression is
/// proved upward-monotone in the referenced set slot(s) and preserves checked
/// runtime evaluation errors under `SetUnion` growth.
pub(super) fn extract_mono_guard(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    depth: usize,
) -> Option<MonoGuardAst> {
    if depth >= 16 || mentions_prime_or_unchanged(expr) {
        return None;
    }
    let e = unwrap_tlc_eval(expr);
    match &*e.kind {
        ExprKind::And(es) if !es.is_empty() => {
            let mut acc = MonoGuardAst::Truth;
            for x in es {
                acc = MonoGuardAst::conj(acc, extract_mono_guard(ctx, layout, x, aliases, depth + 1)?);
            }
            Some(acc)
        }
        ExprKind::Or(es) if !es.is_empty() => {
            // In `A \/ B`, growing a set slot can make `A` transition `FALSE -> TRUE`
            // and short-circuit `B`, hiding a runtime evaluation error in `B`; require
            // every disjunct to be proved total before relaxing to `MonoGuardAst::Disj`.
            if !es.iter().all(|x| is_total_guard_expr_with_locals(ctx, layout, x, aliases, &BTreeMap::new())) {
                return None;
            }
            let mut it = es.iter();
            let mut acc = extract_mono_guard(ctx, layout, it.next()?, aliases, depth + 1)?;
            for x in it {
                acc = MonoGuardAst::Disj(Box::new(acc), Box::new(extract_mono_guard(ctx, layout, x, aliases, depth + 1)?));
            }
            Some(acc)
        }
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            let SlotRef::Set(slot) = layout.resolve_leaf_slot(ctx, &args[1], aliases)? else { return None };
            Some(MonoGuardAst::Mem { slot, elem: args[0].clone() })
        }
        ExprKind::Builtin { op: B::SubsetEq, args } if args.len() == 2 => {
            let SlotRef::Set(slot) = layout.resolve_leaf_slot(ctx, &args[1], aliases)? else { return None };
            Some(MonoGuardAst::Subset { set_expr: args[0].clone(), slot })
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } if bounds.len() == 1 => {
            let BoundVars::Many(ids) = &bounds[0].vars else { return None };
            if ids.len() != 1 {
                return None;
            }
            let lid = ids[0];
            let b = unwrap_tlc_eval(body);
            let ExprKind::Builtin { op: B::In, args } = &*b.kind else { return None };
            if args.len() != 2 || !matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == lid) {
                return None;
            }
            let mut inner = aliases.clone();
            inner.remove(&lid);
            let SlotRef::Set(slot) = layout.resolve_leaf_slot(ctx, &args[1], &inner)? else { return None };
            Some(MonoGuardAst::Subset { set_expr: bounds[0].set.clone(), slot })
        }
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body } if bounds.len() == 1 => {
            let BoundVars::Many(ids) = &bounds[0].vars else { return None };
            if ids.len() != 1 {
                return None;
            }
            let SlotRef::Set(slot) = layout.resolve_leaf_slot(ctx, &bounds[0].set, aliases)? else { return None };
            if !set_elem_pred_is_total(ctx, layout, slot, ids[0], body, aliases) {
                return None;
            }
            Some(MonoGuardAst::Some { slot, var: ids[0], pred: body.clone() })
        }
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
            // `S /= {}`, `{} /= S`, `{x \in S : P(x)} /= {}`, `Cardinality(...) /= 0`
            for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                if matches!(&*unwrap_tlc_eval(rhs).kind, ExprKind::SetEnum(xs) if xs.is_empty()) {
                    if let Some((slot, var, pred)) = match_set_or_filter(ctx, layout, lhs, aliases) {
                        if set_elem_pred_is_total(ctx, layout, slot, var, &pred, aliases) {
                            return Some(MonoGuardAst::Some { slot, var, pred });
                        }
                    }
                }
                if matches!(eval_const_atom(ctx, rhs, aliases), Some(Atom::Num(0))) {
                    if let Some((slot, var, pred)) = match_card_of_set_or_filter(ctx, layout, lhs, aliases) {
                        if set_elem_pred_is_total(ctx, layout, slot, var, &pred, aliases) {
                            return Some(MonoGuardAst::Some { slot, var, pred });
                        }
                    }
                }
            }
            None
        }
        ExprKind::Builtin { op: op @ (B::Ge | B::Gt | B::Le | B::Lt), args } if args.len() == 2 => {
            // `Cardinality(S) >= k`, `Cardinality({x \in S : P}) > k`, and flipped operand order.
            for (lhs, rhs, is_ge, is_gt) in
                [(&args[0], &args[1], *op == B::Ge, *op == B::Gt), (&args[1], &args[0], *op == B::Le, *op == B::Lt)]
            {
                if !is_ge && !is_gt {
                    continue;
                }
                let Some((slot, var, pred)) = match_card_of_set_or_filter(ctx, layout, lhs, aliases) else {
                    continue;
                };
                if !set_elem_pred_is_total(ctx, layout, slot, var, &pred, aliases) {
                    continue;
                }
                let Some(Atom::Num(c)) = eval_const_atom(ctx, rhs, aliases) else { continue };
                let min_card = if is_ge { c } else { c.checked_add(1)? };
                if min_card <= 0 {
                    return Some(MonoGuardAst::Truth);
                }
                let k = usize::try_from(min_card).ok()?;
                return Some(MonoGuardAst::CardGe { slot, var, pred, min_card: k });
            }
            None
        }
        _ => None,
    }
}

fn match_set_or_filter(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<(usize, LocalId, Expr)> {
    let e = unwrap_tlc_eval(e);
    if let Some(SlotRef::Set(slot)) = layout.resolve_leaf_slot(ctx, e, aliases) {
        return Some((slot, DUMMY_MONO_LOCAL, Expr::new(ExprKind::Bool(true), e.span)));
    }
    if let ExprKind::SetFilter { bound, pred } = &*e.kind {
        let BoundVars::Many(ids) = &bound.vars else { return None };
        if ids.len() != 1 {
            return None;
        }
        let SlotRef::Set(slot) = layout.resolve_leaf_slot(ctx, &bound.set, aliases)? else { return None };
        return Some((slot, ids[0], pred.clone()));
    }
    None
}

fn match_card_of_set_or_filter(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<(usize, LocalId, Expr)> {
    let ExprKind::Builtin { op: B::Cardinality, args } = &*unwrap_tlc_eval(e).kind else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    match_set_or_filter(ctx, layout, &args[0], aliases)
}

/// Conservatively record every non-monotone `Set` slot read in `stripped_expr`,
/// reusing `action_dep`'s shared branch, `EXCEPT`, and `@`-scoped read analysis
/// while skipping ONLY the target LHS `S_l` (or `@`) of a verified `SetUnion`
/// update `S_l' = S_l \cup added` on slots whose `set_ops[l] == SetOp::Union`.
fn record_stripped_action_set_reads(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    stripped_expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    set_ops: &[SetOp],
    fp: &mut ActionFootprint,
) {
    record_action_reads_with_leaf_hook(ctx, layout, stripped_expr, aliases, fp, |slot, allow_at, rhs, br_aliases, fp, budget| {
        if let SlotRef::Set(l) = slot {
            if set_ops[l] == SetOp::Union {
                if let Some(added) = extract_static_set_union_added(ctx, layout, slot, allow_at, rhs, br_aliases) {
                    let slot_slice = [slot];
                    let at_scope = allow_at.then_some(&slot_slice[..]);
                    let mut ok = true;
                    for a in added {
                        ok &= record_expr_reads_scoped(ctx, layout, a, br_aliases, at_scope, fp, budget);
                    }
                    return Some(ok);
                }
            }
        }
        None
    });
}
