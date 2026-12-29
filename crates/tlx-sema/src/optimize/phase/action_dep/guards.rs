//! Short-circuit-safe leading [`GuardAtom`] extraction and conservative
//! guard-dependency queries (`guards_mutually_exclusive`, `effect_can_enable`,
//! `effect_can_disable`) for confluence, mover, and stubborn-POR passes.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::builtins::Builtin as B;
use crate::hir::*;

use super::super::domain::{atoms_mutually_comparable, Atom, Domain};
use super::super::{eval_const_atom, eval_const_exact_set, is_short_circuit_hoist_barrier, unwrap_tlc_eval, EvalCtx};
use super::effects::{ActionFootprint, SlotEffect};
use super::slots::{SlotLayout, SlotRef};

/// Cumulative work budget for leading-guard extraction (`CODE-15`).
pub(in crate::optimize::phase) const MAX_GUARD_WORK: usize = 256;
/// Maximum finite quantifier domain cardinality unrolled by guard/obs passes.
pub(in crate::optimize::phase) const MAX_QUANT_UNROLL: usize = 32;

/// Comparison operator for [`GuardAtom::NatCmp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::optimize::phase) enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Neq,
}

impl CmpOp {
    /// Flip operator when swapping operands (`a <op> b` <=> `b <flip(op)> a`).
    pub(in crate::optimize::phase) const fn flip(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
            Self::Eq => Self::Eq,
            Self::Neq => Self::Neq,
        }
    }

    /// Logical negation (`~(a <op> b)` <=> `a <negate(op)> b`).
    #[allow(dead_code)] // Stage-2 guard negation helper; exercised by `action_dep::tests`
    pub(in crate::optimize::phase) const fn negate(self) -> Self {
        match self {
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
            Self::Eq => Self::Neq,
            Self::Neq => Self::Eq,
        }
    }

    fn from_builtin(op: B) -> Option<Self> {
        match op {
            B::Lt => Some(Self::Lt),
            B::Le => Some(Self::Le),
            B::Gt => Some(Self::Gt),
            B::Ge => Some(Self::Ge),
            B::Eq => Some(Self::Eq),
            B::Neq => Some(Self::Neq),
            _ => None,
        }
    }
}

/// One leading short-circuit-safe guard predicate over a single leaf [`SlotRef`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) enum GuardAtom {
    PhaseEq { slot: usize, phase_idx: usize },
    PhaseNe { slot: usize, phase_idx: usize },
    PhaseIn { slot: usize, mask: u64 },
    NatCmp { slot: usize, op: CmpOp, bound: i32 },
    SetNonEmpty { slot: usize, tag_filter: Option<Atom> },
    SetMemTag { slot: usize, tag: Atom },
}

impl GuardAtom {
    /// The single leaf slot observed by this guard atom.
    pub(in crate::optimize::phase) fn slot(&self) -> SlotRef {
        match *self {
            Self::PhaseEq { slot, .. } | Self::PhaseNe { slot, .. } | Self::PhaseIn { slot, .. } => SlotRef::Phase(slot),
            Self::NatCmp { slot, .. } => SlotRef::Nat(slot),
            Self::SetNonEmpty { slot, .. } | Self::SetMemTag { slot, .. } => SlotRef::Set(slot),
        }
    }
}

// =========================================================================
// Leading Short-Circuiting Guard Extraction (Runtime-Error-Safe)
// =========================================================================

pub(in crate::optimize::phase) fn extract_leading_guards(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Vec<GuardAtom> {
    let mut budget = MAX_GUARD_WORK;
    extract_leading_guards_bounded(ctx, layout, expr, aliases, &mut budget)
}

pub(in crate::optimize::phase) fn extract_leading_guards_bounded(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    budget: &mut usize,
) -> Vec<GuardAtom> {
    let mut guards = Vec::new();
    extract_guards_rec(ctx, layout, expr, aliases, &mut guards, budget, 0);
    guards
}

fn push_unique(guards: &mut Vec<GuardAtom>, atom: GuardAtom) {
    if !guards.contains(&atom) {
        guards.push(atom);
    }
}

/// Returns `true` iff `expr` is guaranteed total (cannot raise a runtime
/// evaluation error on any reachable state), allowing subsequent conjuncts in an
/// `And` to also be inspected for leading guards.
fn extract_guards_rec(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    guards: &mut Vec<GuardAtom>,
    budget: &mut usize,
    depth: usize,
) -> bool {
    if depth >= 32 || *budget == 0 {
        return false;
    }
    *budget -= 1;
    let expr = unwrap_tlc_eval(expr);
    match &*expr.kind {
        ExprKind::And(es) => {
            for e in es {
                if !extract_guards_rec(ctx, layout, e, aliases, guards, budget, depth + 1) {
                    return false;
                }
            }
            true
        }
        ExprKind::Or(es) if !es.is_empty() => extract_or_guards(ctx, layout, es, aliases, guards, budget, depth),
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } if bounds.len() == 1 => {
            extract_forall_guards(ctx, layout, &bounds[0], body, aliases, guards, budget, depth)
        }
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body } if bounds.len() == 1 => {
            if let Some(atom) = match_exists_set_guard(ctx, layout, &bounds[0], body, aliases) {
                push_unique(guards, atom);
            }
            // `Quant` is a short-circuit hoist barrier; do not inspect conjuncts after it.
            false
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            if let Some((atom, total)) = match_negated_guard(ctx, layout, &args[0], aliases) {
                push_unique(guards, atom);
                return total;
            }
            is_total_guard_expr(ctx, layout, expr, aliases, budget, depth + 1)
        }
        ExprKind::Builtin { op: op @ (B::Eq | B::Neq | B::Lt | B::Le | B::Gt | B::Ge), args } if args.len() == 2 => {
            if let Some((atom, total)) = match_cmp_guard(ctx, layout, *op, &args[0], &args[1], aliases) {
                push_unique(guards, atom);
                return total;
            }
            is_total_guard_expr(ctx, layout, expr, aliases, budget, depth + 1)
        }
        ExprKind::Builtin { op: op @ (B::In | B::NotIn), args } if args.len() == 2 => {
            if let Some((atom, total)) = match_membership_guard(ctx, layout, *op, &args[0], &args[1], aliases) {
                push_unique(guards, atom);
                return total;
            }
            is_total_guard_expr(ctx, layout, expr, aliases, budget, depth + 1)
        }
        _ => is_total_guard_expr(ctx, layout, expr, aliases, budget, depth + 1),
    }
}

fn extract_or_guards(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    es: &[Expr],
    aliases: &BTreeMap<LocalId, Atom>,
    guards: &mut Vec<GuardAtom>,
    budget: &mut usize,
    depth: usize,
) -> bool {
    let mut subs: Vec<Vec<GuardAtom>> = Vec::with_capacity(es.len());
    let mut all_total = true;
    for e in es {
        let mut sub = Vec::new();
        let sub_total = extract_guards_rec(ctx, layout, e, aliases, &mut sub, budget, depth + 1);
        all_total &= sub_total;
        subs.push(sub);
    }
    let Some((first, rest)) = subs.split_first() else {
        return all_total;
    };
    let mut exact_phase_slots: BTreeSet<usize> = BTreeSet::new();
    for g in first {
        if rest.iter().all(|sub| sub.contains(g)) {
            if let GuardAtom::PhaseEq { slot, .. } = g {
                exact_phase_slots.insert(*slot);
            }
            push_unique(guards, g.clone());
        }
    }
    // If every disjunct constrains the same phase slot to a `PhaseEq`/`PhaseIn`
    // subset without agreeing on one exact phase, emit their union `PhaseIn` mask.
    for slot in 0..layout.phase_slot_count() {
        if exact_phase_slots.contains(&slot) {
            continue;
        }
        let mut union_mask = 0u64;
        let mut all_constrained = true;
        for sub in &subs {
            if let Some(m) = phase_slot_mask(sub, slot) {
                union_mask |= m;
            } else {
                all_constrained = false;
                break;
            }
        }
        if all_constrained && union_mask != 0 {
            push_unique(guards, GuardAtom::PhaseIn { slot, mask: union_mask });
        }
    }
    all_total
}

fn phase_slot_mask(guards: &[GuardAtom], target_slot: usize) -> Option<u64> {
    let mut mask: Option<u64> = None;
    for g in guards {
        let m = match *g {
            GuardAtom::PhaseEq { slot, phase_idx } if slot == target_slot => 1u64 << phase_idx,
            GuardAtom::PhaseIn { slot, mask } if slot == target_slot => mask,
            _ => continue,
        };
        mask = Some(mask.map_or(m, |prev| prev & m));
    }
    mask
}

#[allow(clippy::too_many_arguments)] // recursive forall guard unroller carries shared layout and budget
fn extract_forall_guards(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    b: &Bound,
    body: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    guards: &mut Vec<GuardAtom>,
    budget: &mut usize,
    depth: usize,
) -> bool {
    let BoundVars::Many(ids) = &b.vars else { return false };
    if ids.len() != 1 {
        return false;
    }
    let Some(set) = eval_const_exact_set(ctx, &b.set, aliases) else {
        return false;
    };
    if set.is_empty() || set.len() > MAX_QUANT_UNROLL || set.len() > *budget {
        return false;
    }
    let mut sub_guards = guards.clone();
    for atom in &set {
        let mut inner = aliases.clone();
        inner.insert(ids[0], atom.clone());
        if !extract_guards_rec(ctx, layout, body, &inner, &mut sub_guards, budget, depth + 1) {
            return false;
        }
    }
    *guards = sub_guards;
    true
}

fn match_negated_guard(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    inner: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<(GuardAtom, bool)> {
    let inner = unwrap_tlc_eval(inner);
    match &*inner.kind {
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            if let Some((atom, total)) = match_cmp_guard(ctx, layout, B::Neq, &args[0], &args[1], aliases) {
                return Some((atom, total));
            }
            None
        }
        ExprKind::Builtin { op: op @ (B::Neq | B::Lt | B::Le | B::Gt | B::Ge), args } if args.len() == 2 => {
            let flipped = match op {
                B::Neq => B::Eq,
                B::Lt => B::Ge,
                B::Le => B::Gt,
                B::Gt => B::Le,
                B::Ge => B::Lt,
                _ => unreachable!(),
            };
            let (atom, total) = match_cmp_guard(ctx, layout, flipped, &args[0], &args[1], aliases)?;
            // Preserve Stage-1 `confluence` eligibility: `~(pc /= "a")` must not
            // synthesize a `PhaseEq` guard where direct `pc = "a"` was required.
            if matches!(atom, GuardAtom::PhaseEq { .. }) {
                return None;
            }
            Some((atom, total))
        }
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            match_membership_guard(ctx, layout, B::NotIn, &args[0], &args[1], aliases)
        }
        ExprKind::Builtin { op: B::NotIn, args } if args.len() == 2 => {
            match_membership_guard(ctx, layout, B::In, &args[0], &args[1], aliases)
        }
        _ => None,
    }
}

fn match_cmp_guard(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    op: B,
    a: &Expr,
    b: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<(GuardAtom, bool)> {
    let cmp_op = CmpOp::from_builtin(op)?;
    // 1. Phase equality / inequality (`pc = "a"`, `"a" = pc`, `pc /= "a"`).
    if matches!(op, B::Eq | B::Neq) {
        for (lhs, rhs) in [(a, b), (b, a)] {
            if let Some(SlotRef::Phase(p)) = layout.resolve_leaf_slot(ctx, lhs, aliases) {
                if let Some(atom) = eval_const_atom(ctx, rhs, aliases) {
                    if let Some(idx) = layout.atom_index(p, &atom) {
                        let g = if op == B::Eq {
                            GuardAtom::PhaseEq { slot: p, phase_idx: idx }
                        } else {
                            GuardAtom::PhaseNe { slot: p, phase_idx: idx }
                        };
                        return Some((g, true));
                    }
                }
            }
        }
    }
    // 2. Nat comparison (`x < c`, `c < x`, `x >= c`, `x = c`, `x /= c`).
    for (lhs, rhs, eff_op) in [(a, b, cmp_op), (b, a, cmp_op.flip())] {
        if let Some(SlotRef::Nat(n)) = layout.resolve_leaf_slot(ctx, lhs, aliases) {
            if let Some(Atom::Num(c)) = eval_const_atom(ctx, rhs, aliases) {
                if let Ok(bound) = i32::try_from(c) {
                    return Some((GuardAtom::NatCmp { slot: n, op: eff_op, bound }, true));
                }
            }
        }
    }
    // 3. Set non-emptiness (`S /= {}`, `{} /= S`, `{ m \in S : m.type = t } /= {}`).
    if op == B::Neq {
        for (lhs, rhs) in [(a, b), (b, a)] {
            if is_empty_set_literal(rhs) {
                if let Some((slot, tag_filter, total)) = match_set_or_filtered_set(ctx, layout, lhs, aliases) {
                    return Some((GuardAtom::SetNonEmpty { slot, tag_filter }, total));
                }
            }
        }
    }
    // 4. Cardinality non-emptiness (`Cardinality(S) > 0`, `Cardinality(S) >= 1`, `Cardinality(S) /= 0`, reversed).
    for (lhs, rhs, eff_op) in [(a, b, cmp_op), (b, a, cmp_op.flip())] {
        if let ExprKind::Builtin { op: B::Cardinality, args } = &*unwrap_tlc_eval(lhs).kind {
            if args.len() == 1 {
                if let Some(Atom::Num(c)) = eval_const_atom(ctx, rhs, aliases) {
                    let implies_nonempty = matches!((eff_op, c), (CmpOp::Gt, 0) | (CmpOp::Ge, 1..) | (CmpOp::Neq, 0) | (CmpOp::Eq, 1..));
                    if implies_nonempty {
                        if let Some((slot, tag_filter, _)) = match_set_or_filtered_set(ctx, layout, &args[0], aliases) {
                            // `Cardinality` fails on infinite sets, so treat as a barrier for later conjuncts.
                            return Some((GuardAtom::SetNonEmpty { slot, tag_filter }, false));
                        }
                    }
                }
            }
        }
    }
    None
}

fn match_membership_guard(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    op: B,
    lhs: &Expr,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<(GuardAtom, bool)> {
    // 1. Phase set membership (`pc \in S`, `pc \notin S`).
    if let Some(SlotRef::Phase(p)) = layout.resolve_leaf_slot(ctx, lhs, aliases) {
        if let Some(set) = eval_const_exact_set(ctx, rhs, aliases) {
            let mut u: BTreeSet<Atom> = layout.phase_domains[p].iter().cloned().collect();
            u.extend(set.iter().cloned());
            if atoms_mutually_comparable(&u) {
                let mut mask = 0u64;
                for (idx, atom) in layout.phase_domains[p].iter().enumerate() {
                    let in_set = set.contains(atom);
                    if (op == B::In && in_set) || (op == B::NotIn && !in_set) {
                        mask |= 1u64 << idx;
                    }
                }
                return Some((GuardAtom::PhaseIn { slot: p, mask }, true));
            }
        }
    }
    // 2. Positive tagged-record membership (`[type |-> "1a", ...] \in msgs`).
    //    TLC evaluates the entire LHS record before testing membership in `msgs`,
    //    so publish `SetMemTag` ONLY when every record field expression is proved
    //    total and the constructed record is mutually comparable with every
    //    element shape of `msgs` (preventing a false guard from skipping errors).
    if op == B::In {
        if let Some(SlotRef::Set(s)) = layout.resolve_leaf_slot(ctx, rhs, aliases) {
            let lhs = unwrap_tlc_eval(lhs);
            if let ExprKind::Record(fields) = &*lhs.kind {
                if let Some((_, val)) = fields.iter().find(|(k, _)| k.as_ref() == "type") {
                    if let Some(tag) = eval_const_atom(ctx, val, aliases) {
                        if let Some(rec_dom) = value_expr_domain_if_total(ctx, layout, lhs, aliases, 0) {
                            if set_slot_record_comparable(layout, s, &rec_dom) {
                                return Some((GuardAtom::SetMemTag { slot: s, tag }, false));
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

fn match_exists_set_guard(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    b: &Bound,
    body: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<GuardAtom> {
    let BoundVars::Many(ids) = &b.vars else { return None };
    if ids.len() != 1 {
        return None;
    }
    let SlotRef::Set(slot) = layout.resolve_leaf_slot(ctx, &b.set, aliases)? else {
        return None;
    };
    let mut inner = aliases.clone();
    inner.remove(&ids[0]);
    if let Some(tag) = leading_record_type_eq(ctx, ids[0], body, &inner) {
        if set_slot_type_field_total(layout, slot, &tag) {
            return Some(GuardAtom::SetMemTag { slot, tag });
        }
    }
    // When `slot` is empty (`SetNonEmpty` false), `\E m \in {} : body` runs zero
    // iterations and evaluates to `FALSE` without error.
    Some(GuardAtom::SetNonEmpty { slot, tag_filter: None })
}

fn is_empty_set_literal(e: &Expr) -> bool {
    matches!(&*unwrap_tlc_eval(e).kind, ExprKind::SetEnum(es) if es.is_empty())
}

fn match_set_or_filtered_set(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<(usize, Option<Atom>, bool)> {
    let e = unwrap_tlc_eval(e);
    if let Some(SlotRef::Set(slot)) = layout.resolve_leaf_slot(ctx, e, aliases) {
        return Some((slot, None, true));
    }
    if let ExprKind::SetFilter { bound, pred } = &*e.kind {
        let BoundVars::Many(ids) = &bound.vars else { return None };
        if ids.len() != 1 {
            return None;
        }
        let SlotRef::Set(slot) = layout.resolve_leaf_slot(ctx, &bound.set, aliases)? else {
            return None;
        };
        let mut inner = aliases.clone();
        inner.remove(&ids[0]);
        let raw_tag = leading_record_type_eq(ctx, ids[0], pred, &inner);
        let safe_tag = raw_tag.filter(|t| set_slot_type_field_total(layout, slot, t));
        let is_simple_type_eq = safe_tag.as_ref().is_some_and(|t| is_exact_record_type_eq(ctx, ids[0], pred, &inner, t));
        return Some((slot, safe_tag, is_simple_type_eq));
    }
    None
}

fn leading_record_type_eq(ctx: EvalCtx<'_>, elem_lid: LocalId, pred: &Expr, aliases: &BTreeMap<LocalId, Atom>) -> Option<Atom> {
    let pred = unwrap_tlc_eval(pred);
    match &*pred.kind {
        ExprKind::And(es) => es.first().and_then(|first| leading_record_type_eq(ctx, elem_lid, first, aliases)),
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                if is_local_type_field(lhs, elem_lid) {
                    if let Some(atom) = eval_const_atom(ctx, rhs, aliases) {
                        return Some(atom);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn is_exact_record_type_eq(ctx: EvalCtx<'_>, elem_lid: LocalId, pred: &Expr, aliases: &BTreeMap<LocalId, Atom>, expected: &Atom) -> bool {
    let pred = unwrap_tlc_eval(pred);
    let ExprKind::Builtin { op: B::Eq, args } = &*pred.kind else { return false };
    if args.len() != 2 {
        return false;
    }
    for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
        if is_local_type_field(lhs, elem_lid) && eval_const_atom(ctx, rhs, aliases).as_ref() == Some(expected) {
            return true;
        }
    }
    false
}

fn is_local_type_field(e: &Expr, elem_lid: LocalId) -> bool {
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::Field { record, field } => {
            field.as_ref() == "type" && matches!(&*unwrap_tlc_eval(record).kind, ExprKind::Local(l) if *l == elem_lid)
        }
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            matches!(&*unwrap_tlc_eval(func).kind, ExprKind::Local(l) if *l == elem_lid)
                && matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Str(s) if s.as_ref() == "type")
        }
        _ => false,
    }
}

fn set_slot_type_field_total(layout: &SlotLayout, slot: usize, tag: &Atom) -> bool {
    let Some(Domain::Set(elem)) = layout.set_domains.get(slot) else {
        return false;
    };
    match elem.as_ref() {
        Domain::Bottom => true,
        Domain::Record(fs) => record_type_field_comparable(fs, tag),
        Domain::Records(rs) => rs.iter().all(|fs| record_type_field_comparable(fs, tag)),
        _ => false,
    }
}

fn record_type_field_comparable(fs: &BTreeMap<Arc<str>, Domain>, tag: &Atom) -> bool {
    let Some(Domain::Atoms(atoms)) = fs.get("type") else {
        return false;
    };
    let mut u = atoms.clone();
    u.insert(tag.clone());
    atoms_mutually_comparable(&u)
}

/// Infer a conservative [`Domain`] for `e` ONLY when evaluating `e` is proved
/// guaranteed total on every reachable state (no partial ops such as `Head`,
/// `Div`, `Mod`, dynamic indexing, or overflowing arithmetic).
fn value_expr_domain_if_total(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    depth: usize,
) -> Option<Domain> {
    if depth >= 16 {
        return None;
    }
    let e = unwrap_tlc_eval(e);
    if let Some(a) = eval_const_atom(ctx, e, aliases) {
        return Some(Domain::Atoms(BTreeSet::from([a])));
    }
    if let Some(slot) = layout.resolve_leaf_slot(ctx, e, aliases) {
        return match slot {
            SlotRef::Phase(p) => Some(Domain::Atoms(layout.phase_domains[p].iter().cloned().collect())),
            SlotRef::Nat(_) => Some(Domain::Integer(0)),
            SlotRef::Set(s) => layout.set_domains.get(s).cloned(),
            SlotRef::Data(_) => None,
        };
    }
    if let ExprKind::Record(fields) = &*e.kind {
        let mut map = BTreeMap::new();
        for (k, v) in fields {
            let dom = value_expr_domain_if_total(ctx, layout, v, aliases, depth + 1)?;
            map.insert(k.clone(), dom);
        }
        return Some(Domain::Record(map));
    }
    None
}

fn set_slot_record_comparable(layout: &SlotLayout, slot: usize, rec_dom: &Domain) -> bool {
    let Some(Domain::Set(elem)) = layout.set_domains.get(slot) else {
        return false;
    };
    domains_mutually_comparable(rec_dom, elem)
}

fn domains_mutually_comparable(a: &Domain, b: &Domain) -> bool {
    match (a, b) {
        (Domain::Bottom, _) | (_, Domain::Bottom) => true,
        (Domain::Atoms(xs), Domain::Atoms(ys)) => {
            let u: BTreeSet<Atom> = xs.union(ys).cloned().collect();
            atoms_mutually_comparable(&u)
        }
        (Domain::Integer(_), x) | (x, Domain::Integer(_)) => x.integer_min().is_some(),
        (Domain::Record(fa), Domain::Record(fb)) => {
            // In TLC, records with distinct field-name sets compare unequal
            // immediately without comparing field values.
            fa.keys().ne(fb.keys()) || fa.iter().all(|(k, va)| domains_mutually_comparable(va, &fb[k]))
        }
        (Domain::Record(fa), Domain::Records(rs)) | (Domain::Records(rs), Domain::Record(fa)) => {
            rs.iter().all(|fb| fa.keys().ne(fb.keys()) || fa.iter().all(|(k, va)| domains_mutually_comparable(va, &fb[k])))
        }
        (Domain::Set(ea), Domain::Set(eb)) => domains_mutually_comparable(ea, eb),
        _ => false,
    }
}

/// Conservative check that a guard predicate cannot raise a runtime error on any
/// reachable state (used strictly to decide whether a later conjunct is still a
/// leading short-circuiting guard).
fn is_total_guard_expr(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    budget: &mut usize,
    depth: usize,
) -> bool {
    if depth >= 32 || *budget == 0 {
        return false;
    }
    *budget -= 1;
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::Bool(_) => true,
        ExprKind::And(es) | ExprKind::Or(es) => es.iter().all(|x| is_total_guard_expr(ctx, layout, x, aliases, budget, depth + 1)),
        _ if is_short_circuit_hoist_barrier(e) => false,
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => is_total_guard_expr(ctx, layout, &args[0], aliases, budget, depth + 1),
        ExprKind::Builtin { op: B::Eq | B::Neq, args } if args.len() == 2 => {
            for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                if let Some(SlotRef::Phase(p)) = layout.resolve_leaf_slot(ctx, lhs, aliases) {
                    if let Some(atom) = eval_const_atom(ctx, rhs, aliases) {
                        let mut u: BTreeSet<Atom> = layout.phase_domains[p].iter().cloned().collect();
                        u.insert(atom);
                        if atoms_mutually_comparable(&u) {
                            return true;
                        }
                    }
                }
                if let Some(SlotRef::Nat(_)) = layout.resolve_leaf_slot(ctx, lhs, aliases) {
                    if matches!(eval_const_atom(ctx, rhs, aliases), Some(Atom::Num(_))) {
                        return true;
                    }
                }
                if let Some(SlotRef::Set(_)) = layout.resolve_leaf_slot(ctx, lhs, aliases) {
                    if is_empty_set_literal(rhs) {
                        return true;
                    }
                }
            }
            false
        }
        ExprKind::Builtin { op: B::Lt | B::Le | B::Gt | B::Ge, args } if args.len() == 2 => {
            let is_int_term = |x: &Expr| {
                matches!(layout.resolve_leaf_slot(ctx, x, aliases), Some(SlotRef::Nat(_)))
                    || matches!(eval_const_atom(ctx, x, aliases), Some(Atom::Num(_)))
            };
            is_int_term(&args[0]) && is_int_term(&args[1])
        }
        ExprKind::Builtin { op: B::In | B::NotIn, args } if args.len() == 2 => {
            if let Some(SlotRef::Phase(p)) = layout.resolve_leaf_slot(ctx, &args[0], aliases) {
                if let Some(set) = eval_const_exact_set(ctx, &args[1], aliases) {
                    let mut u: BTreeSet<Atom> = layout.phase_domains[p].iter().cloned().collect();
                    u.extend(set);
                    return atoms_mutually_comparable(&u);
                }
            }
            false
        }
        _ => {
            // Boolean-valued phase slot used directly as a predicate (e.g., `hungry[self]`).
            if let Some(SlotRef::Phase(p)) = layout.resolve_leaf_slot(ctx, e, aliases) {
                return layout.phase_domains[p].iter().all(|a| matches!(a, Atom::Bool(_)));
            }
            false
        }
    }
}

// =========================================================================
// Guard Dependency Queries (Mutex / NES / NDS)
// =========================================================================

/// Returns `true` when `g1` and `g2` cannot both hold simultaneously in any
/// reachable state.
pub(in crate::optimize::phase) fn guards_mutually_exclusive(g1: &[GuardAtom], g2: &[GuardAtom]) -> bool {
    let mut phase_allowed: BTreeMap<usize, Option<u64>> = BTreeMap::new();
    let mut phase_forbidden: BTreeMap<usize, u64> = BTreeMap::new();
    let mut nat_bounds: BTreeMap<usize, (i64, i64, BTreeSet<i64>)> = BTreeMap::new();

    for g in g1.iter().chain(g2.iter()) {
        match *g {
            GuardAtom::PhaseEq { slot, phase_idx } => {
                let bit = 1u64 << phase_idx;
                let entry = phase_allowed.entry(slot).or_insert(None);
                *entry = Some(entry.unwrap_or(u64::MAX) & bit);
            }
            GuardAtom::PhaseIn { slot, mask } => {
                let entry = phase_allowed.entry(slot).or_insert(None);
                *entry = Some(entry.unwrap_or(u64::MAX) & mask);
            }
            GuardAtom::PhaseNe { slot, phase_idx } => {
                *phase_forbidden.entry(slot).or_insert(0) |= 1u64 << phase_idx;
            }
            GuardAtom::NatCmp { slot, op, bound } => {
                let b = i64::from(bound);
                let (lo, hi, excl) = nat_bounds.entry(slot).or_insert_with(|| (0, i64::MAX, BTreeSet::new()));
                match op {
                    CmpOp::Lt => *hi = (*hi).min(b - 1),
                    CmpOp::Le => *hi = (*hi).min(b),
                    CmpOp::Gt => *lo = (*lo).max(b + 1),
                    CmpOp::Ge => *lo = (*lo).max(b),
                    CmpOp::Eq => {
                        *lo = (*lo).max(b);
                        *hi = (*hi).min(b);
                    }
                    CmpOp::Neq => {
                        excl.insert(b);
                    }
                }
            }
            GuardAtom::SetNonEmpty { .. } | GuardAtom::SetMemTag { .. } => {}
        }
    }

    for (slot, allowed) in phase_allowed {
        if let Some(a) = allowed {
            let forb = phase_forbidden.get(&slot).copied().unwrap_or(0);
            if (a & !forb) == 0 {
                return true;
            }
        }
    }
    for (lo, hi, excl) in nat_bounds.values() {
        if lo > hi || (lo == hi && excl.contains(lo)) {
            return true;
        }
    }
    false
}

/// Conservative Necessary Enabling Set (NES) query: returns `false` only when
/// `writer` can never turn `guard` from `false` in the pre-state to `true` in
/// the post-state.
#[allow(dead_code)] // Stage-2 NES stubborn-POR query; exercised by `action_dep::tests`
pub(in crate::optimize::phase) fn effect_can_enable(guard: &GuardAtom, writer: &ActionFootprint) -> bool {
    let eff = writer.effect(guard.slot());
    match eff {
        SlotEffect::Unchanged => false,
        SlotEffect::Assign | SlotEffect::OpaqueWrite => true,
        SlotEffect::NatDelta { min_delta, max_delta } => match *guard {
            GuardAtom::NatCmp { op, .. } => match op {
                CmpOp::Gt | CmpOp::Ge => *max_delta > 0,
                CmpOp::Lt | CmpOp::Le => *min_delta < 0,
                CmpOp::Eq | CmpOp::Neq => *min_delta != 0 || *max_delta != 0,
            },
            _ => true,
        },
        SlotEffect::NatMonotone => match *guard {
            GuardAtom::NatCmp { op, .. } => match op {
                CmpOp::Lt | CmpOp::Le => false,
                CmpOp::Gt | CmpOp::Ge | CmpOp::Eq | CmpOp::Neq => true,
            },
            _ => true,
        },
        SlotEffect::FuncDomGrow { .. } => true,
        SlotEffect::SetUnion { added_record_type_tags } => match guard {
            GuardAtom::SetNonEmpty { tag_filter: None, .. } => !added_record_type_tags.as_ref().is_some_and(BTreeSet::is_empty),
            GuardAtom::SetNonEmpty { tag_filter: Some(tag), .. } | GuardAtom::SetMemTag { tag, .. } => {
                added_record_type_tags.as_ref().is_none_or(|tags| tags.contains(tag))
            }
            _ => true,
        },
    }
}

/// Conservative Necessary Disabling Set (NDS) / Right-Mover query: returns
/// `false` only when `writer` can never turn `guard` from `true` in the
/// pre-state to `false` in the post-state.
#[allow(dead_code)] // Stage-2 NDS / right-mover query; exercised by `action_dep::tests`
pub(in crate::optimize::phase) fn effect_can_disable(guard: &GuardAtom, writer: &ActionFootprint) -> bool {
    let eff = writer.effect(guard.slot());
    match eff {
        SlotEffect::Unchanged => false,
        SlotEffect::Assign | SlotEffect::OpaqueWrite => true,
        SlotEffect::NatDelta { min_delta, max_delta } => match *guard {
            GuardAtom::NatCmp { op, .. } => match op {
                CmpOp::Gt | CmpOp::Ge => *min_delta < 0,
                CmpOp::Lt | CmpOp::Le => *max_delta > 0,
                CmpOp::Eq | CmpOp::Neq => *min_delta != 0 || *max_delta != 0,
            },
            _ => true,
        },
        SlotEffect::NatMonotone => match *guard {
            GuardAtom::NatCmp { op, .. } => match op {
                CmpOp::Gt | CmpOp::Ge => false,
                CmpOp::Lt | CmpOp::Le | CmpOp::Eq | CmpOp::Neq => true,
            },
            _ => true,
        },
        SlotEffect::FuncDomGrow { .. } => true,
        SlotEffect::SetUnion { .. } => !matches!(guard, GuardAtom::SetNonEmpty { .. } | GuardAtom::SetMemTag { .. }),
    }
}
