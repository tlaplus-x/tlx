//! Conservative HIR read/write footprint and leading short-circuiting guard
//! analysis for tau-confluence.
//!
//! Every sibling action in `Next` — not just tau candidates — is analyzed here,
//! and observation fallback reuses [`record_expr_reads`]. Any unsupported or
//! dynamic construct must fail closed (over-approximating reads and writes, or
//! dropping guards) so commutativity and observation obligations remain sound.

use std::collections::{BTreeMap, BTreeSet};

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::{visit, Program};

use super::super::domain::{atoms_mutually_comparable, Atom};
use super::super::{
    collect_unchanged_vars, eval_const_atom, eval_const_exact_set, ordinary_unchanged, split_aliased_branches, unwrap_tlc_eval, variable,
    EvalCtx,
};
use super::layout::{ActionRw, NatRange, SlotLayout, SlotRef, VarSlots};

const MAX_READ_WORK: usize = 4096;
pub(super) const MAX_GUARD_WORK: usize = 256;
pub(super) const MAX_QUANT_UNROLL: usize = 32;

/// Resolve an expression that reads a single slot (`Var(v)` or `Var(v)[const_key]`,
/// or when `allow_prime` is true, also `v'` or `v'[const_key]`).
pub(super) fn resolve_slot_read_ex(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    allow_prime: bool,
) -> Option<SlotRef> {
    let e = unwrap_tlc_eval(e);
    let inner = match &*e.kind {
        ExprKind::Builtin { op: B::Prime, args } if allow_prime && args.len() == 1 => unwrap_tlc_eval(&args[0]),
        _ => e,
    };
    match &*inner.kind {
        ExprKind::Var(v) => match &layout.var_slots[v.idx()] {
            VarSlots::Scalar(s) => Some(*s),
            VarSlots::Map(_) => None,
        },
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            let func_u = unwrap_tlc_eval(func);
            let target = match &*func_u.kind {
                ExprKind::Var(v) => Some(*v),
                ExprKind::Builtin { op: B::Prime, args: pa } if allow_prime && pa.len() == 1 => {
                    if let ExprKind::Var(v) = &*unwrap_tlc_eval(&pa[0]).kind {
                        Some(*v)
                    } else {
                        None
                    }
                }
                _ => None,
            }?;
            let VarSlots::Map(map) = &layout.var_slots[target.idx()] else { return None };
            let k = eval_const_atom(ctx, &args[0], aliases)?;
            map.get(&k).copied()
        }
        _ => None,
    }
}

/// Resolve an expression that reads a single unprimed slot (`Var(v)` or `Var(v)[const_key]`).
pub(super) fn resolve_slot_read(ctx: EvalCtx<'_>, layout: &SlotLayout, e: &Expr, aliases: &BTreeMap<LocalId, Atom>) -> Option<SlotRef> {
    resolve_slot_read_ex(ctx, layout, e, aliases, false)
}

// =========================================================================
// Conservative Read/Write Extraction
// =========================================================================

pub(super) fn collect_action_rw(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> ActionRw {
    let mut rw = ActionRw::empty(layout);
    let mut branches = Vec::new();
    if split_aliased_branches(expr, aliases, 0, &mut branches).is_none() || branches.is_empty() {
        // Conservative fallback: every variable read if mentioned, every variable written.
        record_expr_reads(ctx, layout, expr, aliases, &mut rw);
        for v in 0..program.vars.len() {
            rw.mark_all_write(layout, VarId(v as u32));
        }
        return rw;
    }

    let mut branch_writes: Vec<BTreeSet<SlotRef>> = Vec::with_capacity(branches.len());
    for branch in &branches {
        for r in &branch.extra_reads {
            record_expr_reads(ctx, layout, r, &branch.aliases, &mut rw);
        }
        // `frame_writes[v] = Some(slots)` means at least one explicit frame binding
        // (`UNCHANGED v`, `v' = v`, or `v' = [v EXCEPT ![const_k] = ...]`) was seen
        // on this branch, bounding which slots of `v` can change. `None` means no
        // frame binding was seen (or a whole-var write was seen), so all slots of `v`
        // are conservatively marked written.
        let mut frame_writes: Vec<Option<BTreeSet<SlotRef>>> = vec![None; program.vars.len()];
        let mut whole_write = vec![false; program.vars.len()];

        for term in &branch.terms {
            analyze_rw_term(ctx, layout, term, &branch.aliases, &mut rw, &mut frame_writes, &mut whole_write);
        }

        let mut this_writes = BTreeSet::new();
        for v in 0..program.vars.len() {
            let vid = VarId(v as u32);
            if whole_write[v] {
                for s in layout.all_slots_of(vid) {
                    rw.mark_write(s);
                    this_writes.insert(s);
                }
            } else if let Some(slots) = &frame_writes[v] {
                for &s in slots {
                    rw.mark_write(s);
                    this_writes.insert(s);
                }
            } else {
                // Unconstrained primed variable in TLA+ can change arbitrarily.
                for s in layout.all_slots_of(vid) {
                    rw.mark_write(s);
                    this_writes.insert(s);
                }
            }
        }
        branch_writes.push(this_writes);
    }
    // If an action writes slot `s` on some branch and preserves `s` unchanged on
    // another branch, the post-state value of `s` depends on the pre-state value
    // of `s`, so `s` must also be recorded as read.
    if branch_writes.len() > 1 {
        let union_writes: BTreeSet<SlotRef> = branch_writes.iter().flat_map(|bs| bs.iter().copied()).collect();
        for s in union_writes {
            if branch_writes.iter().any(|bs| !bs.contains(&s)) {
                rw.mark_read(s);
            }
        }
    }
    rw
}

fn analyze_rw_term(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    term: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &mut ActionRw,
    frame_writes: &mut [Option<BTreeSet<SlotRef>>],
    whole_write: &mut [bool],
) {
    let term = unwrap_tlc_eval(term);
    if let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind {
        if args.len() == 1 && ordinary_unchanged(&args[0]) {
            let mut vars = Vec::new();
            collect_unchanged_vars(&args[0], &mut vars);
            for v in vars {
                frame_writes[v.idx()].get_or_insert_with(BTreeSet::new);
            }
            return;
        }
    }
    if let ExprKind::Builtin { op: B::Eq, args } = &*term.kind {
        if args.len() == 2 {
            let target = match (variable(&args[0], true), variable(&args[1], true)) {
                (Some(v), None) => Some((v, &args[1])),
                (None, Some(v)) => Some((v, &args[0])),
                _ => None,
            };
            if let Some((v, rhs)) = target {
                let rhs = unwrap_tlc_eval(rhs);
                // `v' = v` is equivalent to `UNCHANGED v`.
                if matches!(&*rhs.kind, ExprKind::Var(rv) if *rv == v) {
                    frame_writes[v.idx()].get_or_insert_with(BTreeSet::new);
                    return;
                }
                // `v' = [v EXCEPT ![k] = val, ...]` on an expanded map variable.
                if let ExprKind::Except { base, updates } = &*rhs.kind {
                    if matches!(&*unwrap_tlc_eval(base).kind, ExprKind::Var(bv) if *bv == v) {
                        if let VarSlots::Map(map) = &layout.var_slots[v.idx()] {
                            analyze_except_rw(ctx, layout, v, map, updates, aliases, rw, frame_writes, whole_write);
                            return;
                        }
                    }
                }
                // General `v' = rhs`.
                record_expr_reads(ctx, layout, rhs, aliases, rw);
                whole_write[v.idx()] = true;
                return;
            }
        }
    }
    // Any other term (guards, `v' \in S`, `v'[k] = ...`, etc.): record all slot reads.
    record_expr_reads(ctx, layout, term, aliases, rw);
}

#[allow(clippy::too_many_arguments)] // passes per-branch RW accumulators directly
fn analyze_except_rw(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    v: VarId,
    map: &BTreeMap<Atom, SlotRef>,
    updates: &[(Vec<ExceptKey>, Expr)],
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &mut ActionRw,
    frame_writes: &mut [Option<BTreeSet<SlotRef>>],
    whole_write: &mut [bool],
) {
    let mut ok = true;
    let mut touched = BTreeSet::new();
    for (path, val) in updates {
        record_expr_reads(ctx, layout, val, aliases, rw);
        // Always record reads from every index in the update path,
        // even when the outer key is unresolved or multi-dimensional.
        for pk in path {
            if let ExceptKey::Index(ixs) = pk {
                for ix in ixs {
                    record_expr_reads(ctx, layout, ix, aliases, rw);
                }
            }
        }
        match path.first() {
            Some(ExceptKey::Index(ixs)) if ixs.len() == 1 => {
                if let Some(k) = eval_const_atom(ctx, &ixs[0], aliases) {
                    if let Some(&slot) = map.get(&k) {
                        touched.insert(slot);
                        if path.len() > 1 {
                            // Sub-field/sub-index EXCEPT reads old value at `k`.
                            rw.mark_read(slot);
                        }
                        continue;
                    }
                }
                ok = false;
            }
            _ => {
                ok = false;
            }
        }
    }
    if ok {
        frame_writes[v.idx()].get_or_insert_with(BTreeSet::new).extend(touched);
    } else {
        rw.mark_all_read(layout, v);
        whole_write[v.idx()] = true;
    }
}

/// Conservatively record every slot that evaluating `e` may read.
/// Shared by both action footprint extraction and invariant observation fallback.
pub(super) fn record_expr_reads(ctx: EvalCtx<'_>, layout: &SlotLayout, e: &Expr, aliases: &BTreeMap<LocalId, Atom>, rw: &mut ActionRw) {
    let mut budget = MAX_READ_WORK;
    record_expr_reads_rec(ctx, layout, e, aliases, rw, &mut budget, 0);
}

fn record_expr_reads_rec(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &mut ActionRw,
    budget: &mut usize,
    depth: usize,
) {
    if depth >= 128 || *budget == 0 {
        // Conservative fail-closed on deep or oversized trees: mark every slot read.
        rw.reads_phase.fill(true);
        rw.reads_data.fill(true);
        rw.reads_nat.fill(true);
        rw.reads_set.fill(true);
        return;
    }
    *budget -= 1;
    match &*e.kind {
        ExprKind::Var(v) => {
            rw.mark_all_read(layout, *v);
        }
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            // Recognize both `v[k]` and `v'[k]` (for primed reads in sibling actions).
            let target_var = match &*unwrap_tlc_eval(func).kind {
                ExprKind::Var(v) => Some(*v),
                ExprKind::Builtin { op: B::Prime, args: pa } if pa.len() == 1 => {
                    if let ExprKind::Var(v) = &*unwrap_tlc_eval(&pa[0]).kind {
                        Some(*v)
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some(v) = target_var {
                if let VarSlots::Map(map) = &layout.var_slots[v.idx()] {
                    if let Some(k) = eval_const_atom(ctx, &args[0], aliases) {
                        if let Some(&slot) = map.get(&k) {
                            rw.mark_read(slot);
                            return;
                        }
                    }
                }
            }
            record_expr_reads_rec(ctx, layout, func, aliases, rw, budget, depth + 1);
            record_expr_reads_rec(ctx, layout, &args[0], aliases, rw, budget, depth + 1);
        }
        ExprKind::Quant { bounds, body, .. } | ExprKind::FnConstruct { bounds, body } => {
            let mut inner = aliases.clone();
            for b in bounds {
                record_expr_reads_rec(ctx, layout, &b.set, &inner, rw, budget, depth + 1);
                for &lid in b.vars.locals() {
                    inner.remove(&lid);
                }
            }
            record_expr_reads_rec(ctx, layout, body, &inner, rw, budget, depth + 1);
        }
        ExprKind::SetMap { expr, bounds } => {
            let mut inner = aliases.clone();
            for b in bounds {
                record_expr_reads_rec(ctx, layout, &b.set, &inner, rw, budget, depth + 1);
                for &lid in b.vars.locals() {
                    inner.remove(&lid);
                }
            }
            record_expr_reads_rec(ctx, layout, expr, &inner, rw, budget, depth + 1);
        }
        ExprKind::SetFilter { bound, pred } => {
            record_expr_reads_rec(ctx, layout, &bound.set, aliases, rw, budget, depth + 1);
            let mut inner = aliases.clone();
            for &lid in bound.vars.locals() {
                inner.remove(&lid);
            }
            record_expr_reads_rec(ctx, layout, pred, &inner, rw, budget, depth + 1);
        }
        ExprKind::Choose { vars, set, body } => {
            if let Some(s) = set {
                record_expr_reads_rec(ctx, layout, s, aliases, rw, budget, depth + 1);
            }
            let mut inner = aliases.clone();
            for &lid in vars.locals() {
                inner.remove(&lid);
            }
            record_expr_reads_rec(ctx, layout, body, &inner, rw, budget, depth + 1);
        }
        _ => {
            visit::children(e, &mut |c| record_expr_reads_rec(ctx, layout, c, aliases, rw, budget, depth + 1));
        }
    }
}

// =========================================================================
// Leading Short-Circuiting Guard Extraction (Runtime-Error-Safe)
// =========================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct LeadingGuards {
    pub phase: Vec<Option<usize>>,
    pub nat: Vec<NatRange>,
    pub set: Vec<NatRange>,
}

impl LeadingGuards {
    fn empty(layout: &SlotLayout) -> Self {
        Self {
            phase: vec![None; layout.phase_slot_count()],
            nat: vec![NatRange::ANY; layout.nat_count],
            set: vec![NatRange::ANY; layout.set_count],
        }
    }

    fn merge_and(&mut self, other: &Self) {
        for (a, b) in self.phase.iter_mut().zip(&other.phase) {
            if a.is_none() {
                *a = *b;
            }
        }
        for (a, b) in self.nat.iter_mut().zip(&other.nat) {
            *a = a.intersect(*b);
        }
        for (a, b) in self.set.iter_mut().zip(&other.set) {
            *a = a.intersect(*b);
        }
    }

    fn merge_or(&mut self, other: &Self) {
        for (a, b) in self.phase.iter_mut().zip(&other.phase) {
            if *a != *b {
                *a = None;
            }
        }
        for (a, b) in self.nat.iter_mut().zip(&other.nat) {
            *a = a.union(*b);
        }
        for (a, b) in self.set.iter_mut().zip(&other.set) {
            *a = a.union(*b);
        }
    }

    fn apply_range(&mut self, slot: SlotRef, range: NatRange) {
        match slot {
            SlotRef::Nat(k) => self.nat[k] = self.nat[k].intersect(range),
            SlotRef::Set(c) => self.set[c] = self.set[c].intersect(range),
            SlotRef::Phase(_) | SlotRef::Data(_) => {}
        }
    }
}

pub(super) fn extract_leading_guards(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> LeadingGuards {
    let mut budget = MAX_GUARD_WORK;
    extract_leading_guards_bounded(ctx, layout, expr, aliases, &mut budget)
}

pub(super) fn extract_leading_guards_bounded(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    budget: &mut usize,
) -> LeadingGuards {
    let mut guards = LeadingGuards::empty(layout);
    extract_leading_guards_rec(ctx, layout, expr, aliases, &mut guards, budget, 0);
    guards
}

/// Returns `true` if `expr` is guaranteed total (cannot raise a runtime evaluation
/// error on any reachable state), allowing subsequent conjuncts in an `And` to also
/// be inspected for leading guards. Bounded cumulatively by `budget` across all
/// recursive calls and quantifier unrolls (`CODE-15`); on exhaustion, returns
/// `false` so unproved guard deductions are discarded.
fn extract_leading_guards_rec(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    guards: &mut LeadingGuards,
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
                if !extract_leading_guards_rec(ctx, layout, e, aliases, guards, budget, depth + 1) {
                    return false;
                }
            }
            true
        }
        ExprKind::Or(es) if !es.is_empty() => {
            let mut acc: Option<LeadingGuards> = None;
            let mut all_total = true;
            for e in es {
                let mut sub = LeadingGuards::empty(layout);
                let sub_total = extract_leading_guards_rec(ctx, layout, e, aliases, &mut sub, budget, depth + 1);
                all_total &= sub_total;
                match &mut acc {
                    None => acc = Some(sub),
                    Some(prev) => prev.merge_or(&sub),
                }
            }
            if let Some(merged) = acc {
                guards.merge_and(&merged);
            }
            all_total
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } if bounds.len() == 1 => {
            let b = &bounds[0];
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
                if !extract_leading_guards_rec(ctx, layout, body, &inner, &mut sub_guards, budget, depth + 1) {
                    return false;
                }
            }
            *guards = sub_guards;
            true
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            if let Some((p, idx)) = match_phase_eq(ctx, layout, &args[0], &args[1], aliases) {
                if guards.phase[p].is_none() {
                    guards.phase[p] = Some(idx);
                }
                return true;
            }
            if let Some((slot, range)) = match_range_guard(ctx, layout, expr, aliases) {
                guards.apply_range(slot, range);
                return true;
            }
            is_total_guard_expr(ctx, layout, expr, aliases, budget, depth + 1)
        }
        _ => {
            if let Some((slot, range)) = match_range_guard(ctx, layout, expr, aliases) {
                guards.apply_range(slot, range);
                return true;
            }
            is_total_guard_expr(ctx, layout, expr, aliases, budget, depth + 1)
        }
    }
}

fn match_phase_eq(ctx: EvalCtx<'_>, layout: &SlotLayout, a: &Expr, b: &Expr, aliases: &BTreeMap<LocalId, Atom>) -> Option<(usize, usize)> {
    for (lhs, rhs) in [(a, b), (b, a)] {
        if let Some(SlotRef::Phase(p)) = resolve_slot_read(ctx, layout, lhs, aliases) {
            if let Some(atom) = eval_const_atom(ctx, rhs, aliases) {
                if let Some(idx) = layout.atom_index(p, &atom) {
                    return Some((p, idx));
                }
            }
        }
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum MetricCmpOp {
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
}

impl MetricCmpOp {
    fn flip(self) -> Self {
        match self {
            Self::Eq => Self::Eq,
            Self::Neq => Self::Neq,
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
        }
    }
}

/// Decoded comparison `metric(slot) <op> rhs` where `metric(slot)` is a `Nat`
/// slot or `Cardinality` of a `Set` slot, and `rhs` is a constant integer.
///
/// Set emptiness tests (`s = {}`, `s /= {}`, `~(s = {})`) are decoded as
/// `Cardinality(s) = 0` / `Cardinality(s) /= 0`. Every decoded comparison is
/// guaranteed total on reachable states (cannot raise a runtime error).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct MetricComparison {
    pub slot: SlotRef,
    pub op: MetricCmpOp,
    pub rhs: i128,
}

pub(super) fn resolve_metric_slot(ctx: EvalCtx<'_>, layout: &SlotLayout, e: &Expr, aliases: &BTreeMap<LocalId, Atom>) -> Option<SlotRef> {
    let e = unwrap_tlc_eval(e);
    if let Some(s @ SlotRef::Nat(_)) = resolve_slot_read(ctx, layout, e, aliases) {
        return Some(s);
    }
    if let ExprKind::Builtin { op: B::Cardinality, args } = &*e.kind {
        if args.len() == 1 {
            if let Some(s @ SlotRef::Set(_)) = resolve_slot_read(ctx, layout, &args[0], aliases) {
                return Some(s);
            }
        }
    }
    None
}

pub(super) fn decode_metric_comparison(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<MetricComparison> {
    let e = unwrap_tlc_eval(e);
    let (raw_op, a, b) = match &*e.kind {
        ExprKind::Builtin { op, args } if args.len() == 2 => {
            let cmp = match op {
                B::Eq => MetricCmpOp::Eq,
                B::Neq => MetricCmpOp::Neq,
                B::Lt => MetricCmpOp::Lt,
                B::Le => MetricCmpOp::Le,
                B::Gt => MetricCmpOp::Gt,
                B::Ge => MetricCmpOp::Ge,
                _ => return None,
            };
            (cmp, &args[0], &args[1])
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            let ExprKind::Builtin { op: B::Eq, args: eq } = &*unwrap_tlc_eval(&args[0]).kind else {
                return None;
            };
            if eq.len() != 2 {
                return None;
            }
            (MetricCmpOp::Neq, &eq[0], &eq[1])
        }
        _ => return None,
    };

    let is_empty_set = |x: &Expr| matches!(&*unwrap_tlc_eval(x).kind, ExprKind::SetEnum(es) if es.is_empty());

    for (lhs, rhs, op) in [(a, b, raw_op), (b, a, raw_op.flip())] {
        if let Some(slot) = resolve_metric_slot(ctx, layout, lhs, aliases) {
            if let Some(Atom::Num(c)) = eval_const_atom(ctx, rhs, aliases) {
                return Some(MetricComparison { slot, op, rhs: c });
            }
        }
        if matches!(op, MetricCmpOp::Eq | MetricCmpOp::Neq) {
            if let Some(slot @ SlotRef::Set(_)) = resolve_slot_read(ctx, layout, lhs, aliases) {
                if is_empty_set(rhs) {
                    return Some(MetricComparison { slot, op, rhs: 0 });
                }
            }
        }
    }
    None
}

/// Extract a total leading `NatRange` guard on a `Nat` slot or `Set` slot's cardinality.
/// Every matched expression is guaranteed total (cannot raise a runtime error).
fn match_range_guard(ctx: EvalCtx<'_>, layout: &SlotLayout, e: &Expr, aliases: &BTreeMap<LocalId, Atom>) -> Option<(SlotRef, NatRange)> {
    if let Some(cmp) = decode_metric_comparison(ctx, layout, e, aliases) {
        let v = u32::try_from(cmp.rhs).ok().filter(|&v| v <= i32::MAX as u32)?;
        let range = match cmp.op {
            MetricCmpOp::Eq => NatRange::eq(v)?,
            MetricCmpOp::Neq if v == 0 => NatRange::ge(1),
            MetricCmpOp::Neq => return None,
            MetricCmpOp::Lt => NatRange::lt(v),
            MetricCmpOp::Le => NatRange::lt(v.checked_add(1)?),
            MetricCmpOp::Gt => NatRange::ge(v.checked_add(1)?),
            MetricCmpOp::Ge => NatRange::ge(v),
        };
        return Some((cmp.slot, range));
    }
    let e = unwrap_tlc_eval(e);
    if let ExprKind::Builtin { op: B::In, args } = &*e.kind {
        if args.len() == 2 {
            if let Some(slot @ SlotRef::Set(c)) = resolve_slot_read(ctx, layout, &args[1], aliases) {
                if let (Some(atom), Some(elem_atoms)) = (eval_const_atom(ctx, &args[0], aliases), &layout.set_elem_atoms[c]) {
                    let mut u = elem_atoms.clone();
                    u.insert(atom);
                    if atoms_mutually_comparable(&u) {
                        return Some((slot, NatRange::ge(1)));
                    }
                }
            }
        }
    }
    None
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
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => is_total_guard_expr(ctx, layout, &args[0], aliases, budget, depth + 1),
        ExprKind::Builtin { op: B::Eq | B::Neq, args } if args.len() == 2 => {
            // Phase slot compared to a mutually-comparable constant atom, Nat/Cardinality
            // integer comparisons, or finite-set emptiness tests (`pending = {}` / `pending /= {}`).
            for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                if let Some(SlotRef::Phase(p)) = resolve_slot_read(ctx, layout, lhs, aliases) {
                    if let Some(atom) = eval_const_atom(ctx, rhs, aliases) {
                        let mut u: BTreeSet<Atom> = layout.phase_domains[p].iter().cloned().collect();
                        u.insert(atom);
                        if atoms_mutually_comparable(&u) {
                            return true;
                        }
                    }
                }
                if is_total_int_term(ctx, layout, lhs, aliases) && matches!(eval_const_atom(ctx, rhs, aliases), Some(Atom::Num(_))) {
                    return true;
                }
                if matches!(resolve_slot_read(ctx, layout, lhs, aliases), Some(SlotRef::Set(_)))
                    && matches!(&*unwrap_tlc_eval(rhs).kind, ExprKind::SetEnum(es) if es.is_empty())
                {
                    return true;
                }
            }
            false
        }
        ExprKind::Builtin { op: B::Lt | B::Le | B::Gt | B::Ge, args } if args.len() == 2 => {
            is_total_int_term(ctx, layout, &args[0], aliases) && is_total_int_term(ctx, layout, &args[1], aliases)
        }
        ExprKind::Builtin { op: B::In | B::NotIn, args } if args.len() == 2 => {
            if let Some(SlotRef::Phase(p)) = resolve_slot_read(ctx, layout, &args[0], aliases) {
                if let Some(set) = eval_const_exact_set(ctx, &args[1], aliases) {
                    let mut u: BTreeSet<Atom> = layout.phase_domains[p].iter().cloned().collect();
                    u.extend(set);
                    return atoms_mutually_comparable(&u);
                }
            }
            if let Some(SlotRef::Set(c)) = resolve_slot_read(ctx, layout, &args[1], aliases) {
                if let (Some(atom), Some(elem_atoms)) = (eval_const_atom(ctx, &args[0], aliases), &layout.set_elem_atoms[c]) {
                    let mut u = elem_atoms.clone();
                    u.insert(atom);
                    return atoms_mutually_comparable(&u);
                }
            }
            false
        }
        _ => {
            // Boolean-valued phase slot used directly as a predicate (e.g., `hungry[self]`).
            if let Some(SlotRef::Phase(p)) = resolve_slot_read(ctx, layout, e, aliases) {
                return layout.phase_domains[p].iter().all(|a| matches!(a, Atom::Bool(_)));
            }
            false
        }
    }
}

fn is_total_int_term(ctx: EvalCtx<'_>, layout: &SlotLayout, e: &Expr, aliases: &BTreeMap<LocalId, Atom>) -> bool {
    resolve_metric_slot(ctx, layout, e, aliases).is_some()
        || matches!(eval_const_atom(ctx, unwrap_tlc_eval(e), aliases), Some(Atom::Num(_)))
}
