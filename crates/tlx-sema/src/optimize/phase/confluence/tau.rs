//! Deterministic tau-action recognition for tau-confluence.
//!
//! Unlike [`super::footprint`], which must conservatively over-approximate every
//! sibling action in `Next`, this module screens only a restricted deterministic
//! update grammar for tau candidates and rejects (`None`) any action outside it.

use std::collections::BTreeMap;

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::Program;

use super::super::const_eval::matches_slot_expr;
use super::super::domain::Atom;
use super::super::{
    collect_unchanged_vars, eval_const_atom, eval_const_exact_set, expr_alpha_eq, guards_imply_ge, is_scalar_add_sub,
    mentions_prime_or_unchanged, ordinary_unchanged, unwrap_tlc_eval, variable, EvalCtx,
};
use super::footprint::{decode_metric_comparison, resolve_slot_read, MetricCmpOp};
use super::layout::{ActionRw, NormalizedAction, PhaseExpr, SlotLayout, SlotRef, TauNatOp, TauSetOp, VarSlots};

const MAX_TAU_PATHS: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TauNatOpWithBound {
    Keep,
    Dec(u32),
    Inc { delta: u32, bound: u32 },
    SetConst(u32),
    Other,
}

impl TauNatOpWithBound {
    pub(super) fn op(self) -> TauNatOp {
        match self {
            Self::Keep => TauNatOp::Keep,
            Self::Dec(d) => TauNatOp::Dec(d),
            Self::Inc { delta, .. } => TauNatOp::Inc(delta),
            Self::SetConst(v) => TauNatOp::SetConst(v),
            Self::Other => TauNatOp::Other,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TauSetOpWithBound {
    Keep,
    Erase,
    Clear,
    Insert { bound: u32 },
    ConstCard(u32),
    Other,
}

impl TauSetOpWithBound {
    pub(super) fn op(self) -> TauSetOp {
        match self {
            Self::Keep => TauSetOp::Keep,
            Self::Erase => TauSetOp::Erase,
            Self::Clear => TauSetOp::Clear,
            Self::Insert { .. } => TauSetOp::Insert,
            Self::ConstCard(k) => TauSetOp::ConstCard(k),
            Self::Other => TauSetOp::Other,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct TauCandidate {
    pub orig_index: usize,
    pub phase_exprs: Vec<PhaseExpr>,
    pub nat_ops: Vec<TauNatOpWithBound>,
    pub set_ops: Vec<TauSetOpWithBound>,
}

// =========================================================================
// Deterministic Tau-Action Screening
// =========================================================================

enum TauTree {
    Leaf(Vec<Expr>),
    Branch { cond_id: usize, then_branch: Box<TauTree>, els_branch: Box<TauTree> },
}

fn build_tau_tree(e: &Expr, next_cond_id: &mut usize, leaves: &mut usize, depth: usize) -> Option<TauTree> {
    if depth >= 32 || *leaves >= MAX_TAU_PATHS {
        return None;
    }
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::Or(_) | ExprKind::Quant { .. } => {
            if mentions_prime_or_unchanged(e) {
                return None;
            }
            Some(TauTree::Leaf(vec![e.clone()]))
        }
        ExprKind::If { cond, then, els } if mentions_prime_or_unchanged(then) || mentions_prime_or_unchanged(els) => {
            if mentions_prime_or_unchanged(cond) {
                return None;
            }
            let cid = *next_cond_id;
            *next_cond_id += 1;
            let yes = build_tau_tree(then, next_cond_id, leaves, depth + 1)?;
            let no = build_tau_tree(els, next_cond_id, leaves, depth + 1)?;
            Some(TauTree::Branch { cond_id: cid, then_branch: Box::new(yes), els_branch: Box::new(no) })
        }
        ExprKind::And(es) => {
            let mut flat = Vec::new();
            let mut branch_ifs = Vec::new();
            for x in es {
                let x = unwrap_tlc_eval(x);
                match &*x.kind {
                    ExprKind::And(_) => {
                        let sub = build_tau_tree(x, next_cond_id, leaves, depth + 1)?;
                        match sub {
                            TauTree::Leaf(ts) => flat.extend(ts),
                            other => branch_ifs.push(other),
                        }
                    }
                    ExprKind::If { cond, then, els } if mentions_prime_or_unchanged(then) || mentions_prime_or_unchanged(els) => {
                        if mentions_prime_or_unchanged(cond) {
                            return None;
                        }
                        let cid = *next_cond_id;
                        *next_cond_id += 1;
                        let yes = build_tau_tree(then, next_cond_id, leaves, depth + 1)?;
                        let no = build_tau_tree(els, next_cond_id, leaves, depth + 1)?;
                        branch_ifs.push(TauTree::Branch { cond_id: cid, then_branch: Box::new(yes), els_branch: Box::new(no) });
                    }
                    ExprKind::Or(_) | ExprKind::Quant { .. } if mentions_prime_or_unchanged(x) => {
                        return None;
                    }
                    _ => flat.push(x.clone()),
                }
            }
            let mut tree = TauTree::Leaf(flat);
            for b in branch_ifs {
                tree = compose_tau_trees(tree, b, leaves)?;
            }
            Some(tree)
        }
        _ => {
            *leaves += 1;
            if *leaves > MAX_TAU_PATHS {
                return None;
            }
            Some(TauTree::Leaf(vec![e.clone()]))
        }
    }
}

fn compose_tau_trees(a: TauTree, b: TauTree, leaves: &mut usize) -> Option<TauTree> {
    match a {
        TauTree::Leaf(mut terms) => match b {
            TauTree::Leaf(more) => {
                terms.extend(more);
                Some(TauTree::Leaf(terms))
            }
            TauTree::Branch { cond_id, then_branch, els_branch } => {
                let yes = prepend_terms_to_tree(&terms, *then_branch, leaves)?;
                let no = prepend_terms_to_tree(&terms, *els_branch, leaves)?;
                Some(TauTree::Branch { cond_id, then_branch: Box::new(yes), els_branch: Box::new(no) })
            }
        },
        TauTree::Branch { cond_id, then_branch, els_branch } => {
            let b_clone = clone_tau_tree(&b);
            let yes = compose_tau_trees(*then_branch, b, leaves)?;
            let no = compose_tau_trees(*els_branch, b_clone, leaves)?;
            Some(TauTree::Branch { cond_id, then_branch: Box::new(yes), els_branch: Box::new(no) })
        }
    }
}

fn prepend_terms_to_tree(prefix: &[Expr], tree: TauTree, leaves: &mut usize) -> Option<TauTree> {
    match tree {
        TauTree::Leaf(mut terms) => {
            let mut merged = prefix.to_vec();
            merged.append(&mut terms);
            Some(TauTree::Leaf(merged))
        }
        TauTree::Branch { cond_id, then_branch, els_branch } => {
            *leaves += 1;
            if *leaves > MAX_TAU_PATHS {
                return None;
            }
            let yes = prepend_terms_to_tree(prefix, *then_branch, leaves)?;
            let no = prepend_terms_to_tree(prefix, *els_branch, leaves)?;
            Some(TauTree::Branch { cond_id, then_branch: Box::new(yes), els_branch: Box::new(no) })
        }
    }
}

fn clone_tau_tree(t: &TauTree) -> TauTree {
    match t {
        TauTree::Leaf(ts) => TauTree::Leaf(ts.clone()),
        TauTree::Branch { cond_id, then_branch, els_branch } => TauTree::Branch {
            cond_id: *cond_id,
            then_branch: Box::new(clone_tau_tree(then_branch)),
            els_branch: Box::new(clone_tau_tree(els_branch)),
        },
    }
}

#[derive(Clone)]
enum LeafBinding {
    Unchanged,
    Assign(Expr),
    ExceptMap(BTreeMap<Atom, Expr>),
}

struct LeafAnalysis {
    phase_exprs: Vec<PhaseExpr>,
    nat_ops: Vec<TauNatOpWithBound>,
    set_ops: Vec<TauSetOpWithBound>,
}

pub(super) fn extract_tau_candidate(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    orig_index: usize,
    act: &NormalizedAction,
    rw: &ActionRw,
) -> Option<TauCandidate> {
    let mut next_cond_id = 0usize;
    let mut leaves = 0usize;
    let tree = build_tau_tree(&act.expr, &mut next_cond_id, &mut leaves, 0)?;

    let mut leaf_nat_ops: Vec<Vec<TauNatOpWithBound>> = Vec::new();
    let mut leaf_set_ops: Vec<Vec<TauSetOpWithBound>> = Vec::new();
    let phase_exprs =
        eval_tau_tree(program, ctx, layout, &tree, &act.aliases, rw, &mut next_cond_id, &mut leaf_nat_ops, &mut leaf_set_ops)?;

    if leaf_nat_ops.is_empty() {
        return None;
    }
    let nat_ops = merge_leaf_ops(&leaf_nat_ops, &rw.writes_nat, TauNatOpWithBound::Keep, TauNatOpWithBound::Other)?;
    let set_ops = merge_leaf_ops(&leaf_set_ops, &rw.writes_set, TauSetOpWithBound::Keep, TauSetOpWithBound::Other)?;

    Some(TauCandidate { orig_index, phase_exprs, nat_ops, set_ops })
}

fn merge_leaf_ops<T: Copy + PartialEq>(leaf_ops: &[Vec<T>], writes: &[bool], keep: T, other: T) -> Option<Vec<T>> {
    let count = writes.len();
    let mut merged = vec![keep; count];
    for (k, slot) in merged.iter_mut().enumerate() {
        let first = leaf_ops[0][k];
        if !leaf_ops[1..].iter().all(|ops| ops[k] == first) {
            if writes[k] {
                *slot = other;
            } else {
                return None;
            }
        } else {
            *slot = first;
        }
    }
    Some(merged)
}

#[allow(clippy::too_many_arguments)] // tree traversal carries shared context and accumulators
fn eval_tau_tree(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    tree: &TauTree,
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionRw,
    next_cond_id: &mut usize,
    leaf_nat_ops: &mut Vec<Vec<TauNatOpWithBound>>,
    leaf_set_ops: &mut Vec<Vec<TauSetOpWithBound>>,
) -> Option<Vec<PhaseExpr>> {
    match tree {
        TauTree::Leaf(terms) => {
            let la = analyze_tau_leaf(program, ctx, layout, terms, aliases, rw, next_cond_id)?;
            leaf_nat_ops.push(la.nat_ops);
            leaf_set_ops.push(la.set_ops);
            Some(la.phase_exprs)
        }
        TauTree::Branch { cond_id, then_branch, els_branch } => {
            let yes = eval_tau_tree(program, ctx, layout, then_branch, aliases, rw, next_cond_id, leaf_nat_ops, leaf_set_ops)?;
            let no = eval_tau_tree(program, ctx, layout, els_branch, aliases, rw, next_cond_id, leaf_nat_ops, leaf_set_ops)?;
            let mut merged = Vec::with_capacity(yes.len());
            for (i, (y, n)) in yes.into_iter().zip(no.into_iter()).enumerate() {
                if !rw.writes_phase[i] {
                    merged.push(PhaseExpr::Const(0));
                } else {
                    merged.push(PhaseExpr::Ite { cond_id: *cond_id, yes: Box::new(y), no: Box::new(n) });
                }
            }
            Some(merged)
        }
    }
}

fn analyze_tau_leaf(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    terms: &[Expr],
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionRw,
    next_cond_id: &mut usize,
) -> Option<LeafAnalysis> {
    let (bindings, guards) = collect_leaf_bindings(program, ctx, layout, terms, aliases)?;
    extract_leaf_updates(ctx, layout, bindings, &guards, aliases, rw, next_cond_id)
}

fn collect_leaf_bindings<'a>(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    terms: &'a [Expr],
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<(Vec<LeafBinding>, Vec<&'a Expr>)> {
    let mut bindings: Vec<Option<LeafBinding>> = vec![None; program.vars.len()];
    let mut guards: Vec<&'a Expr> = Vec::new();

    for term in terms {
        let term = unwrap_tlc_eval(term);
        if !mentions_prime_or_unchanged(term) {
            guards.push(term);
            continue;
        }
        if let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind {
            if args.len() != 1 || !ordinary_unchanged(&args[0]) {
                return None;
            }
            let mut vars = Vec::new();
            collect_unchanged_vars(&args[0], &mut vars);
            for v in vars {
                if bindings[v.idx()].is_some() {
                    return None;
                }
                bindings[v.idx()] = Some(LeafBinding::Unchanged);
            }
            continue;
        }
        if let ExprKind::Builtin { op: B::Eq, args } = &*term.kind {
            if args.len() == 2 {
                let (v, rhs) = match (variable(&args[0], true), variable(&args[1], true)) {
                    (Some(v), None) => (v, &args[1]),
                    (None, Some(v)) => (v, &args[0]),
                    _ => return None,
                };
                if mentions_prime_or_unchanged(rhs) || bindings[v.idx()].is_some() {
                    return None;
                }
                bindings[v.idx()] = Some(classify_leaf_rhs(ctx, layout, v, rhs, aliases));
                continue;
            }
        }
        // Any other primed/unchanged construct (e.g., `v' \in S`) is rejected for tau.
        return None;
    }

    // Every state variable must be uniquely bound on this leaf (determinism).
    let complete: Option<Vec<LeafBinding>> = bindings.into_iter().collect();
    Some((complete?, guards))
}

fn classify_leaf_rhs(ctx: EvalCtx<'_>, layout: &SlotLayout, v: VarId, rhs: &Expr, aliases: &BTreeMap<LocalId, Atom>) -> LeafBinding {
    let rhs = unwrap_tlc_eval(rhs);
    if matches!(&*rhs.kind, ExprKind::Var(rv) if *rv == v) {
        return LeafBinding::Unchanged;
    }
    if let ExprKind::Except { base, updates } = &*rhs.kind {
        if matches!(&*unwrap_tlc_eval(base).kind, ExprKind::Var(bv) if *bv == v) {
            if let VarSlots::Map(map) = &layout.var_slots[v.idx()] {
                let mut key_updates = BTreeMap::new();
                let mut all_single_key = true;
                for (path, val) in updates {
                    if let [ExceptKey::Index(ixs)] = path.as_slice() {
                        if ixs.len() == 1 {
                            if let Some(k) = eval_const_atom(ctx, &ixs[0], aliases) {
                                if map.contains_key(&k) && !key_updates.contains_key(&k) {
                                    key_updates.insert(k, val.clone());
                                    continue;
                                }
                            }
                        }
                    }
                    all_single_key = false;
                    break;
                }
                if all_single_key {
                    return LeafBinding::ExceptMap(key_updates);
                }
            }
        }
    }
    LeafBinding::Assign(rhs.clone())
}

fn extract_leaf_updates(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    bindings: Vec<LeafBinding>,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionRw,
    next_cond_id: &mut usize,
) -> Option<LeafAnalysis> {
    let mut phase_exprs = vec![PhaseExpr::Const(0); layout.phase_slot_count()];
    let mut nat_ops = vec![TauNatOpWithBound::Keep; layout.nat_count];
    let mut set_ops = vec![TauSetOpWithBound::Keep; layout.set_count];

    for (v_idx, binding) in bindings.into_iter().enumerate() {
        let vid = VarId(v_idx as u32);
        match (&layout.var_slots[v_idx], binding) {
            (_, LeafBinding::Unchanged) => {
                for slot in layout.all_slots_of(vid) {
                    if let SlotRef::Phase(p) = slot {
                        if rw.writes_phase[p] {
                            let src = rw.guard_phase[p]?;
                            phase_exprs[p] = PhaseExpr::Const(src);
                        }
                    }
                }
            }
            (VarSlots::Scalar(slot), LeafBinding::Assign(rhs)) => {
                extract_slot_update(
                    ctx,
                    layout,
                    vid,
                    None,
                    *slot,
                    &rhs,
                    guards,
                    aliases,
                    rw,
                    next_cond_id,
                    &mut phase_exprs,
                    &mut nat_ops,
                    &mut set_ops,
                )?;
            }
            (VarSlots::Map(map), LeafBinding::ExceptMap(updates)) => {
                for (k, &slot) in map {
                    if let Some(rhs) = updates.get(k) {
                        extract_slot_update(
                            ctx,
                            layout,
                            vid,
                            Some(k),
                            slot,
                            rhs,
                            guards,
                            aliases,
                            rw,
                            next_cond_id,
                            &mut phase_exprs,
                            &mut nat_ops,
                            &mut set_ops,
                        )?;
                    } else if let SlotRef::Phase(p) = slot {
                        if rw.writes_phase[p] {
                            let src = rw.guard_phase[p]?;
                            phase_exprs[p] = PhaseExpr::Const(src);
                        }
                    }
                }
            }
            (VarSlots::Map(map), LeafBinding::Assign(_)) => {
                for &slot in map.values() {
                    match slot {
                        SlotRef::Data(_) => {}
                        SlotRef::Phase(_) => return None,
                        SlotRef::Nat(k) => nat_ops[k] = TauNatOpWithBound::Other,
                        SlotRef::Set(c) => set_ops[c] = TauSetOpWithBound::Other,
                    }
                }
            }
            (VarSlots::Scalar(_), LeafBinding::ExceptMap(_)) => return None,
        }
    }

    Some(LeafAnalysis { phase_exprs, nat_ops, set_ops })
}

#[allow(clippy::too_many_arguments)] // passes slot identity and mutable output slices directly
fn extract_slot_update(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    vid: VarId,
    key: Option<&Atom>,
    slot: SlotRef,
    rhs: &Expr,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionRw,
    next_cond_id: &mut usize,
    phase_exprs: &mut [PhaseExpr],
    nat_ops: &mut [TauNatOpWithBound],
    set_ops: &mut [TauSetOpWithBound],
) -> Option<()> {
    match slot {
        SlotRef::Phase(p) => {
            if !rw.writes_phase[p] {
                return Some(());
            }
            phase_exprs[p] = extract_phase_expr(ctx, layout, p, rhs, aliases, next_cond_id, 0)?;
            Some(())
        }
        SlotRef::Data(_) => Some(()),
        SlotRef::Nat(k) => {
            if !rw.writes_nat[k] {
                return Some(());
            }
            if let Some((is_inc, delta)) = is_scalar_add_sub(ctx, vid, key, rhs, aliases) {
                if !is_inc && guards_imply_ge(ctx, vid, key, delta, guards, aliases) && rw.reads_nat[k] {
                    nat_ops[k] = TauNatOpWithBound::Dec(delta);
                    return Some(());
                }
                if is_inc && rw.reads_nat[k] {
                    if let Some(bound) = metric_inc_upper_bound(ctx, layout, SlotRef::Nat(k), delta, guards, aliases) {
                        nat_ops[k] = TauNatOpWithBound::Inc { delta, bound };
                        return Some(());
                    }
                }
            }
            if let Some(Atom::Num(v)) = eval_const_atom(ctx, rhs, aliases) {
                if let Ok(v) = u32::try_from(v) {
                    if v <= i32::MAX as u32 {
                        nat_ops[k] = TauNatOpWithBound::SetConst(v);
                        return Some(());
                    }
                }
            }
            nat_ops[k] = TauNatOpWithBound::Other;
            Some(())
        }
        SlotRef::Set(c) => {
            if !rw.writes_set[c] {
                return Some(());
            }
            set_ops[c] = classify_set_update(ctx, layout, vid, key, c, rhs, guards, aliases, rw);
            Some(())
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn classify_set_update(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    vid: VarId,
    key: Option<&Atom>,
    c: usize,
    rhs: &Expr,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionRw,
) -> TauSetOpWithBound {
    let rhs = unwrap_tlc_eval(rhs);
    if rw.reads_set[c] {
        // 1. `pending' = {}` with a non-emptiness guard.
        if matches!(&*rhs.kind, ExprKind::SetEnum(es) if es.is_empty()) && guards_imply_set_nonempty(ctx, layout, c, guards, aliases) {
            return TauSetOpWithBound::Clear;
        }
        // 2. `pending' = pending \ {elem}` with `elem \in pending` or `CHOOSE y \in pending : ...`.
        if let ExprKind::Builtin { op: B::SetMinus, args } = &*rhs.kind {
            if args.len() == 2 && matches_slot_expr(ctx, &args[0], vid, key, aliases) {
                if let ExprKind::SetEnum(es) = &*unwrap_tlc_eval(&args[1]).kind {
                    if es.len() == 1 && elem_proved_in_set(ctx, layout, vid, key, c, &es[0], guards, aliases) {
                        return TauSetOpWithBound::Erase;
                    }
                }
            }
        }
        // 3. `pending' = pending \cup {elem}` (or `{elem} \cup pending`) with `elem \notin pending`
        //    and a finite cardinality upper bound.
        if let ExprKind::Builtin { op: B::Cup, args } = &*rhs.kind {
            if args.len() == 2 {
                let singleton = if matches_slot_expr(ctx, &args[0], vid, key, aliases) {
                    Some(&args[1])
                } else if matches_slot_expr(ctx, &args[1], vid, key, aliases) {
                    Some(&args[0])
                } else {
                    None
                };
                if let Some(s) = singleton {
                    if let ExprKind::SetEnum(es) = &*unwrap_tlc_eval(s).kind {
                        if es.len() == 1 && guards_imply_not_in_set(ctx, vid, key, &es[0], guards, aliases) {
                            if let Some(bound) = set_insert_upper_bound(ctx, layout, c, guards, aliases) {
                                return TauSetOpWithBound::Insert { bound };
                            }
                        }
                    }
                }
            }
        }
    }
    // 4. Constant-cardinality set assignment (`pending' = Items`, `{a, b}`, `{}`),
    //    allowing higher-tier tau actions to preserve `Cardinality(pending) <= C` constraints.
    if let Some(exact) = eval_const_exact_set(ctx, rhs, aliases) {
        if let Ok(card) = u32::try_from(exact.len()) {
            if card <= i32::MAX as u32 {
                return TauSetOpWithBound::ConstCard(card);
            }
        }
    } else if let ExprKind::SetEnum(es) = &*rhs.kind {
        if let Ok(card) = u32::try_from(es.len()) {
            if card <= i32::MAX as u32 {
                return TauSetOpWithBound::ConstCard(card);
            }
        }
    }
    TauSetOpWithBound::Other
}

#[allow(clippy::too_many_arguments)]
fn elem_proved_in_set(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    vid: VarId,
    key: Option<&Atom>,
    c: usize,
    elem: &Expr,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
) -> bool {
    let elem = unwrap_tlc_eval(elem);
    // `CHOOSE y \in pending : P(y)` with non-emptiness guard.
    if let ExprKind::Choose { vars: BoundVars::Many(ids), set: Some(s), body } = &*elem.kind {
        if ids.len() == 1
            && matches_slot_expr(ctx, s, vid, key, aliases)
            && !mentions_prime_or_unchanged(body)
            && guards_imply_set_nonempty(ctx, layout, c, guards, aliases)
        {
            return true;
        }
    }
    // Explicit membership guard `elem \in pending`.
    let elem_atom = eval_const_atom(ctx, elem, aliases);
    for g in guards {
        let g = unwrap_tlc_eval(g);
        if let ExprKind::Builtin { op: B::In, args } = &*g.kind {
            if args.len() == 2 && matches_slot_expr(ctx, &args[1], vid, key, aliases) {
                let lhs = unwrap_tlc_eval(&args[0]);
                if expr_alpha_eq(lhs, elem) || (elem_atom.is_some() && eval_const_atom(ctx, lhs, aliases) == elem_atom) {
                    return true;
                }
            }
        }
    }
    false
}

fn guards_imply_set_nonempty(ctx: EvalCtx<'_>, layout: &SlotLayout, c: usize, guards: &[&Expr], aliases: &BTreeMap<LocalId, Atom>) -> bool {
    let target = SlotRef::Set(c);
    for g in guards {
        if let Some(cmp) = decode_metric_comparison(ctx, layout, g, aliases) {
            if cmp.slot == target {
                let nonempty = match cmp.op {
                    MetricCmpOp::Neq => cmp.rhs == 0,
                    MetricCmpOp::Eq | MetricCmpOp::Ge => cmp.rhs >= 1,
                    MetricCmpOp::Gt => cmp.rhs >= 0,
                    MetricCmpOp::Lt | MetricCmpOp::Le => false,
                };
                if nonempty {
                    return true;
                }
            }
        }
        let g = unwrap_tlc_eval(g);
        match &*g.kind {
            ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
                if resolve_slot_read(ctx, layout, &args[1], aliases) == Some(target) {
                    return true;
                }
            }
            ExprKind::Quant { kind: QuantKind::Exists, bounds, .. } => {
                if bounds.iter().any(|b| resolve_slot_read(ctx, layout, &b.set, aliases) == Some(target)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn guards_imply_not_in_set(
    ctx: EvalCtx<'_>,
    vid: VarId,
    key: Option<&Atom>,
    elem: &Expr,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
) -> bool {
    let elem = unwrap_tlc_eval(elem);
    let elem_atom = eval_const_atom(ctx, elem, aliases);
    let same_elem = |x: &Expr| {
        let x = unwrap_tlc_eval(x);
        expr_alpha_eq(x, elem) || (elem_atom.is_some() && eval_const_atom(ctx, x, aliases) == elem_atom)
    };
    for g in guards {
        let g = unwrap_tlc_eval(g);
        match &*g.kind {
            ExprKind::Builtin { op: B::NotIn, args } if args.len() == 2 => {
                if matches_slot_expr(ctx, &args[1], vid, key, aliases) && same_elem(&args[0]) {
                    return true;
                }
            }
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
                if let ExprKind::Builtin { op: B::In, args: ia } = &*unwrap_tlc_eval(&args[0]).kind {
                    if ia.len() == 2 && matches_slot_expr(ctx, &ia[1], vid, key, aliases) && same_elem(&ia[0]) {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

/// Checks whether any branch guard proves `metric(target) + delta <= B` for
/// some constant `B <= i32::MAX`.
fn metric_inc_upper_bound(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    target: SlotRef,
    delta: u32,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<u32> {
    let delta = i128::from(delta);
    let max_i32 = i128::from(i32::MAX);
    let mut best: Option<u32> = None;
    for g in guards {
        let Some(cmp) = decode_metric_comparison(ctx, layout, g, aliases) else { continue };
        if cmp.slot != target {
            continue;
        }
        let cand = match cmp.op {
            MetricCmpOp::Lt if cmp.rhs >= 1 => {
                cmp.rhs.checked_sub(1).and_then(|v| v.checked_add(delta)).filter(|&b| b <= max_i32).map(|b| b as u32)
            }
            MetricCmpOp::Le | MetricCmpOp::Eq if cmp.rhs >= 0 => cmp.rhs.checked_add(delta).filter(|&b| b <= max_i32).map(|b| b as u32),
            _ => None,
        };
        if let Some(b) = cand {
            best = Some(best.map_or(b, |old| old.min(b)));
        }
    }
    best
}

fn set_insert_upper_bound(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    c: usize,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<u32> {
    let elem_bound = layout.set_elem_atoms[c].as_ref().and_then(|atoms| u32::try_from(atoms.len()).ok().filter(|&n| n <= i32::MAX as u32));
    let guard_bound = metric_inc_upper_bound(ctx, layout, SlotRef::Set(c), 1, guards, aliases);
    match (elem_bound, guard_bound) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}

fn extract_phase_expr(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    p: usize,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    next_cond_id: &mut usize,
    depth: usize,
) -> Option<PhaseExpr> {
    if depth >= 8 {
        return None;
    }
    let rhs = unwrap_tlc_eval(rhs);
    if let Some(atom) = eval_const_atom(ctx, rhs, aliases) {
        let idx = layout.atom_index(p, &atom)?;
        return Some(PhaseExpr::Const(idx));
    }
    if let ExprKind::If { cond: _, then, els } = &*rhs.kind {
        let cid = *next_cond_id;
        *next_cond_id += 1;
        let yes = extract_phase_expr(ctx, layout, p, then, aliases, next_cond_id, depth + 1)?;
        let no = extract_phase_expr(ctx, layout, p, els, aliases, next_cond_id, depth + 1)?;
        return Some(PhaseExpr::Ite { cond_id: cid, yes: Box::new(yes), no: Box::new(no) });
    }
    None
}
