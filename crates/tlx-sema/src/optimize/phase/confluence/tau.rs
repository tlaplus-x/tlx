//! Deterministic tau-action recognition for tau-confluence.
//!
//! Unlike [`super::super::action_dep`], which must conservatively
//! over-approximate every sibling action in `Next`, this module screens only a
//! restricted deterministic update grammar for tau candidates and rejects
//! (`None`) any action outside it.

use std::collections::BTreeMap;

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::Program;

use super::super::action_dep::NormalizedAction;
use super::super::action_dep::{ActionFootprint, SlotLayout, SlotRef, SlotTree};
use super::super::domain::Atom;
use super::super::{
    collect_unchanged_vars, eval_const_atom, guards_imply_ge, guards_imply_upper_bound, is_scalar_add_sub, mentions_prime_or_unchanged,
    ordinary_unchanged, unwrap_tlc_eval, variable, EvalCtx,
};
use super::analyze::{PhaseExpr, TauNatOp};

const MAX_TAU_PATHS: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TauNatOpWithBound {
    Keep,
    Dec(u32),
    Inc { delta: u32, bound: u32 },
    Other,
}

impl TauNatOpWithBound {
    pub(super) fn op(self) -> TauNatOp {
        match self {
            Self::Keep => TauNatOp::Keep,
            Self::Dec(d) => TauNatOp::Dec(d),
            Self::Inc { delta, .. } => TauNatOp::Inc(delta),
            Self::Other => TauNatOp::Other,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct TauCandidate {
    pub orig_index: usize,
    pub phase_exprs: Vec<PhaseExpr>,
    pub nat_ops: Vec<TauNatOpWithBound>,
    pub guard_expr: Expr,
    pub cond_exprs: BTreeMap<usize, Expr>,
    pub data_exprs: Vec<Option<Expr>>,
    pub nat_exprs: Vec<Option<Expr>>,
}

// =========================================================================
// Deterministic Tau-Action Screening
// =========================================================================

enum TauTree {
    Leaf(Vec<Expr>),
    Branch { cond_id: usize, cond: Expr, then_branch: Box<TauTree>, els_branch: Box<TauTree> },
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
            Some(TauTree::Branch { cond_id: cid, cond: cond.clone(), then_branch: Box::new(yes), els_branch: Box::new(no) })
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
                        branch_ifs.push(TauTree::Branch {
                            cond_id: cid,
                            cond: cond.clone(),
                            then_branch: Box::new(yes),
                            els_branch: Box::new(no),
                        });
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
            TauTree::Branch { cond_id, cond, then_branch, els_branch } => {
                let yes = prepend_terms_to_tree(&terms, *then_branch, leaves)?;
                let no = prepend_terms_to_tree(&terms, *els_branch, leaves)?;
                Some(TauTree::Branch { cond_id, cond, then_branch: Box::new(yes), els_branch: Box::new(no) })
            }
        },
        TauTree::Branch { cond_id, cond, then_branch, els_branch } => {
            let b_clone = clone_tau_tree(&b);
            let yes = compose_tau_trees(*then_branch, b, leaves)?;
            let no = compose_tau_trees(*els_branch, b_clone, leaves)?;
            Some(TauTree::Branch { cond_id, cond, then_branch: Box::new(yes), els_branch: Box::new(no) })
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
        TauTree::Branch { cond_id, cond, then_branch, els_branch } => {
            *leaves += 1;
            if *leaves > MAX_TAU_PATHS {
                return None;
            }
            let yes = prepend_terms_to_tree(prefix, *then_branch, leaves)?;
            let no = prepend_terms_to_tree(prefix, *els_branch, leaves)?;
            Some(TauTree::Branch { cond_id, cond, then_branch: Box::new(yes), els_branch: Box::new(no) })
        }
    }
}

fn clone_tau_tree(t: &TauTree) -> TauTree {
    match t {
        TauTree::Leaf(ts) => TauTree::Leaf(ts.clone()),
        TauTree::Branch { cond_id, cond, then_branch, els_branch } => TauTree::Branch {
            cond_id: *cond_id,
            cond: cond.clone(),
            then_branch: Box::new(clone_tau_tree(then_branch)),
            els_branch: Box::new(clone_tau_tree(els_branch)),
        },
    }
}

#[derive(Clone)]
enum LeafBinding {
    Unchanged,
    Assign(Expr),
    ExceptMap(BTreeMap<Atom, (Expr, Expr)>),
}

struct TreeEvalResult {
    phase_exprs: Vec<PhaseExpr>,
    guard_expr: Expr,
    data_exprs: Vec<Option<Expr>>,
    nat_exprs: Vec<Option<Expr>>,
}

struct LeafAnalysis {
    phase_exprs: Vec<PhaseExpr>,
    nat_ops: Vec<TauNatOpWithBound>,
    guard_expr: Expr,
    data_exprs: Vec<Option<Expr>>,
    nat_exprs: Vec<Option<Expr>>,
}

pub(super) fn extract_tau_candidate(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    orig_index: usize,
    act: &NormalizedAction,
    rw: &ActionFootprint,
) -> Option<TauCandidate> {
    let mut next_cond_id = 0usize;
    let mut leaves = 0usize;
    let tree = build_tau_tree(&act.expr, &mut next_cond_id, &mut leaves, 0)?;

    let mut leaf_nat_ops: Vec<Vec<TauNatOpWithBound>> = Vec::new();
    let mut cond_exprs: BTreeMap<usize, Expr> = BTreeMap::new();
    let res = eval_tau_tree(program, ctx, layout, &tree, &act.aliases, rw, &mut next_cond_id, &mut cond_exprs, &mut leaf_nat_ops)?;

    if leaf_nat_ops.is_empty() {
        return None;
    }
    // Combine `TauNatOp` across leaves: all leaves must agree on the same `TauNatOp`
    // for every nat slot (`SlotModel.tauNatOp` is branch-independent).
    let n_count = layout.nat_count;
    let mut nat_ops = vec![TauNatOpWithBound::Keep; n_count];
    for k in 0..n_count {
        let first = leaf_nat_ops[0][k];
        if !leaf_nat_ops[1..].iter().all(|ops| ops[k] == first) {
            // Fall back to `Other` if written inconsistently across branches, else fail.
            if rw.writes_nat(k) {
                nat_ops[k] = TauNatOpWithBound::Other;
            } else {
                return None;
            }
        } else {
            nat_ops[k] = first;
        }
    }

    Some(TauCandidate {
        orig_index,
        phase_exprs: res.phase_exprs,
        nat_ops,
        guard_expr: res.guard_expr,
        cond_exprs,
        data_exprs: res.data_exprs,
        nat_exprs: res.nat_exprs,
    })
}

#[allow(clippy::too_many_arguments)] // tree traversal carries shared context and accumulators
fn eval_tau_tree(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    tree: &TauTree,
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionFootprint,
    next_cond_id: &mut usize,
    cond_exprs: &mut BTreeMap<usize, Expr>,
    leaf_nat_ops: &mut Vec<Vec<TauNatOpWithBound>>,
) -> Option<TreeEvalResult> {
    match tree {
        TauTree::Leaf(terms) => {
            let la = analyze_tau_leaf(program, ctx, layout, terms, aliases, rw, next_cond_id, cond_exprs)?;
            leaf_nat_ops.push(la.nat_ops);
            Some(TreeEvalResult {
                phase_exprs: la.phase_exprs,
                guard_expr: la.guard_expr,
                data_exprs: la.data_exprs,
                nat_exprs: la.nat_exprs,
            })
        }
        TauTree::Branch { cond_id, cond, then_branch, els_branch } => {
            cond_exprs.insert(*cond_id, cond.clone());
            let yes = eval_tau_tree(program, ctx, layout, then_branch, aliases, rw, next_cond_id, cond_exprs, leaf_nat_ops)?;
            let no = eval_tau_tree(program, ctx, layout, els_branch, aliases, rw, next_cond_id, cond_exprs, leaf_nat_ops)?;
            let mut merged_phase = Vec::with_capacity(yes.phase_exprs.len());
            for (i, (y, n)) in yes.phase_exprs.into_iter().zip(no.phase_exprs.into_iter()).enumerate() {
                if !rw.writes_phase(i) {
                    merged_phase.push(PhaseExpr::Const(0));
                } else {
                    merged_phase.push(PhaseExpr::Ite { cond_id: *cond_id, yes: Box::new(y), no: Box::new(n) });
                }
            }
            let merge_opt = |ys: Vec<Option<Expr>>, ns: Vec<Option<Expr>>| -> Vec<Option<Expr>> {
                ys.into_iter()
                    .zip(ns)
                    .map(|(y, n)| match (y, n) {
                        (Some(ye), Some(ne)) => Some(Expr::new(ExprKind::If { cond: cond.clone(), then: ye, els: ne }, cond.span)),
                        _ => None,
                    })
                    .collect()
            };
            let guard_expr = Expr::new(ExprKind::If { cond: cond.clone(), then: yes.guard_expr, els: no.guard_expr }, cond.span);
            Some(TreeEvalResult {
                phase_exprs: merged_phase,
                guard_expr,
                data_exprs: merge_opt(yes.data_exprs, no.data_exprs),
                nat_exprs: merge_opt(yes.nat_exprs, no.nat_exprs),
            })
        }
    }
}

#[allow(clippy::too_many_arguments)] // leaf analysis shares context and condition table
fn analyze_tau_leaf(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    terms: &[Expr],
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionFootprint,
    next_cond_id: &mut usize,
    cond_exprs: &mut BTreeMap<usize, Expr>,
) -> Option<LeafAnalysis> {
    let (bindings, guards) = collect_leaf_bindings(program, ctx, layout, terms, aliases)?;
    extract_leaf_updates(ctx, layout, bindings, &guards, aliases, rw, next_cond_id, cond_exprs)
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
            if let Some(map) = layout.var_slots[v.idx()].as_1d_map() {
                let mut key_updates = BTreeMap::new();
                let mut all_single_key = true;
                for (path, val) in updates {
                    if let [ExceptKey::Index(ixs)] = path.as_slice() {
                        if ixs.len() == 1 {
                            if let Some(k) = eval_const_atom(ctx, &ixs[0], aliases) {
                                if map.contains_key(&k) && !key_updates.contains_key(&k) {
                                    key_updates.insert(k, (ixs[0].clone(), val.clone()));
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

fn atom_key_expr(k: &Atom, aliases: &BTreeMap<LocalId, Atom>) -> Expr {
    let sp = Span::default();
    if let Some((&lid, _)) = aliases.iter().find(|(_, a)| *a == k) {
        return Expr::new(ExprKind::Local(lid), sp);
    }
    match k {
        Atom::Num(n) => Expr::new(ExprKind::Num(*n), sp),
        Atom::Bool(b) => Expr::new(ExprKind::Bool(*b), sp),
        Atom::Str(s) => Expr::new(ExprKind::Str(s.clone()), sp),
        Atom::Model(m) => Expr::new(ExprKind::CfgLiteral(std::sync::Arc::new(tlx_front::cfg::CfgValue::ModelValue(m.to_string()))), sp),
    }
}

fn slot_read_expr(vid: VarId, key: Option<&Atom>, aliases: &BTreeMap<LocalId, Atom>) -> Expr {
    let sp = Span::default();
    let var_expr = Expr::new(ExprKind::Var(vid), sp);
    match key {
        None => var_expr,
        Some(k) => Expr::new(ExprKind::FnApp { func: var_expr, args: vec![atom_key_expr(k, aliases)] }, sp),
    }
}

#[allow(clippy::too_many_arguments)] // passes slot layout, bindings, guards, and condition table directly
fn extract_leaf_updates(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    bindings: Vec<LeafBinding>,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionFootprint,
    next_cond_id: &mut usize,
    cond_exprs: &mut BTreeMap<usize, Expr>,
) -> Option<LeafAnalysis> {
    let mut phase_exprs = vec![PhaseExpr::Const(0); layout.phase_slot_count()];
    let mut nat_ops = vec![TauNatOpWithBound::Keep; layout.nat_count];
    let mut data_exprs: Vec<Option<Expr>> = vec![None; layout.data_count];
    let mut nat_exprs: Vec<Option<Expr>> = vec![None; layout.nat_count];

    for (v_idx, binding) in bindings.into_iter().enumerate() {
        let vid = VarId(v_idx as u32);
        let var_tree = &layout.var_slots[v_idx];
        match (var_tree, binding) {
            (SlotTree::Scalar(slot), LeafBinding::Unchanged) => {
                record_unchanged_slot(vid, None, *slot, aliases, rw, &mut phase_exprs, &mut data_exprs, &mut nat_exprs)?;
            }
            (SlotTree::Map(_), LeafBinding::Unchanged) => {
                let map = var_tree.as_1d_map()?;
                for (k, slot) in &map {
                    record_unchanged_slot(vid, Some(k), *slot, aliases, rw, &mut phase_exprs, &mut data_exprs, &mut nat_exprs)?;
                }
            }
            (SlotTree::Scalar(slot), LeafBinding::Assign(rhs)) => {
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
                    cond_exprs,
                    &mut phase_exprs,
                    &mut nat_ops,
                    &mut data_exprs,
                    &mut nat_exprs,
                )?;
            }
            (SlotTree::Map(_), LeafBinding::ExceptMap(updates)) => {
                let map = var_tree.as_1d_map()?;
                for (k, slot) in &map {
                    if let Some((_, rhs)) = updates.get(k) {
                        extract_slot_update(
                            ctx,
                            layout,
                            vid,
                            Some(k),
                            *slot,
                            rhs,
                            guards,
                            aliases,
                            rw,
                            next_cond_id,
                            cond_exprs,
                            &mut phase_exprs,
                            &mut nat_ops,
                            &mut data_exprs,
                            &mut nat_exprs,
                        )?;
                    } else {
                        record_unchanged_slot(vid, Some(k), *slot, aliases, rw, &mut phase_exprs, &mut data_exprs, &mut nat_exprs)?;
                    }
                }
            }
            (SlotTree::Map(_), LeafBinding::Assign(rhs)) => {
                // Whole-map assignment: allowed only for pure Data/Nat slots.
                let map = var_tree.as_1d_map()?;
                for (k, slot) in &map {
                    let elem_rhs = Expr::new(ExprKind::FnApp { func: rhs.clone(), args: vec![atom_key_expr(k, aliases)] }, rhs.span);
                    match *slot {
                        SlotRef::Data(j) => {
                            if rw.writes_data(j) {
                                data_exprs[j] = Some(elem_rhs);
                            }
                        }
                        SlotRef::Phase(_) | SlotRef::Set(_) => return None,
                        SlotRef::Nat(n) => {
                            nat_ops[n] = TauNatOpWithBound::Other;
                            if rw.writes_nat(n) {
                                nat_exprs[n] = Some(elem_rhs);
                            }
                        }
                    }
                }
            }
            (SlotTree::Scalar(_), LeafBinding::ExceptMap(_)) | (SlotTree::Record(_), _) => return None,
        }
    }

    let guard_expr = match guards {
        [] => Expr::new(ExprKind::Bool(true), Span::default()),
        [single] => (*single).clone(),
        many => Expr::new(ExprKind::And(many.iter().map(|g| (*g).clone()).collect()), many[0].span),
    };
    Some(LeafAnalysis { phase_exprs, nat_ops, guard_expr, data_exprs, nat_exprs })
}

#[allow(clippy::too_many_arguments)] // records unchanged slot defaults across phase/data/nat outputs
fn record_unchanged_slot(
    vid: VarId,
    key: Option<&Atom>,
    slot: SlotRef,
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionFootprint,
    phase_exprs: &mut [PhaseExpr],
    data_exprs: &mut [Option<Expr>],
    nat_exprs: &mut [Option<Expr>],
) -> Option<()> {
    match slot {
        SlotRef::Phase(p) => {
            if rw.writes_phase(p) {
                // Unchanged on this branch, written on another branch -> needs `guardPhase`.
                let src = rw.phase_eq_guard(p)?;
                phase_exprs[p] = PhaseExpr::Const(src);
            }
        }
        SlotRef::Data(j) => {
            if rw.writes_data(j) {
                data_exprs[j] = Some(slot_read_expr(vid, key, aliases));
            }
        }
        SlotRef::Nat(k) => {
            if rw.writes_nat(k) {
                nat_exprs[k] = Some(slot_read_expr(vid, key, aliases));
            }
        }
        SlotRef::Set(_) => return None,
    }
    Some(())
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
    rw: &ActionFootprint,
    next_cond_id: &mut usize,
    cond_exprs: &mut BTreeMap<usize, Expr>,
    phase_exprs: &mut [PhaseExpr],
    nat_ops: &mut [TauNatOpWithBound],
    data_exprs: &mut [Option<Expr>],
    nat_exprs: &mut [Option<Expr>],
) -> Option<()> {
    match slot {
        SlotRef::Phase(p) => {
            if !rw.writes_phase(p) {
                return Some(());
            }
            phase_exprs[p] = extract_phase_expr(ctx, layout, p, rhs, aliases, next_cond_id, cond_exprs, 0)?;
            Some(())
        }
        SlotRef::Data(j) => {
            if rw.writes_data(j) {
                data_exprs[j] = Some(rhs.clone());
            }
            Some(())
        }
        SlotRef::Nat(k) => {
            if !rw.writes_nat(k) {
                return Some(());
            }
            nat_exprs[k] = Some(rhs.clone());
            if let Some((is_inc, delta)) = is_scalar_add_sub(ctx, vid, key, rhs, aliases) {
                if !is_inc && guards_imply_ge(ctx, vid, key, delta, guards, aliases) && rw.reads_nat[k] {
                    nat_ops[k] = TauNatOpWithBound::Dec(delta);
                    return Some(());
                }
                if is_inc && rw.reads_nat[k] {
                    if let Some(bound) = guards_imply_upper_bound(ctx, vid, key, delta, guards, aliases) {
                        nat_ops[k] = TauNatOpWithBound::Inc { delta, bound };
                        return Some(());
                    }
                }
            }
            nat_ops[k] = TauNatOpWithBound::Other;
            Some(())
        }
        SlotRef::Set(_) => None,
    }
}

#[allow(clippy::too_many_arguments)] // recursive phase-expression extraction with shared condition table
fn extract_phase_expr(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    p: usize,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    next_cond_id: &mut usize,
    cond_exprs: &mut BTreeMap<usize, Expr>,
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
    if let ExprKind::If { cond, then, els } = &*rhs.kind {
        let cid = *next_cond_id;
        *next_cond_id += 1;
        cond_exprs.insert(cid, cond.clone());
        let yes = extract_phase_expr(ctx, layout, p, then, aliases, next_cond_id, cond_exprs, depth + 1)?;
        let no = extract_phase_expr(ctx, layout, p, els, aliases, next_cond_id, cond_exprs, depth + 1)?;
        return Some(PhaseExpr::Ite { cond_id: cid, yes: Box::new(yes), no: Box::new(no) });
    }
    None
}
