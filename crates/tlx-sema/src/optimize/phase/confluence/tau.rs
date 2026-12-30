//! Deterministic tau-action recognition for generalized tau-confluence.
//!
//! Screens deterministic top-level `Next` disjuncts over recursive multi-dimensional
//! [`SlotTree`] layouts (`Phase`, `Data`, `Nat`, `Set`), substituting any bound
//! `ExprKind::At` (`@`) in extracted RHS expressions and extracting `PhaseExpr`,
//! `TauNatOpWithBound`, `SetOp` (`SetUnion` added-set / general set RHS), and
//! upward-monotone set guards (`MonoGuardAst`).

use std::collections::BTreeMap;

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::Program;

use super::super::action_dep::{
    extract_static_set_union_added, is_proved_set_expr, ActionFootprint, NormalizedAction, SlotLayout, SlotRef, SlotStep, SlotTree,
};
use super::super::domain::Atom;
use super::super::{
    collect_unchanged_vars, eval_const_atom, eval_const_exact_set, guards_imply_ge_matching, guards_imply_upper_bound_matching,
    is_scalar_add_sub_matching, mentions_prime_or_unchanged, ordinary_unchanged, try_subst_at_bounded, unwrap_tlc_eval, variable, EvalCtx,
    MAX_SUBST_DEPTH,
};
use super::analyze::{PhaseExpr, TauNatOp};
use super::mono::{split_tau_guard_mono, MonoGuardAst, SetOp};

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
    pub set_ops: Vec<SetOp>,
    pub guard_expr: Expr,
    pub mono_guard: MonoGuardAst,
    pub cond_exprs: BTreeMap<usize, Expr>,
    pub data_exprs: Vec<Option<Expr>>,
    pub nat_exprs: Vec<Option<Expr>>,
    pub set_add_exprs: Vec<Option<Expr>>,
    pub set_other_exprs: Vec<Option<Expr>>,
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
enum VarBinding {
    Unchanged,
    Assign(Expr),
    Except(Vec<(Vec<ExceptKey>, Expr)>),
}

struct TreeEvalResult {
    phase_exprs: Vec<PhaseExpr>,
    guard_expr: Expr,
    data_exprs: Vec<Option<Expr>>,
    nat_exprs: Vec<Option<Expr>>,
    set_ops: Vec<SetOp>,
    set_add_exprs: Vec<Option<Expr>>,
    set_other_exprs: Vec<Option<Expr>>,
}

struct LeafAnalysis {
    phase_exprs: Vec<PhaseExpr>,
    nat_ops: Vec<TauNatOpWithBound>,
    set_ops: Vec<SetOp>,
    guard_expr: Expr,
    data_exprs: Vec<Option<Expr>>,
    nat_exprs: Vec<Option<Expr>>,
    set_add_exprs: Vec<Option<Expr>>,
    set_other_exprs: Vec<Option<Expr>>,
}

pub(super) fn extract_tau_candidate(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    orig_index: usize,
    act: &NormalizedAction,
    rw: &ActionFootprint,
    expected_set_ops: &[SetOp],
) -> Option<TauCandidate> {
    let (plain_expr, mono_guard) = split_tau_guard_mono(ctx, layout, &act.expr, &act.aliases);
    let mut next_cond_id = 0usize;
    let mut leaves = 0usize;
    let tree = build_tau_tree(&plain_expr, &mut next_cond_id, &mut leaves, 0)?;

    let mut leaf_nat_ops: Vec<Vec<TauNatOpWithBound>> = Vec::new();
    let mut cond_exprs: BTreeMap<usize, Expr> = BTreeMap::new();
    let res = eval_tau_tree(
        program,
        ctx,
        layout,
        &tree,
        &act.aliases,
        rw,
        expected_set_ops,
        &mut next_cond_id,
        &mut cond_exprs,
        &mut leaf_nat_ops,
    )?;

    if leaf_nat_ops.is_empty() {
        return None;
    }
    let n_count = layout.nat_count;
    let mut nat_ops = vec![TauNatOpWithBound::Keep; n_count];
    for k in 0..n_count {
        let first = leaf_nat_ops[0][k];
        if !leaf_nat_ops[1..].iter().all(|ops| ops[k] == first) {
            if rw.writes_nat(k) {
                nat_ops[k] = TauNatOpWithBound::Other;
            } else {
                return None;
            }
        } else {
            nat_ops[k] = first;
        }
    }
    // Every `Set` slot's extracted deterministic `SetOp` must agree with the
    // action's footprint `SetOp`.
    if res.set_ops != expected_set_ops {
        return None;
    }

    Some(TauCandidate {
        orig_index,
        phase_exprs: res.phase_exprs,
        nat_ops,
        set_ops: res.set_ops,
        guard_expr: res.guard_expr,
        mono_guard,
        cond_exprs,
        data_exprs: res.data_exprs,
        nat_exprs: res.nat_exprs,
        set_add_exprs: res.set_add_exprs,
        set_other_exprs: res.set_other_exprs,
    })
}

#[allow(clippy::too_many_arguments)]
fn eval_tau_tree(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    tree: &TauTree,
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionFootprint,
    expected_set_ops: &[SetOp],
    next_cond_id: &mut usize,
    cond_exprs: &mut BTreeMap<usize, Expr>,
    leaf_nat_ops: &mut Vec<Vec<TauNatOpWithBound>>,
) -> Option<TreeEvalResult> {
    match tree {
        TauTree::Leaf(terms) => {
            let la = analyze_tau_leaf(program, ctx, layout, terms, aliases, rw, expected_set_ops, next_cond_id, cond_exprs)?;
            leaf_nat_ops.push(la.nat_ops);
            Some(TreeEvalResult {
                phase_exprs: la.phase_exprs,
                guard_expr: la.guard_expr,
                data_exprs: la.data_exprs,
                nat_exprs: la.nat_exprs,
                set_ops: la.set_ops,
                set_add_exprs: la.set_add_exprs,
                set_other_exprs: la.set_other_exprs,
            })
        }
        TauTree::Branch { cond_id, cond, then_branch, els_branch } => {
            cond_exprs.insert(*cond_id, cond.clone());
            let yes =
                eval_tau_tree(program, ctx, layout, then_branch, aliases, rw, expected_set_ops, next_cond_id, cond_exprs, leaf_nat_ops)?;
            let no =
                eval_tau_tree(program, ctx, layout, els_branch, aliases, rw, expected_set_ops, next_cond_id, cond_exprs, leaf_nat_ops)?;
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
            let s_count = layout.set_count;
            let mut set_ops = Vec::with_capacity(s_count);
            let mut set_add_exprs = Vec::with_capacity(s_count);
            let mut set_other_exprs = Vec::with_capacity(s_count);
            for l in 0..s_count {
                let (op, add_e, other_e) = merge_branch_set_op(
                    cond,
                    (yes.set_ops[l], yes.set_add_exprs[l].clone(), yes.set_other_exprs[l].clone()),
                    (no.set_ops[l], no.set_add_exprs[l].clone(), no.set_other_exprs[l].clone()),
                )?;
                set_ops.push(op);
                set_add_exprs.push(add_e);
                set_other_exprs.push(other_e);
            }
            let guard_expr = Expr::new(ExprKind::If { cond: cond.clone(), then: yes.guard_expr, els: no.guard_expr }, cond.span);
            Some(TreeEvalResult {
                phase_exprs: merged_phase,
                guard_expr,
                data_exprs: merge_opt(yes.data_exprs, no.data_exprs),
                nat_exprs: merge_opt(yes.nat_exprs, no.nat_exprs),
                set_ops,
                set_add_exprs,
                set_other_exprs,
            })
        }
    }
}

fn merge_branch_set_op(
    cond: &Expr,
    yes: (SetOp, Option<Expr>, Option<Expr>),
    no: (SetOp, Option<Expr>, Option<Expr>),
) -> Option<(SetOp, Option<Expr>, Option<Expr>)> {
    let empty_set = || Expr::new(ExprKind::SetEnum(vec![]), cond.span);
    match (yes.0, no.0) {
        (SetOp::Keep, SetOp::Keep) => Some((SetOp::Keep, None, None)),
        (SetOp::Union, SetOp::Union) => {
            let e = Expr::new(ExprKind::If { cond: cond.clone(), then: yes.1?, els: no.1? }, cond.span);
            Some((SetOp::Union, Some(e), None))
        }
        (SetOp::Union, SetOp::Keep) => {
            let e = Expr::new(ExprKind::If { cond: cond.clone(), then: yes.1?, els: empty_set() }, cond.span);
            Some((SetOp::Union, Some(e), None))
        }
        (SetOp::Keep, SetOp::Union) => {
            let e = Expr::new(ExprKind::If { cond: cond.clone(), then: empty_set(), els: no.1? }, cond.span);
            Some((SetOp::Union, Some(e), None))
        }
        _ => {
            let e = Expr::new(ExprKind::If { cond: cond.clone(), then: yes.2?, els: no.2? }, cond.span);
            Some((SetOp::Other, None, Some(e)))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_tau_leaf(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    terms: &[Expr],
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionFootprint,
    expected_set_ops: &[SetOp],
    next_cond_id: &mut usize,
    cond_exprs: &mut BTreeMap<usize, Expr>,
) -> Option<LeafAnalysis> {
    let (bindings, guards) = collect_leaf_bindings(program, terms)?;
    extract_leaf_updates(ctx, layout, bindings, &guards, aliases, rw, expected_set_ops, next_cond_id, cond_exprs)
}

fn collect_leaf_bindings<'a>(program: &Program, terms: &'a [Expr]) -> Option<(Vec<VarBinding>, Vec<&'a Expr>)> {
    let mut bindings: Vec<Option<VarBinding>> = vec![None; program.vars.len()];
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
                bindings[v.idx()] = Some(VarBinding::Unchanged);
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
                let rhs_u = unwrap_tlc_eval(rhs);
                let b = if matches!(&*rhs_u.kind, ExprKind::Var(rv) if *rv == v) {
                    VarBinding::Unchanged
                } else if let ExprKind::Except { base, updates } = &*rhs_u.kind {
                    if matches!(&*unwrap_tlc_eval(base).kind, ExprKind::Var(bv) if *bv == v) {
                        VarBinding::Except(updates.clone())
                    } else {
                        VarBinding::Assign(rhs_u.clone())
                    }
                } else {
                    VarBinding::Assign(rhs_u.clone())
                };
                bindings[v.idx()] = Some(b);
                continue;
            }
        }
        // Any other primed/unchanged construct (e.g. `v' \in S`) is rejected for tau.
        return None;
    }

    let complete: Option<Vec<VarBinding>> = bindings.into_iter().collect();
    Some((complete?, guards))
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

pub(super) fn slot_read_expr(vid: VarId, path: &[SlotStep], aliases: &BTreeMap<LocalId, Atom>) -> Expr {
    let sp = Span::default();
    let mut cur = Expr::new(ExprKind::Var(vid), sp);
    for step in path {
        cur = match step {
            SlotStep::Index(k) => Expr::new(ExprKind::FnApp { func: cur, args: vec![atom_key_expr(k, aliases)] }, sp),
            SlotStep::Field(f) => Expr::new(ExprKind::Field { record: cur, field: f.clone() }, sp),
        };
    }
    cur
}

fn project_expr(base: &Expr, step: &SlotStep, aliases: &BTreeMap<LocalId, Atom>) -> Expr {
    match step {
        SlotStep::Index(k) => Expr::new(ExprKind::FnApp { func: base.clone(), args: vec![atom_key_expr(k, aliases)] }, base.span),
        SlotStep::Field(f) => Expr::new(ExprKind::Field { record: base.clone(), field: f.clone() }, base.span),
    }
}

struct LeafOut<'a> {
    ctx: EvalCtx<'a>,
    layout: &'a SlotLayout,
    guards: &'a [&'a Expr],
    aliases: &'a BTreeMap<LocalId, Atom>,
    rw: &'a ActionFootprint,
    expected_set_ops: &'a [SetOp],
    next_cond_id: &'a mut usize,
    cond_exprs: &'a mut BTreeMap<usize, Expr>,
    phase_exprs: Vec<PhaseExpr>,
    nat_ops: Vec<TauNatOpWithBound>,
    set_ops: Vec<SetOp>,
    data_exprs: Vec<Option<Expr>>,
    nat_exprs: Vec<Option<Expr>>,
    set_add_exprs: Vec<Option<Expr>>,
    set_other_exprs: Vec<Option<Expr>>,
}

#[allow(clippy::too_many_arguments)]
fn extract_leaf_updates(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    bindings: Vec<VarBinding>,
    guards: &[&Expr],
    aliases: &BTreeMap<LocalId, Atom>,
    rw: &ActionFootprint,
    expected_set_ops: &[SetOp],
    next_cond_id: &mut usize,
    cond_exprs: &mut BTreeMap<usize, Expr>,
) -> Option<LeafAnalysis> {
    let mut out = LeafOut {
        ctx,
        layout,
        guards,
        aliases,
        rw,
        expected_set_ops,
        next_cond_id,
        cond_exprs,
        phase_exprs: vec![PhaseExpr::Const(0); layout.phase_slot_count()],
        nat_ops: vec![TauNatOpWithBound::Keep; layout.nat_count],
        set_ops: vec![SetOp::Keep; layout.set_count],
        data_exprs: vec![None; layout.data_count],
        nat_exprs: vec![None; layout.nat_count],
        set_add_exprs: vec![None; layout.set_count],
        set_other_exprs: vec![None; layout.set_count],
    };

    for (v_idx, binding) in bindings.into_iter().enumerate() {
        let vid = VarId(v_idx as u32);
        let var_tree = &layout.var_slots[v_idx];
        let mut path = Vec::new();
        match binding {
            VarBinding::Unchanged => {
                out.record_unchanged_tree(vid, var_tree, &mut path)?;
            }
            VarBinding::Assign(rhs) => {
                out.extract_assigned_tree(vid, var_tree, &mut path, &rhs, 0)?;
            }
            VarBinding::Except(updates) => {
                if let SlotTree::Scalar(SlotRef::Data(_)) = var_tree {
                    let full =
                        Expr::new(ExprKind::Except { base: Expr::new(ExprKind::Var(vid), Span::default()), updates }, Span::default());
                    out.extract_slot_update(vid, &[], var_tree.all_slots()[0], &full)?;
                } else {
                    let mut leaf_updates: BTreeMap<Vec<SlotStep>, Expr> = BTreeMap::new();
                    collect_except_leaf_updates(ctx, vid, var_tree, &[], &updates, aliases, &mut leaf_updates, 0)?;
                    out.apply_except_tree(vid, var_tree, &mut path, &leaf_updates)?;
                }
            }
        }
    }

    let guard_expr = match guards {
        [] => Expr::new(ExprKind::Bool(true), Span::default()),
        [single] => (*single).clone(),
        many => Expr::new(ExprKind::And(many.iter().map(|g| (*g).clone()).collect()), many[0].span),
    };
    Some(LeafAnalysis {
        phase_exprs: out.phase_exprs,
        nat_ops: out.nat_ops,
        set_ops: out.set_ops,
        guard_expr,
        data_exprs: out.data_exprs,
        nat_exprs: out.nat_exprs,
        set_add_exprs: out.set_add_exprs,
        set_other_exprs: out.set_other_exprs,
    })
}

/// Resolve deterministic `EXCEPT` update paths against a recursive [`SlotTree`],
/// substituting any bound `ExprKind::At` (`@`) with the exact leaf read expression
/// and expanding nested `[sub EXCEPT ...]` / record literals cleanly.
#[allow(clippy::too_many_arguments)]
fn collect_except_leaf_updates(
    ctx: EvalCtx<'_>,
    vid: VarId,
    root: &SlotTree,
    prefix: &[SlotStep],
    updates: &[(Vec<ExceptKey>, Expr)],
    aliases: &BTreeMap<LocalId, Atom>,
    out: &mut BTreeMap<Vec<SlotStep>, Expr>,
    depth: usize,
) -> Option<()> {
    if depth >= 8 {
        return None;
    }
    for (raw_path, val) in updates {
        let (cur, resolved_steps) = root.walk_except_prefix(ctx, raw_path, aliases);
        let consumed = resolved_steps.len();
        let mut full_path = prefix.to_vec();
        full_path.extend(resolved_steps);
        let val_u = unwrap_tlc_eval(val);
        match cur {
            SlotTree::Scalar(SlotRef::Data(_)) if consumed < raw_path.len() => {
                // Partial `EXCEPT` deeper than an unexpanded `Data` leaf (e.g. map/record stored in a `Data` slot).
                let leaf_base = slot_read_expr(vid, &full_path, aliases);
                let tail_path = raw_path[consumed..].to_vec();
                let rebuilt = Expr::new(ExprKind::Except { base: leaf_base, updates: vec![(tail_path, val_u.clone())] }, val_u.span);
                if out.insert(full_path, rebuilt).is_some() {
                    return None;
                }
            }
            SlotTree::Scalar(_) if consumed == raw_path.len() => {
                let leaf_read = slot_read_expr(vid, &full_path, aliases);
                let rhs = try_subst_at_bounded(val_u, &leaf_read, MAX_SUBST_DEPTH)?;
                if out.insert(full_path, rhs).is_some() {
                    return None;
                }
            }
            sub if consumed == raw_path.len() => {
                // Exact subtree update: nested `[sub EXCEPT ...]` with base `@`,
                // record literal, or whole-subtree assignment.
                if let ExprKind::Except { base, updates: inner } = &*val_u.kind {
                    if matches!(&*unwrap_tlc_eval(base).kind, ExprKind::At) {
                        collect_except_leaf_updates(ctx, vid, sub, &full_path, inner, aliases, out, depth + 1)?;
                        continue;
                    }
                }
                let sub_read = slot_read_expr(vid, &full_path, aliases);
                let rhs = try_subst_at_bounded(val_u, &sub_read, MAX_SUBST_DEPTH)?;
                expand_subtree_assignment(ctx, sub, &full_path, &rhs, aliases, out, depth + 1)?;
            }
            _ => return None,
        }
    }
    Some(())
}

fn expand_subtree_assignment(
    ctx: EvalCtx<'_>,
    tree: &SlotTree,
    prefix: &[SlotStep],
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    out: &mut BTreeMap<Vec<SlotStep>, Expr>,
    depth: usize,
) -> Option<()> {
    if depth >= 8 {
        return None;
    }
    let rhs = unwrap_tlc_eval(rhs);
    match tree {
        SlotTree::Scalar(_) => {
            if out.insert(prefix.to_vec(), rhs.clone()).is_some() {
                return None;
            }
            Some(())
        }
        SlotTree::Record(fields) => {
            if let ExprKind::Record(rhs_fields) = &*rhs.kind {
                if rhs_fields.len() == fields.len() && rhs_fields.iter().all(|(k, _)| fields.contains_key(k)) {
                    for (fname, fval) in rhs_fields {
                        let mut p = prefix.to_vec();
                        p.push(SlotStep::Field(fname.clone()));
                        expand_subtree_assignment(ctx, &fields[fname], &p, fval, aliases, out, depth + 1)?;
                    }
                    return Some(());
                }
            }
            for (fname, child) in fields {
                let step = SlotStep::Field(fname.clone());
                let elem_rhs = project_expr(rhs, &step, aliases);
                let mut p = prefix.to_vec();
                p.push(step);
                expand_subtree_assignment(ctx, child, &p, &elem_rhs, aliases, out, depth + 1)?;
            }
            Some(())
        }
        SlotTree::Map(entries) => {
            if let ExprKind::FnConstruct { bounds, body } = &*rhs.kind {
                if let [b] = bounds.as_slice() {
                    if let BoundVars::Many(ls) = &b.vars {
                        if ls.len() == 1 {
                            if let Some(dom_atoms) = eval_const_exact_set(ctx, &b.set, aliases) {
                                if dom_atoms.len() == entries.len() && dom_atoms.iter().all(|a| entries.contains_key(a)) {
                                    let lid = ls[0];
                                    for (k, child) in entries {
                                        let k_expr = atom_key_expr(k, aliases);
                                        let inst_body = super::super::try_subst_local(body, lid, &k_expr)?;
                                        let mut p = prefix.to_vec();
                                        p.push(SlotStep::Index(k.clone()));
                                        expand_subtree_assignment(ctx, child, &p, &inst_body, aliases, out, depth + 1)?;
                                    }
                                    return Some(());
                                }
                            }
                        }
                    }
                }
            }
            for (k, child) in entries {
                let step = SlotStep::Index(k.clone());
                let elem_rhs = project_expr(rhs, &step, aliases);
                let mut p = prefix.to_vec();
                p.push(step);
                expand_subtree_assignment(ctx, child, &p, &elem_rhs, aliases, out, depth + 1)?;
            }
            Some(())
        }
    }
}

impl LeafOut<'_> {
    fn record_unchanged_tree(&mut self, vid: VarId, tree: &SlotTree, path: &mut Vec<SlotStep>) -> Option<()> {
        match tree {
            SlotTree::Scalar(slot) => self.record_unchanged_slot(vid, path, *slot),
            SlotTree::Map(entries) => {
                for (k, child) in entries {
                    path.push(SlotStep::Index(k.clone()));
                    self.record_unchanged_tree(vid, child, path)?;
                    path.pop();
                }
                Some(())
            }
            SlotTree::Record(fields) => {
                for (f, child) in fields {
                    path.push(SlotStep::Field(f.clone()));
                    self.record_unchanged_tree(vid, child, path)?;
                    path.pop();
                }
                Some(())
            }
        }
    }

    fn apply_except_tree(
        &mut self,
        vid: VarId,
        tree: &SlotTree,
        path: &mut Vec<SlotStep>,
        updates: &BTreeMap<Vec<SlotStep>, Expr>,
    ) -> Option<()> {
        match tree {
            SlotTree::Scalar(slot) => {
                if let Some(rhs) = updates.get(path) {
                    self.extract_slot_update(vid, path, *slot, rhs)
                } else {
                    self.record_unchanged_slot(vid, path, *slot)
                }
            }
            SlotTree::Map(entries) => {
                for (k, child) in entries {
                    path.push(SlotStep::Index(k.clone()));
                    self.apply_except_tree(vid, child, path, updates)?;
                    path.pop();
                }
                Some(())
            }
            SlotTree::Record(fields) => {
                for (f, child) in fields {
                    path.push(SlotStep::Field(f.clone()));
                    self.apply_except_tree(vid, child, path, updates)?;
                    path.pop();
                }
                Some(())
            }
        }
    }

    fn extract_assigned_tree(&mut self, vid: VarId, tree: &SlotTree, path: &mut Vec<SlotStep>, rhs: &Expr, depth: usize) -> Option<()> {
        if depth >= 8 {
            return None;
        }
        let mut leaf_map = BTreeMap::new();
        expand_subtree_assignment(self.ctx, tree, path, rhs, self.aliases, &mut leaf_map, depth)?;
        self.apply_except_tree(vid, tree, path, &leaf_map)
    }

    fn record_unchanged_slot(&mut self, vid: VarId, path: &[SlotStep], slot: SlotRef) -> Option<()> {
        match slot {
            SlotRef::Phase(p) => {
                if self.rw.writes_phase(p) {
                    let src = self.rw.phase_eq_guard(p)?;
                    self.phase_exprs[p] = PhaseExpr::Const(src);
                }
            }
            SlotRef::Data(j) => {
                if self.rw.writes_data(j) {
                    self.data_exprs[j] = Some(slot_read_expr(vid, path, self.aliases));
                }
            }
            SlotRef::Nat(k) => {
                if self.rw.writes_nat(k) {
                    self.nat_exprs[k] = Some(slot_read_expr(vid, path, self.aliases));
                }
            }
            SlotRef::Set(l) => {
                self.set_ops[l] = SetOp::Keep;
                if self.expected_set_ops[l] == SetOp::Other {
                    self.set_other_exprs[l] = Some(slot_read_expr(vid, path, self.aliases));
                }
            }
        }
        Some(())
    }

    fn extract_slot_update(&mut self, vid: VarId, path: &[SlotStep], slot: SlotRef, rhs: &Expr) -> Option<()> {
        match slot {
            SlotRef::Phase(p) => {
                if !self.rw.writes_phase(p) {
                    return Some(());
                }
                self.phase_exprs[p] =
                    extract_phase_expr(self.ctx, self.layout, p, rhs, self.aliases, self.next_cond_id, self.cond_exprs, 0)?;
                Some(())
            }
            SlotRef::Data(j) => {
                if self.rw.writes_data(j) {
                    self.data_exprs[j] = Some(rhs.clone());
                }
                Some(())
            }
            SlotRef::Nat(k) => {
                if !self.rw.writes_nat(k) {
                    return Some(());
                }
                self.nat_exprs[k] = Some(rhs.clone());
                let matches_nat = |e: &Expr| self.layout.resolve_leaf_slot(self.ctx, e, self.aliases) == Some(SlotRef::Nat(k));
                if let Some((is_inc, delta)) = is_scalar_add_sub_matching(self.ctx, matches_nat, rhs, self.aliases) {
                    if !is_inc && guards_imply_ge_matching(self.ctx, matches_nat, delta, self.guards, self.aliases) && self.rw.reads_nat[k]
                    {
                        self.nat_ops[k] = TauNatOpWithBound::Dec(delta);
                        return Some(());
                    }
                    if is_inc && self.rw.reads_nat[k] {
                        if let Some(bound) = guards_imply_upper_bound_matching(self.ctx, matches_nat, delta, self.guards, self.aliases) {
                            self.nat_ops[k] = TauNatOpWithBound::Inc { delta, bound };
                            return Some(());
                        }
                    }
                }
                self.nat_ops[k] = TauNatOpWithBound::Other;
                Some(())
            }
            SlotRef::Set(l) => {
                let rhs_u = unwrap_tlc_eval(rhs);
                if self.layout.resolve_leaf_slot(self.ctx, rhs_u, self.aliases) == Some(SlotRef::Set(l)) {
                    return self.record_unchanged_slot(vid, path, slot);
                }
                if self.expected_set_ops[l] == SetOp::Union {
                    if let Some(added) = extract_static_set_union_added(self.ctx, self.layout, slot, false, rhs_u, self.aliases) {
                        self.set_ops[l] = SetOp::Union;
                        self.set_add_exprs[l] = Some(fold_cup_exprs(&added));
                        return Some(());
                    }
                }
                if is_proved_set_expr(self.ctx, self.layout, rhs_u, self.aliases, 0) {
                    self.set_ops[l] = SetOp::Other;
                    self.set_other_exprs[l] = Some(rhs_u.clone());
                    return Some(());
                }
                None
            }
        }
    }
}

fn fold_cup_exprs(es: &[&Expr]) -> Expr {
    let mut it = es.iter();
    let first = (*it.next().expect("non-empty SetUnion added list")).clone();
    it.fold(first, |acc, next| {
        let sp = acc.span;
        Expr::new(ExprKind::Builtin { op: B::Cup, args: vec![acc, (*next).clone()] }, sp)
    })
}

#[allow(clippy::too_many_arguments)]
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
