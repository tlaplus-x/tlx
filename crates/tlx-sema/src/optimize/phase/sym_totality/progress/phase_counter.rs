//! Phase-indexed interval analysis for bounded integer counters guarded by a
//! finite-literal phase variable (e.g. PlusCal `while loopVariant < K do ...`).
//!
//! Strictly conservative: derived exclusively from `Init` and `Next` (never from
//! checked invariants). For a widened scalar or per-slot function counter `c`
//! paired with a finite-literal phase variable `pc`, computes a sound inductive
//! invariant `\A k \in D : c[k] \in bound[pc[k]]` via forward fixed-point
//! iteration with threshold widening over guard constants.

use std::collections::{BTreeMap, BTreeSet};

use super::super::narrow::{flip_cmp, negate_cmp, restrict_int_interval};
use super::super::shape::*;
use super::super::{CheckEnv, Shape, TotalityChecker};
use super::branches::{branch_proves_in, guards_prove_not_in, syntactic_subset_matches, unwrap_branch_if, ActionBranch, VarUpdate};
use super::dag::{collect_dag_rhs_lits, extract_finite_lit_domain, narrow_lit_set_from_guards, LitVal};
use super::ProgressBound;
use crate::{builtins::Builtin as B, hir::*};

const MAX_PHASE_ROUNDS: usize = 48;
const WIDEN_PHASE_ROUND: usize = 8;

/// Sound `Init`+`Next`-only inductive mapping `(phase_var, lit) -> [(counter_var, lo, hi)]`
/// recording per-phase scalar integer bounds.
pub(in crate::optimize::phase::sym_totality) type PhaseIntMap = BTreeMap<(VarId, LitVal), Vec<(VarId, i32, i32)>>;

/// Sound `Init`+`Next`-only inductive relational bound `(map_var, flag_var) -> (lo, hi)`:
/// whenever key `k` is active in `flag_var` (`k \in flag_var` for a finite key set,
/// or `flag_var[k] = TRUE` for a boolean map), `map_var[k] \in [lo, hi]`.
pub(in crate::optimize::phase::sym_totality) type FlaggedMapIntMap = BTreeMap<(VarId, VarId), (i32, i32)>;

struct PhaseCtx<'a> {
    checker: &'a TotalityChecker<'a>,
    c_var: usize,
    p_var: usize,
    c_dom: Option<&'a Shape>,
    p_kind: PhaseKind,
    p_values: &'a BTreeSet<LitVal>,
    cur_shapes: &'a [Shape],
}

fn extract_counter_candidate<'a>(
    init_sh: &Shape,
    cur_sh: &'a Shape,
    want_widened: bool,
) -> Option<(Option<&'a Shape>, (i32, i32), Option<(i32, i32)>)> {
    let (dom, ri, rc) = match (init_sh, cur_sh) {
        (Shape::Int(Some(ir)), Shape::Int(cr)) => (None, *ir, *cr),
        (Shape::Func { range: ri, .. }, Shape::Func { dom, exact_dom: true, range: rc, .. })
            if !matches!(&**dom, Shape::Bottom | Shape::Top) =>
        {
            let (Shape::Int(Some(ir)), Shape::Int(cr)) = (&**ri, &**rc) else { return None };
            (Some(&**dom), *ir, *cr)
        }
        _ => return None,
    };
    match (want_widened, rc) {
        (true, None) => Some((dom, ri, None)),
        (false, Some((lo, hi))) if lo < hi => Some((dom, ri, Some((lo, hi)))),
        _ => None,
    }
}

/// Infer sound phase-indexed integer bounds for widened scalar or function
/// counters (`Shape::Int(None)` or `Shape::Func { range: Shape::Int(None) }`),
/// including `KeySet` (`leaders \subseteq D`) and `BoolMap` (`flag \in [D -> BOOLEAN]`) flags.
pub(super) fn infer_phase_counter_bounds(
    checker: &TotalityChecker<'_>,
    init: &Expr,
    init_shapes: &[Shape],
    cur_shapes: &[Shape],
    branches: &[ActionBranch],
    out: &mut [Option<ProgressBound>],
) {
    for c_var in 0..checker.program.vars.len() {
        if out[c_var].is_some() {
            continue;
        }
        let Some((c_dom, init_rng, _)) = extract_counter_candidate(&init_shapes[c_var], &cur_shapes[c_var], true) else {
            continue;
        };
        for p_var in (0..checker.program.vars.len()).filter(|&p| p != c_var) {
            let Some((p_kind, p_values, init_lits)) = match_phase_var(init, c_dom, p_var, &init_shapes[p_var], &cur_shapes[p_var]) else {
                continue;
            };
            let ctx = PhaseCtx { checker, c_var, p_var, c_dom, p_kind, p_values: &p_values, cur_shapes };
            if let Some((lo, hi, _)) = ctx.solve(init_rng, &init_lits, branches) {
                out[c_var] =
                    Some(if c_dom.is_some() { ProgressBound::FuncIntUpper { lo, hi } } else { ProgressBound::IntUpper { lo, hi } });
                break;
            }
        }
    }
}

/// Infer sound per-phase scalar correlations (`p_var = lit => c_var \in [lo, hi]`) and
/// flagged-map correlations (`k active in flag_var => map_var[k] \in [lo, hi]`).
pub(in crate::optimize::phase::sym_totality) fn infer_phase_correlations(
    checker: &TotalityChecker<'_>,
    init: &Expr,
    next: &Expr,
    cur_shapes: &[Shape],
) -> (PhaseIntMap, FlaggedMapIntMap) {
    let (mut scalar_out, mut flagged_out) = (PhaseIntMap::new(), FlaggedMapIntMap::new());
    let n = checker.program.vars.len();
    let Some(init_shapes) = (n >= 2).then(|| checker.run_init_fixpoint(init, n)).flatten() else { return (scalar_out, flagged_out) };
    let Some(branches) = super::branches::collect_action_branches(checker, next, cur_shapes).filter(|b| !b.is_empty()) else {
        return (scalar_out, flagged_out);
    };
    for c_var in 0..n {
        let Some((c_dom, init_rng, Some((clo, chi)))) = extract_counter_candidate(&init_shapes[c_var], &cur_shapes[c_var], false) else {
            continue;
        };
        for p_var in (0..n).filter(|&p| p != c_var) {
            let Some((p_kind, p_values, init_lits)) = match_phase_var(init, c_dom, p_var, &init_shapes[p_var], &cur_shapes[p_var]) else {
                continue;
            };
            if c_dom.is_some() && !p_values.contains(&LitVal::Bool(true)) {
                continue;
            }
            let ctx = PhaseCtx { checker, c_var, p_var, c_dom, p_kind, p_values: &p_values, cur_shapes };
            let Some((_, _, per_phase)) = ctx.solve(init_rng, &init_lits, &branches) else { continue };
            if c_dom.is_none() {
                for (lit, rng_opt) in per_phase {
                    if let Some((lo, hi)) = rng_opt.filter(|&(lo, hi)| lo > clo || hi < chi) {
                        scalar_out.entry((VarId(p_var as u32), lit)).or_default().push((VarId(c_var as u32), lo, hi));
                    }
                }
            } else if let Some(Some((flo, fhi))) = per_phase.get(&LitVal::Bool(true)) {
                if *flo > clo || *fhi < chi {
                    flagged_out.insert((VarId(c_var as u32), VarId(p_var as u32)), (*flo, *fhi));
                }
            }
        }
    }
    (scalar_out, flagged_out)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PhaseKind {
    Scalar,
    Func,
    KeySet,
}

pub(in crate::optimize::phase::sym_totality) fn extract_init_lits(s: &Shape) -> Option<BTreeSet<LitVal>> {
    match s {
        Shape::Bool => Some(BTreeSet::from([LitVal::Bool(false), LitVal::Bool(true)])),
        Shape::Str { groups: 0, unmoved: Some(ss) } if !ss.is_empty() && ss.len() <= 16 => {
            Some(ss.iter().cloned().map(LitVal::Str).collect())
        }
        Shape::Model { groups: 0, unmoved: Some(ms), .. } if !ms.is_empty() && ms.len() <= 16 => {
            Some(ms.iter().cloned().map(LitVal::Model).collect())
        }
        Shape::Int(Some((lo, hi))) if *lo <= *hi && (*hi as i128 - *lo as i128 + 1) <= 16 => Some((*lo..=*hi).map(LitVal::Int).collect()),
        _ => None,
    }
}

fn match_phase_var(
    init: &Expr,
    c_dom: Option<&Shape>,
    p_var: usize,
    p_init: &Shape,
    p_cur: &Shape,
) -> Option<(PhaseKind, BTreeSet<LitVal>, BTreeSet<LitVal>)> {
    let Some(cd) = c_dom else {
        let p_vals = extract_finite_lit_domain(p_cur)?;
        let init_lits = extract_init_lits(p_init)?;
        return init_lits.is_subset(&p_vals).then_some((PhaseKind::Scalar, p_vals, init_lits));
    };
    match p_cur {
        Shape::Func { dom: p_dom, exact_dom: true, range: p_range, .. } if shape_leq(cd, p_dom) => {
            let p_vals = extract_finite_lit_domain(p_range)?;
            let Shape::Func { range: p_init_range, .. } = p_init else { return None };
            let init_lits = if matches!(&**p_range, Shape::Bool) && init_bool_map_always_false(init, p_var) {
                BTreeSet::from([LitVal::Bool(false)])
            } else {
                extract_init_lits(p_init_range)?
            };
            init_lits.is_subset(&p_vals).then_some((PhaseKind::Func, p_vals, init_lits))
        }
        Shape::Set { elem, finite: true, .. } if matches!(&**elem, Shape::Bottom) || shape_leq(elem, cd) => {
            let p_vals = BTreeSet::from([LitVal::Bool(false), LitVal::Bool(true)]);
            let init_lits =
                if matches!(p_init, Shape::Set { max_card: Some(0), .. }) { BTreeSet::from([LitVal::Bool(false)]) } else { p_vals.clone() };
            Some((PhaseKind::KeySet, p_vals, init_lits))
        }
        _ => None,
    }
}

impl<'a> PhaseCtx<'a> {
    fn solve(
        &self,
        init_range: (i32, i32),
        init_lits: &BTreeSet<LitVal>,
        branches: &[ActionBranch],
    ) -> Option<(i32, i32, BTreeMap<LitVal, Option<(i32, i32)>>)> {
        let thresholds = collect_guard_thresholds(self.checker, self.c_var, branches);
        let mut bounds: BTreeMap<LitVal, Option<(i32, i32)>> =
            self.p_values.iter().map(|lv| (lv.clone(), init_lits.contains(lv).then_some(init_range))).collect();

        for round in 0..MAX_PHASE_ROUNDS {
            let mut next = bounds.clone();
            for branch in branches {
                self.step_branch(branch, &bounds, &mut next)?;
            }
            if round >= WIDEN_PHASE_ROUND {
                for (lv, new_opt) in &mut next {
                    if let (Some((o_lo, o_hi)), Some((n_lo, n_hi))) = (bounds[lv], *new_opt) {
                        let w_lo = if n_lo < o_lo { widen_lo_threshold(n_lo, &thresholds).unwrap_or(n_lo) } else { n_lo };
                        let w_hi = if n_hi > o_hi { widen_hi_threshold(n_hi, &thresholds).unwrap_or(n_hi) } else { n_hi };
                        *new_opt = Some((w_lo, w_hi));
                    }
                }
            }
            if next == bounds {
                return overall_bound(&bounds).map(|(lo, hi)| (lo, hi, bounds));
            }
            bounds = next;
        }
        None
    }
}

fn widen_hi_threshold(hi: i32, thresholds: &BTreeSet<i32>) -> Option<i32> {
    thresholds.range(hi..).next().copied()
}

fn widen_lo_threshold(lo: i32, thresholds: &BTreeSet<i32>) -> Option<i32> {
    thresholds.range(..=lo).next_back().copied()
}

fn collect_guard_thresholds(checker: &TotalityChecker<'_>, c_var: usize, branches: &[ActionBranch]) -> BTreeSet<i32> {
    fn walk(checker: &TotalityChecker<'_>, c_var: usize, e: &Expr, out: &mut BTreeSet<i32>) {
        match &*e.kind {
            ExprKind::And(es) | ExprKind::Or(es) => {
                for item in es {
                    walk(checker, c_var, item, out);
                }
            }
            ExprKind::Builtin { op: B::Not | B::TLCEval, args } if args.len() == 1 => walk(checker, c_var, &args[0], out),
            ExprKind::Builtin { op: B::Lt | B::Le | B::Gt | B::Ge | B::Eq | B::Neq, args } if args.len() == 2 => {
                let k = if mentions_var_slot(&args[0], c_var) {
                    checker.const_exact_i32(&args[1])
                } else if mentions_var_slot(&args[1], c_var) {
                    checker.const_exact_i32(&args[0])
                } else {
                    None
                };
                if let Some(v) = k {
                    insert_threshold(out, v);
                }
            }
            ExprKind::Builtin { op: B::In, args } if args.len() == 2 && mentions_var_slot(&args[0], c_var) => {
                if let Some((lo, hi)) = static_int_set_range(checker, &args[1]) {
                    insert_threshold(out, lo);
                    insert_threshold(out, hi);
                }
            }
            _ => {}
        }
    }
    fn insert_threshold(out: &mut BTreeSet<i32>, v: i32) {
        out.insert(v);
        if let Some(m1) = v.checked_sub(1) {
            out.insert(m1);
        }
        if let Some(p1) = v.checked_add(1) {
            out.insert(p1);
        }
    }
    let mut out = BTreeSet::new();
    for b in branches {
        for g in &b.guards {
            walk(checker, c_var, g, &mut out);
        }
    }
    out
}

fn mentions_var_slot(e: &Expr, var: usize) -> bool {
    match &*e.kind {
        ExprKind::Var(v) => v.idx() == var,
        ExprKind::FnApp { func, args } if args.len() == 1 => matches!(&*func.kind, ExprKind::Var(v) if v.idx() == var),
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => mentions_var_slot(&args[0], var),
        _ => false,
    }
}

enum SlotUpd<'a> {
    Unchanged,
    SingleKey { key: Expr, rhs: &'a Expr },
    ConstAll(i32),
}

enum PhasePost<'a> {
    Expr(&'a Expr),
    Lit(LitVal),
}

enum PhaseUpd<'a> {
    Unchanged,
    SingleKey { key: Expr, post: PhasePost<'a> },
    ClearAll,
    Singleton(Expr),
}

fn classify_func_update<'a>(
    checker: &TotalityChecker<'_>,
    var: usize,
    upd: Option<&'a VarUpdate>,
    c_dom: &Shape,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
) -> Option<SlotUpd<'a>> {
    match upd? {
        VarUpdate::Unchanged => Some(SlotUpd::Unchanged),
        VarUpdate::Other => None,
        VarUpdate::Expr(raw) => {
            let rhs = unwrap_branch_if(checker, &branch.guards, raw);
            if matches!(&*rhs.kind, ExprKind::Var(v) if v.idx() == var) {
                return Some(SlotUpd::Unchanged);
            }
            if let ExprKind::FnConstruct { body, .. } = &*rhs.kind {
                if let Some(k) = checker.const_exact_i32(body) {
                    return Some(SlotUpd::ConstAll(k));
                }
            }
            let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
            if !matches!(&*base.kind, ExprKind::Var(v) if v.idx() == var) || updates.len() != 1 {
                return None;
            }
            let (path, urhs) = &updates[0];
            let [ExceptKey::Index(ixs)] = path.as_slice() else { return None };
            let [key] = ixs.as_slice() else { return None };
            let key_shape = infer_key_shape(checker, key, cur_shapes, branch);
            if disjoint_shapes(&key_shape, c_dom) {
                return Some(SlotUpd::Unchanged);
            }
            Some(SlotUpd::SingleKey { key: key.clone(), rhs: urhs })
        }
    }
}

fn classify_phase_update<'a>(
    checker: &TotalityChecker<'_>,
    p_var: usize,
    p_kind: PhaseKind,
    upd: Option<&'a VarUpdate>,
    c_dom: &Shape,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
) -> Option<PhaseUpd<'a>> {
    match p_kind {
        PhaseKind::Scalar => None,
        PhaseKind::Func => {
            if let Some(VarUpdate::Expr(raw)) = upd {
                let rhs = unwrap_branch_if(checker, &branch.guards, raw);
                if matches!(&*rhs.kind, ExprKind::FnConstruct { body, .. } if matches!(&*body.kind, ExprKind::Bool(false))) {
                    return Some(PhaseUpd::ClearAll);
                }
            }
            match classify_func_update(checker, p_var, upd, c_dom, cur_shapes, branch)? {
                SlotUpd::Unchanged => Some(PhaseUpd::Unchanged),
                SlotUpd::SingleKey { key, rhs } => Some(PhaseUpd::SingleKey { key, post: PhasePost::Expr(rhs) }),
                SlotUpd::ConstAll(_) => None,
            }
        }
        PhaseKind::KeySet => match upd? {
            VarUpdate::Unchanged => Some(PhaseUpd::Unchanged),
            VarUpdate::Other => None,
            VarUpdate::Expr(raw) => {
                let rhs = unwrap_branch_if(checker, &branch.guards, raw);
                if matches!(&*rhs.kind, ExprKind::Var(v) if v.idx() == p_var) {
                    return Some(PhaseUpd::Unchanged);
                }
                match &*rhs.kind {
                    ExprKind::SetEnum(es) if es.is_empty() => Some(PhaseUpd::ClearAll),
                    ExprKind::SetEnum(es) if es.len() == 1 => Some(PhaseUpd::Singleton(es[0].clone())),
                    ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
                        let single = if matches!(&*args[0].kind, ExprKind::Var(v) if v.idx() == p_var) {
                            &args[1]
                        } else if matches!(&*args[1].kind, ExprKind::Var(v) if v.idx() == p_var) {
                            &args[0]
                        } else {
                            return None;
                        };
                        let ExprKind::SetEnum(es) = &*single.kind else { return None };
                        let [item] = es.as_slice() else { return None };
                        Some(PhaseUpd::SingleKey { key: item.clone(), post: PhasePost::Lit(LitVal::Bool(true)) })
                    }
                    ExprKind::Builtin { op: B::SetMinus, args }
                        if args.len() == 2 && matches!(&*args[0].kind, ExprKind::Var(v) if v.idx() == p_var) =>
                    {
                        let ExprKind::SetEnum(es) = &*args[1].kind else { return None };
                        let [item] = es.as_slice() else { return None };
                        Some(PhaseUpd::SingleKey { key: item.clone(), post: PhasePost::Lit(LitVal::Bool(false)) })
                    }
                    _ => None,
                }
            }
        },
    }
}

fn infer_key_shape(checker: &TotalityChecker<'_>, key: &Expr, cur_shapes: &[Shape], branch: &ActionBranch) -> Shape {
    let mut env = CheckEnv::default();
    for (id, _, sh) in &branch.locals {
        env.bind_local(*id, sh.clone(), None);
    }
    let mut steps = 2000;
    checker.infer_expr(key, false, cur_shapes, &env, &mut steps)
}

fn join_phase_range(next: &mut BTreeMap<LitVal, Option<(i32, i32)>>, ph: LitVal, r: (i32, i32)) {
    let slot = next.entry(ph).or_insert(None);
    *slot = Some(slot.map_or(r, |(lo, hi)| (lo.min(r.0), hi.max(r.1))));
}

fn overall_bound(bounds: &BTreeMap<LitVal, Option<(i32, i32)>>) -> Option<(i32, i32)> {
    bounds.values().flatten().copied().reduce(|(l1, h1), (l2, h2)| (l1.min(l2), h1.max(h2)))
}

impl<'a> PhaseCtx<'a> {
    fn step_branch(
        &self,
        branch: &ActionBranch,
        bounds: &BTreeMap<LitVal, Option<(i32, i32)>>,
        next: &mut BTreeMap<LitVal, Option<(i32, i32)>>,
    ) -> Option<()> {
        let span = Span::default();
        let c_expr = Expr::new(ExprKind::Var(VarId(self.c_var as u32)), span);
        let p_expr = Expr::new(ExprKind::Var(VarId(self.p_var as u32)), span);

        let Some(cd) = self.c_dom else {
            let (c_upd, p_upd) = (branch.updates[self.c_var].as_ref()?, branch.updates[self.p_var].as_ref()?);
            if matches!(c_upd, VarUpdate::Unchanged) && matches!(p_upd, VarUpdate::Unchanged) {
                return Some(());
            }
            let c_rhs = match c_upd {
                VarUpdate::Unchanged => None,
                VarUpdate::Expr(e) => Some(unwrap_branch_if(self.checker, &branch.guards, e)),
                VarUpdate::Other => return None,
            };
            let p_post = match p_upd {
                VarUpdate::Unchanged => None,
                VarUpdate::Expr(e) => Some(PhasePost::Expr(unwrap_branch_if(self.checker, &branch.guards, e))),
                VarUpdate::Other => return None,
            };
            return self.apply_slot_transition(None, &c_expr, &p_expr, c_rhs, p_post, false, branch, bounds, next);
        };

        let c_slot_upd = classify_func_update(self.checker, self.c_var, branch.updates[self.c_var].as_ref(), cd, self.cur_shapes, branch)?;
        let p_slot_upd =
            classify_phase_update(self.checker, self.p_var, self.p_kind, branch.updates[self.p_var].as_ref(), cd, self.cur_shapes, branch)?;
        let apply_key = |k: &Expr, c_rhs: Option<&Expr>, p_post: Option<PhasePost<'_>>, next: &mut BTreeMap<LitVal, Option<(i32, i32)>>| {
            let c_slot = Expr::new(ExprKind::FnApp { func: c_expr.clone(), args: vec![k.clone()] }, span);
            let p_slot = Expr::new(ExprKind::FnApp { func: p_expr.clone(), args: vec![k.clone()] }, span);
            self.apply_slot_transition(Some(k), &c_slot, &p_slot, c_rhs, p_post, true, branch, bounds, next)
        };
        if let SlotUpd::ConstAll(k) = c_slot_upd {
            match p_slot_upd {
                PhaseUpd::ClearAll => join_phase_range(next, LitVal::Bool(false), (k, k)),
                _ => self.p_values.iter().for_each(|ph| join_phase_range(next, ph.clone(), (k, k))),
            }
            return Some(());
        }
        if matches!(p_slot_upd, PhaseUpd::ClearAll | PhaseUpd::Singleton(_)) {
            if let Some(all) = overall_bound(bounds) {
                join_phase_range(next, LitVal::Bool(false), all);
            }
        }
        let (other_post, pk_upd) = match p_slot_upd {
            PhaseUpd::Unchanged => (None, None),
            PhaseUpd::ClearAll => (Some(PhasePost::Lit(LitVal::Bool(false))), None),
            PhaseUpd::Singleton(ks) => (Some(PhasePost::Lit(LitVal::Bool(false))), Some((ks, PhasePost::Lit(LitVal::Bool(true))))),
            PhaseUpd::SingleKey { key, post } => (None, Some((key, post))),
        };
        match (c_slot_upd, pk_upd) {
            (SlotUpd::Unchanged, None) => Some(()),
            (SlotUpd::Unchanged, Some((pk, post))) => apply_key(&pk, None, Some(post), next),
            (SlotUpd::SingleKey { key: ck, rhs: crhs }, None) => apply_key(&ck, Some(crhs), other_post, next),
            (SlotUpd::SingleKey { key: ck, rhs: crhs }, Some((pk, post))) if expr_alpha_eq(&ck, false, &pk, false) => {
                apply_key(&ck, Some(crhs), Some(post), next)
            }
            (SlotUpd::SingleKey { key: ck, rhs: crhs }, Some((pk, post))) => {
                if !disjoint_shapes(
                    &infer_key_shape(self.checker, &ck, self.cur_shapes, branch),
                    &infer_key_shape(self.checker, &pk, self.cur_shapes, branch),
                ) {
                    return None;
                }
                apply_key(&ck, Some(crhs), other_post, next)?;
                apply_key(&pk, None, Some(post), next)
            }
            (SlotUpd::ConstAll(_), _) => unreachable!(),
        }
    }

    fn narrow_pre_phases(&self, key_opt: Option<&Expr>, p_place: &Expr, branch: &ActionBranch) -> BTreeSet<LitVal> {
        let p_vid = VarId(self.p_var as u32);
        if let Some(key) = key_opt {
            let is_bool_flag = self.p_kind != PhaseKind::Scalar && self.p_values.contains(&LitVal::Bool(true));
            if is_bool_flag {
                let mut proves_true = choose_expr_proves_flag(key, p_vid);
                let mut proves_false = false;
                if let ExprKind::Local(l) = &*key.kind {
                    if let Some((_, Some(bound_set), _)) = branch.locals.iter().rev().find(|(id, _, _)| id == l) {
                        proves_true |= set_expr_proves_flag(bound_set, p_vid);
                    }
                }
                if self.p_kind == PhaseKind::KeySet {
                    let pv_expr = Expr::new(ExprKind::Var(p_vid), key.span);
                    proves_true |= branch_proves_in(branch, key, &pv_expr);
                    proves_false |= guards_prove_not_in(&branch.guards, key, &pv_expr);
                } else {
                    proves_true |= branch.guards.iter().any(|g| expr_proves_bool_map(g, p_vid, key, true));
                    proves_false |= branch.guards.iter().any(|g| expr_proves_bool_map(g, p_vid, key, false));
                }
                if proves_true || proves_false {
                    return match (proves_true, proves_false) {
                        (true, false) => BTreeSet::from([LitVal::Bool(true)]),
                        (false, true) => BTreeSet::from([LitVal::Bool(false)]),
                        (true, true) => BTreeSet::new(),
                        (false, false) => unreachable!(),
                    };
                }
                if self.p_kind == PhaseKind::KeySet {
                    return self.p_values.clone();
                }
            }
        }
        narrow_lit_set_from_guards(self.checker, p_place, self.p_values, &branch.guards)
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_slot_transition(
        &self,
        key_opt: Option<&Expr>,
        c_place: &Expr,
        p_place: &Expr,
        c_rhs: Option<&Expr>,
        p_post: Option<PhasePost<'_>>,
        allow_at: bool,
        branch: &ActionBranch,
        bounds: &BTreeMap<LitVal, Option<(i32, i32)>>,
        next: &mut BTreeMap<LitVal, Option<(i32, i32)>>,
    ) -> Option<()> {
        let guards = &branch.guards;
        let pre_phases = self.narrow_pre_phases(key_opt, p_place, branch);
        let pre =
            pre_phases.iter().filter_map(|ph| bounds.get(ph).copied().flatten()).reduce(|(l1, h1), (l2, h2)| (l1.min(l2), h1.max(h2)));
        let Some(pre) = pre else { return Some(()) };
        let Some(narrowed) = narrow_int_from_guards(self.checker, c_place, pre, guards) else { return Some(()) };
        let post_range = match c_rhs {
            None => narrowed,
            Some(rhs) => self.eval_counter_rhs(branch, c_place, rhs, narrowed, allow_at, bounds)?,
        };
        let post_phases = match p_post {
            None => pre_phases,
            Some(PhasePost::Lit(lv)) => BTreeSet::from([lv]),
            Some(PhasePost::Expr(rhs)) => {
                let mut post = BTreeSet::new();
                let mut may_unch = false;
                if collect_dag_rhs_lits(self.checker, guards, rhs, p_place, allow_at, &mut post, &mut may_unch) {
                    if may_unch {
                        post.extend(pre_phases);
                    }
                    post
                } else if let Some(affine) = eval_int_phase_rhs(self.checker, p_place, rhs, &pre_phases, allow_at) {
                    affine
                } else {
                    return None;
                }
            }
        };
        for ph in post_phases {
            if !self.p_values.contains(&ph) {
                return None;
            }
            join_phase_range(next, ph, post_range);
        }
        Some(())
    }

    fn eval_counter_rhs(
        &self,
        branch: &ActionBranch,
        place: &Expr,
        rhs: &Expr,
        pre: (i32, i32),
        allow_at: bool,
        bounds: &BTreeMap<LitVal, Option<(i32, i32)>>,
    ) -> Option<(i32, i32)> {
        let rhs = unwrap_branch_if(self.checker, &branch.guards, rhs);
        let mut sim_vars = self.cur_shapes.to_vec();
        let pre_sh = Shape::Int(Some(pre));
        match &mut sim_vars[self.c_var] {
            Shape::Func { range, .. } if self.c_dom.is_some() => {
                **range = overall_bound(bounds).map_or(Shape::Int(None), |r| Shape::Int(Some(r)));
            }
            slot => *slot = pre_sh.clone(),
        }
        let mut env = CheckEnv::default();
        for (id, _, sh) in &branch.locals {
            env.bind_local(*id, sh.clone(), None);
        }
        for g in &branch.guards {
            self.checker.apply_fact_with_vars(g, true, false, self.cur_shapes, &mut env);
        }
        let c_vid = VarId(self.c_var as u32);
        env.var_overrides.remove(&(c_vid, false));
        env.fn_app_overrides.retain(|(v, _, _), _| *v != c_vid);
        env.expr_overrides.retain(|(e, _, _)| !mentions_var_slot(e, self.c_var));
        if self.c_dom.is_some() {
            if let ExprKind::FnApp { func, args } = &*place.kind {
                if let Some(key) = fn_app_place(func, args, false) {
                    env.fn_app_overrides.insert(key, pre_sh.clone());
                } else {
                    env.expr_overrides.push((place.clone(), false, pre_sh.clone()));
                }
            }
        }
        if allow_at {
            env.at_shape = Some(pre_sh);
        }
        let mut steps = 2000;
        match self.checker.infer_expr(rhs, false, &sim_vars, &env, &mut steps) {
            Shape::Int(Some(r)) => Some(r),
            _ => None,
        }
    }
}

fn eval_int_phase_rhs(
    checker: &TotalityChecker<'_>,
    p_place: &Expr,
    rhs: &Expr,
    pre_phases: &BTreeSet<LitVal>,
    allow_at: bool,
) -> Option<BTreeSet<LitVal>> {
    let is_self = |e: &Expr| (allow_at && matches!(&*e.kind, ExprKind::At)) || expr_alpha_eq(e, false, p_place, false);
    let delta = match &*rhs.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => {
            return eval_int_phase_rhs(checker, p_place, &args[0], pre_phases, allow_at);
        }
        ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 => {
            if is_self(&args[0]) {
                checker.const_exact_i32(&args[1])?
            } else if is_self(&args[1]) {
                checker.const_exact_i32(&args[0])?
            } else {
                return None;
            }
        }
        ExprKind::Builtin { op: B::Minus, args } if args.len() == 2 && is_self(&args[0]) => {
            checker.const_exact_i32(&args[1])?.checked_neg()?
        }
        _ => return None,
    };
    let mut out = BTreeSet::new();
    for ph in pre_phases {
        let LitVal::Int(k) = ph else { return None };
        out.insert(LitVal::Int(k.checked_add(delta)?));
    }
    Some(out)
}

fn narrow_int_from_guards(checker: &TotalityChecker<'_>, place: &Expr, range: (i32, i32), guards: &[Expr]) -> Option<(i32, i32)> {
    let mut cur = range;
    for g in guards {
        cur = narrow_int_from_expr(checker, place, g, true, cur)?;
    }
    Some(cur)
}

fn narrow_int_from_expr(checker: &TotalityChecker<'_>, place: &Expr, g: &Expr, positive: bool, mut cur: (i32, i32)) -> Option<(i32, i32)> {
    match &*g.kind {
        ExprKind::And(es) if positive => {
            for item in es {
                cur = narrow_int_from_expr(checker, place, item, true, cur)?;
            }
            Some(cur)
        }
        ExprKind::Or(es) if !positive => {
            for item in es {
                cur = narrow_int_from_expr(checker, place, item, false, cur)?;
            }
            Some(cur)
        }
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => narrow_int_from_expr(checker, place, &args[0], positive, cur),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => narrow_int_from_expr(checker, place, &args[0], !positive, cur),
        ExprKind::Builtin { op: op @ (B::Lt | B::Le | B::Gt | B::Ge | B::Eq | B::Neq), args } if args.len() == 2 => {
            let eff_op = if positive { *op } else { negate_cmp(*op) };
            let (rel, k) = if expr_alpha_eq(&args[0], false, place, false) {
                let Some(k) = checker.const_exact_i32(&args[1]) else { return Some(cur) };
                (eff_op, k)
            } else if expr_alpha_eq(&args[1], false, place, false) {
                let Some(k) = checker.const_exact_i32(&args[0]) else { return Some(cur) };
                (flip_cmp(eff_op), k)
            } else {
                return Some(cur);
            };
            restrict_int_interval(cur, rel, k)
        }
        ExprKind::Builtin { op: B::In, args } if positive && args.len() == 2 && expr_alpha_eq(&args[0], false, place, false) => {
            let Some((lo, hi)) = static_int_set_range(checker, &args[1]) else { return Some(cur) };
            let nlo = cur.0.max(lo);
            let nhi = cur.1.min(hi);
            (nlo <= nhi).then_some((nlo, nhi))
        }
        _ => Some(cur),
    }
}

fn static_int_set_range(checker: &TotalityChecker<'_>, set: &Expr) -> Option<(i32, i32)> {
    let mut steps = 500;
    let empty_vars: &[Shape] = &[];
    let (elem, _, _) = checker.infer_set_info(set, false, empty_vars, &CheckEnv::default(), &mut steps);
    match elem {
        Shape::Int(Some(r)) => Some(r),
        _ => None,
    }
}

// ---- Flag initialization & guard predicates ----

fn init_bool_map_always_false(init: &Expr, f_var: usize) -> bool {
    match &*init.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => init_bool_map_always_false(&args[0], f_var),
        ExprKind::And(es) => es.iter().any(|e| init_bool_map_always_false(e, f_var)),
        ExprKind::Or(es) => !es.is_empty() && es.iter().all(|e| init_bool_map_always_false(e, f_var)),
        ExprKind::Quant { kind: QuantKind::Exists, body, .. } => init_bool_map_always_false(body, f_var),
        ExprKind::If { then, els, .. } => init_bool_map_always_false(then, f_var) && init_bool_map_always_false(els, f_var),
        ExprKind::Case { arms, other: Some(o) } => {
            arms.iter().all(|(_, b)| init_bool_map_always_false(b, f_var)) && init_bool_map_always_false(o, f_var)
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            let rhs = if matches!(&*args[0].kind, ExprKind::Var(v) if v.idx() == f_var) {
                &args[1]
            } else if matches!(&*args[1].kind, ExprKind::Var(v) if v.idx() == f_var) {
                &args[0]
            } else {
                return false;
            };
            matches!(&*rhs.kind, ExprKind::FnConstruct { body, .. } if matches!(&*body.kind, ExprKind::Bool(false)))
        }
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn set_expr_proves_flag(set: &Expr, f_var: VarId) -> bool {
    let target = Expr::new(ExprKind::Var(f_var), set.span);
    syntactic_subset_matches(set, &target, |bound, pred| {
        matches!(
            &bound.vars,
            BoundVars::Many(ids)
                if matches!(ids.as_slice(), [fid] if expr_proves_bool_map(pred, f_var, &Expr::new(ExprKind::Local(*fid), pred.span), true))
        )
    })
}

pub(in crate::optimize::phase::sym_totality) fn choose_expr_proves_flag(mut e: &Expr, f_var: VarId) -> bool {
    while let ExprKind::Builtin { op: B::TLCEval, args } = &*e.kind {
        if args.len() == 1 {
            e = &args[0];
        } else {
            break;
        }
    }
    let ExprKind::Choose { vars: BoundVars::Many(ids), set: Some(cset), body: cpred } = &*e.kind else { return false };
    let [v] = ids.as_slice() else { return false };
    set_expr_proves_flag(cset, f_var) || expr_proves_bool_map(cpred, f_var, &Expr::new(ExprKind::Local(*v), cpred.span), true)
}

fn is_bool_map_app(e: &Expr, f_var: VarId, key: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => is_bool_map_app(&args[0], f_var, key),
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            matches!(&*func.kind, ExprKind::Var(fv) if *fv == f_var) && expr_alpha_eq(&args[0], false, key, false)
        }
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn expr_proves_bool_map(g: &Expr, f_var: VarId, key: &Expr, expected: bool) -> bool {
    match &*g.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => expr_proves_bool_map(&args[0], f_var, key, expected),
        ExprKind::And(es) => es.iter().any(|e| expr_proves_bool_map(e, f_var, key, expected)),
        ExprKind::Builtin { op: B::Not, args } if !expected && args.len() == 1 => is_bool_map_app(&args[0], f_var, key),
        ExprKind::Builtin { op: B::In, args } if expected && args.len() == 2 => {
            expr_alpha_eq(&args[0], false, key, false) && set_expr_proves_flag(&args[1], f_var)
        }
        ExprKind::FnApp { .. } if expected => is_bool_map_app(g, f_var, key),
        ExprKind::Builtin { op: op @ (B::Eq | B::Neq), args } if args.len() == 2 => {
            let want = if *op == B::Eq { expected } else { !expected };
            let matches_side = |e: &Expr| {
                if *op == B::Eq && expected {
                    expr_proves_bool_map(e, f_var, key, true)
                } else {
                    is_bool_map_app(e, f_var, key)
                }
            };
            (matches!(&*args[1].kind, ExprKind::Bool(b) if *b == want) && matches_side(&args[0]))
                || (matches!(&*args[0].kind, ExprKind::Bool(b) if *b == want) && matches_side(&args[1]))
        }
        _ => false,
    }
}
