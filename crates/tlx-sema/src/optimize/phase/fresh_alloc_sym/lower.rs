//! Branch splitting, allocator `CHOOSE` hoisting, and `EquivRule` lowering for
//! `FreshAllocSymCertificate.lean`.

use std::collections::{BTreeMap, BTreeSet};

use tlx_front::cfg::CfgValue;

use super::schema::{expr_as_key_free_atom, expr_as_single_group, partition_init_conjuncts, FreshAllocSchema, WitnessSourceInfo};
use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::optimize::phase::choose_sym::expr_has_choose;
use crate::optimize::phase::equiv_sym::lower::LowerCtx;
use crate::optimize::phase::equiv_sym::{AtomKey, GroupInfo, MovedKeys};
use crate::optimize::phase::{
    collect_unchanged_vars, expr_alpha_eq, max_local, mentions_local, mentions_prime_or_unchanged, ordinary_unchanged, subst_primed_var,
    CheckSpec,
};
use crate::Program;

const MAX_BRANCHES: usize = 64;

#[derive(Clone, Debug)]
pub(super) struct RawBranch {
    pub(super) bounds: Vec<(LocalId, Expr)>,
    pub(super) conjuncts: Vec<Expr>,
}

#[derive(Clone, Debug)]
pub(super) struct LoweredInitBranch {
    pub(super) bounds: Vec<String>,
    pub(super) bounds_raw: Vec<Expr>,
    pub(super) guard: String,
    pub(super) guards_raw: Vec<Expr>,
    pub(super) inits: Vec<String>,
    pub(super) inits_raw: Vec<Expr>,
}

#[derive(Clone, Debug)]
pub(super) enum LoweredStepBound {
    FreeDom { lean: String, raw_dom: Expr },
    AllocSortKey,
    MemSetVar(VarId),
    MemMapSetVar { var: VarId, idx_lean: String, raw_idx: Expr },
}

#[derive(Clone, Debug)]
pub(super) enum MapUpdMeta {
    Unchanged,
    Single0 { val_expr: Expr },
    Broadcast1 { outer_sort: usize, val_expr: Expr },
    Single1 { idx_db: usize, val_expr: Expr },
}

#[derive(Clone, Debug)]
pub(super) enum SetUpdMeta {
    Unchanged,
    Add0 { elem: Expr },
    Rem0 { elem: Expr },
    BroadcastAdd1 { outer_sort: usize, elem: Expr },
    SingleAdd1 { idx_db: usize, elem: Expr },
    SingleRem1 { idx_db: usize, elem: Expr },
}

#[derive(Clone, Debug)]
pub(super) struct LoweredStepBranch {
    pub(super) bounds: Vec<LoweredStepBound>,
    pub(super) bound_locals: Vec<LocalId>,
    pub(super) pre_guard_lean: String,
    pub(super) pre_guards_raw: Vec<Expr>,
    pub(super) alloc_val_lean: Option<String>,
    pub(super) alloc_val_raw: Option<Expr>,
    pub(super) alloc_local: Option<LocalId>,
    pub(super) post_guard_lean: String,
    pub(super) post_guards_raw: Vec<Expr>,
    pub(super) updates_lean: Vec<String>,
    pub(super) updates_raw: Vec<Expr>,
    pub(super) map_upds: Vec<MapUpdMeta>,
    pub(super) set_upds: Vec<SetUpdMeta>,
}

#[derive(Clone, Debug)]
pub(super) struct LoweredFreshAllocModel {
    pub(super) init_branches: Vec<LoweredInitBranch>,
    pub(super) step_branches: Vec<LoweredStepBranch>,
    pub(super) witness_sources: Vec<WitnessSourceInfo>,
    pub(super) obs_lean: String,
    pub(super) init_obs_lean: String,
    pub(super) constraint_lean: String,
    pub(super) action_constraint_lean: String,
    pub(super) action_obs_lean: String,
    pub(super) constrained: bool,
}

struct FreshAllocSplitHooks;

impl crate::optimize::phase::BranchSplitHooks for FreshAllocSplitHooks {
    fn split_if(&self) -> bool {
        true
    }

    fn max_branches(&self) -> usize {
        MAX_BRANCHES
    }

    fn on_exists(&self, _bounds: &[Bound], body: &Expr) -> crate::optimize::phase::ExistsHandling {
        if mentions_prime_or_unchanged(body) {
            crate::optimize::phase::ExistsHandling::Hoist
        } else {
            crate::optimize::phase::ExistsHandling::KeepAtomic
        }
    }
}

/// Split an action or init formula into existentially quantified conjunctive
/// branches via the shared bounded phase splitter, hoisting action-bearing
/// existentials while keeping guard-only existentials atomic.
pub(super) fn split_action_branches(e: &Expr) -> Option<Vec<RawBranch>> {
    let branches = crate::optimize::phase::branches_with_hooks(e, &FreshAllocSplitHooks)?;
    if branches.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(branches.len());
    for b in branches {
        let mut bounds = Vec::new();
        for bnd in b.bounds {
            let BoundVars::Many(ids) = bnd.vars else { return None };
            for id in ids {
                bounds.push((id, bnd.set.clone()));
            }
        }
        out.push(RawBranch { bounds, conjuncts: b.terms });
    }
    Some(out)
}

/// Match `tbl[h] = val` or `val = tbl[h]` where `h == bound_id`.
fn match_tbl_eq(e: &Expr, tbl_var: VarId, bound_id: LocalId) -> Option<&Expr> {
    let ExprKind::Builtin { op: B::Eq, args } = &*e.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let is_tbl_h = |x: &Expr| match &*x.kind {
        ExprKind::FnApp { func, args: fargs } if fargs.len() == 1 => {
            matches!(&*func.kind, ExprKind::Var(v) if *v == tbl_var) && matches!(&*fargs[0].kind, ExprKind::Local(id) if *id == bound_id)
        }
        _ => false,
    };
    if is_tbl_h(&args[0]) {
        Some(&args[1])
    } else if is_tbl_h(&args[1]) {
        Some(&args[0])
    } else {
        None
    }
}

fn is_alloc_domain(dom: &Expr, g_alloc: usize, tbl_var: VarId, groups: &[GroupInfo], consts: &BTreeMap<ConstId, &CfgValue>) -> bool {
    if expr_as_single_group(dom, groups, consts) == Some(g_alloc) {
        return true;
    }
    matches!(
        &*dom.kind,
        ExprKind::Builtin { op: B::Domain, args }
            if args.len() == 1 && matches!(&*args[0].kind, ExprKind::Var(v) if *v == tbl_var)
    )
}

/// Match `CHOOSE h \in dom : tbl[h] = rhs` and return `rhs`.
fn match_choose_tbl_eq<'a>(
    e: &'a Expr,
    schema: &FreshAllocSchema,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
) -> Option<&'a Expr> {
    let ExprKind::Choose { vars: BoundVars::Many(ids), set: Some(dom), body } = &*e.kind else {
        return None;
    };
    if ids.len() != 1 || !is_alloc_domain(dom, schema.g_alloc, schema.tbl_var, groups, consts) {
        return None;
    }
    match_tbl_eq(body, schema.tbl_var, ids[0])
}

/// Match `\E h \in dom : tbl[h] = rhs` and return `rhs`.
fn match_exists_tbl_eq<'a>(
    e: &'a Expr,
    schema: &FreshAllocSchema,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
) -> Option<&'a Expr> {
    let ExprKind::Quant { kind: QuantKind::Exists, bounds, body } = &*e.kind else {
        return None;
    };
    if bounds.len() != 1 {
        return None;
    }
    let BoundVars::Many(ids) = &bounds[0].vars else { return None };
    if ids.len() != 1 || !is_alloc_domain(&bounds[0].set, schema.g_alloc, schema.tbl_var, groups, consts) {
        return None;
    }
    match_tbl_eq(body, schema.tbl_var, ids[0])
}

/// Match either branch order of the memo/alloc `CHOOSE` idiom and return `v_expr`:
/// - `IF \E h \in G : tbl[h] = v THEN CHOOSE h \in G : tbl[h] = v ELSE CHOOSE h \in G : tbl[h] = empty`
/// - `IF ~\E h \in G : tbl[h] = v THEN CHOOSE h \in G : tbl[h] = empty ELSE CHOOSE h \in G : tbl[h] = v`
fn match_alloc_ite<'a>(
    e: &'a Expr,
    schema: &FreshAllocSchema,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    all_keys: &MovedKeys,
) -> Option<&'a Expr> {
    let ExprKind::If { cond, then, els } = &*e.kind else { return None };
    let (v_cond, memo_branch, alloc_branch) = if let Some(v) = match_exists_tbl_eq(cond, schema, groups, consts) {
        (v, then, els)
    } else if let ExprKind::Builtin { op: B::Not, args } = &*cond.kind {
        if args.len() != 1 {
            return None;
        }
        let v = match_exists_tbl_eq(&args[0], schema, groups, consts)?;
        (v, els, then)
    } else {
        return None;
    };
    let v_memo = match_choose_tbl_eq(memo_branch, schema, groups, consts)?;
    let empty_rhs = match_choose_tbl_eq(alloc_branch, schema, groups, consts)?;
    if !expr_alpha_eq(v_cond, v_memo) {
        return None;
    }
    if expr_as_key_free_atom(empty_rhs, consts, all_keys).as_ref() != Some(&schema.empty_atom) {
        return None;
    }
    Some(v_cond)
}

/// Find the first memo/alloc `CHOOSE` `IF` expression in `e` using the
/// canonical exhaustive HIR child traversal (`visit::children`).
fn find_first_alloc_ite(
    e: &Expr,
    schema: &FreshAllocSchema,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    all_keys: &MovedKeys,
) -> Option<Expr> {
    if let Some(v) = match_alloc_ite(e, schema, groups, consts, all_keys) {
        return Some(v.clone());
    }
    let mut found = None;
    crate::visit::children(e, &mut |child| {
        if found.is_none() {
            found = find_first_alloc_ite(child, schema, groups, consts, all_keys);
        }
    });
    found
}

/// Replace every alpha-equivalent occurrence of `alloc_ite(target_v)` with
/// `Local(h_local)` via the canonical exhaustive mutable HIR child traversal
/// (`visit::children_mut`).
fn replace_alloc_ite(
    e: &Expr,
    target_v: &Expr,
    h_local: LocalId,
    schema: &FreshAllocSchema,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    all_keys: &MovedKeys,
) -> Expr {
    fn rewrite(
        e: &mut Expr,
        target_v: &Expr,
        h_local: LocalId,
        schema: &FreshAllocSchema,
        groups: &[GroupInfo],
        consts: &BTreeMap<ConstId, &CfgValue>,
        all_keys: &MovedKeys,
    ) {
        if let Some(v) = match_alloc_ite(e, schema, groups, consts, all_keys) {
            if expr_alpha_eq(v, target_v) {
                *e = Expr::new(ExprKind::Local(h_local), e.span);
                return;
            }
        }
        crate::visit::children_mut(e, &mut |child| {
            rewrite(child, target_v, h_local, schema, groups, consts, all_keys);
        });
    }
    let mut out = e.clone();
    rewrite(&mut out, target_v, h_local, schema, groups, consts, all_keys);
    out
}

fn fold_conj_lean(forms: &[String]) -> String {
    let mut it = forms.iter();
    let Some(first) = it.next() else {
        return "(Form.truth true)".to_string();
    };
    it.fold(first.clone(), |acc, f| format!("(Form.conj {acc} {f})"))
}

/// Lower one `Init` branch using the canonical `partition_init_conjuncts` split
/// shared with schema inference and validation.
fn lower_init_branch(program: &Program, rb: &RawBranch, ctx: &mut LowerCtx<'_>) -> Option<LoweredInitBranch> {
    let nvars = program.vars.len();
    let (inits_raw, guards_raw) = partition_init_conjuncts(&rb.conjuncts, nvars)?;
    ctx.with_scope(|scope| {
        let mut bound_leans = Vec::with_capacity(rb.bounds.len());
        let mut bounds_raw = Vec::with_capacity(rb.bounds.len());
        for (id, dom) in &rb.bounds {
            let dom_lean = scope.lower_set_pred(dom, false)?;
            bound_leans.push(dom_lean);
            bounds_raw.push(dom.clone());
            scope.bind_local(*id, Some(dom));
        }
        let mut guard_leans = Vec::with_capacity(guards_raw.len());
        for g in &guards_raw {
            guard_leans.push(scope.lower_form(g, false)?);
        }
        let mut inits = Vec::with_capacity(nvars);
        for e in &inits_raw {
            inits.push(scope.lower_expr(e, false)?);
        }
        Some(LoweredInitBranch { bounds: bound_leans, bounds_raw, guard: fold_conj_lean(&guard_leans), guards_raw, inits, inits_raw })
    })
}

fn match_primed_var_eq(c: &Expr) -> Option<(VarId, &Expr)> {
    let ExprKind::Builtin { op: B::Eq, args } = &*c.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let as_prime_var = |e: &Expr| match &*e.kind {
        ExprKind::Builtin { op: B::Prime, args: pa } if pa.len() == 1 => match &*pa[0].kind {
            ExprKind::Var(v) => Some(*v),
            _ => None,
        },
        _ => None,
    };
    if let Some(v) = as_prime_var(&args[0]) {
        return Some((v, &args[1]));
    }
    if let Some(v) = as_prime_var(&args[1]) {
        return Some((v, &args[0]));
    }
    None
}

/// Extract primed updates and unprimed guards from a step branch, performing
/// fixed-point forward substitution of `v' = rhs` (and `UNCHANGED v`) into
/// sibling guards and variable updates. When a variable has multiple equalities
/// `v' = e1 /\ v' = e2`, prefers a defining equality containing `CHOOSE` (or
/// otherwise the first definition) and retains every additional equality as a
/// guard (`e1 = e2` after substitution), preserving exact TLA+ semantics
/// regardless of conjunct order.
fn partition_step_conjuncts(conjuncts: &[Expr], nvars: usize) -> Option<(Vec<Expr>, Vec<Expr>)> {
    let mut updates: Vec<Option<Expr>> = vec![None; nvars];
    let mut pending_eqs: Vec<(VarId, Expr, Expr)> = Vec::new();
    let mut raw_guards: Vec<Expr> = Vec::new();
    for c in conjuncts {
        if let ExprKind::Builtin { op: B::Unchanged, args } = &*c.kind {
            if args.len() != 1 || !ordinary_unchanged(&args[0]) {
                return None;
            }
            let mut vars = Vec::new();
            collect_unchanged_vars(&args[0], &mut vars);
            for v in vars {
                let unch_rhs = Expr::new(ExprKind::Var(v), c.span);
                if updates[v.idx()].is_some() {
                    let eq = Expr::new(
                        ExprKind::Builtin {
                            op: B::Eq,
                            args: vec![Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![unch_rhs.clone()] }, c.span), unch_rhs],
                        },
                        c.span,
                    );
                    raw_guards.push(eq);
                } else {
                    updates[v.idx()] = Some(unch_rhs);
                }
            }
            continue;
        }
        if let Some((v, rhs)) = match_primed_var_eq(c) {
            if !mentions_prime_or_unchanged(rhs) {
                match &updates[v.idx()] {
                    None => updates[v.idx()] = Some(rhs.clone()),
                    Some(prev) if !expr_has_choose(prev) && expr_has_choose(rhs) => {
                        let old = updates[v.idx()].replace(rhs.clone()).unwrap();
                        let old_eq = Expr::new(
                            ExprKind::Builtin {
                                op: B::Eq,
                                args: vec![
                                    Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![Expr::new(ExprKind::Var(v), c.span)] }, c.span),
                                    old,
                                ],
                            },
                            c.span,
                        );
                        raw_guards.push(old_eq);
                    }
                    Some(_) => raw_guards.push(c.clone()),
                }
            } else {
                pending_eqs.push((v, rhs.clone(), c.clone()));
            }
            continue;
        }
        raw_guards.push(c.clone());
    }
    // Fixed-point substitute resolved `v' = rhs` into pending updates and guards.
    for _ in 0..=nvars {
        let mut progress = false;
        let mut still = Vec::new();
        for (v, mut rhs, orig) in pending_eqs {
            if updates[v.idx()].is_some() {
                raw_guards.push(orig);
                progress = true;
                continue;
            }
            for (u_idx, u_opt) in updates.iter().enumerate() {
                if let Some(u_rhs) = u_opt {
                    subst_primed_var(&mut rhs, VarId(u_idx as u32), u_rhs);
                }
            }
            if !mentions_prime_or_unchanged(&rhs) {
                updates[v.idx()] = Some(rhs);
                progress = true;
            } else {
                still.push((v, rhs, orig));
            }
        }
        pending_eqs = still;
        if pending_eqs.is_empty() || !progress {
            break;
        }
    }
    if !pending_eqs.is_empty() {
        return None;
    }
    let upds: Vec<Expr> = updates.into_iter().collect::<Option<Vec<_>>>()?;
    let mut guards = Vec::with_capacity(raw_guards.len());
    for mut g in raw_guards {
        if mentions_prime_or_unchanged(&g) {
            for (u_idx, u_rhs) in upds.iter().enumerate() {
                subst_primed_var(&mut g, VarId(u_idx as u32), u_rhs);
            }
        }
        if mentions_prime_or_unchanged(&g) {
            return None;
        }
        guards.push(g);
    }
    Some((guards, upds))
}

fn lower_tbl_update(
    rhs: &Expr,
    schema: &FreshAllocSchema,
    alloc_local: Option<LocalId>,
    alloc_val: Option<&Expr>,
    ctx: &mut LowerCtx<'_>,
) -> Option<String> {
    let tbl_idx = schema.tbl_var.idx();
    if let ExprKind::Var(v) = &*rhs.kind {
        if *v == schema.tbl_var && alloc_local.is_none() {
            return Some(format!("(Expr.var (Sum.inl (Fin.mk {tbl_idx} (by decide))))"));
        }
    }
    let h_id = alloc_local?;
    let v_expr = alloc_val?;
    let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
    if !matches!(&*base.kind, ExprKind::Var(v) if *v == schema.tbl_var) || updates.len() != 1 {
        return None;
    }
    let (path, val) = &updates[0];
    let [ExceptKey::Index(ixs)] = path.as_slice() else { return None };
    if ixs.len() != 1 || !matches!(&*ixs[0].kind, ExprKind::Local(id) if *id == h_id) {
        return None;
    }
    if !expr_alpha_eq(val, v_expr) {
        return None;
    }
    let val_lean = ctx.with_at_local(|ctx| ctx.lower_expr(val, false))?;
    Some(format!("(Expr.except (Expr.var (Sum.inl (Fin.mk {tbl_idx} (by decide)))) (Expr.localVar 0) {val_lean})"))
}

fn lower_last_update(rhs: &Expr, lv: VarId, alloc_local: Option<LocalId>) -> Option<String> {
    let lv_idx = lv.idx();
    match alloc_local {
        None => {
            if matches!(&*rhs.kind, ExprKind::Var(v) if *v == lv) {
                Some(format!("(Expr.var (Sum.inl (Fin.mk {lv_idx} (by decide))))"))
            } else {
                None
            }
        }
        Some(h_id) => {
            if matches!(&*rhs.kind, ExprKind::Local(id) if *id == h_id) {
                Some("(Expr.localVar 0)".to_string())
            } else {
                None
            }
        }
    }
}

fn lower_map_default_update(
    rhs: &Expr,
    mv: VarId,
    outer_sort: Option<usize>,
    alloc_local: Option<LocalId>,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Option<(String, MapUpdMeta)> {
    let mv_idx = mv.idx();
    if matches!(&*rhs.kind, ExprKind::Var(v) if *v == mv) {
        return Some((format!("(Expr.var (Sum.inl (Fin.mk {mv_idx} (by decide))))"), MapUpdMeta::Unchanged));
    }
    let h_id = alloc_local?;
    match outer_sort {
        None => {
            let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
            if !matches!(&*base.kind, ExprKind::Var(v) if *v == mv) || updates.len() != 1 {
                return None;
            }
            let (path, val) = &updates[0];
            let [ExceptKey::Index(ixs)] = path.as_slice() else { return None };
            if ixs.len() != 1 || !matches!(&*ixs[0].kind, ExprKind::Local(id) if *id == h_id) {
                return None;
            }
            let val_lean = ctx.with_at_local(|ctx| ctx.lower_expr(val, false))?;
            Some((
                format!("(Expr.except (Expr.var (Sum.inl (Fin.mk {mv_idx} (by decide)))) (Expr.localVar 0) {val_lean})"),
                MapUpdMeta::Single0 { val_expr: val.clone() },
            ))
        }
        Some(g_outer) => {
            if let ExprKind::FnConstruct { bounds, body } = &*rhs.kind {
                if bounds.len() == 1
                    && bounds[0].vars.locals().len() == 1
                    && expr_as_single_group(&bounds[0].set, groups, consts) == Some(g_outer)
                {
                    let o_id = bounds[0].vars.locals()[0];
                    if let ExprKind::Except { base, updates } = &*body.kind {
                        let base_ok = match &*base.kind {
                            ExprKind::FnApp { func, args } if args.len() == 1 => {
                                matches!(&*func.kind, ExprKind::Var(v) if *v == mv)
                                    && matches!(&*args[0].kind, ExprKind::Local(id) if *id == o_id)
                            }
                            _ => false,
                        };
                        if base_ok && updates.len() == 1 {
                            let (path, val) = &updates[0];
                            if let [ExceptKey::Index(ixs)] = path.as_slice() {
                                if ixs.len() == 1 && matches!(&*ixs[0].kind, ExprKind::Local(id) if *id == h_id) {
                                    let mask = ctx.mask_lean_str(1u16 << g_outer);
                                    let val_lean = ctx.with_scope(|scope| {
                                        scope.bind_sym_key(o_id, g_outer);
                                        scope.push_at();
                                        scope.lower_expr(val, false)
                                    })?;
                                    return Some((
                                        format!(
                                            "(Expr.fnConstruct (Expr.groupSet ({mask})) (Expr.except (Expr.fnApp (Expr.var (Sum.inl (Fin.mk {mv_idx} (by decide)))) (Expr.localVar 0)) (Expr.localVar 1) {val_lean}))"
                                        ),
                                        MapUpdMeta::Broadcast1 { outer_sort: g_outer, val_expr: val.clone() },
                                    ));
                                }
                            }
                        }
                    }
                }
            }
            // single1: `[mv EXCEPT ![o][h] = val]` or `[mv EXCEPT ![o] = [@ EXCEPT ![h] = val]]`
            let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
            if !matches!(&*base.kind, ExprKind::Var(v) if *v == mv) || updates.len() != 1 {
                return None;
            }
            let (path, urhs) = &updates[0];
            let (o_local, val) = match path.as_slice() {
                [ExceptKey::Index(o_ixs), ExceptKey::Index(h_ixs)] if o_ixs.len() == 1 && h_ixs.len() == 1 => {
                    let ExprKind::Local(o_id) = &*o_ixs[0].kind else { return None };
                    if !matches!(&*h_ixs[0].kind, ExprKind::Local(id) if *id == h_id) {
                        return None;
                    }
                    (*o_id, urhs)
                }
                [ExceptKey::Index(o_ixs)] if o_ixs.len() == 1 => {
                    let ExprKind::Local(o_id) = &*o_ixs[0].kind else { return None };
                    let ExprKind::Except { base: ib, updates: iu } = &*urhs.kind else { return None };
                    if !matches!(&*ib.kind, ExprKind::At) || iu.len() != 1 {
                        return None;
                    }
                    let [ExceptKey::Index(h_ixs)] = iu[0].0.as_slice() else { return None };
                    if h_ixs.len() != 1 || !matches!(&*h_ixs[0].kind, ExprKind::Local(id) if *id == h_id) {
                        return None;
                    }
                    (*o_id, &iu[0].1)
                }
                _ => return None,
            };
            let idx_db = ctx.lookup_local_index(o_local)?;
            if idx_db == 0 {
                return None;
            }
            let val_lean = ctx.with_scope(|scope| {
                scope.push_at();
                scope.push_at();
                scope.lower_expr(val, false)
            })?;
            Some((
                format!(
                    "(Expr.except (Expr.var (Sum.inl (Fin.mk {mv_idx} (by decide)))) (Expr.localVar {idx_db}) (Expr.except (Expr.localVar 0) (Expr.localVar 1) {val_lean}))"
                ),
                MapUpdMeta::Single1 { idx_db: idx_db - 1, val_expr: val.clone() },
            ))
        }
    }
}

fn match_cup_singleton(e: &Expr, is_base: impl Fn(&Expr) -> bool) -> Option<&Expr> {
    let ExprKind::Builtin { op: B::Cup, args } = &*e.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    if is_base(&args[0]) {
        if let ExprKind::SetEnum(xs) = &*args[1].kind {
            if xs.len() == 1 {
                return Some(&xs[0]);
            }
        }
    }
    if is_base(&args[1]) {
        if let ExprKind::SetEnum(xs) = &*args[0].kind {
            if xs.len() == 1 {
                return Some(&xs[0]);
            }
        }
    }
    None
}

fn match_diff_singleton(e: &Expr, is_base: impl Fn(&Expr) -> bool) -> Option<&Expr> {
    let ExprKind::Builtin { op: B::SetMinus, args } = &*e.kind else { return None };
    if args.len() != 2 || !is_base(&args[0]) {
        return None;
    }
    if let ExprKind::SetEnum(xs) = &*args[1].kind {
        if xs.len() == 1 {
            return Some(&xs[0]);
        }
    }
    None
}

fn lower_elem_fixed_update(
    rhs: &Expr,
    ev: VarId,
    outer_sort: Option<usize>,
    has_alloc: bool,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Option<(String, SetUpdMeta)> {
    let ev_idx = ev.idx();
    if matches!(&*rhs.kind, ExprKind::Var(v) if *v == ev) {
        return Some((format!("(Expr.var (Sum.inl (Fin.mk {ev_idx} (by decide))))"), SetUpdMeta::Unchanged));
    }
    match outer_sort {
        None => {
            let is_ev = |x: &Expr| matches!(&*x.kind, ExprKind::Var(v) if *v == ev);
            if let Some(elem) = match_cup_singleton(rhs, is_ev) {
                let elem_lean = ctx.lower_expr(elem, false)?;
                return Some((
                    format!("(Expr.cup (Expr.var (Sum.inl (Fin.mk {ev_idx} (by decide)))) (Expr.setEnum [{elem_lean}]))"),
                    SetUpdMeta::Add0 { elem: elem.clone() },
                ));
            }
            if let Some(elem) = match_diff_singleton(rhs, is_ev) {
                let elem_lean = ctx.lower_expr(elem, false)?;
                return Some((
                    format!("(Expr.setMinus (Expr.var (Sum.inl (Fin.mk {ev_idx} (by decide)))) (Expr.setEnum [{elem_lean}]))"),
                    SetUpdMeta::Rem0 { elem: elem.clone() },
                ));
            }
            None
        }
        Some(g_outer) => {
            if let ExprKind::FnConstruct { bounds, body } = &*rhs.kind {
                if bounds.len() == 1
                    && bounds[0].vars.locals().len() == 1
                    && expr_as_single_group(&bounds[0].set, groups, consts) == Some(g_outer)
                {
                    let o_id = bounds[0].vars.locals()[0];
                    let is_ev_o = |x: &Expr| match &*x.kind {
                        ExprKind::FnApp { func, args } if args.len() == 1 => {
                            matches!(&*func.kind, ExprKind::Var(v) if *v == ev)
                                && matches!(&*args[0].kind, ExprKind::Local(id) if *id == o_id)
                        }
                        _ => false,
                    };
                    if let Some(elem) = match_cup_singleton(body, is_ev_o) {
                        let mask = ctx.mask_lean_str(1u16 << g_outer);
                        let elem_lean = ctx.with_sym_key_local(o_id, g_outer, |ctx| ctx.lower_expr(elem, false))?;
                        return Some((
                            format!(
                                "(Expr.fnConstruct (Expr.groupSet ({mask})) (Expr.cup (Expr.fnApp (Expr.var (Sum.inl (Fin.mk {ev_idx} (by decide)))) (Expr.localVar 0)) (Expr.setEnum [{elem_lean}])))"
                            ),
                            SetUpdMeta::BroadcastAdd1 { outer_sort: g_outer, elem: elem.clone() },
                        ));
                    }
                }
            }
            let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
            if !matches!(&*base.kind, ExprKind::Var(v) if *v == ev) || updates.len() != 1 {
                return None;
            }
            let (path, urhs) = &updates[0];
            let [ExceptKey::Index(o_ixs)] = path.as_slice() else { return None };
            if o_ixs.len() != 1 {
                return None;
            }
            let ExprKind::Local(o_id) = &*o_ixs[0].kind else { return None };
            let idx_db = ctx.lookup_local_index(*o_id)?;
            let idx_shift = usize::from(has_alloc);
            if idx_db < idx_shift {
                return None;
            }
            let is_at_or_evo = |x: &Expr| {
                matches!(&*x.kind, ExprKind::At)
                    || matches!(&*x.kind, ExprKind::FnApp { func, args } if args.len() == 1
                        && matches!(&*func.kind, ExprKind::Var(v) if *v == ev)
                        && matches!(&*args[0].kind, ExprKind::Local(id) if *id == *o_id))
            };
            if let Some(elem) = match_cup_singleton(urhs, is_at_or_evo) {
                let elem_lean = ctx.with_at_local(|ctx| ctx.lower_expr(elem, false))?;
                return Some((
                    format!(
                        "(Expr.except (Expr.var (Sum.inl (Fin.mk {ev_idx} (by decide)))) (Expr.localVar {idx_db}) (Expr.cup (Expr.localVar 0) (Expr.setEnum [{elem_lean}])))"
                    ),
                    SetUpdMeta::SingleAdd1 { idx_db: idx_db - idx_shift, elem: elem.clone() },
                ));
            }
            if let Some(elem) = match_diff_singleton(urhs, is_at_or_evo) {
                let elem_lean = ctx.with_at_local(|ctx| ctx.lower_expr(elem, false))?;
                return Some((
                    format!(
                        "(Expr.except (Expr.var (Sum.inl (Fin.mk {ev_idx} (by decide)))) (Expr.localVar {idx_db}) (Expr.setMinus (Expr.localVar 0) (Expr.setEnum [{elem_lean}])))"
                    ),
                    SetUpdMeta::SingleRem1 { idx_db: idx_db - idx_shift, elem: elem.clone() },
                ));
            }
            None
        }
    }
}

/// Lower existential step bounds left-to-right, pushing each bound into `ctx`
/// on success and rolling back all pushed locals, `check_env`, and `used_groups`
/// on `None` or unwinding.
fn lower_step_bounds(
    bounds: &[(LocalId, Expr)],
    schema: &FreshAllocSchema,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Option<(Vec<LoweredStepBound>, Vec<LocalId>)> {
    ctx.with_rollback_on_none(|scope| {
        let mut lowered_bounds = Vec::with_capacity(bounds.len());
        let mut bound_locals = Vec::with_capacity(bounds.len());
        for (id, dom) in bounds {
            let lb = if expr_as_single_group(dom, groups, consts) == Some(schema.g_alloc) {
                scope.bind_sym_key(*id, schema.g_alloc);
                LoweredStepBound::AllocSortKey
            } else if let ExprKind::Var(v) = &*dom.kind {
                if schema.elem_fixed_vars.iter().any(|ef| ef.var == *v && ef.outer_sort.is_none()) {
                    scope.bind_local(*id, Some(dom));
                    LoweredStepBound::MemSetVar(*v)
                } else {
                    let dom_lean = scope.lower_set_pred(dom, false)?;
                    scope.bind_local(*id, Some(dom));
                    LoweredStepBound::FreeDom { lean: dom_lean, raw_dom: dom.clone() }
                }
            } else if let ExprKind::FnApp { func, args } = &*dom.kind {
                if args.len() == 1
                    && matches!(&*func.kind, ExprKind::Var(v) if schema.elem_fixed_vars.iter().any(|ef| ef.var == *v && ef.outer_sort.is_some()))
                {
                    let ExprKind::Var(v) = &*func.kind else { unreachable!() };
                    let idx_lean = scope.lower_expr(&args[0], false)?;
                    scope.bind_local(*id, Some(dom));
                    LoweredStepBound::MemMapSetVar { var: *v, idx_lean, raw_idx: args[0].clone() }
                } else {
                    let dom_lean = scope.lower_set_pred(dom, false)?;
                    scope.bind_local(*id, Some(dom));
                    LoweredStepBound::FreeDom { lean: dom_lean, raw_dom: dom.clone() }
                }
            } else {
                let dom_lean = scope.lower_set_pred(dom, false)?;
                scope.bind_local(*id, Some(dom));
                LoweredStepBound::FreeDom { lean: dom_lean, raw_dom: dom.clone() }
            };
            lowered_bounds.push(lb);
            bound_locals.push(*id);
        }
        Some((lowered_bounds, bound_locals))
    })
}

/// Lower one `Next` step branch.
#[allow(clippy::too_many_arguments)]
fn lower_step_branch(
    program: &Program,
    schema: &FreshAllocSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    rb: &RawBranch,
    ctx: &mut LowerCtx<'_>,
    next_local: &mut u32,
) -> Option<LoweredStepBranch> {
    let nvars = program.vars.len();
    let (raw_guards, raw_upds) = partition_step_conjuncts(&rb.conjuncts, nvars)?;

    // Detect & hoist memo/alloc `CHOOSE` `IF` expression.
    let alloc_v = raw_guards.iter().chain(raw_upds.iter()).find_map(|e| find_first_alloc_ite(e, schema, groups, consts, all_keys));

    let (alloc_local, guards, upds) = if let Some(ref v_expr) = alloc_v {
        if mentions_prime_or_unchanged(v_expr) {
            return None;
        }
        let h_id = LocalId(*next_local);
        *next_local += 1;
        let g2: Vec<Expr> = raw_guards.iter().map(|e| replace_alloc_ite(e, v_expr, h_id, schema, groups, consts, all_keys)).collect();
        let u2: Vec<Expr> = raw_upds.iter().map(|e| replace_alloc_ite(e, v_expr, h_id, schema, groups, consts, all_keys)).collect();
        (Some(h_id), g2, u2)
    } else {
        (None, raw_guards, raw_upds)
    };

    let (pre_guards, post_guards): (Vec<Expr>, Vec<Expr>) =
        if let Some(h_id) = alloc_local { guards.into_iter().partition(|g| !mentions_local(g, h_id)) } else { (guards, Vec::new()) };

    ctx.with_scope(|scope| {
        let (lowered_bounds, bound_locals) = lower_step_bounds(&rb.bounds, schema, groups, consts, scope)?;

        let mut pre_leans = Vec::with_capacity(pre_guards.len());
        for g in &pre_guards {
            let gl = scope.lower_form(g, false)?;
            scope.apply_positive_fact(g);
            pre_leans.push(gl);
        }
        let pre_guard_lean = fold_conj_lean(&pre_leans);
        let alloc_val_lean = match &alloc_v {
            None => None,
            Some(v) => Some(scope.lower_expr(v, false)?),
        };

        if let Some(h_id) = alloc_local {
            scope.bind_sym_key(h_id, schema.g_alloc);
        }

        let mut post_leans = Vec::with_capacity(post_guards.len());
        for g in &post_guards {
            let gl = scope.lower_form(g, false)?;
            scope.apply_positive_fact(g);
            post_leans.push(gl);
        }
        let post_guard_lean = fold_conj_lean(&post_leans);

        let mut updates_lean = vec![String::new(); nvars];
        let mut map_upds = Vec::with_capacity(schema.map_defaults.len());
        let mut set_upds = Vec::with_capacity(schema.elem_fixed_vars.len());

        updates_lean[schema.tbl_var.idx()] = lower_tbl_update(&upds[schema.tbl_var.idx()], schema, alloc_local, alloc_v.as_ref(), scope)?;
        if let Some((lv, _)) = &schema.last_var {
            updates_lean[lv.idx()] = lower_last_update(&upds[lv.idx()], *lv, alloc_local)?;
        }
        for md in &schema.map_defaults {
            let (lean, meta) = lower_map_default_update(&upds[md.var.idx()], md.var, md.outer_sort, alloc_local, groups, consts, scope)?;
            updates_lean[md.var.idx()] = lean;
            map_upds.push(meta);
        }
        for ef in &schema.elem_fixed_vars {
            let (lean, meta) =
                lower_elem_fixed_update(&upds[ef.var.idx()], ef.var, ef.outer_sort, alloc_local.is_some(), groups, consts, scope)?;
            updates_lean[ef.var.idx()] = lean;
            set_upds.push(meta);
        }

        Some(LoweredStepBranch {
            bounds: lowered_bounds,
            bound_locals,
            pre_guard_lean,
            pre_guards_raw: pre_guards,
            alloc_val_lean,
            alloc_val_raw: alloc_v,
            alloc_local,
            post_guard_lean,
            post_guards_raw: post_guards,
            updates_lean,
            updates_raw: upds,
            map_upds,
            set_upds,
        })
    })
}

/// Find all record field paths (depth `<= 3`) along which `container` extracts to
/// an expression alpha-equivalent to `target` (either by descending into a
/// `Record` literal `container` or by peeling `Field` projections off `target`).
fn find_extract_paths(
    container: &Expr,
    target: &Expr,
    all_keys: &MovedKeys,
    depth: usize,
    prefix: &mut Vec<AtomKey>,
    out: &mut Vec<Vec<AtomKey>>,
) {
    // Check `container` directly and also peel `Field` projections off `target`
    // (e.g. `container = signedBlock`, `target = signedBlock.block` -> `["block"]`).
    let mut cur_target = target;
    let mut rev_suffix = Vec::new();
    loop {
        if expr_alpha_eq(container, cur_target) {
            let mut full = prefix.clone();
            full.extend(rev_suffix.iter().rev().cloned());
            if !out.contains(&full) {
                out.push(full);
            }
        }
        if depth + rev_suffix.len() >= 3 {
            break;
        }
        if let ExprKind::Field { record, field } = &*cur_target.kind {
            if all_keys.contains_str(field) {
                break;
            }
            rev_suffix.push(AtomKey::Str(field.clone()));
            cur_target = record;
        } else {
            break;
        }
    }
    if depth >= 3 {
        return;
    }
    if let ExprKind::Record(fs) = &*container.kind {
        let mut seen = BTreeSet::new();
        if fs.iter().any(|(k, _)| !seen.insert(k.clone())) {
            return;
        }
        for (fname, fval) in fs {
            if all_keys.contains_str(fname) {
                continue;
            }
            prefix.push(AtomKey::Str(fname.clone()));
            find_extract_paths(fval, target, all_keys, depth + 1, prefix, out);
            prefix.pop();
        }
    }
}

/// Structurally infer retained `WitnessSourceInfo`s when `tbl_var` is omitted from `VIEW`.
fn infer_witness_sources(
    schema: &FreshAllocSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    step_branches: &[LoweredStepBranch],
) -> Vec<WitnessSourceInfo> {
    if schema.retained[schema.tbl_var.idx()] {
        return Vec::new();
    }
    let mut sources = Vec::new();
    for (mi, md) in schema.map_defaults.iter().enumerate() {
        if !schema.retained[md.var.idx()] {
            continue;
        }
        if let Some(g_o) = md.outer_sort {
            if groups[g_o].keys.is_empty() {
                continue;
            }
        }
        let mut common_paths: Option<Vec<Vec<AtomKey>>> = None;
        for br in step_branches {
            let Some(ref v_expr) = br.alloc_val_raw else { continue };
            let val_expr = match &br.map_upds[mi] {
                MapUpdMeta::Unchanged => continue,
                MapUpdMeta::Single0 { val_expr } | MapUpdMeta::Broadcast1 { val_expr, .. } | MapUpdMeta::Single1 { val_expr, .. } => {
                    val_expr
                }
            };
            let mut paths = Vec::new();
            find_extract_paths(val_expr, v_expr, all_keys, 0, &mut Vec::new(), &mut paths);
            common_paths = Some(match common_paths {
                None => paths,
                Some(prev) => prev.into_iter().filter(|p| paths.contains(p)).collect(),
            });
        }
        if let Some(paths) = common_paths {
            if let Some(val_path) = paths.into_iter().next() {
                sources.push(WitnessSourceInfo::MapSource {
                    var: md.var,
                    outer_sort: md.outer_sort,
                    val_path,
                    empty_atom: md.default_atom.clone(),
                });
            }
        }
    }
    for (ei, ef) in schema.elem_fixed_vars.iter().enumerate() {
        if !schema.retained[ef.var.idx()] {
            continue;
        }
        if let Some(g_o) = ef.outer_sort {
            if groups[g_o].keys.is_empty() {
                continue;
            }
        }
        let mut common_pairs: Option<Vec<(Vec<AtomKey>, Vec<AtomKey>)>> = None;
        for br in step_branches {
            let (Some(ref v_expr), Some(h_id)) = (&br.alloc_val_raw, br.alloc_local) else { continue };
            let elem = match &br.set_upds[ei] {
                SetUpdMeta::Add0 { elem } | SetUpdMeta::BroadcastAdd1 { elem, .. } | SetUpdMeta::SingleAdd1 { elem, .. } => elem,
                _ => continue,
            };
            let h_expr = Expr::new(ExprKind::Local(h_id), elem.span);
            let mut kpaths = Vec::new();
            let mut vpaths = Vec::new();
            find_extract_paths(elem, &h_expr, all_keys, 0, &mut Vec::new(), &mut kpaths);
            find_extract_paths(elem, v_expr, all_keys, 0, &mut Vec::new(), &mut vpaths);
            let mut pairs = Vec::new();
            for kp in &kpaths {
                for vp in &vpaths {
                    pairs.push((kp.clone(), vp.clone()));
                }
            }
            common_pairs = Some(match common_pairs {
                None => pairs,
                Some(prev) => prev.into_iter().filter(|p| pairs.contains(p)).collect(),
            });
        }
        if let Some(pairs) = common_pairs {
            if let Some((key_path, val_path)) = pairs.into_iter().next() {
                sources.push(WitnessSourceInfo::SetSource { var: ef.var, outer_sort: ef.outer_sort, key_path, val_path });
            }
        }
    }
    sources
}

/// Lower the full `FreshAllocSymRule` model (init branches, step branches,
/// witness sources, and observation/constraint formulas) via `LowerCtx`.
#[allow(clippy::too_many_arguments)]
pub(super) fn lower_model(
    program: &Program,
    schema: &FreshAllocSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    init_branches: &[RawBranch],
    step_branches: &[RawBranch],
    spec: CheckSpec<'_>,
    ctx: &mut LowerCtx<'_>,
    base_local: u32,
) -> Option<LoweredFreshAllocModel> {
    let mut next_local = base_local;
    for rb in init_branches.iter().chain(step_branches.iter()) {
        for (id, d) in &rb.bounds {
            next_local = next_local.max(id.0 + 1).max(max_local(d) + 1);
        }
        for c in &rb.conjuncts {
            next_local = next_local.max(max_local(c) + 1);
        }
    }
    let lowered_inits: Vec<LoweredInitBranch> =
        init_branches.iter().map(|rb| lower_init_branch(program, rb, ctx)).collect::<Option<_>>()?;
    let lowered_steps: Vec<LoweredStepBranch> = step_branches
        .iter()
        .map(|rb| lower_step_branch(program, schema, groups, all_keys, consts, rb, ctx, &mut next_local))
        .collect::<Option<_>>()?;

    let witness_sources = infer_witness_sources(schema, groups, all_keys, &lowered_steps);

    let obs_lean = crate::optimize::phase::equiv_sym::lower_form_conj(ctx, spec.invariants, false)?;
    let init_obs_lean = crate::optimize::phase::equiv_sym::lower_form_conj(ctx, spec.init_props, false)?;
    let constraint_lean = crate::optimize::phase::equiv_sym::lower_form_conj(ctx, spec.constraints, false)?;
    let action_constraint_lean = crate::optimize::phase::equiv_sym::lower_form_conj(ctx, spec.action_constraints, true)?;
    let action_obs_lean = crate::optimize::phase::equiv_sym::lower_form_conj(ctx, spec.action_props, true)?;

    // Intern all schema and witness atoms so atom IDs are available before emission.
    ctx.atom_id_of(schema.empty_atom.clone());
    if let Some((_, ref ek)) = schema.last_var {
        ctx.atom_id_of(ek.clone());
    }
    for md in &schema.map_defaults {
        ctx.atom_id_of(md.default_atom.clone());
    }
    for ws in &witness_sources {
        match ws {
            WitnessSourceInfo::MapSource { val_path, empty_atom, .. } => {
                ctx.atom_id_of(empty_atom.clone());
                for f in val_path {
                    ctx.atom_id_of(f.clone());
                }
            }
            WitnessSourceInfo::SetSource { key_path, val_path, .. } => {
                for f in key_path.iter().chain(val_path.iter()) {
                    ctx.atom_id_of(f.clone());
                }
            }
        }
    }

    Some(LoweredFreshAllocModel {
        init_branches: lowered_inits,
        step_branches: lowered_steps,
        witness_sources,
        obs_lean,
        init_obs_lean,
        constraint_lean,
        action_constraint_lean,
        action_obs_lean,
        constrained: spec.is_constrained(),
    })
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::sync::Arc;

    use tlx_front::ast::Span;
    use tlx_front::cfg::parse_cfg;

    use super::*;
    use crate::optimize::phase::equiv_sym::{collect_const_bindings, validate_subgroup};
    use crate::optimize::phase::fresh_alloc_sym::schema::{ElemFixedInfo, MapDefaultInfo};
    use crate::optimize::phase::sym_norm::SymNormalizer;
    use crate::optimize::phase::sym_totality::{collect_const_info, Shape, TotalityChecker};
    use crate::optimize::phase::{SymGroup, SymSubgroup};

    const FRESH_TEST_TLA: &str = r#"
---- MODULE FreshLowerScopeTest ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS Hash, Node, Empty
VARIABLES tbl, mp, seen

HashOf(v) ==
  IF \E h \in Hash : tbl[h] = v
  THEN CHOOSE h \in Hash : tbl[h] = v
  ELSE CHOOSE h \in Hash : tbl[h] = Empty

Init ==
  /\ tbl = [h \in Hash |-> Empty]
  /\ mp = [n \in Node |-> [h \in Hash |-> Empty]]
  /\ seen = {}

Next ==
  \E n \in Node :
    LET h == HashOf(n)
    IN /\ tbl' = [tbl EXCEPT ![h] = n]
       /\ mp' = [mp EXCEPT ![n][h] = n]
       /\ seen' = seen \cup {h}
====
"#;

    const FRESH_TEST_CFG: &str = r#"
CONSTANTS
  Hash = {h1, h2}
  Node = {n1, n2}
  Empty = Empty
INIT Init
NEXT Next
"#;

    fn span() -> Span {
        Span::default()
    }

    fn assert_false_expr() -> Expr {
        Expr::new(
            ExprKind::Builtin {
                op: B::Assert,
                args: vec![Expr::new(ExprKind::Bool(false), span()), Expr::new(ExprKind::Str("boom".into()), span())],
            },
            span(),
        )
    }

    fn build_fixture() -> (Program, tlx_front::cfg::Config, Vec<GroupInfo>, MovedKeys, Vec<Vec<Vec<usize>>>, FreshAllocSchema) {
        let dir = tlx_testkit::TempDir::with_spec("FreshLowerScopeTest", FRESH_TEST_TLA, FRESH_TEST_CFG);
        let mut prog = Program::load(&dir.join("FreshLowerScopeTest.tla"), &[]).expect("load");
        prog.resolve_all_root();
        let cfg = parse_cfg(FRESH_TEST_CFG).expect("cfg");
        let sg = SymSubgroup {
            groups: vec![SymGroup::model(vec!["h1".into(), "h2".into()]), SymGroup::model(vec!["n1".into(), "n2".into()])],
            generators: vec![vec![vec![1, 0], vec![0, 1]], vec![vec![0, 1], vec![1, 0]]],
        };
        let (groups, all_keys, gens) = validate_subgroup(&sg).expect("valid subgroup");
        let schema = FreshAllocSchema {
            g_alloc: 0,
            tbl_var: VarId(0),
            empty_atom: AtomKey::Model(Arc::from("Empty")),
            last_var: None,
            map_defaults: vec![MapDefaultInfo { var: VarId(1), outer_sort: Some(1), default_atom: AtomKey::Model(Arc::from("Empty")) }],
            elem_fixed_vars: vec![ElemFixedInfo { var: VarId(2), outer_sort: None }],
            retained: vec![true, true, true],
        };
        (prog, cfg, groups, all_keys, gens, schema)
    }

    fn def_expr(prog: &mut Program, name: &str) -> Expr {
        let Some(RootSymbol::Def(id)) = prog.lookup_root(name) else {
            panic!("missing {name}");
        };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, prog.defs[id.idx()].span)
    }

    fn const_expr(prog: &Program, name: &str) -> Expr {
        let cid = prog
            .consts
            .iter()
            .position(|c| c.name.as_ref() == name)
            .map(|i| ConstId(i as u32))
            .unwrap_or_else(|| panic!("missing const {name}"));
        Expr::new(ExprKind::Const(cid), span())
    }

    #[test]
    fn lower_init_branch_restores_ctx_on_midway_none() {
        let (mut prog, cfg, groups, all_keys, gens, _schema) = build_fixture();
        let init_root = def_expr(&mut prog, "Init");
        let next_root = def_expr(&mut prog, "Next");
        let consts = collect_const_bindings(&prog, &cfg).expect("consts");
        let const_info = collect_const_info(&prog, &cfg);
        let mut norm = SymNormalizer::for_equiv_with_config(&prog, &cfg);
        let init = norm.normalize(&init_root).expect("init");
        let next = norm.normalize_with_current_state(&next_root).expect("next");
        let empty_folds = HashMap::new();
        let totality = TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
            &prog,
            &groups,
            &all_keys,
            const_info,
            &init,
            &next,
            Some(&empty_folds),
            norm.rec_ops.clone(),
            Some(&gens),
            None,
        );
        let mut ctx = LowerCtx::for_subgroup(&prog, &groups, &all_keys, &consts, &totality, &gens, None);

        let hash_const = const_expr(&prog, "Hash");
        let l0 = LocalId(50);
        let l1 = LocalId(51);
        let l0_expr = Expr::new(ExprKind::Local(l0), span());
        let eq =
            |v: VarId, rhs: Expr| Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![Expr::new(ExprKind::Var(v), span()), rhs] }, span());

        // Failure on 2nd bound after binding `l0 \in Hash`.
        let rb_bad_bound = RawBranch {
            bounds: vec![(l0, hash_const.clone()), (l1, assert_false_expr())],
            conjuncts: vec![eq(VarId(0), l0_expr.clone()), eq(VarId(1), l0_expr.clone()), eq(VarId(2), l0_expr.clone())],
        };
        assert!(lower_init_branch(&prog, &rb_bad_bound, &mut ctx).is_none());
        assert_eq!(ctx.local_depth(), 0);
        assert_eq!(ctx.used_groups, 0);
        assert!(ctx.lookup_local_index(l0).is_none());
        assert!(matches!(ctx.infer_expr_shape(&l0_expr), Shape::Top));

        // Failure on guard after binding `l0 \in Hash`.
        let rb_bad_guard = RawBranch {
            bounds: vec![(l0, hash_const.clone())],
            conjuncts: vec![
                assert_false_expr(),
                eq(VarId(0), l0_expr.clone()),
                eq(VarId(1), l0_expr.clone()),
                eq(VarId(2), l0_expr.clone()),
            ],
        };
        assert!(lower_init_branch(&prog, &rb_bad_guard, &mut ctx).is_none());
        assert_eq!(ctx.local_depth(), 0);
        assert_eq!(ctx.used_groups, 0);
        assert!(ctx.lookup_local_index(l0).is_none());

        // Failure on init expression after binding `l0 \in Hash`.
        let rb_bad_init = RawBranch {
            bounds: vec![(l0, hash_const.clone())],
            conjuncts: vec![eq(VarId(0), l0_expr.clone()), eq(VarId(1), assert_false_expr()), eq(VarId(2), l0_expr.clone())],
        };
        assert!(lower_init_branch(&prog, &rb_bad_init, &mut ctx).is_none());
        assert_eq!(ctx.local_depth(), 0);
        assert_eq!(ctx.used_groups, 0);
        assert!(ctx.lookup_local_index(l0).is_none());

        // Subsequent valid init branch succeeds with exact De Bruijn index 0.
        let rb_ok = RawBranch {
            bounds: vec![(l0, hash_const)],
            conjuncts: vec![eq(VarId(0), l0_expr.clone()), eq(VarId(1), l0_expr.clone()), eq(VarId(2), l0_expr)],
        };
        let lowered = lower_init_branch(&prog, &rb_ok, &mut ctx).expect("valid init branch lowers");
        assert_eq!(lowered.inits[0], "(Expr.localVar 0)");
        assert_eq!(ctx.local_depth(), 0);
        assert_eq!(ctx.used_groups, 1 << 0);
    }

    #[test]
    fn lower_step_bounds_and_branch_restore_ctx_on_midway_none() {
        let (mut prog, cfg, groups, all_keys, gens, schema) = build_fixture();
        let init_root = def_expr(&mut prog, "Init");
        let next_root = def_expr(&mut prog, "Next");
        let consts = collect_const_bindings(&prog, &cfg).expect("consts");
        let const_info = collect_const_info(&prog, &cfg);
        let mut norm = SymNormalizer::for_equiv_with_config(&prog, &cfg);
        let init = norm.normalize(&init_root).expect("init");
        let next = norm.normalize_with_current_state(&next_root).expect("next");
        let empty_folds = HashMap::new();
        let totality = TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
            &prog,
            &groups,
            &all_keys,
            const_info,
            &init,
            &next,
            Some(&empty_folds),
            norm.rec_ops.clone(),
            Some(&gens),
            None,
        );
        let mut ctx = LowerCtx::for_subgroup(&prog, &groups, &all_keys, &consts, &totality, &gens, None);

        let hash_const = const_expr(&prog, "Hash");
        let node_const = const_expr(&prog, "Node");
        let l0 = LocalId(60);
        let l1 = LocalId(61);
        let l0_expr = Expr::new(ExprKind::Local(l0), span());

        // 1. `lower_step_bounds` fails on 2nd bound after pushing `l0 \in Hash` (AllocSortKey).
        let bad_bounds = vec![(l0, hash_const.clone()), (l1, assert_false_expr())];
        assert!(lower_step_bounds(&bad_bounds, &schema, &groups, &consts, &mut ctx).is_none());
        assert_eq!(ctx.local_depth(), 0);
        assert_eq!(ctx.used_groups, 0);
        assert!(ctx.lookup_local_index(l0).is_none());
        assert!(matches!(ctx.infer_expr_shape(&l0_expr), Shape::Top));

        // 2. `lower_step_branch` fails in pre_guards after binding bounds + applying a positive fact.
        let valid_step_branches = split_action_branches(&next).expect("split next");
        let mut bad_pre = valid_step_branches[0].clone();
        bad_pre.conjuncts.insert(0, Expr::new(ExprKind::Builtin { op: B::In, args: vec![l0_expr.clone(), hash_const.clone()] }, span()));
        bad_pre.bounds.insert(0, (l0, hash_const.clone()));
        bad_pre.conjuncts.push(assert_false_expr());
        let mut next_local = 100;
        assert!(lower_step_branch(&prog, &schema, &groups, &all_keys, &consts, &bad_pre, &mut ctx, &mut next_local).is_none());
        assert_eq!(ctx.local_depth(), 0);
        assert_eq!(ctx.used_groups, 0);
        assert!(ctx.lookup_local_index(l0).is_none());
        assert!(matches!(ctx.infer_expr_shape(&l0_expr), Shape::Top));

        // 3. `lower_step_branch` fails in update lowering (bare `?`) after binding step bounds + alloc_local.
        let mut bad_upd = valid_step_branches[0].clone();
        for c in &mut bad_upd.conjuncts {
            if let Some((v, _)) = match_primed_var_eq(c) {
                if v == VarId(2) {
                    *c = Expr::new(
                        ExprKind::Builtin {
                            op: B::Eq,
                            args: vec![
                                Expr::new(
                                    ExprKind::Builtin { op: B::Prime, args: vec![Expr::new(ExprKind::Var(VarId(2)), span())] },
                                    span(),
                                ),
                                assert_false_expr(),
                            ],
                        },
                        span(),
                    );
                }
            }
        }
        assert!(lower_step_branch(&prog, &schema, &groups, &all_keys, &consts, &bad_upd, &mut ctx, &mut next_local).is_none());
        assert_eq!(ctx.local_depth(), 0);
        assert_eq!(ctx.used_groups, 0);

        // 4. Subsequent valid `lower_step_branch` on the same `ctx` succeeds with exact De Bruijn indices.
        let ok = lower_step_branch(&prog, &schema, &groups, &all_keys, &consts, &valid_step_branches[0], &mut ctx, &mut next_local)
            .expect("valid step branch lowers after prior failures");
        assert_eq!(ctx.local_depth(), 0);
        assert_eq!(ctx.used_groups, (1 << 0) | (1 << 1));
        assert!(
            ok.updates_lean[0].contains("(Expr.localVar 0)"),
            "tbl update should bind alloc_local at De Bruijn 0: {}",
            ok.updates_lean[0]
        );
        assert!(
            ok.updates_lean[1].contains("(Expr.localVar 1)"),
            "mp update should address outer node local at De Bruijn 1: {}",
            ok.updates_lean[1]
        );
        // Also verify direct `lower_step_bounds` succeeds cleanly inside `with_scope`.
        let bound_ok = ctx.with_scope(|scope| {
            let (lbs, ids) = lower_step_bounds(&[(l0, node_const)], &schema, &groups, &consts, scope)?;
            assert_eq!(lbs.len(), 1);
            assert_eq!(ids, vec![l0]);
            assert_eq!(scope.lookup_local_index(l0), Some(0));
            Some(())
        });
        assert!(bound_ok.is_some());
        assert_eq!(ctx.local_depth(), 0);
    }

    #[test]
    fn fresh_alloc_syntactic_perturbations_produce_identical_updates() {
        let tla_perturbed = FRESH_TEST_TLA
            .replace("tbl[h] = v", "v = tbl[h]")
            .replace(
                "IF \\E h \\in Hash : v = tbl[h]\n  THEN CHOOSE h \\in Hash : v = tbl[h]\n  ELSE CHOOSE h \\in Hash : tbl[h] = Empty",
                "IF ~(\\E h \\in Hash : v = tbl[h])\n  THEN CHOOSE h \\in Hash : Empty = tbl[h]\n  ELSE CHOOSE h \\in Hash : v = tbl[h]",
            )
            .replace("mp' = [mp EXCEPT ![n][h] = n]", "[mp EXCEPT ![n] = [@ EXCEPT ![h] = n]] = mp'");

        let run = |src: &str| {
            let dir = tlx_testkit::TempDir::with_spec("FreshLowerScopeTest", src, FRESH_TEST_CFG);
            let mut prog = Program::load(&dir.join("FreshLowerScopeTest.tla"), &[]).expect("load");
            prog.resolve_all_root();
            let cfg = parse_cfg(FRESH_TEST_CFG).expect("cfg");
            let sg = SymSubgroup {
                groups: vec![SymGroup::model(vec!["h1".into(), "h2".into()]), SymGroup::model(vec!["n1".into(), "n2".into()])],
                generators: vec![vec![vec![1, 0], vec![0, 1]], vec![vec![0, 1], vec![1, 0]]],
            };
            let (groups, all_keys, gens) = validate_subgroup(&sg).expect("valid subgroup");
            let init_root = def_expr(&mut prog, "Init");
            let next_root = def_expr(&mut prog, "Next");
            let consts = collect_const_bindings(&prog, &cfg).expect("consts");
            let const_info = collect_const_info(&prog, &cfg);
            let mut norm = SymNormalizer::for_equiv_with_config(&prog, &cfg);
            let init = norm.normalize(&init_root).expect("init");
            let next = norm.normalize_with_current_state(&next_root).expect("next");
            let empty_folds = HashMap::new();
            let totality = TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
                &prog,
                &groups,
                &all_keys,
                const_info,
                &init,
                &next,
                Some(&empty_folds),
                norm.rec_ops.clone(),
                Some(&gens),
                None,
            );
            let schema = FreshAllocSchema {
                g_alloc: 0,
                tbl_var: VarId(0),
                empty_atom: AtomKey::Model(Arc::from("Empty")),
                last_var: None,
                map_defaults: vec![MapDefaultInfo { var: VarId(1), outer_sort: Some(1), default_atom: AtomKey::Model(Arc::from("Empty")) }],
                elem_fixed_vars: vec![ElemFixedInfo { var: VarId(2), outer_sort: None }],
                retained: vec![true, true, true],
            };
            let mut ctx = LowerCtx::for_subgroup(&prog, &groups, &all_keys, &consts, &totality, &gens, None);
            let step_branches = split_action_branches(&next).expect("split next");
            let mut next_local = norm.local + 10;
            lower_step_branch(&prog, &schema, &groups, &all_keys, &consts, &step_branches[0], &mut ctx, &mut next_local)
                .expect("step branch lowers")
        };

        let base = run(FRESH_TEST_TLA);
        let pert = run(&tla_perturbed);
        assert_eq!(base.updates_lean, pert.updates_lean);
        assert_eq!(base.pre_guard_lean, pert.pre_guard_lean);
        assert_eq!(base.post_guard_lean, pert.post_guard_lean);
        assert_eq!(base.alloc_val_lean, pert.alloc_val_lean);
    }
}
