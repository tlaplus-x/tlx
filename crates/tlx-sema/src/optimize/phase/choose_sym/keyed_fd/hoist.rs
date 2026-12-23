//! Projected `CHOOSE` site extraction and hoisting (`StepItem.letExpr` + `StepItem.choose`).
//!
//! Soundness: NEVER hoists out of quantifiers, comprehensions, function constructors,
//! disjunctions, implications, or arbitrary `IF` branches (which could alter empty-witness
//! error semantics or reference inner bound locals). Any remaining `CHOOSE` must pass
//! `LowerCtx`'s strict key-free non-empty `CHOOSE` checker.

use std::collections::{BTreeMap, BTreeSet};

use tlx_front::cfg::CfgValue;

use super::lower::{
    alloc_local, extract_key_free_atom_id, extract_simple_expr, match_local_field_eq, match_local_field_neq_atom, PinnedField,
    RawChooseSite, SimpleExpr, StepItemLowered,
};
use super::schema::{MapStepRaw, ModelSchema, MsgStepRaw};
use crate::optimize::phase::choose_sym::domain_infer::expr_has_choose;
use crate::optimize::phase::equiv_sym::lower::{LowerCtx, LowerScope};
use crate::optimize::phase::equiv_sym::{fold_form_conj, AtomKey, GroupInfo, MovedKeys};
use crate::optimize::phase::hir_util::expr_alpha_eq_primed;
use crate::optimize::phase::sym_totality::join_shape_pub;
use crate::optimize::phase::{flatten_conjuncts, mentions_local, try_subst_local, variable};
use crate::{builtins::Builtin as B, hir::*, visit};

#[allow(clippy::too_many_arguments)]
pub(super) fn hoist_choose_in_map_step(
    raw: MapStepRaw,
    schema: &ModelSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    scope: &mut LowerScope<'_, '_>,
    next_local: &mut u32,
    items: &mut Vec<StepItemLowered>,
) -> Option<MapStepRaw> {
    match raw {
        MapStepRaw::Keep => Some(MapStepRaw::Keep),
        MapStepRaw::SetEntry { key_exprs, val_expr } => {
            let mut nkeys = Vec::with_capacity(key_exprs.len());
            for ke in &key_exprs {
                nkeys.push(hoist_choose_sites_in_expr(ke, schema, groups, all_keys, consts, scope, next_local, items, false)?);
            }
            let nval = hoist_choose_sites_in_expr(&val_expr, schema, groups, all_keys, consts, scope, next_local, items, false)?;
            Some(MapStepRaw::SetEntry { key_exprs: nkeys, val_expr: nval })
        }
        MapStepRaw::UpdateFields { key_exprs, updates } => {
            let mut nkeys = Vec::with_capacity(key_exprs.len());
            for ke in &key_exprs {
                nkeys.push(hoist_choose_sites_in_expr(ke, schema, groups, all_keys, consts, scope, next_local, items, false)?);
            }
            let mut nupd = Vec::with_capacity(updates.len());
            for (f, ue) in &updates {
                let nu = hoist_choose_sites_in_expr(ue, schema, groups, all_keys, consts, scope, next_local, items, false)?;
                nupd.push((f.clone(), nu));
            }
            Some(MapStepRaw::UpdateFields { key_exprs: nkeys, updates: nupd })
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn hoist_choose_in_msg_step(
    raw: MsgStepRaw,
    schema: &ModelSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    scope: &mut LowerScope<'_, '_>,
    next_local: &mut u32,
    items: &mut Vec<StepItemLowered>,
) -> Option<MsgStepRaw> {
    match raw {
        MsgStepRaw::Keep => Some(MsgStepRaw::Keep),
        MsgStepRaw::AddRecord(fields) => {
            let mut nf = Vec::with_capacity(fields.len());
            for (f, e) in &fields {
                let ne = hoist_choose_sites_in_expr(e, schema, groups, all_keys, consts, scope, next_local, items, false)?;
                nf.push((f.clone(), ne));
            }
            Some(MsgStepRaw::AddRecord(nf))
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn hoist_choose_sites_in_expr(
    e: &Expr,
    schema: &ModelSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    scope: &mut LowerScope<'_, '_>,
    next_local: &mut u32,
    items: &mut Vec<StepItemLowered>,
    obs_only: bool,
) -> Option<Expr> {
    if !expr_has_choose(e) {
        return Some(e.clone());
    }

    // Pattern 1: Sentinel-guarded `IF active = sentinel THEN fallback ELSE (CHOOSE m \in S : P(m)).f`
    // (or swapped `=` / `#` / `~(active = sentinel)`).
    if let ExprKind::If { cond, then, els } = &*e.kind {
        if let Some((active_expr, sentinel_atom, fallback_expr, choose_proj_expr)) =
            match_sentinel_choose_ite(cond, then, els, all_keys, consts, scope)
        {
            if let Some(site_lid) = try_hoist_single_site(
                Some((active_expr, sentinel_atom, fallback_expr)),
                choose_proj_expr,
                schema,
                groups,
                all_keys,
                consts,
                scope,
                next_local,
                items,
                obs_only,
            )? {
                return Some(Expr::new(ExprKind::Local(site_lid), e.span));
            }
        }
        return Some(e.clone());
    }

    // Pattern 2: Unconditional `(CHOOSE m \in S : P(m)).f`.
    if matches!(&*e.kind, ExprKind::Field { record, .. } if matches!(&*record.kind, ExprKind::Choose { .. })) {
        if let Some(site_lid) = try_hoist_single_site(None, e, schema, groups, all_keys, consts, scope, next_local, items, obs_only)? {
            return Some(Expr::new(ExprKind::Local(site_lid), e.span));
        }
        return Some(e.clone());
    }

    // Recurse ONLY into strictly, unconditionally evaluated unprimed child positions (never
    // into Prime, Unchanged, Enabled, Compose, Implies, Or, es[1..] of short-circuiting And,
    // Quant, SetFilter, SetMap, FnConstruct, If, Case, or Choose).
    match &*e.kind {
        ExprKind::And(es) if !es.is_empty() => {
            let mut out = es.clone();
            out[0] = hoist_choose_sites_in_expr(&es[0], schema, groups, all_keys, consts, scope, next_local, items, obs_only)?;
            Some(Expr::new(ExprKind::And(out), e.span))
        }
        ExprKind::Builtin { op, args } if is_strict_unprimed_builtin(*op) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(hoist_choose_sites_in_expr(a, schema, groups, all_keys, consts, scope, next_local, items, obs_only)?);
            }
            Some(Expr::new(ExprKind::Builtin { op: *op, args: out }, e.span))
        }
        ExprKind::Record(fields) => {
            let mut out = Vec::with_capacity(fields.len());
            for (f, v) in fields {
                let nv = hoist_choose_sites_in_expr(v, schema, groups, all_keys, consts, scope, next_local, items, obs_only)?;
                out.push((f.clone(), nv));
            }
            Some(Expr::new(ExprKind::Record(out), e.span))
        }
        ExprKind::Tuple(es) => {
            let mut out = Vec::with_capacity(es.len());
            for x in es {
                out.push(hoist_choose_sites_in_expr(x, schema, groups, all_keys, consts, scope, next_local, items, obs_only)?);
            }
            Some(Expr::new(ExprKind::Tuple(out), e.span))
        }
        ExprKind::SetEnum(es) => {
            let mut out = Vec::with_capacity(es.len());
            for x in es {
                out.push(hoist_choose_sites_in_expr(x, schema, groups, all_keys, consts, scope, next_local, items, obs_only)?);
            }
            Some(Expr::new(ExprKind::SetEnum(out), e.span))
        }
        ExprKind::Field { record, field } => {
            let nr = hoist_choose_sites_in_expr(record, schema, groups, all_keys, consts, scope, next_local, items, obs_only)?;
            Some(Expr::new(ExprKind::Field { record: nr, field: field.clone() }, e.span))
        }
        ExprKind::FnApp { func, args } => {
            let nf = hoist_choose_sites_in_expr(func, schema, groups, all_keys, consts, scope, next_local, items, obs_only)?;
            let mut na = Vec::with_capacity(args.len());
            for a in args {
                na.push(hoist_choose_sites_in_expr(a, schema, groups, all_keys, consts, scope, next_local, items, obs_only)?);
            }
            Some(Expr::new(ExprKind::FnApp { func: nf, args: na }, e.span))
        }
        _ => Some(e.clone()),
    }
}

fn is_strict_unprimed_builtin(op: B) -> bool {
    !op.is_volatile() && (op.is_strict_value_op() || op == B::Not)
}

fn match_sentinel_choose_ite<'a>(
    cond: &'a Expr,
    then: &'a Expr,
    els: &'a Expr,
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Option<(&'a Expr, usize, &'a Expr, &'a Expr)> {
    let is_choose_proj =
        |ex: &Expr| matches!(&*ex.kind, ExprKind::Field { record, .. } if matches!(&*record.kind, ExprKind::Choose { .. }));
    let (active, atom, eq_polarity) = match &*cond.kind {
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            if let Some(a) = extract_key_free_atom_id(&args[1], all_keys, consts, ctx) {
                (&args[0], a, true)
            } else if let Some(a) = extract_key_free_atom_id(&args[0], all_keys, consts, ctx) {
                (&args[1], a, true)
            } else {
                return None;
            }
        }
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
            if let Some(a) = extract_key_free_atom_id(&args[1], all_keys, consts, ctx) {
                (&args[0], a, false)
            } else if let Some(a) = extract_key_free_atom_id(&args[0], all_keys, consts, ctx) {
                (&args[1], a, false)
            } else {
                return None;
            }
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            let ExprKind::Builtin { op: B::Eq, args: eq_args } = &*args[0].kind else { return None };
            if eq_args.len() != 2 {
                return None;
            }
            if let Some(a) = extract_key_free_atom_id(&eq_args[1], all_keys, consts, ctx) {
                (&eq_args[0], a, false)
            } else if let Some(a) = extract_key_free_atom_id(&eq_args[0], all_keys, consts, ctx) {
                (&eq_args[1], a, false)
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let (fallback, choose_proj) = if eq_polarity { (then, els) } else { (els, then) };
    if !is_choose_proj(choose_proj) || expr_has_choose(fallback) {
        return None;
    }
    Some((active, atom, fallback, choose_proj))
}

struct PartitionedConjuncts {
    tag_field: usize,
    tag_atom: usize,
    raw_pins: Vec<(usize, String, Option<SimpleExpr>, Expr)>,
    active_neqs: Vec<(usize, usize)>,
    extra_conjuncts: Vec<Expr>,
}

fn partition_choose_conjuncts(
    raw_conjuncts: &[Expr],
    m_local: LocalId,
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    ctx: &mut LowerCtx<'_>,
) -> Option<Option<PartitionedConjuncts>> {
    let mut atom_pins: Vec<(usize, usize, String, Option<SimpleExpr>, Expr)> = Vec::new();
    let mut raw_pins: Vec<(usize, String, Option<SimpleExpr>, Expr)> = Vec::new();
    let mut active_neqs: Vec<(usize, usize)> = Vec::new();
    let mut extra_conjuncts: Vec<Expr> = Vec::new();
    let mut seen_pin_fields: BTreeSet<usize> = BTreeSet::new();

    for c in raw_conjuncts {
        if let Some((fname, rhs)) = match_local_field_eq(c, m_local) {
            if !mentions_local(rhs, m_local) {
                if let Some(fid) = ctx.str_atom_id_checked(&fname) {
                    if seen_pin_fields.insert(fid) {
                        let rhs_lean = ctx.lower_expr(rhs, false)?;
                        let rhs_simple = extract_simple_expr(rhs, ctx);
                        if let Some(aid) = extract_key_free_atom_id(rhs, all_keys, consts, ctx) {
                            atom_pins.push((fid, aid, rhs_lean, rhs_simple, rhs.clone()));
                        } else {
                            raw_pins.push((fid, rhs_lean, rhs_simple, rhs.clone()));
                        }
                        continue;
                    }
                }
            }
        }
        if let Some((fname, aid)) = match_local_field_neq_atom(c, m_local, all_keys, consts, ctx) {
            if let Some(fid) = ctx.str_atom_id_checked(&fname) {
                active_neqs.push((fid, aid));
                continue;
            }
        }
        extra_conjuncts.push(c.clone());
    }

    let Some(tag_pos) = atom_pins
        .iter()
        .position(|(_, aid, _, _, _)| matches!(ctx.atoms.get(*aid), Some(AtomKey::Str(_))))
        .or_else(|| (!atom_pins.is_empty()).then_some(0))
    else {
        return Some(None);
    };
    let (tag_field, tag_atom, _, _, _) = atom_pins.remove(tag_pos);
    for (fid, _, lean, simp, rhs) in atom_pins {
        raw_pins.push((fid, lean, simp, rhs));
    }
    Some(Some(PartitionedConjuncts { tag_field, tag_atom, raw_pins, active_neqs, extra_conjuncts }))
}

#[allow(clippy::too_many_arguments)]
fn try_hoist_single_site(
    sentinel: Option<(&Expr, usize, &Expr)>,
    choose_proj_expr: &Expr,
    schema: &ModelSchema,
    _groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    scope: &mut LowerScope<'_, '_>,
    next_local: &mut u32,
    items: &mut Vec<StepItemLowered>,
    obs_only: bool,
) -> Option<Option<LocalId>> {
    let ExprKind::Field { record, field: proj_field_name } = &*choose_proj_expr.kind else {
        return Some(None);
    };
    let ExprKind::Choose { vars: BoundVars::Many(vs), set: Some(choose_set), body: choose_body } = &*record.kind else {
        return Some(None);
    };
    if vs.len() != 1 {
        return Some(None);
    }
    let m_local = vs[0];
    let Some((msid, mut raw_conjuncts)) = unwrap_msg_set_filters(choose_set, m_local, schema) else {
        return Some(None);
    };
    let mut body_conjuncts = Vec::new();
    flatten_conjuncts(choose_body, &mut body_conjuncts);
    raw_conjuncts.extend(body_conjuncts.into_iter().cloned());

    let items_len = items.len();
    let mut declined = false;
    let hoisted = scope.with_rollback_on_none(|inner| {
        let mut active_replacement: Option<(Expr, LocalId)> = None;
        let mut fallback_shape = None;
        let cond_and_fallback = if let Some((active_expr, sentinel_atom, fallback_expr)) = sentinel {
            let active_expr_use = if !obs_only && extract_simple_expr(active_expr, inner).is_none() {
                let active_lean = inner.lower_expr(active_expr, false)?;
                let active_shape = inner.infer_expr_shape(active_expr);
                let lid = alloc_local(next_local);
                items.push(StepItemLowered::LetExpr(active_lean));
                inner.bind_local_with_shape(lid, active_shape);
                active_replacement = Some((active_expr.clone(), lid));
                Expr::new(ExprKind::Local(lid), active_expr.span)
            } else {
                active_expr.clone()
            };
            let fb_use = match &active_replacement {
                Some((pat, lid)) => replace_alpha_equiv(fallback_expr, pat, *lid),
                None => fallback_expr.clone(),
            };
            fallback_shape = Some(inner.infer_expr_shape(&fb_use));
            let active_lean = inner.lower_expr(&active_expr_use, false)?;
            let active_simple = extract_simple_expr(&active_expr_use, inner);
            let fb_lean = inner.lower_expr(&fb_use, false)?;
            Some((active_lean, active_simple, sentinel_atom, fb_lean))
        } else {
            None
        };

        if let Some((pat, lid)) = &active_replacement {
            for c in &mut raw_conjuncts {
                *c = replace_alpha_equiv(c, pat, *lid);
            }
        }

        let Some(part) = partition_choose_conjuncts(&raw_conjuncts, m_local, all_keys, consts, inner)? else {
            declined = true;
            return None;
        };

        let msg_var_expr = Expr::new(ExprKind::Var(schema.msg_sets[msid].var), choose_proj_expr.span);
        let (extra_pred_base, pinned_fields, proj_shape) = inner.with_scope(|msg_scope| {
            msg_scope.bind_local(m_local, Some(&msg_var_expr));
            let mut forms = Vec::with_capacity(part.extra_conjuncts.len());
            for ec in &part.extra_conjuncts {
                forms.push(msg_scope.lower_form(ec, false)?);
            }
            let mut pinned_fields = Vec::with_capacity(part.raw_pins.len());
            for (fid, expr_lean, expr_simple, rhs) in part.raw_pins {
                let expr_under_msg_lean = msg_scope.lower_expr(&rhs, false)?;
                pinned_fields.push(PinnedField { field_id: fid, expr_lean, expr_under_msg_lean, expr_simple });
            }
            let proj_shape = msg_scope.infer_expr_shape(&Expr::new(
                ExprKind::Field { record: Expr::new(ExprKind::Local(m_local), choose_proj_expr.span), field: proj_field_name.clone() },
                choose_proj_expr.span,
            ));
            Some((fold_form_conj(forms), pinned_fields, proj_shape))
        })?;
        let site_shape = match fallback_shape {
            Some(fb_sh) => join_shape_pub(&proj_shape, &fb_sh),
            None => proj_shape,
        };

        let proj_field = inner.str_atom_id_checked(proj_field_name)?;
        let (cond_expr, fallback_expr) = match cond_and_fallback {
            Some((cl, cs, sa, fb)) => (Some((cl, cs, sa)), fb),
            None => (None, "(Expr.atom 0)".to_string()),
        };

        let site = RawChooseSite {
            at_depth: inner.local_depth(),
            msid,
            tag_field: part.tag_field,
            tag_atom: part.tag_atom,
            pinned_fields,
            active_neqs: part.active_neqs,
            extra_pred_base,
            proj_field,
            cond_expr,
            fallback_expr,
            final_key_fields: Vec::new(),
            final_key_exprs: Vec::new(),
            final_active_neq: None,
            final_extra_pred: String::new(),
            just: None,
        };

        let site_lid = alloc_local(next_local);
        items.push(StepItemLowered::Choose(site));
        inner.bind_local_with_shape(site_lid, site_shape);
        Some(site_lid)
    });
    match hoisted {
        Some(site_lid) => Some(Some(site_lid)),
        None => {
            items.truncate(items_len);
            if declined {
                Some(None)
            } else {
                None
            }
        }
    }
}

fn unwrap_msg_set_filters(set_expr: &Expr, target_local: LocalId, schema: &ModelSchema) -> Option<(usize, Vec<Expr>)> {
    if let Some(v) = variable(set_expr, false) {
        if let Some(msid) = schema.msg_set_id(v) {
            return Some((msid, Vec::new()));
        }
    }
    let ExprKind::SetFilter { bound, pred } = &*set_expr.kind else { return None };
    let BoundVars::Many(vs) = &bound.vars else { return None };
    if vs.len() != 1 {
        return None;
    }
    let inner_local = vs[0];
    let (msid, mut conjuncts) = unwrap_msg_set_filters(&bound.set, target_local, schema)?;
    let renamed = if inner_local == target_local {
        pred.clone()
    } else {
        try_subst_local(pred, inner_local, &Expr::new(ExprKind::Local(target_local), pred.span))?
    };
    let mut flat = Vec::new();
    flatten_conjuncts(&renamed, &mut flat);
    conjuncts.extend(flat.into_iter().cloned());
    Some((msid, conjuncts))
}

fn replace_alpha_equiv(e: &Expr, pat: &Expr, lid: LocalId) -> Expr {
    if expr_alpha_eq_primed(e, false, pat, false, &[]) {
        return Expr::new(ExprKind::Local(lid), e.span);
    }
    let mut cloned = e.clone();
    visit::children_mut(&mut cloned, &mut |c| *c = replace_alpha_equiv(c, pat, lid));
    cloned
}
