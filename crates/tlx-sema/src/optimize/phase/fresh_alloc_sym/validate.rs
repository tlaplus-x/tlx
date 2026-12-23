//! Rust-side fail-closed mirror of `FreshAllocSymRule.checkModel`.
//!
//! Ensures invalid or uncertified specs return `None` in Rust before emitting
//! any Lean certificate, and guarantees emitted certificates satisfy
//! `checkModel = true` decidably.

use std::collections::BTreeMap;

use tlx_front::cfg::CfgValue;

use super::lower::{LoweredFreshAllocModel, LoweredStepBound, LoweredStepBranch, MapUpdMeta, SetUpdMeta};
use super::schema::{FreshAllocSchema, WitnessSourceInfo};
use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::optimize::phase::equiv_sym::const_eval::ConstVal;
use crate::optimize::phase::equiv_sym::{expr_as_key_free_atom, expr_as_single_group, AtomKey, GroupInfo, MovedKeys};
use crate::optimize::phase::{expr_alpha_eq, mentions_any_var, mentions_var, CheckSpec};

/// Check that a lowered subgroup `ConstVal` contains no keys of sort `g_alloc`.
fn const_val_free_of_sort(g_alloc: usize, cv: &ConstVal) -> bool {
    match cv {
        ConstVal::Atom(_) => true,
        ConstVal::Key(g, _) => *g != g_alloc,
        ConstVal::Seq(xs) => xs.iter().all(|x| const_val_free_of_sort(g_alloc, x)),
        ConstVal::Set(xs) => xs.iter().all(|x| const_val_free_of_sort(g_alloc, x)),
        ConstVal::Fn(ps) => ps.iter().all(|(k, v)| const_val_free_of_sort(g_alloc, k) && const_val_free_of_sort(g_alloc, v)),
    }
}

fn set_dom_free_of_sort(
    e: &Expr,
    g_alloc: usize,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    all_keys: &MovedKeys,
) -> bool {
    if let Some(g) = expr_as_single_group(e, groups, consts) {
        return g != g_alloc;
    }
    match &*e.kind {
        ExprKind::SetEnum(es) => es.iter().all(|el| expr_as_key_free_atom(el, consts, all_keys).is_some()),
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
            set_dom_free_of_sort(&args[0], g_alloc, groups, consts, all_keys)
                && set_dom_free_of_sort(&args[1], g_alloc, groups, consts, all_keys)
        }
        ExprKind::Builtin { op: B::Cap | B::SetMinus, args } if args.len() == 2 => {
            set_dom_free_of_sort(&args[0], g_alloc, groups, consts, all_keys)
        }
        ExprKind::SetFilter { bound, .. } => set_dom_free_of_sort(&bound.set, g_alloc, groups, consts, all_keys),
        ExprKind::Builtin { op: B::DotDot, .. } => true,
        ExprKind::Const(cid) => {
            matches!(consts.get(cid), Some(CfgValue::Set(xs)) if xs.iter().all(|x| !matches!(x, CfgValue::Set(_)) && {
                match x {
                    CfgValue::ModelValue(m) => !groups[g_alloc].key_set.contains(m.as_str()),
                    CfgValue::Str(s) => !groups[g_alloc].key_set.contains(s.as_str()),
                    _ => true,
                }
            }))
        }
        _ => false,
    }
}

fn is_non_atom_expr(e: &Expr) -> bool {
    matches!(
        &*e.kind,
        ExprKind::Tuple(_)
            | ExprKind::SetEnum(_)
            | ExprKind::Record(_)
            | ExprKind::FnConstruct { .. }
            | ExprKind::FnSet { .. }
            | ExprKind::RecordSet(_)
            | ExprKind::Builtin { op: B::ColonGt | B::AtAt | B::Subset | B::Times, .. }
    )
}

fn guard_contains_neq_atom(
    target: &Expr,
    atom: &AtomKey,
    guards: &[Expr],
    consts: &BTreeMap<ConstId, &CfgValue>,
    all_keys: &MovedKeys,
) -> bool {
    guards.iter().any(|g| form_contains_neq_atom(target, atom, g, consts, all_keys))
}

fn peel_rec_proj(e: &Expr) -> Expr {
    match &*e.kind {
        ExprKind::Field { record, field } => {
            let rec = peel_rec_proj(record);
            if let ExprKind::Record(fs) = &*rec.kind {
                let mut seen = std::collections::BTreeSet::new();
                if fs.iter().all(|(k, _)| seen.insert(k.as_ref())) {
                    if let Some((_, sub)) = fs.iter().find(|(k, _)| k == field) {
                        return sub.clone();
                    }
                }
            }
            Expr::new(ExprKind::Field { record: rec, field: field.clone() }, e.span)
        }
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            let f = peel_rec_proj(func);
            let a = peel_rec_proj(&args[0]);
            Expr::new(ExprKind::FnApp { func: f, args: vec![a] }, e.span)
        }
        _ => e.clone(),
    }
}

fn expr_eq_rec_proj(a: &Expr, b: &Expr) -> bool {
    expr_alpha_eq(a, b) || expr_alpha_eq(&peel_rec_proj(a), &peel_rec_proj(b))
}

fn is_app_chain_of(x: &Expr, target: &Expr) -> bool {
    match &*x.kind {
        ExprKind::Field { record, .. } => expr_eq_rec_proj(record, target) || is_app_chain_of(record, target),
        ExprKind::FnApp { func, args } if args.len() == 1 => expr_eq_rec_proj(func, target) || is_app_chain_of(func, target),
        _ => false,
    }
}

fn form_contains_neq_atom(target: &Expr, atom: &AtomKey, g: &Expr, consts: &BTreeMap<ConstId, &CfgValue>, all_keys: &MovedKeys) -> bool {
    match &*g.kind {
        ExprKind::And(cs) => cs.iter().any(|c| form_contains_neq_atom(target, atom, c, consts, all_keys)),
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
            (expr_eq_rec_proj(&args[0], target) && expr_as_key_free_atom(&args[1], consts, all_keys).as_ref() == Some(atom))
                || (expr_eq_rec_proj(&args[1], target) && expr_as_key_free_atom(&args[0], consts, all_keys).as_ref() == Some(atom))
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            if let ExprKind::Builtin { op: B::Eq, args: eq_args } = &*args[0].kind {
                if eq_args.len() == 2 {
                    return (expr_eq_rec_proj(&eq_args[0], target)
                        && expr_as_key_free_atom(&eq_args[1], consts, all_keys).as_ref() == Some(atom))
                        || (expr_eq_rec_proj(&eq_args[1], target)
                            && expr_as_key_free_atom(&eq_args[0], consts, all_keys).as_ref() == Some(atom));
                }
            }
            false
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            (is_app_chain_of(&args[0], target) && expr_as_key_free_atom(&args[1], consts, all_keys).is_some())
                || (is_app_chain_of(&args[1], target) && expr_as_key_free_atom(&args[0], consts, all_keys).is_some())
        }
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            if !is_app_chain_of(&args[0], target) {
                return false;
            }
            match &*args[1].kind {
                ExprKind::SetEnum(es) => es.iter().all(|el| expr_as_key_free_atom(el, consts, all_keys).is_some()),
                _ => false,
            }
        }
        _ => false,
    }
}

fn expr_neq_atom(e: &Expr, atom: &AtomKey, guards: &[Expr], consts: &BTreeMap<ConstId, &CfgValue>, all_keys: &MovedKeys) -> bool {
    if let Some(a) = expr_as_key_free_atom(e, consts, all_keys) {
        return a != *atom;
    }
    if let ExprKind::If { then, els, .. } = &*e.kind {
        return expr_neq_atom(then, atom, guards, consts, all_keys) && expr_neq_atom(els, atom, guards, consts, all_keys);
    }
    is_non_atom_expr(e) || guard_contains_neq_atom(e, atom, guards, consts, all_keys)
}

fn apply_path_hir(base: &Expr, path: &[AtomKey]) -> Option<Expr> {
    let mut cur = base.clone();
    for step in path {
        let AtomKey::Str(fname) = step else { return None };
        cur = Expr::new(ExprKind::Field { record: cur, field: fname.clone() }, base.span);
    }
    Some(cur)
}

fn expr_extracts_to(e: &Expr, path: &[AtomKey], target: &Expr) -> bool {
    if path.is_empty() {
        return expr_alpha_eq(e, target);
    }
    if apply_path_hir(e, path).is_some_and(|p| expr_alpha_eq(&p, target)) {
        return true;
    }
    if let ExprKind::Record(fs) = &*e.kind {
        let AtomKey::Str(fid) = &path[0] else { return false };
        if let Some((_, sub)) = fs.iter().find(|(k, _)| k == fid) {
            return expr_extracts_to(sub, &path[1..], target);
        }
    }
    false
}

fn guards_prove_eq(lhs: &Expr, rhs: &Expr, guards: &[Expr]) -> bool {
    guards.iter().any(|g| form_proves_eq(lhs, rhs, g))
}

fn form_proves_eq(lhs: &Expr, rhs: &Expr, g: &Expr) -> bool {
    match &*g.kind {
        ExprKind::And(cs) => cs.iter().any(|c| form_proves_eq(lhs, rhs, c)),
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            (expr_alpha_eq(&args[0], lhs) && expr_alpha_eq(&args[1], rhs)) || (expr_alpha_eq(&args[0], rhs) && expr_alpha_eq(&args[1], lhs))
        }
        _ => false,
    }
}

fn is_sort_or_empty_set(
    e: &Expr,
    g_alloc: usize,
    empty_key: &AtomKey,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    all_keys: &MovedKeys,
) -> bool {
    let ExprKind::Builtin { op: B::Cup, args } = &*e.kind else { return false };
    if args.len() != 2 {
        return false;
    }
    let is_empty_singleton = |x: &Expr| match &*x.kind {
        ExprKind::SetEnum(xs) if xs.len() == 1 => expr_as_key_free_atom(&xs[0], consts, all_keys).as_ref() == Some(empty_key),
        _ => false,
    };
    (expr_as_single_group(&args[0], groups, consts) == Some(g_alloc) && is_empty_singleton(&args[1]))
        || (is_empty_singleton(&args[0]) && expr_as_single_group(&args[1], groups, consts) == Some(g_alloc))
}

fn form_last_indiff(
    e: &Expr,
    lv: VarId,
    g_alloc: usize,
    empty_key: &AtomKey,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    all_keys: &MovedKeys,
) -> bool {
    if !mentions_var(e, lv) {
        return true;
    }
    match &*e.kind {
        ExprKind::And(cs) | ExprKind::Or(cs) => cs.iter().all(|c| form_last_indiff(c, lv, g_alloc, empty_key, groups, consts, all_keys)),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            form_last_indiff(&args[0], lv, g_alloc, empty_key, groups, consts, all_keys)
        }
        ExprKind::Builtin { op: B::Implies | B::Equiv, args } if args.len() == 2 => {
            form_last_indiff(&args[0], lv, g_alloc, empty_key, groups, consts, all_keys)
                && form_last_indiff(&args[1], lv, g_alloc, empty_key, groups, consts, all_keys)
        }
        ExprKind::If { cond, then, els } => {
            form_last_indiff(cond, lv, g_alloc, empty_key, groups, consts, all_keys)
                && form_last_indiff(then, lv, g_alloc, empty_key, groups, consts, all_keys)
                && form_last_indiff(els, lv, g_alloc, empty_key, groups, consts, all_keys)
        }
        ExprKind::Quant { bounds, body, .. } => {
            bounds.iter().all(|b| !mentions_var(&b.set, lv)) && form_last_indiff(body, lv, g_alloc, empty_key, groups, consts, all_keys)
        }
        ExprKind::Builtin { op: B::Eq | B::Neq, args } if args.len() == 2 => {
            (matches!(&*args[0].kind, ExprKind::Var(v) if *v == lv)
                && expr_as_key_free_atom(&args[1], consts, all_keys).as_ref() == Some(empty_key))
                || (matches!(&*args[1].kind, ExprKind::Var(v) if *v == lv)
                    && expr_as_key_free_atom(&args[0], consts, all_keys).as_ref() == Some(empty_key))
        }
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            matches!(&*args[0].kind, ExprKind::Var(v) if *v == lv)
                && is_sort_or_empty_set(&args[1], g_alloc, empty_key, groups, consts, all_keys)
        }
        _ => false,
    }
}

fn check_step_bounds(
    br: &LoweredStepBranch,
    schema: &FreshAllocSchema,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    all_keys: &MovedKeys,
) -> bool {
    let is_single_group_bound = |idx: usize, g: usize| match &br.bounds[idx] {
        LoweredStepBound::FreeDom { raw_dom, .. } => expr_as_single_group(raw_dom, groups, consts) == Some(g),
        _ => false,
    };
    for (i, b) in br.bounds.iter().enumerate() {
        let lid = br.bound_locals[i];
        match b {
            LoweredStepBound::FreeDom { raw_dom, .. } => {
                if !set_dom_free_of_sort(raw_dom, schema.g_alloc, groups, consts, all_keys) {
                    return false;
                }
            }
            LoweredStepBound::AllocSortKey => {
                let key_expr = Expr::new(ExprKind::Local(lid), Span::default());
                let tbl_app = Expr::new(
                    ExprKind::FnApp { func: Expr::new(ExprKind::Var(schema.tbl_var), Span::default()), args: vec![key_expr.clone()] },
                    Span::default(),
                );
                let mut proved = guard_contains_neq_atom(&tbl_app, &schema.empty_atom, &br.pre_guards_raw, consts, all_keys);
                if !proved {
                    'md_loop: for md in &schema.map_defaults {
                        match md.outer_sort {
                            None => {
                                let md_app = Expr::new(
                                    ExprKind::FnApp {
                                        func: Expr::new(ExprKind::Var(md.var), Span::default()),
                                        args: vec![key_expr.clone()],
                                    },
                                    Span::default(),
                                );
                                if guard_contains_neq_atom(&md_app, &md.default_atom, &br.pre_guards_raw, consts, all_keys) {
                                    proved = true;
                                    break;
                                }
                            }
                            Some(g_o) => {
                                for (j, &o_lid) in br.bound_locals.iter().enumerate() {
                                    if !is_single_group_bound(j, g_o) {
                                        continue;
                                    }
                                    let outer_app = Expr::new(
                                        ExprKind::FnApp {
                                            func: Expr::new(ExprKind::Var(md.var), Span::default()),
                                            args: vec![Expr::new(ExprKind::Local(o_lid), Span::default())],
                                        },
                                        Span::default(),
                                    );
                                    let inner_app =
                                        Expr::new(ExprKind::FnApp { func: outer_app, args: vec![key_expr.clone()] }, Span::default());
                                    if guard_contains_neq_atom(&inner_app, &md.default_atom, &br.pre_guards_raw, consts, all_keys) {
                                        proved = true;
                                        break 'md_loop;
                                    }
                                }
                            }
                        }
                    }
                }
                if !proved {
                    return false;
                }
            }
            LoweredStepBound::MemSetVar(v) => {
                if !schema.elem_fixed_vars.iter().any(|ef| ef.var == *v && ef.outer_sort.is_none()) {
                    return false;
                }
            }
            LoweredStepBound::MemMapSetVar { var, raw_idx, .. } => {
                let ExprKind::Local(idx_lid) = &*raw_idx.kind else { return false };
                let Some(pos) = br.bound_locals[..i].iter().rposition(|&x| x == *idx_lid) else {
                    return false;
                };
                let ok = schema
                    .elem_fixed_vars
                    .iter()
                    .any(|ef| ef.var == *var && ef.outer_sort.is_some_and(|g_o| is_single_group_bound(pos, g_o)));
                if !ok {
                    return false;
                }
            }
        }
    }
    true
}

fn check_witness_step(
    br: &LoweredStepBranch,
    schema: &FreshAllocSchema,
    witness_sources: &[WitnessSourceInfo],
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    all_keys: &MovedKeys,
) -> bool {
    if schema.retained[schema.tbl_var.idx()] {
        return true;
    }
    let mut has_map_witness = false;
    for ws in witness_sources {
        let WitnessSourceInfo::MapSource { var, val_path, empty_atom, .. } = ws else { continue };
        let Some(mi) = schema.map_defaults.iter().position(|md| md.var == *var) else {
            return false;
        };
        let (Some(ref v_expr), _) = (&br.alloc_val_raw, br.alloc_local) else {
            if !matches!(br.map_upds[mi], MapUpdMeta::Unchanged) {
                return false;
            }
            continue;
        };
        let all_guards: Vec<Expr> = br.pre_guards_raw.iter().chain(br.post_guards_raw.iter()).cloned().collect();
        match &br.map_upds[mi] {
            MapUpdMeta::Unchanged => {}
            MapUpdMeta::Single0 { val_expr } | MapUpdMeta::Single1 { val_expr, .. } => {
                let ok = expr_extracts_to(val_expr, val_path, v_expr) && expr_neq_atom(val_expr, empty_atom, &all_guards, consts, all_keys);
                if !ok {
                    return false;
                }
                has_map_witness = true;
            }
            MapUpdMeta::Broadcast1 { outer_sort, val_expr } => {
                let ok = expr_extracts_to(val_expr, val_path, v_expr) && expr_neq_atom(val_expr, empty_atom, &all_guards, consts, all_keys);
                if !ok {
                    return false;
                }
                if !groups[*outer_sort].keys.is_empty() {
                    has_map_witness = true;
                }
            }
        }
    }

    let mut has_set_witness = false;
    for ws in witness_sources {
        let WitnessSourceInfo::SetSource { var, key_path, val_path, .. } = ws else { continue };
        let Some(ei) = schema.elem_fixed_vars.iter().position(|ef| ef.var == *var) else {
            return false;
        };
        let (Some(ref v_expr), Some(h_id)) = (&br.alloc_val_raw, br.alloc_local) else {
            if !matches!(br.set_upds[ei], SetUpdMeta::Unchanged) {
                return false;
            }
            continue;
        };
        let h_expr = Expr::new(ExprKind::Local(h_id), Span::default());
        match &br.set_upds[ei] {
            SetUpdMeta::Unchanged => {}
            SetUpdMeta::Add0 { elem } | SetUpdMeta::SingleAdd1 { elem, .. } => {
                let ok = expr_extracts_to(elem, key_path, &h_expr) && expr_extracts_to(elem, val_path, v_expr);
                if !ok {
                    return false;
                }
                has_set_witness = true;
            }
            SetUpdMeta::BroadcastAdd1 { outer_sort, elem } => {
                let ok = expr_extracts_to(elem, key_path, &h_expr) && expr_extracts_to(elem, val_path, v_expr);
                if !ok {
                    return false;
                }
                if !groups[*outer_sort].keys.is_empty() {
                    has_set_witness = true;
                }
            }
            SetUpdMeta::Rem0 { elem } | SetUpdMeta::SingleRem1 { elem, .. } => {
                let Some(k_app) = apply_path_hir(elem, key_path) else { return false };
                if !has_map_witness || !guards_prove_eq(&k_app, &h_expr, &br.post_guards_raw) {
                    return false;
                }
            }
        }
    }

    br.alloc_val_raw.is_none() || has_map_witness || has_set_witness
}

/// Validate every precondition required by `FreshAllocSymRule.checkModel`.
#[allow(clippy::too_many_arguments)]
pub(super) fn validate_model(
    schema: &FreshAllocSchema,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    lowered_consts: &[ConstVal],
    model: &LoweredFreshAllocModel,
    spec: CheckSpec<'_>,
) -> bool {
    if groups[schema.g_alloc].keys.is_empty() {
        return false;
    }
    if !lowered_consts.iter().all(|c| const_val_free_of_sort(schema.g_alloc, c)) {
        return false;
    }

    // Init branches (using the exact lowered `(bounds, guards, inits)` partition):
    // bounds must be free of `g_alloc` and no state variables may appear in
    // bounds, guards, or init RHS expressions.
    for ib in &model.init_branches {
        for dom in &ib.bounds_raw {
            if !set_dom_free_of_sort(dom, schema.g_alloc, groups, consts, all_keys) || mentions_any_var(dom) {
                return false;
            }
        }
        if ib.guards_raw.iter().any(mentions_any_var) || ib.inits_raw.iter().any(mentions_any_var) {
            return false;
        }
    }

    let omit_last = schema.last_var.as_ref().is_some_and(|(lv, _)| !schema.retained[lv.idx()]);

    for br in &model.step_branches {
        if !check_step_bounds(br, schema, groups, consts, all_keys) {
            return false;
        }
        let is_bound_of_sort = |g: usize, db_idx: usize| {
            let n = br.bounds.len();
            if db_idx >= n {
                return false;
            }
            match &br.bounds[n - 1 - db_idx] {
                LoweredStepBound::FreeDom { raw_dom, .. } => expr_as_single_group(raw_dom, groups, consts) == Some(g),
                _ => false,
            }
        };
        for (mi, md) in schema.map_defaults.iter().enumerate() {
            if let MapUpdMeta::Single1 { idx_db, .. } = &br.map_upds[mi] {
                let Some(g_o) = md.outer_sort else { return false };
                if !is_bound_of_sort(g_o, *idx_db) {
                    return false;
                }
            }
        }
        for (ei, ef) in schema.elem_fixed_vars.iter().enumerate() {
            match &br.set_upds[ei] {
                SetUpdMeta::SingleAdd1 { idx_db, .. } | SetUpdMeta::SingleRem1 { idx_db, .. } => {
                    let Some(g_o) = ef.outer_sort else { return false };
                    if !is_bound_of_sort(g_o, *idx_db) {
                        return false;
                    }
                }
                _ => {}
            }
        }
        if let Some(ref v_expr) = br.alloc_val_raw {
            if !expr_neq_atom(v_expr, &schema.empty_atom, &br.pre_guards_raw, consts, all_keys) {
                return false;
            }
        }
        if !check_witness_step(br, schema, &model.witness_sources, groups, consts, all_keys) {
            return false;
        }
        if omit_last {
            let (lv, ref ek) = schema.last_var.as_ref().unwrap();
            for b in &br.bounds {
                match b {
                    LoweredStepBound::FreeDom { raw_dom, .. } if mentions_var(raw_dom, *lv) => return false,
                    LoweredStepBound::MemSetVar(v) if *v == *lv => return false,
                    LoweredStepBound::MemMapSetVar { var, raw_idx, .. } if *var == *lv || mentions_var(raw_idx, *lv) => {
                        return false;
                    }
                    _ => {}
                }
            }
            if !br.pre_guards_raw.iter().all(|g| form_last_indiff(g, *lv, schema.g_alloc, ek, groups, consts, all_keys)) {
                return false;
            }
            if !br.post_guards_raw.iter().all(|g| form_last_indiff(g, *lv, schema.g_alloc, ek, groups, consts, all_keys)) {
                return false;
            }
            if br.alloc_val_raw.as_ref().is_some_and(|v| mentions_var(v, *lv)) {
                return false;
            }
            for (vi, u) in br.updates_raw.iter().enumerate() {
                if vi != lv.idx() && mentions_var(u, *lv) {
                    return false;
                }
            }
        }
    }

    if omit_last {
        let (lv, ref ek) = schema.last_var.as_ref().unwrap();
        for f in spec.all_exprs() {
            if !form_last_indiff(f, *lv, schema.g_alloc, ek, groups, consts, all_keys) {
                return false;
            }
        }
    }

    true
}
