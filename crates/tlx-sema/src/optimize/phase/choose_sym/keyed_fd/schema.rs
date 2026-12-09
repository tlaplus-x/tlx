//! Structural schema inference for keyed functional-dependency `CHOOSE` symmetry.
//!
//! Classifies every state variable strictly from `Init`, `Next`, and `TotalityChecker`
//! shapes into `Core`, `Map` (1D–ND symmetric-key-indexed scalar or record map), or
//! `MsgSet` (monotone record-set initialized to `{}`). Zero hardcoded variable, field,
//! tag, or sentinel names.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use crate::optimize::phase::equiv_sym::{GroupInfo, GroupMask, MovedKeys};
use crate::optimize::phase::hir_util::expr_alpha_eq_primed;
use crate::optimize::phase::sym_totality::Shape;
use crate::optimize::phase::{variable, Branch, SymGroupKind};
use crate::{builtins::Builtin as B, hir::*, visit, Program};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum VarRole {
    Core(usize),
    Map(usize),
    MsgSet(usize),
}

#[derive(Clone, Debug)]
pub(super) struct MapSchema {
    pub var: VarId,
    pub key_groups: Vec<GroupMask>,
    pub record_fields: Option<Vec<Arc<str>>>,
}

#[derive(Clone, Debug)]
pub(super) struct MsgSetSchema {
    pub var: VarId,
}

#[derive(Clone, Debug)]
pub(super) struct ModelSchema {
    pub roles: Vec<VarRole>,
    pub core_vars: Vec<VarId>,
    pub maps: Vec<MapSchema>,
    pub msg_sets: Vec<MsgSetSchema>,
}

#[derive(Clone, Debug)]
pub(super) enum MapInitRaw {
    Expr { key_locals: Vec<LocalId>, body: Expr },
    ConstRec { key_locals: Vec<LocalId>, fields: Vec<(Arc<str>, Expr)> },
}

#[derive(Clone, Debug)]
pub(super) enum MapStepRaw {
    Keep,
    SetEntry { key_exprs: Vec<Expr>, val_expr: Expr },
    UpdateFields { key_exprs: Vec<Expr>, updates: Vec<(Arc<str>, Expr)> },
}

impl ModelSchema {
    pub(super) fn infer(
        program: &Program,
        groups: &[GroupInfo],
        all_keys: &MovedKeys,
        consts: &BTreeMap<ConstId, &CfgValue>,
        var_shapes: &[Shape],
        init_branches: &[Branch],
        step_branches: &[Branch],
    ) -> Option<Self> {
        let mut roles = Vec::with_capacity(program.vars.len());
        let mut core_vars = Vec::new();
        let mut maps = Vec::new();
        let mut msg_sets = Vec::new();

        for vi in 0..program.vars.len() {
            let var = VarId(vi as u32);
            let shape = var_shapes.get(vi)?;
            if is_monotone_msg_set(var, shape, init_branches, step_branches) {
                let id = msg_sets.len();
                msg_sets.push(MsgSetSchema { var });
                roles.push(VarRole::MsgSet(id));
            } else if let Some((key_groups, record_fields)) =
                infer_keyed_map(var, shape, groups, all_keys, consts, init_branches, step_branches)
            {
                let id = maps.len();
                maps.push(MapSchema { var, key_groups, record_fields });
                roles.push(VarRole::Map(id));
            } else {
                let id = core_vars.len();
                core_vars.push(var);
                roles.push(VarRole::Core(id));
            }
        }
        Some(Self { roles, core_vars, maps, msg_sets })
    }

    pub(super) fn msg_set_id(&self, var: VarId) -> Option<usize> {
        match self.roles.get(var.idx())? {
            VarRole::MsgSet(id) => Some(*id),
            _ => None,
        }
    }

    pub(super) fn map_id(&self, var: VarId) -> Option<usize> {
        match self.roles.get(var.idx())? {
            VarRole::Map(id) => Some(*id),
            _ => None,
        }
    }
}

fn is_monotone_msg_set(var: VarId, shape: &Shape, init_branches: &[Branch], step_branches: &[Branch]) -> bool {
    let Shape::Set { elem, finite: true, .. } = shape else { return false };
    if !is_record_or_record_union(elem) {
        return false;
    }
    let init_ok = init_branches
        .iter()
        .all(|b| extract_init_rhs(b, var).is_some_and(|rhs| matches!(&*rhs.kind, ExprKind::SetEnum(es) if es.is_empty())));
    if !init_ok {
        return false;
    }
    step_branches.iter().all(|b| extract_msg_step(b, var).is_some())
}

fn is_record_or_record_union(s: &Shape) -> bool {
    match s {
        Shape::Bottom | Shape::Record(_) => true,
        Shape::Union(ms) => !ms.is_empty() && ms.iter().all(is_record_or_record_union),
        _ => false,
    }
}

fn infer_keyed_map(
    var: VarId,
    shape: &Shape,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    init_branches: &[Branch],
    step_branches: &[Branch],
) -> Option<(Vec<GroupMask>, Option<Vec<Arc<str>>>)> {
    let mut key_groups = Vec::new();
    let mut cur = shape;
    while let Shape::Func { dom, exact_dom: true, range, .. } = cur {
        let mask = exact_sym_mask_of_shape(dom)?;
        key_groups.push(mask);
        cur = range;
    }
    if key_groups.is_empty() {
        return None;
    }
    let record_fields = match cur {
        Shape::Record(fields) => Some(fields.keys().cloned().collect::<Vec<_>>()),
        _ => None,
    };
    for b in init_branches {
        extract_map_init(b, var, &key_groups, groups, all_keys, consts)?;
    }
    for b in step_branches {
        extract_map_step(b, var, key_groups.len(), record_fields.as_deref())?;
    }
    Some((key_groups, record_fields))
}

pub(super) fn exact_sym_mask_of_shape(s: &Shape) -> Option<GroupMask> {
    match s {
        Shape::Model { groups, unmoved: Some(u), .. } if *groups != 0 && u.is_empty() => Some(*groups),
        Shape::Str { groups, unmoved: Some(u) } if *groups != 0 && u.is_empty() => Some(*groups),
        Shape::Union(ms) if !ms.is_empty() => {
            let mut mask = 0u16;
            for m in ms {
                mask |= exact_sym_mask_of_shape(m)?;
            }
            (mask != 0).then_some(mask)
        }
        _ => None,
    }
}

pub(super) fn exact_sym_mask_of_set_expr(
    e: &Expr,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
) -> Option<GroupMask> {
    match &*e.kind {
        ExprKind::Const(cid) => {
            let cfg_val = consts.get(cid)?;
            exact_sym_mask_of_cfg_val(cfg_val, groups, all_keys)
        }
        ExprKind::CfgLiteral(v) => exact_sym_mask_of_cfg_val(v, groups, all_keys),
        ExprKind::SetEnum(es) => {
            let mut models = BTreeSet::new();
            let mut strs = BTreeSet::new();
            for item in es {
                match &*item.kind {
                    ExprKind::Str(s) => {
                        if !all_keys.contains_str(s) {
                            return None;
                        }
                        strs.insert(s.clone());
                    }
                    ExprKind::CfgLiteral(v) => {
                        let CfgValue::ModelValue(m) = &**v else { return None };
                        let a: Arc<str> = Arc::from(m.as_str());
                        if !all_keys.contains_model(&a) {
                            return None;
                        }
                        models.insert(a);
                    }
                    _ => return None,
                }
            }
            match_key_sets_to_mask(&models, &strs, groups)
        }
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
            let m1 = exact_sym_mask_of_set_expr(&args[0], groups, all_keys, consts)?;
            let m2 = exact_sym_mask_of_set_expr(&args[1], groups, all_keys, consts)?;
            Some(m1 | m2)
        }
        _ => None,
    }
}

fn exact_sym_mask_of_cfg_val(val: &CfgValue, groups: &[GroupInfo], all_keys: &MovedKeys) -> Option<GroupMask> {
    let CfgValue::Set(items) = val else { return None };
    let mut models = BTreeSet::new();
    let mut strs = BTreeSet::new();
    for item in items {
        match item {
            CfgValue::ModelValue(m) => {
                let a: Arc<str> = Arc::from(m.as_str());
                if !all_keys.contains_model(&a) {
                    return None;
                }
                models.insert(a);
            }
            CfgValue::Str(s) => {
                let a: Arc<str> = Arc::from(s.as_str());
                if !all_keys.contains_str(&a) {
                    return None;
                }
                strs.insert(a);
            }
            _ => return None,
        }
    }
    match_key_sets_to_mask(&models, &strs, groups)
}

fn match_key_sets_to_mask(models: &BTreeSet<Arc<str>>, strs: &BTreeSet<Arc<str>>, groups: &[GroupInfo]) -> Option<GroupMask> {
    if models.is_empty() && strs.is_empty() {
        return None;
    }
    let mut mask = 0u16;
    let mut rem_models = models.clone();
    let mut rem_strs = strs.clone();
    for (gi, g) in groups.iter().enumerate() {
        let target = match g.kind {
            SymGroupKind::Model => &mut rem_models,
            SymGroupKind::Str => &mut rem_strs,
            SymGroupKind::Int => continue,
        };
        if g.key_set.iter().all(|k| target.contains(k)) {
            for k in &g.key_set {
                target.remove(k);
            }
            mask |= 1u16 << gi;
        }
    }
    (mask != 0 && rem_models.is_empty() && rem_strs.is_empty()).then_some(mask)
}

pub(super) fn extract_init_rhs(branch: &Branch, var: VarId) -> Option<&Expr> {
    let mut found = None;
    for t in &branch.terms {
        if let Some(rhs) = match_var_eq(t, var, false) {
            if found.is_some() {
                return None;
            }
            found = Some(rhs);
        } else if mentions_var(t, var) {
            return None;
        }
    }
    found
}

pub(super) fn extract_map_init(
    branch: &Branch,
    var: VarId,
    key_groups: &[GroupMask],
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
) -> Option<MapInitRaw> {
    let mut cur = extract_init_rhs(branch, var)?;
    let mut key_locals = Vec::with_capacity(key_groups.len());
    for &expected_mask in key_groups {
        let ExprKind::FnConstruct { bounds, body } = &*cur.kind else { return None };
        if bounds.len() != 1 {
            return None;
        }
        let BoundVars::Many(vs) = &bounds[0].vars else { return None };
        if vs.len() != 1 {
            return None;
        }
        let dom_mask = exact_sym_mask_of_set_expr(&bounds[0].set, groups, all_keys, consts)?;
        if dom_mask != expected_mask {
            return None;
        }
        key_locals.push(vs[0]);
        cur = body;
    }
    if let ExprKind::Record(fields) = &*cur.kind {
        let mut seen = BTreeSet::new();
        for (f, _) in fields {
            if !seen.insert(f.clone()) {
                return None;
            }
        }
        Some(MapInitRaw::ConstRec { key_locals, fields: fields.clone() })
    } else {
        Some(MapInitRaw::Expr { key_locals, body: cur.clone() })
    }
}

#[derive(Clone, Debug)]
pub(super) enum MsgStepRaw {
    Keep,
    AddRecord(Vec<(Arc<str>, Expr)>),
}

/// Extract how `branch` updates `MsgSet` variable `var` (rejecting duplicate/conflicting primed updates).
pub(super) fn extract_msg_step(branch: &Branch, var: VarId) -> Option<(MsgStepRaw, usize)> {
    let mut found: Option<(MsgStepRaw, usize)> = None;
    for (ti, t) in branch.terms.iter().enumerate() {
        if let Some(step) = match_msg_update_term(t, var) {
            if found.is_some() {
                return None;
            }
            found = Some((step, ti));
        } else if mentions_primed_var(t, var) {
            return None;
        }
    }
    found
}

fn match_msg_update_term(t: &Expr, var: VarId) -> Option<MsgStepRaw> {
    if is_unchanged_of(t, var) {
        return Some(MsgStepRaw::Keep);
    }
    let rhs = match_var_eq(t, var, true)?;
    if variable(rhs, false) == Some(var) {
        return Some(MsgStepRaw::Keep);
    }
    let ExprKind::Builtin { op: B::Cup, args } = &*rhs.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let singleton = if variable(&args[0], false) == Some(var) {
        &args[1]
    } else if variable(&args[1], false) == Some(var) {
        &args[0]
    } else {
        return None;
    };
    let ExprKind::SetEnum(es) = &*singleton.kind else { return None };
    if es.len() != 1 {
        return None;
    }
    let ExprKind::Record(fields) = &*es[0].kind else { return None };
    let mut seen = BTreeSet::new();
    for (f, _) in fields {
        if !seen.insert(f.clone()) {
            return None;
        }
    }
    Some(MsgStepRaw::AddRecord(fields.clone()))
}

/// Extract how `branch` updates `Map` variable `var` and return `(step, term_index)`.
pub(super) fn extract_map_step(
    branch: &Branch,
    var: VarId,
    key_depth: usize,
    record_fields: Option<&[Arc<str>]>,
) -> Option<(MapStepRaw, usize)> {
    let mut found: Option<(MapStepRaw, usize)> = None;
    for (ti, t) in branch.terms.iter().enumerate() {
        if let Some(step) = match_map_update_term(t, var, key_depth, record_fields) {
            if found.is_some() {
                return None;
            }
            found = Some((step, ti));
        } else if mentions_primed_var(t, var) {
            return None;
        }
    }
    found
}

fn match_map_update_term(t: &Expr, var: VarId, key_depth: usize, record_fields: Option<&[Arc<str>]>) -> Option<MapStepRaw> {
    if is_unchanged_of(t, var) {
        return Some(MapStepRaw::Keep);
    }
    let rhs = match_var_eq(t, var, true)?;
    if variable(rhs, false) == Some(var) {
        return Some(MapStepRaw::Keep);
    }
    let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
    if variable(base, false) != Some(var) || updates.is_empty() {
        return None;
    }
    let mut flat = Vec::new();
    flatten_except_updates(var, &[], updates, &mut flat)?;
    if flat.is_empty() {
        return None;
    }
    let mut shared_keys: Option<Vec<Expr>> = None;
    let mut field_updates: Vec<(Arc<str>, Expr)> = Vec::new();
    let mut whole_val: Option<Expr> = None;

    for (path, val) in flat {
        if path.len() < key_depth {
            return None;
        }
        let mut keys = Vec::with_capacity(key_depth);
        for k in &path[..key_depth] {
            let ExceptKey::Index(idx) = k else { return None };
            if idx.len() != 1 {
                return None;
            }
            keys.push(idx[0].clone());
        }
        if let Some(ref prev) = shared_keys {
            if prev.len() != keys.len() || !prev.iter().zip(&keys).all(|(a, b)| expr_alpha_eq_primed(a, false, b, false, &[])) {
                return None;
            }
        } else {
            shared_keys = Some(keys);
        }
        let tail = &path[key_depth..];
        if tail.is_empty() {
            if !field_updates.is_empty() || whole_val.is_some() {
                return None;
            }
            whole_val = Some(val);
        } else if tail.len() == 1 {
            let ExceptKey::Field(f) = &tail[0] else { return None };
            if whole_val.is_some() {
                return None;
            }
            field_updates.push((f.clone(), val));
        } else {
            return None;
        }
    }

    let key_exprs = shared_keys?;
    if let Some(val_expr) = whole_val {
        if let (Some(expected_fields), ExprKind::Record(rec_fields)) = (record_fields, &*val_expr.kind) {
            let mut by_name: BTreeMap<Arc<str>, Expr> = BTreeMap::new();
            for (f, e) in rec_fields {
                if by_name.insert(f.clone(), e.clone()).is_some() {
                    return None;
                }
            }
            if by_name.len() == expected_fields.len() && expected_fields.iter().all(|f| by_name.contains_key(f)) {
                return Some(MapStepRaw::UpdateFields { key_exprs, updates: rec_fields.clone() });
            }
        }
        return Some(MapStepRaw::SetEntry { key_exprs, val_expr });
    }

    // Deduplicate sequential field updates (last write wins only if no earlier update is referenced via `@`).
    let mut seen = BTreeSet::new();
    for (f, _) in &field_updates {
        if !seen.insert(f.clone()) {
            return None;
        }
    }
    Some(MapStepRaw::UpdateFields { key_exprs, updates: field_updates })
}

fn flatten_except_updates(
    var: VarId,
    prefix: &[ExceptKey],
    updates: &[(Vec<ExceptKey>, Expr)],
    out: &mut Vec<(Vec<ExceptKey>, Expr)>,
) -> Option<()> {
    for (path, val) in updates {
        let mut full = prefix.to_vec();
        full.extend(path.iter().cloned());
        if let ExprKind::Except { base, updates: inner } = &*val.kind {
            if matches!(&*base.kind, ExprKind::At) {
                flatten_except_updates(var, &full, inner, out)?;
                continue;
            }
        }
        let at_expr = build_path_read(var, &full, val.span)?;
        let resolved = subst_at(val, &at_expr);
        out.push((full, resolved));
    }
    Some(())
}

fn build_path_read(var: VarId, path: &[ExceptKey], span: Span) -> Option<Expr> {
    let mut acc = Expr::new(ExprKind::Var(var), span);
    for step in path {
        acc = match step {
            ExceptKey::Index(args) if args.len() == 1 => Expr::new(ExprKind::FnApp { func: acc, args: vec![args[0].clone()] }, span),
            ExceptKey::Field(f) => Expr::new(ExprKind::Field { record: acc, field: f.clone() }, span),
            _ => return None,
        };
    }
    Some(acc)
}

fn subst_at(e: &Expr, replacement: &Expr) -> Expr {
    match &*e.kind {
        ExprKind::At => replacement.clone(),
        ExprKind::Except { base, updates } => {
            // Inside an inner EXCEPT, `@` refers to the inner base, not the outer path.
            let new_base = subst_at(base, replacement);
            let new_updates = updates
                .iter()
                .map(|(p, v)| {
                    let np = p
                        .iter()
                        .map(|k| match k {
                            ExceptKey::Field(f) => ExceptKey::Field(f.clone()),
                            ExceptKey::Index(es) => ExceptKey::Index(es.iter().map(|x| subst_at(x, replacement)).collect()),
                        })
                        .collect();
                    (np, v.clone())
                })
                .collect();
            Expr::new(ExprKind::Except { base: new_base, updates: new_updates }, e.span)
        }
        _ => {
            let mut cloned = e.clone();
            visit::children_mut(&mut cloned, &mut |c| *c = subst_at(c, replacement));
            cloned
        }
    }
}

pub(super) fn match_var_eq(term: &Expr, var: VarId, primed: bool) -> Option<&Expr> {
    let ExprKind::Builtin { op: B::Eq, args } = &*term.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let is_target = |e: &Expr| variable(e, primed) == Some(var);
    if is_target(&args[0]) {
        Some(&args[1])
    } else if is_target(&args[1]) {
        Some(&args[0])
    } else {
        None
    }
}

pub(super) fn is_var_or_var_tuple(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Var(_) => true,
        ExprKind::Tuple(es) => !es.is_empty() && es.iter().all(is_var_or_var_tuple),
        _ => false,
    }
}

pub(super) fn is_unchanged_of(term: &Expr, var: VarId) -> bool {
    let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind else { return false };
    args.len() == 1 && is_var_or_var_tuple(&args[0]) && expr_contains_unchanged_var(&args[0], var)
}

pub(super) fn expr_contains_unchanged_var(e: &Expr, var: VarId) -> bool {
    match &*e.kind {
        ExprKind::Var(v) => *v == var,
        ExprKind::Tuple(es) => es.iter().any(|x| expr_contains_unchanged_var(x, var)),
        _ => false,
    }
}

pub(super) fn mentions_var(e: &Expr, var: VarId) -> bool {
    if matches!(&*e.kind, ExprKind::Var(v) if *v == var) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |c| found |= mentions_var(c, var));
    found
}

pub(super) fn mentions_primed_var(e: &Expr, var: VarId) -> bool {
    if let ExprKind::Builtin { op: B::Prime | B::Unchanged, args } = &*e.kind {
        if args.len() == 1 && mentions_var(&args[0], var) {
            return true;
        }
    }
    let mut found = false;
    visit::children(e, &mut |c| found |= mentions_primed_var(c, var));
    found
}
