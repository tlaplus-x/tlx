//! Fixed-schema record decomposition, sound pure-constant simplification, and
//! field-level backward liveness for `ErasureRule` and `ErasedEquivRule`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use crate::{
    builtins::{Builtin as B, Effect},
    hir::*,
    visit, Program,
};

use super::super::{
    expr_structurally_eq, mentions_phase_var, mentions_var, ordinary_unchanged, sym_totality::ConstInfo, try_subst_at_bounded, unchanged,
    variable, Branch, MAX_SUBST_DEPTH,
};

const MAX_SIMPLIFY_DEPTH: usize = 96;
const MAX_DECOMPOSE_DEPTH: usize = 64;
const MAX_SCHEMA_FIELDS: usize = 64;

/// A single erased coordinate: either a whole state variable or one dead field
/// of a variable proven to maintain an invariant fixed record schema.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) enum HiddenSlot {
    WholeVar(VarId),
    RecordField(VarId, Arc<str>),
}

/// Fixed-schema partial record erasure plan for one state variable `var`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) struct PartialRecordPlan {
    pub(in crate::optimize::phase) var: VarId,
    /// Complete inductive record domain `F(var)`.
    pub(in crate::optimize::phase) schema: BTreeSet<Arc<str>>,
    /// Strictly non-empty retained subset `F_live(var) ⊂ F(var)`.
    pub(in crate::optimize::phase) live_fields: BTreeSet<Arc<str>>,
    /// Strictly non-empty erased subset `F_dead(var) = F(var) \ F_live(var)`.
    pub(in crate::optimize::phase) dead_fields: BTreeSet<Arc<str>>,
}

/// Static decomposition of a fixed-key record expression.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct DecomposedRecord {
    pub(in crate::optimize::phase) fields: BTreeMap<Arc<str>, Expr>,
    /// Branch conditions (`IF` / `CASE`) whose values govern field selection.
    pub(in crate::optimize::phase) conds: Vec<Expr>,
    /// Shadowed expressions in `@@` / `EXCEPT` still evaluated at runtime.
    pub(in crate::optimize::phase) shadowed: Vec<Expr>,
}

/// Per-branch record-variable binding for a fixed-schema variable.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) enum RecordBranchBinding {
    Unchanged,
    Assign { term_idx: usize, decomposed: DecomposedRecord },
}

/// Whether `e` is statically guaranteed to evaluate without runtime error in
/// any well-scoped state (so dropping it when selecting a sibling tuple/record
/// element or checking `k \in DOMAIN rec` cannot suppress an evaluation error).
///
/// Rejects `Var(_)` (may be unassigned during `Init`), unassigned or
/// operator-substituted `Const(_)` (only `.cfg` value-bound constants are
/// infallible), unbound `Local(_)` (only in-scope value-bound quantifier /
/// comprehension / function / bounded-`CHOOSE` locals are infallible), and
/// `SetEnum` with `>= 2` elements (element comparison during set normalization
/// can error on incomparable values).
fn is_provably_infallible(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>, bound_locals: &[LocalId], depth: usize) -> bool {
    if depth >= MAX_SIMPLIFY_DEPTH {
        return false;
    }
    match &*e.kind {
        ExprKind::Bool(_) | ExprKind::Str(_) | ExprKind::CfgLiteral(_) => true,
        ExprKind::Local(lid) => bound_locals.contains(lid),
        ExprKind::Const(cid) => matches!(const_info.get(cid), Some(ConstInfo::Value(_))),
        ExprKind::Num(n) => i32::try_from(*n).is_ok(),
        ExprKind::Tuple(es) => es.iter().all(|x| is_provably_infallible(x, const_info, bound_locals, depth + 1)),
        ExprKind::SetEnum(es) => es.len() <= 1 && es.iter().all(|x| is_provably_infallible(x, const_info, bound_locals, depth + 1)),
        ExprKind::Record(fs) => fs.iter().all(|(_, v)| is_provably_infallible(v, const_info, bound_locals, depth + 1)),
        _ => false,
    }
}

/// Whether `e` is syntactically guaranteed to yield a boolean whenever it
/// evaluates without error, so stripping a redundant `TRUE` conjunct from
/// `e /\ TRUE` cannot suppress a TLC non-boolean runtime error.
fn is_syntactically_boolean(e: &Expr, depth: usize) -> bool {
    if depth >= MAX_SIMPLIFY_DEPTH {
        return false;
    }
    match &*e.kind {
        ExprKind::Bool(_) | ExprKind::And(_) | ExprKind::Or(_) | ExprKind::Quant { .. } => true,
        ExprKind::Builtin { op, .. } => matches!(
            op,
            B::Eq
                | B::Neq
                | B::Lt
                | B::Le
                | B::Gt
                | B::Ge
                | B::In
                | B::NotIn
                | B::SubsetEq
                | B::Not
                | B::Implies
                | B::Equiv
                | B::Unchanged
                | B::Enabled
        ),
        ExprKind::If { then, els, .. } => is_syntactically_boolean(then, depth + 1) && is_syntactically_boolean(els, depth + 1),
        _ => false,
    }
}

/// Sound, error-preserving constant simplification for pure literal
/// equalities, static record `DOMAIN` checks, `IF`/`CASE` on boolean literals,
/// and infallible-sibling tuple/record projections, gated on `.cfg`-assigned
/// constants in `const_info` and value-bound locals in scope.
pub(in crate::optimize::phase) fn simplify_pure_const_with(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Expr {
    let mut bound_locals = Vec::new();
    simplify_rec(e, const_info, &mut bound_locals, 0)
}

#[cfg(test)]
fn simplify_pure_const(e: &Expr) -> Expr {
    simplify_pure_const_with(e, &BTreeMap::new())
}

/// Recursively simplify every child of `rebuilt`, pushing value-bound locals
/// onto `bound_locals` only while descending into their scopes (and never into
/// a binder's own domain set or call-by-name `LAMBDA` parameters).
fn simplify_children(rebuilt: &mut Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>, bound_locals: &mut Vec<LocalId>, depth: usize) {
    match Arc::make_mut(&mut rebuilt.kind) {
        ExprKind::Quant { bounds, body, .. } | ExprKind::FnConstruct { bounds, body } => {
            for b in bounds.iter_mut() {
                b.set = simplify_rec(&b.set, const_info, bound_locals, depth);
            }
            let mark = bound_locals.len();
            for b in bounds.iter() {
                bound_locals.extend_from_slice(b.vars.locals());
            }
            *body = simplify_rec(body, const_info, bound_locals, depth);
            bound_locals.truncate(mark);
        }
        ExprKind::SetMap { expr, bounds } => {
            for b in bounds.iter_mut() {
                b.set = simplify_rec(&b.set, const_info, bound_locals, depth);
            }
            let mark = bound_locals.len();
            for b in bounds.iter() {
                bound_locals.extend_from_slice(b.vars.locals());
            }
            *expr = simplify_rec(expr, const_info, bound_locals, depth);
            bound_locals.truncate(mark);
        }
        ExprKind::SetFilter { bound, pred } => {
            bound.set = simplify_rec(&bound.set, const_info, bound_locals, depth);
            let mark = bound_locals.len();
            bound_locals.extend_from_slice(bound.vars.locals());
            *pred = simplify_rec(pred, const_info, bound_locals, depth);
            bound_locals.truncate(mark);
        }
        ExprKind::Choose { vars, set, body } => {
            let has_set = if let Some(s) = set {
                *s = simplify_rec(s, const_info, bound_locals, depth);
                true
            } else {
                false
            };
            let mark = bound_locals.len();
            if has_set {
                bound_locals.extend_from_slice(vars.locals());
            }
            *body = simplify_rec(body, const_info, bound_locals, depth);
            bound_locals.truncate(mark);
        }
        _ => {
            visit::children_mut(rebuilt, &mut |c| *c = simplify_rec(c, const_info, bound_locals, depth));
        }
    }
}

fn simplify_rec(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>, bound_locals: &mut Vec<LocalId>, depth: usize) -> Expr {
    if depth >= MAX_SIMPLIFY_DEPTH {
        return e.clone();
    }
    let span = e.span;
    let mut rebuilt = Expr::new((*e.kind).clone(), span);
    simplify_children(&mut rebuilt, const_info, bound_locals, depth + 1);

    match &*rebuilt.kind {
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            if let ExprKind::Bool(b) = &*args[0].kind {
                return Expr::new(ExprKind::Bool(!b), span);
            }
        }
        ExprKind::Builtin { op: op @ (B::Eq | B::Neq), args } if args.len() == 2 => {
            let eq = match (&*args[0].kind, &*args[1].kind) {
                (ExprKind::Str(a), ExprKind::Str(b)) => Some(a == b),
                (ExprKind::Bool(a), ExprKind::Bool(b)) => Some(a == b),
                (ExprKind::Num(a), ExprKind::Num(b)) if i32::try_from(*a).is_ok() && i32::try_from(*b).is_ok() => Some(a == b),
                _ => None,
            };
            if let Some(eq) = eq {
                return Expr::new(ExprKind::Bool(if *op == B::Eq { eq } else { !eq }), span);
            }
        }
        ExprKind::Builtin { op: op @ (B::In | B::NotIn), args } if args.len() == 2 => {
            if let (ExprKind::Str(key), ExprKind::Builtin { op: B::Domain, args: dargs }) = (&*args[0].kind, &*args[1].kind) {
                if let [rec] = dargs.as_slice() {
                    if let ExprKind::Record(fs) = &*rec.kind {
                        if fs.iter().all(|(_, v)| is_provably_infallible(v, const_info, bound_locals, 0)) {
                            let member = fs.iter().any(|(f, _)| f == key);
                            return Expr::new(ExprKind::Bool(if *op == B::In { member } else { !member }), span);
                        }
                    }
                }
            }
        }
        ExprKind::If { cond, then, els } => match &*cond.kind {
            ExprKind::Bool(true) => return then.clone(),
            ExprKind::Bool(false) => return els.clone(),
            _ => {}
        },
        ExprKind::Case { arms, other } => {
            let mut kept = Vec::with_capacity(arms.len());
            for (g, b) in arms {
                match &*g.kind {
                    ExprKind::Bool(false) => continue,
                    ExprKind::Bool(true) if kept.is_empty() => return b.clone(),
                    _ => kept.push((g.clone(), b.clone())),
                }
            }
            if kept.is_empty() {
                if let Some(o) = other {
                    return o.clone();
                }
            } else if kept.len() != arms.len() {
                return Expr::new(ExprKind::Case { arms: kept, other: other.clone() }, span);
            }
        }
        ExprKind::FnApp { func, args } if args.len() == 1 => match (&*func.kind, &*args[0].kind) {
            (ExprKind::Tuple(es), ExprKind::Num(n)) => {
                if let Ok(idx) = usize::try_from(*n) {
                    if (1..=es.len()).contains(&idx)
                        && es.iter().enumerate().all(|(i, x)| i + 1 == idx || is_provably_infallible(x, const_info, bound_locals, 0))
                    {
                        return es[idx - 1].clone();
                    }
                }
            }
            (ExprKind::Record(fs), ExprKind::Str(field)) => {
                if let Some(pos) = fs.iter().position(|(f, _)| f == field) {
                    if fs.iter().enumerate().all(|(i, (_, v))| i == pos || is_provably_infallible(v, const_info, bound_locals, 0)) {
                        return fs[pos].1.clone();
                    }
                }
            }
            _ => {}
        },
        ExprKind::Field { record, field } => {
            if let ExprKind::Record(fs) = &*record.kind {
                if let Some(pos) = fs.iter().position(|(f, _)| f == field) {
                    if fs.iter().enumerate().all(|(i, (_, v))| i == pos || is_provably_infallible(v, const_info, bound_locals, 0)) {
                        return fs[pos].1.clone();
                    }
                }
            }
        }
        ExprKind::And(es) if !es.is_empty() => {
            if matches!(&*es[0].kind, ExprKind::Bool(false)) {
                return Expr::new(ExprKind::Bool(false), span);
            }
            let kept: Vec<Expr> = es.iter().filter(|x| !matches!(&*x.kind, ExprKind::Bool(true))).cloned().collect();
            if kept.is_empty() {
                return Expr::new(ExprKind::Bool(true), span);
            }
            if kept.len() == 1 {
                if is_syntactically_boolean(&kept[0], 0) {
                    return kept.into_iter().next().unwrap();
                }
                return rebuilt;
            }
            if kept.len() != es.len() {
                return Expr::new(ExprKind::And(kept), span);
            }
        }
        _ => {}
    }
    rebuilt
}

/// Check if `e` is `v.field` or `v["field"]` for the given state variable `v`.
pub(in crate::optimize::phase) fn is_var_field_read(e: &Expr, var: Option<VarId>, field: &str) -> bool {
    let Some(v) = var else { return false };
    match &*e.kind {
        ExprKind::Field { record, field: f } => matches!(&*record.kind, ExprKind::Var(u) if *u == v) && &**f == field,
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            matches!(&*func.kind, ExprKind::Var(u) if *u == v) && matches!(&*args[0].kind, ExprKind::Str(f) if &**f == field)
        }
        _ => false,
    }
}

/// Extract `(var, field)` if `e` is `v.field` or `v["field"]` (unprimed).
pub(in crate::optimize::phase) fn extract_var_field_read(e: &Expr) -> Option<(VarId, Arc<str>)> {
    match &*e.kind {
        ExprKind::Field { record, field } => match &*record.kind {
            ExprKind::Var(v) => Some((*v, field.clone())),
            _ => None,
        },
        ExprKind::FnApp { func, args } if args.len() == 1 => match (&*func.kind, &*args[0].kind) {
            (ExprKind::Var(v), ExprKind::Str(field)) => Some((*v, field.clone())),
            _ => None,
        },
        _ => None,
    }
}

/// Statically decompose `e` into a fixed-key record map across `Record`,
/// single-level field `Except`, `If`, total `Case`, `B::AtAt` (`@@`),
/// `B::ColonGt` (`:>`), and base record variable `Var(v)` (when `base_var` is
/// supplied).
pub(in crate::optimize::phase) fn decompose_fixed_record(
    e: &Expr,
    base_var: Option<(VarId, &BTreeSet<Arc<str>>)>,
) -> Option<DecomposedRecord> {
    decompose_rec(e, base_var, 0)
}

fn decompose_rec(e: &Expr, base_var: Option<(VarId, &BTreeSet<Arc<str>>)>, depth: usize) -> Option<DecomposedRecord> {
    if depth >= MAX_DECOMPOSE_DEPTH {
        return None;
    }
    match &*e.kind {
        ExprKind::Var(u) => {
            let (v, schema) = base_var?;
            if *u != v {
                return None;
            }
            let fields = schema
                .iter()
                .map(|f| (f.clone(), Expr::new(ExprKind::Field { record: Expr::new(ExprKind::Var(v), e.span), field: f.clone() }, e.span)))
                .collect();
            Some(DecomposedRecord { fields, conds: Vec::new(), shadowed: Vec::new() })
        }
        ExprKind::Record(fs) if !fs.is_empty() && fs.len() <= MAX_SCHEMA_FIELDS => {
            let mut fields = BTreeMap::new();
            for (k, val) in fs {
                if fields.insert(k.clone(), val.clone()).is_some() {
                    return None;
                }
            }
            Some(DecomposedRecord { fields, conds: Vec::new(), shadowed: Vec::new() })
        }
        ExprKind::Builtin { op: B::ColonGt, args } if args.len() == 2 => {
            let ExprKind::Str(field) = &*args[0].kind else { return None };
            Some(DecomposedRecord { fields: BTreeMap::from([(field.clone(), args[1].clone())]), conds: Vec::new(), shadowed: Vec::new() })
        }
        ExprKind::Builtin { op: B::AtAt, args } if args.len() == 2 => {
            let left = decompose_rec(&args[0], base_var, depth + 1)?;
            let mut right = decompose_rec(&args[1], base_var, depth + 1)?;
            if left.fields.len() + right.fields.len() > MAX_SCHEMA_FIELDS * 2 {
                return None;
            }
            let base_id = base_var.map(|(v, _)| v);
            let mut shadowed = left.shadowed;
            shadowed.extend(right.shadowed);
            let mut conds = left.conds;
            conds.extend(right.conds);
            for (k, val) in left.fields {
                if let Some(old) = right.fields.insert(k.clone(), val) {
                    if !is_var_field_read(&old, base_id, &k) {
                        shadowed.push(old);
                    }
                }
            }
            if right.fields.len() > MAX_SCHEMA_FIELDS {
                return None;
            }
            Some(DecomposedRecord { fields: right.fields, conds, shadowed })
        }
        ExprKind::Except { base, updates } if !updates.is_empty() => {
            let mut rec = decompose_rec(base, base_var, depth + 1)?;
            let base_id = base_var.map(|(v, _)| v);
            for (path, rhs) in updates {
                let [step] = path.as_slice() else { return None };
                let field = match step {
                    ExceptKey::Field(f) => f.clone(),
                    ExceptKey::Index(args) if args.len() == 1 => match &*args[0].kind {
                        ExprKind::Str(f) => f.clone(),
                        _ => return None,
                    },
                    _ => return None,
                };
                let old = rec.fields.get(&field)?.clone();
                let resolved = try_subst_at_bounded(rhs, &old, MAX_SUBST_DEPTH)?;
                if !is_var_field_read(&old, base_id, &field) {
                    rec.shadowed.push(old);
                }
                rec.fields.insert(field, resolved);
            }
            Some(rec)
        }
        ExprKind::If { cond, then, els } => {
            let t = decompose_rec(then, base_var, depth + 1)?;
            let f = decompose_rec(els, base_var, depth + 1)?;
            if t.fields.len() != f.fields.len() || !t.fields.keys().eq(f.fields.keys()) {
                return None;
            }
            let mut conds = vec![cond.clone()];
            conds.extend(t.conds);
            conds.extend(f.conds);
            let mut shadowed = t.shadowed;
            shadowed.extend(f.shadowed);
            let mut fields = BTreeMap::new();
            for (k, tv) in t.fields {
                let fv = &f.fields[&k];
                let merged = if expr_structurally_eq(&tv, fv) {
                    tv
                } else {
                    Expr::new(ExprKind::If { cond: cond.clone(), then: tv, els: fv.clone() }, e.span)
                };
                fields.insert(k, merged);
            }
            Some(DecomposedRecord { fields, conds, shadowed })
        }
        ExprKind::Case { arms, other: Some(oth) } if !arms.is_empty() => {
            let oth_rec = decompose_rec(oth, base_var, depth + 1)?;
            let mut arm_recs = Vec::with_capacity(arms.len());
            let mut conds = Vec::new();
            let mut shadowed = oth_rec.shadowed;
            for (guard, body) in arms {
                let rec = decompose_rec(body, base_var, depth + 1)?;
                if rec.fields.len() != oth_rec.fields.len() || !rec.fields.keys().eq(oth_rec.fields.keys()) {
                    return None;
                }
                conds.push(guard.clone());
                conds.extend(rec.conds);
                shadowed.extend(rec.shadowed);
                arm_recs.push((guard.clone(), rec.fields));
            }
            conds.extend(oth_rec.conds);
            let mut fields = BTreeMap::new();
            for (k, oth_val) in oth_rec.fields {
                let all_same = arm_recs.iter().all(|(_, m)| expr_structurally_eq(&m[&k], &oth_val));
                let merged = if all_same {
                    oth_val
                } else {
                    let field_arms = arm_recs.iter().map(|(g, m)| (g.clone(), m[&k].clone())).collect();
                    Expr::new(ExprKind::Case { arms: field_arms, other: Some(oth_val) }, e.span)
                };
                fields.insert(k, merged);
            }
            Some(DecomposedRecord { fields, conds, shadowed })
        }
        _ => None,
    }
}

/// Decompose `e` and verify its exact field set matches `expected_schema`.
pub(in crate::optimize::phase) fn decompose_exact_record(
    e: &Expr,
    expected_schema: &BTreeSet<Arc<str>>,
    base_var: Option<VarId>,
) -> Option<DecomposedRecord> {
    let rec = decompose_fixed_record(e, base_var.map(|v| (v, expected_schema)))?;
    if rec.fields.len() != expected_schema.len() || !rec.fields.keys().all(|k| expected_schema.contains(k)) {
        return None;
    }
    Some(rec)
}

/// Extract the unique deterministic record binding of `v` on `branch` matching
/// `expected_schema`. Unlike `branch_hidden_binding`, allows primed reads of
/// *other* variables inside field RHSes (individual dead fields are checked
/// separately for totality and primed-read eligibility).
pub(in crate::optimize::phase) fn branch_record_binding(
    branch: &Branch,
    v: VarId,
    expected_schema: &BTreeSet<Arc<str>>,
    primed: bool,
) -> Option<RecordBranchBinding> {
    let mut count = 0usize;
    let mut found = None;
    for (idx, term) in branch.terms.iter().enumerate() {
        match &*term.kind {
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                if variable(&args[0], primed) == Some(v) {
                    count += 1;
                    found = Some((idx, args[1].clone()));
                } else if variable(&args[1], primed) == Some(v) {
                    return None;
                }
            }
            ExprKind::Builtin { op: B::In | B::SubsetEq, args } if args.len() == 2 => {
                if variable(&args[0], primed) == Some(v) {
                    return None;
                }
            }
            ExprKind::Builtin { op: B::Unchanged, args } if primed && args.len() == 1 => {
                let n = unchanged(&args[0], v);
                if n > 0 {
                    if !ordinary_unchanged(&args[0]) {
                        return None;
                    }
                    count += n;
                    found = None;
                }
            }
            _ => {}
        }
    }
    if count != 1 {
        return None;
    }
    let Some((term_idx, rhs)) = found else {
        return primed.then_some(RecordBranchBinding::Unchanged);
    };
    if !primed && (mentions_var(&rhs, v) || mentions_phase_var(&rhs, true)) {
        return None;
    }
    let decomposed = decompose_exact_record(&rhs, expected_schema, primed.then_some(v))?;
    Some(RecordBranchBinding::Assign { term_idx, decomposed })
}

/// Discover every state variable `v` whose value is inductively proven to be a
/// fixed-schema record with at least 2 fields across all `Init` and `Next`
/// branches.
pub(in crate::optimize::phase) fn discover_fixed_record_schemas(
    program: &Program,
    initial: &[Branch],
    steps: &[Branch],
) -> BTreeMap<VarId, BTreeSet<Arc<str>>> {
    let mut schemas = BTreeMap::new();
    for vi in 0..program.vars.len() {
        let v = VarId(vi as u32);
        let Some(first_init) = find_unique_init_rhs(initial.first().unwrap(), v) else { continue };
        if mentions_var(&first_init, v) || mentions_phase_var(&first_init, true) {
            continue;
        }
        let Some(first_dec) = decompose_fixed_record(&first_init, None) else { continue };
        if first_dec.fields.len() < 2 {
            continue;
        }
        let schema: BTreeSet<Arc<str>> = first_dec.fields.keys().cloned().collect();
        let init_ok = initial.iter().all(|b| branch_record_binding(b, v, &schema, false).is_some());
        if !init_ok {
            continue;
        }
        let next_ok = steps.iter().all(|b| branch_record_binding(b, v, &schema, true).is_some());
        if next_ok {
            schemas.insert(v, schema);
        }
    }
    schemas
}

fn find_unique_init_rhs(branch: &Branch, v: VarId) -> Option<Expr> {
    let mut count = 0usize;
    let mut found = None;
    for term in &branch.terms {
        match &*term.kind {
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                if variable(&args[0], false) == Some(v) {
                    count += 1;
                    found = Some(args[1].clone());
                } else if variable(&args[1], false) == Some(v) {
                    return None;
                }
            }
            ExprKind::Builtin { op: B::In | B::SubsetEq, args } if args.len() == 2 => {
                if variable(&args[0], false) == Some(v) {
                    return None;
                }
            }
            _ => {}
        }
    }
    (count == 1).then_some(found?)
}

/// Read coordinate in the unified whole-variable + fixed-schema-field liveness
/// graph. `Whole(v)` marks every field of `v` live.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) enum ReadCoord {
    Whole(VarId),
    Field(VarId, Arc<str>),
}

/// Collect all state-coordinate reads in `e`, treating `DOMAIN v` as
/// schema-only for variables in `schemas`, `v.f` / `v["f"]` as single-field
/// reads, opaque `RECURSIVE` calls via `opaque_vars_cache` as whole-variable
/// reads, and any bare `Var(v)` as a whole-variable read.
///
/// Returns `false` if an unknown opaque def, non-pure/non-output effect, or
/// unsupported construct prevents sound dependency tracking.
pub(in crate::optimize::phase) fn collect_reads(
    e: &Expr,
    schemas: &BTreeMap<VarId, BTreeSet<Arc<str>>>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    allow_output: bool,
    out: &mut BTreeSet<ReadCoord>,
) -> bool {
    collect_reads_rec(e, schemas, opaque_vars, allow_output, out, 0)
}

fn var_unwrapped_prime(e: &Expr) -> Option<VarId> {
    match &*e.kind {
        ExprKind::Var(v) => Some(*v),
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => match &*args[0].kind {
            ExprKind::Var(v) => Some(*v),
            _ => None,
        },
        _ => None,
    }
}

fn collect_reads_rec(
    e: &Expr,
    schemas: &BTreeMap<VarId, BTreeSet<Arc<str>>>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    allow_output: bool,
    out: &mut BTreeSet<ReadCoord>,
    depth: usize,
) -> bool {
    if depth >= 192 {
        return false;
    }
    match &*e.kind {
        ExprKind::Var(v) => {
            out.insert(ReadCoord::Whole(*v));
            true
        }
        ExprKind::Field { record, field } => {
            if let Some(v) = var_unwrapped_prime(record) {
                if let Some(schema) = schemas.get(&v) {
                    if schema.contains(field) {
                        out.insert(ReadCoord::Field(v, field.clone()));
                    } else {
                        out.insert(ReadCoord::Whole(v));
                    }
                    return true;
                }
            }
            collect_reads_rec(record, schemas, opaque_vars, allow_output, out, depth + 1)
        }
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            if let Some(v) = var_unwrapped_prime(func) {
                if let Some(schema) = schemas.get(&v) {
                    if let ExprKind::Str(field) = &*args[0].kind {
                        if schema.contains(field) {
                            out.insert(ReadCoord::Field(v, field.clone()));
                            return true;
                        }
                    }
                    out.insert(ReadCoord::Whole(v));
                    return collect_reads_rec(&args[0], schemas, opaque_vars, allow_output, out, depth + 1);
                }
            }
            collect_reads_rec(func, schemas, opaque_vars, allow_output, out, depth + 1)
                && args.iter().all(|a| collect_reads_rec(a, schemas, opaque_vars, allow_output, out, depth + 1))
        }
        ExprKind::Builtin { op: B::Domain, args } if args.len() == 1 => {
            if let Some(v) = var_unwrapped_prime(&args[0]) {
                if schemas.contains_key(&v) {
                    return true;
                }
            }
            collect_reads_rec(&args[0], schemas, opaque_vars, allow_output, out, depth + 1)
        }
        ExprKind::Builtin { op, args } => {
            let eff = op.metadata().effect;
            let ok = eff == Effect::Pure || (allow_output && eff == Effect::Output);
            ok && args.iter().all(|a| collect_reads_rec(a, schemas, opaque_vars, allow_output, out, depth + 1))
        }
        ExprKind::Apply { op, args } => {
            match op {
                OpRef::Def(id) => {
                    let Some(Some(vars)) = opaque_vars.get(id) else {
                        return false;
                    };
                    for &v in vars {
                        out.insert(ReadCoord::Whole(v));
                    }
                }
                OpRef::Builtin(b) => {
                    let eff = b.metadata().effect;
                    if !(eff == Effect::Pure || (allow_output && eff == Effect::Output)) {
                        return false;
                    }
                }
                OpRef::Const(_) | OpRef::Param(_) => return false,
            }
            args.iter().all(|a| collect_reads_rec(a, schemas, opaque_vars, allow_output, out, depth + 1))
        }
        ExprKind::QuantUnbounded { .. }
        | ExprKind::TemporalQuant { .. }
        | ExprKind::Fairness { .. }
        | ExprKind::InstVar { .. }
        | ExprKind::OpArg(_) => false,
        _ => {
            let mut ok = true;
            visit::children(e, &mut |c| {
                if ok {
                    ok &= collect_reads_rec(c, schemas, opaque_vars, allow_output, out, depth + 1);
                }
            });
            ok
        }
    }
}

/// Backward liveness graph over fixed-schema record fields (and whole
/// variables) constructed directly from normalized `Init`/`Next` branches and
/// checked observations.
pub(in crate::optimize::phase) struct FieldLivenessGraph {
    num_vars: usize,
    schemas: BTreeMap<VarId, BTreeSet<Arc<str>>>,
    base_live: BTreeSet<ReadCoord>,
    deps: BTreeMap<ReadCoord, BTreeSet<ReadCoord>>,
}

impl FieldLivenessGraph {
    pub(in crate::optimize::phase) fn build(
        program: &Program,
        initial: &[Branch],
        steps: &[Branch],
        observations: &[Expr],
        schemas: BTreeMap<VarId, BTreeSet<Arc<str>>>,
        opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    ) -> Option<Self> {
        let mut base_live = BTreeSet::new();
        let mut deps: BTreeMap<ReadCoord, BTreeSet<ReadCoord>> = BTreeMap::new();

        for obs in observations {
            if !collect_reads(obs, &schemas, opaque_vars, true, &mut base_live) {
                return None;
            }
        }

        // Track whole variables that have a unique deterministic binding on
        // every Init/Next branch (required to be whole-variable candidates).
        let mut whole_single_bound = vec![true; program.vars.len()];
        for (vi, slot) in whole_single_bound.iter_mut().enumerate() {
            let v = VarId(vi as u32);
            if schemas.contains_key(&v) {
                continue;
            }
            let ok = initial.iter().all(|b| super::branch_hidden_binding(b, v, false).is_some())
                && steps.iter().all(|b| super::branch_hidden_binding(b, v, true).is_some());
            *slot = ok;
            if !ok {
                base_live.insert(ReadCoord::Whole(v));
            }
        }

        for (branches, primed) in [(initial, false), (steps, true)] {
            for b in branches {
                for bnd in &b.bounds {
                    if !collect_reads(&bnd.set, &schemas, opaque_vars, true, &mut base_live) {
                        return None;
                    }
                }
                // Identify the single assignment term index (if any) for each
                // fixed-schema variable and each single-bound whole variable.
                let mut handled_terms: BTreeMap<usize, VarId> = BTreeMap::new();
                for (&v, schema) in &schemas {
                    match branch_record_binding(b, v, schema, primed)? {
                        RecordBranchBinding::Unchanged => {}
                        RecordBranchBinding::Assign { term_idx, decomposed } => {
                            handled_terms.insert(term_idx, v);
                            for c in &decomposed.conds {
                                if !collect_reads(c, &schemas, opaque_vars, true, &mut base_live) {
                                    return None;
                                }
                            }
                            for sh in &decomposed.shadowed {
                                if !collect_reads(sh, &schemas, opaque_vars, true, &mut base_live) {
                                    return None;
                                }
                            }
                            for (field, rhs) in &decomposed.fields {
                                let coord = ReadCoord::Field(v, field.clone());
                                let mut rhs_reads = BTreeSet::new();
                                if !collect_reads(rhs, &schemas, opaque_vars, false, &mut rhs_reads) {
                                    base_live.insert(coord);
                                    if !collect_reads(rhs, &schemas, opaque_vars, true, &mut base_live) {
                                        return None;
                                    }
                                } else {
                                    deps.entry(coord).or_default().extend(rhs_reads);
                                }
                            }
                        }
                    }
                }
                for (vi, &ok) in whole_single_bound.iter().enumerate() {
                    let v = VarId(vi as u32);
                    if !ok || schemas.contains_key(&v) {
                        continue;
                    }
                    if let Some(super::HiddenBinding::Assign { term_idx, rhs }) = super::branch_hidden_binding(b, v, primed) {
                        handled_terms.insert(term_idx, v);
                        let mut rhs_reads = BTreeSet::new();
                        if !collect_reads(&rhs, &schemas, opaque_vars, false, &mut rhs_reads) {
                            base_live.insert(ReadCoord::Whole(v));
                            if !collect_reads(&rhs, &schemas, opaque_vars, true, &mut base_live) {
                                return None;
                            }
                        } else {
                            deps.entry(ReadCoord::Whole(v)).or_default().extend(rhs_reads);
                        }
                    }
                }
                for (idx, term) in b.terms.iter().enumerate() {
                    if handled_terms.contains_key(&idx) {
                        continue;
                    }
                    if let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind {
                        if primed && args.len() == 1 && ordinary_unchanged(&args[0]) {
                            continue;
                        }
                    }
                    if !collect_reads(term, &schemas, opaque_vars, true, &mut base_live) {
                        return None;
                    }
                }
            }
        }

        Some(Self { num_vars: program.vars.len(), schemas, base_live, deps })
    }

    /// Compute the least fixed point of live coordinates given `forced_live`,
    /// returning `(dead_whole_vars, partial_records)`.
    pub(in crate::optimize::phase) fn dead_plan(
        &self,
        forced_live: &BTreeSet<ReadCoord>,
    ) -> (Vec<VarId>, BTreeMap<VarId, PartialRecordPlan>) {
        let mut live: BTreeSet<ReadCoord> = self.base_live.union(forced_live).cloned().collect();
        let mut work: Vec<ReadCoord> = live.iter().cloned().collect();
        while let Some(c) = work.pop() {
            if let ReadCoord::Whole(v) = c {
                if let Some(schema) = self.schemas.get(&v) {
                    for f in schema {
                        let fc = ReadCoord::Field(v, f.clone());
                        if live.insert(fc.clone()) {
                            work.push(fc);
                        }
                    }
                }
            }
            if let Some(inputs) = self.deps.get(&c) {
                for inp in inputs {
                    if live.insert(inp.clone()) {
                        work.push(inp.clone());
                    }
                }
            }
        }

        let mut dead_whole = Vec::new();
        let mut partial = BTreeMap::new();
        for vi in 0..self.num_vars {
            let v = VarId(vi as u32);
            if let Some(schema) = self.schemas.get(&v) {
                if live.contains(&ReadCoord::Whole(v)) {
                    continue;
                }
                let mut live_fields = BTreeSet::new();
                let mut dead_fields = BTreeSet::new();
                for f in schema {
                    if live.contains(&ReadCoord::Field(v, f.clone())) {
                        live_fields.insert(f.clone());
                    } else {
                        dead_fields.insert(f.clone());
                    }
                }
                if dead_fields.is_empty() {
                    continue;
                }
                if live_fields.is_empty() {
                    dead_whole.push(v);
                } else {
                    partial.insert(v, PartialRecordPlan { var: v, schema: schema.clone(), live_fields, dead_fields });
                }
            } else if !live.contains(&ReadCoord::Whole(v)) {
                dead_whole.push(v);
            }
        }
        (dead_whole, partial)
    }
}

/// Parsed shape of a `VIEW` emitted by `unobserved-state-projection` (supporting
/// both whole-variable erasure and partial fixed-schema record-field erasure).
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct ParsedErasedView {
    /// Ordered retained state variables (including partially erased record vars).
    pub(in crate::optimize::phase) retained_vars: Vec<VarId>,
    /// Whole omitted state variables.
    pub(in crate::optimize::phase) omitted_vars: Vec<VarId>,
    /// For each partially erased record variable `v`, the exact retained field
    /// names in the `VIEW`'s record constructor.
    pub(in crate::optimize::phase) partial_live_fields: BTreeMap<VarId, BTreeSet<Arc<str>>>,
}

/// Parse an erasure `VIEW` tuple whose components are either `Var(v)` or a
/// narrowed field-projection record `[f_1 |-> v.f_1, ..., f_k |-> v.f_k]`.
pub(in crate::optimize::phase) fn parse_erased_view(program: &Program, view: &Expr) -> Option<ParsedErasedView> {
    let ExprKind::Tuple(items) = &*view.kind else { return None };
    let mut retained_vars = Vec::with_capacity(items.len());
    let mut partial_live_fields = BTreeMap::new();
    for item in items {
        match &*item.kind {
            ExprKind::Var(v) => {
                if v.idx() >= program.vars.len() || retained_vars.contains(v) {
                    return None;
                }
                retained_vars.push(*v);
            }
            ExprKind::Record(fs) if !fs.is_empty() => {
                let mut rec_var: Option<VarId> = None;
                let mut live = BTreeSet::new();
                for (fname, fval) in fs {
                    let (v, read_f) = extract_var_field_read(fval)?;
                    if read_f != *fname || v.idx() >= program.vars.len() {
                        return None;
                    }
                    match rec_var {
                        None => rec_var = Some(v),
                        Some(prev) if prev != v => return None,
                        _ => {}
                    }
                    if !live.insert(fname.clone()) {
                        return None;
                    }
                }
                let v = rec_var?;
                if retained_vars.contains(&v) {
                    return None;
                }
                retained_vars.push(v);
                partial_live_fields.insert(v, live);
            }
            _ => return None,
        }
    }
    let omitted_vars: Vec<VarId> = (0..program.vars.len()).map(|i| VarId(i as u32)).filter(|v| !retained_vars.contains(v)).collect();
    if omitted_vars.is_empty() && partial_live_fields.is_empty() {
        return None;
    }
    Some(ParsedErasedView { retained_vars, omitted_vars, partial_live_fields })
}

/// Rewrite `DOMAIN v` (and `DOMAIN v'`) for any erased fixed-schema record
/// variable `v` (whether partially narrowed or wholly omitted) into the
/// explicit constant string set `{"f_1", ...}` of `v`'s full schema `F(v)` so
/// retained expressions depend solely on retained coordinates and schema
/// literals.
pub(in crate::optimize::phase) fn rewrite_record_domains(e: &Expr, schemas: &BTreeMap<VarId, BTreeSet<Arc<str>>>) -> Expr {
    if schemas.is_empty() {
        return e.clone();
    }
    if let ExprKind::Builtin { op: B::Domain, args } = &*e.kind {
        if let [arg] = args.as_slice() {
            if let Some(v) = var_unwrapped_prime(arg) {
                if let Some(schema) = schemas.get(&v) {
                    let elems = schema.iter().map(|f| Expr::new(ExprKind::Str(f.clone()), e.span)).collect();
                    return Expr::new(ExprKind::SetEnum(elems), e.span);
                }
            }
        }
    }
    let mut out = Expr::new((*e.kind).clone(), e.span);
    visit::children_mut(&mut out, &mut |c| *c = rewrite_record_domains(c, schemas));
    out
}

/// Narrow a fixed-schema record variable's assignment `v = rhs` / `v' = rhs` to
/// its retained live fields `[f_1 |-> rhs_1, ..., f_k |-> rhs_k]` (after
/// rewriting `DOMAIN` references inside live field RHSes).
pub(in crate::optimize::phase) fn build_narrowed_record_assign(
    plan: &PartialRecordPlan,
    decomposed: &DecomposedRecord,
    primed: bool,
    span: Span,
) -> Expr {
    let lhs = if primed {
        Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![Expr::new(ExprKind::Var(plan.var), span)] }, span)
    } else {
        Expr::new(ExprKind::Var(plan.var), span)
    };
    let live_entries = plan.live_fields.iter().map(|f| (f.clone(), decomposed.fields[f].clone())).collect();
    let rhs = Expr::new(ExprKind::Record(live_entries), span);
    Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![lhs, rhs] }, span)
}

#[cfg(test)]
mod tests {
    use super::*;
    use tlx_front::cfg::CfgValue;

    fn sp() -> Span {
        Span::default()
    }

    fn num(n: i128) -> Expr {
        Expr::new(ExprKind::Num(n), sp())
    }

    fn str_e(s: &str) -> Expr {
        Expr::new(ExprKind::Str(Arc::from(s)), sp())
    }

    fn rec_field_proj(a_val: Expr) -> Expr {
        let rec = Expr::new(ExprKind::Record(vec![(Arc::from("a"), a_val), (Arc::from("b"), num(2))]), sp());
        Expr::new(ExprKind::Field { record: rec, field: Arc::from("b") }, sp())
    }

    fn rec_domain_check(a_val: Expr) -> Expr {
        let rec = Expr::new(ExprKind::Record(vec![(Arc::from("a"), a_val), (Arc::from("b"), num(2))]), sp());
        let dom = Expr::new(ExprKind::Builtin { op: B::Domain, args: vec![rec] }, sp());
        Expr::new(ExprKind::Builtin { op: B::In, args: vec![str_e("b"), dom] }, sp())
    }

    fn tuple_proj(first: Expr) -> Expr {
        let tup = Expr::new(ExprKind::Tuple(vec![first, num(2)]), sp());
        Expr::new(ExprKind::FnApp { func: tup, args: vec![num(2)] }, sp())
    }

    #[test]
    fn simplify_gates_consts_on_cfg_value_bindings() {
        let c = ConstId(0);
        let c_expr = Expr::new(ExprKind::Const(c), sp());

        // Empty const_info rejects all Const(_) expressions.
        for e in [rec_field_proj(c_expr.clone()), rec_domain_check(c_expr.clone()), tuple_proj(c_expr.clone())] {
            let out = simplify_pure_const(&e);
            assert!(!matches!(&*out.kind, ExprKind::Num(2) | ExprKind::Bool(true)), "must not simplify unassigned const: {out:?}");
        }

        // ConstInfo::Subst and ConstInfo::Builtin must NOT be treated as infallible values.
        for bad_info in [ConstInfo::Subst(DefId(0)), ConstInfo::Builtin(B::Nat)] {
            let map = BTreeMap::from([(c, bad_info)]);
            let out = simplify_pure_const_with(&rec_field_proj(c_expr.clone()), &map);
            assert!(matches!(&*out.kind, ExprKind::Field { .. }), "must not simplify non-value const: {out:?}");
        }

        // ConstInfo::Value simplifies record projections, DOMAIN checks, and tuple projections.
        let val = CfgValue::Int(5);
        let assigned = BTreeMap::from([(c, ConstInfo::Value(&val))]);
        assert!(matches!(&*simplify_pure_const_with(&rec_field_proj(c_expr.clone()), &assigned).kind, ExprKind::Num(2)));
        assert!(matches!(&*simplify_pure_const_with(&rec_domain_check(c_expr.clone()), &assigned).kind, ExprKind::Bool(true)));
        assert!(matches!(&*simplify_pure_const_with(&tuple_proj(c_expr), &assigned).kind, ExprKind::Num(2)));
    }

    #[test]
    fn simplify_gates_locals_on_in_scope_value_binders() {
        let k = LocalId(0);
        let k_expr = Expr::new(ExprKind::Local(k), sp());
        let set_12 = Expr::new(ExprKind::SetEnum(vec![num(1), num(2)]), sp());
        let bound = Bound { vars: BoundVars::Many(vec![k]), set: set_12.clone() };

        // Unbound local is NOT simplified.
        assert!(matches!(&*simplify_pure_const(&rec_field_proj(k_expr.clone())).kind, ExprKind::Field { .. }));

        // Value-bound locals inside Quant, FnConstruct, SetMap, SetFilter, and bounded Choose simplify.
        let quant =
            Expr::new(ExprKind::Quant { kind: QuantKind::Forall, bounds: vec![bound.clone()], body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::Quant { body, .. } = &*simplify_pure_const(&quant).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Num(2)));

        let fnc = Expr::new(ExprKind::FnConstruct { bounds: vec![bound.clone()], body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::FnConstruct { body, .. } = &*simplify_pure_const(&fnc).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Num(2)));

        let smap = Expr::new(ExprKind::SetMap { expr: rec_field_proj(k_expr.clone()), bounds: vec![bound.clone()] }, sp());
        let ExprKind::SetMap { expr, .. } = &*simplify_pure_const(&smap).kind else { panic!() };
        assert!(matches!(&*expr.kind, ExprKind::Num(2)));

        let sfilt = Expr::new(ExprKind::SetFilter { bound: bound.clone(), pred: rec_domain_check(k_expr.clone()) }, sp());
        let ExprKind::SetFilter { pred, .. } = &*simplify_pure_const(&sfilt).kind else { panic!() };
        assert!(matches!(&*pred.kind, ExprKind::Bool(true)));

        let bchoose =
            Expr::new(ExprKind::Choose { vars: BoundVars::Many(vec![k]), set: Some(set_12), body: rec_domain_check(k_expr.clone()) }, sp());
        let ExprKind::Choose { body, .. } = &*simplify_pure_const(&bchoose).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Bool(true)));

        // Non-value binders (Lambda, unbounded Choose, QuantUnbounded, TemporalQuant) and
        // references inside a bound's own set expression must NOT treat the local as infallible.
        let lam = Expr::new(ExprKind::Lambda { params: vec![k], body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::Lambda { body, .. } = &*simplify_pure_const(&lam).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Field { .. }));

        let uchoose = Expr::new(ExprKind::Choose { vars: BoundVars::Many(vec![k]), set: None, body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::Choose { body, .. } = &*simplify_pure_const(&uchoose).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Field { .. }));

        let uquant =
            Expr::new(ExprKind::QuantUnbounded { kind: QuantKind::Forall, vars: vec![k], body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::QuantUnbounded { body, .. } = &*simplify_pure_const(&uquant).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Field { .. }));

        let tquant =
            Expr::new(ExprKind::TemporalQuant { kind: QuantKind::Exists, vars: vec![k], body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::TemporalQuant { body, .. } = &*simplify_pure_const(&tquant).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Field { .. }));

        let sibling_set = Expr::new(
            ExprKind::Quant {
                kind: QuantKind::Forall,
                bounds: vec![bound, Bound { vars: BoundVars::Many(vec![LocalId(1)]), set: rec_field_proj(k_expr) }],
                body: Expr::new(ExprKind::Bool(true), sp()),
            },
            sp(),
        );
        let ExprKind::Quant { bounds, .. } = &*simplify_pure_const(&sibling_set).kind else { panic!() };
        assert!(matches!(&*bounds[1].set.kind, ExprKind::Field { .. }));
    }
}
