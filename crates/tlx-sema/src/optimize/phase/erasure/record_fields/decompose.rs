//! Recursive fixed-schema record decomposition, greatest-fixed-point schema
//! discovery, and narrowed record-assignment rewriting across constructors,
//! conditionals (`IF` / `CASE`), `:>`, `@@`, multi-step `EXCEPT`, and `@`.

use std::collections::BTreeMap;
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, Program};

use super::super::super::{
    expr_structurally_eq, mentions_phase_var, mentions_var, peel_projection_spine, scan_unique_branch_binding,
    try_subst_at_bounded_tracked, variable, Branch, ProjStep, ProjectionPolicy, ReversedEqPolicy, UniqueBranchBinding, MAX_SUBST_DEPTH,
};
use super::schema::{build_path_expr, FieldPath, PartialRecordPlan, RecordSchema, RetentionTree, MAX_RECORD_DEPTH, MAX_SCHEMA_FIELDS};

const MAX_DECOMPOSE_DEPTH: usize = 64;

/// Static tree decomposition of a fixed-key record expression.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) enum DecomposedValue {
    Leaf {
        expr: Expr,
        /// True when this leaf incorporates an actual free-`@` substitution
        /// from an `EXCEPT` update (used by `const_fold` for `DerivedCheckedArith`).
        substituted_at: bool,
        /// True ONLY for synthetic projections synthesized from expanding a
        /// known-schema state variable or sub-record (never user-written RHSes).
        from_base_expansion: bool,
    },
    Record {
        fields: BTreeMap<Arc<str>, DecomposedValue>,
        /// Set when this subtree is still an unmodified expansion of a known-schema
        /// state variable or sub-record path `(var, prefix)`, so nested `@`
        /// substitutions receive `var.prefix` directly without re-materializing
        /// untouched dead siblings.
        base_ref: Option<(VarId, FieldPath)>,
    },
}

impl DecomposedValue {
    fn from_var_prefix(var: VarId, prefix: &[Arc<str>], schema: &RecordSchema, span: Span) -> Self {
        match schema {
            RecordSchema::Leaf => Self::Leaf { expr: build_path_expr(var, prefix, span), substituted_at: false, from_base_expansion: true },
            RecordSchema::Record(fs) => {
                let mut children = BTreeMap::new();
                let mut next = prefix.to_vec();
                for (k, child) in fs {
                    next.push(k.clone());
                    children.insert(k.clone(), Self::from_var_prefix(var, &next, child, span));
                    next.pop();
                }
                Self::Record { fields: children, base_ref: Some((var, prefix.to_vec())) }
            }
        }
    }

    fn record(fields: BTreeMap<Arc<str>, DecomposedValue>) -> Self {
        Self::Record { fields, base_ref: None }
    }

    pub(in crate::optimize::phase) fn to_expr(&self, span: Span) -> Expr {
        match self {
            Self::Leaf { expr, .. } => expr.clone(),
            Self::Record { fields, .. } => {
                let entries = fields.iter().map(|(k, v)| (k.clone(), v.to_expr(span))).collect();
                Expr::new(ExprKind::Record(entries), span)
            }
        }
    }

    pub(in crate::optimize::phase) fn schema(&self) -> RecordSchema {
        match self {
            Self::Leaf { .. } => RecordSchema::Leaf,
            Self::Record { fields, .. } => RecordSchema::Record(fields.iter().map(|(k, v)| (k.clone(), v.schema())).collect()),
        }
    }

    pub(in crate::optimize::phase) fn get_leaf(&self, path: &[Arc<str>]) -> Option<&Expr> {
        let mut cur = self;
        for seg in path {
            let Self::Record { fields, .. } = cur else { return None };
            cur = fields.get(seg)?;
        }
        match cur {
            Self::Leaf { expr, .. } => Some(expr),
            Self::Record { .. } => None,
        }
    }

    pub(in crate::optimize::phase) fn leaves(&self) -> Vec<(FieldPath, &Expr)> {
        let mut out = Vec::new();
        let mut cur = Vec::new();
        self.collect_leaves(&mut cur, &mut out);
        out
    }

    fn collect_leaves<'a>(&'a self, cur: &mut FieldPath, out: &mut Vec<(FieldPath, &'a Expr)>) {
        match self {
            Self::Leaf { expr, .. } => out.push((cur.clone(), expr)),
            Self::Record { fields, .. } => {
                for (k, child) in fields {
                    cur.push(k.clone());
                    child.collect_leaves(cur, out);
                    cur.pop();
                }
            }
        }
    }

    /// Push every non-synthetic leaf expression in this overwritten subtree into
    /// `shadowed` so its runtime evaluation remains audited for totality/liveness.
    fn push_shadowed_leaves(&self, shadowed: &mut Vec<Expr>) {
        match self {
            Self::Leaf { expr, from_base_expansion, .. } => {
                if !*from_base_expansion {
                    shadowed.push(expr.clone());
                }
            }
            Self::Record { fields, .. } => {
                for child in fields.values() {
                    child.push_shadowed_leaves(shadowed);
                }
            }
        }
    }

    fn has_substituted_at(&self) -> bool {
        match self {
            Self::Leaf { substituted_at, .. } => *substituted_at,
            Self::Record { fields, .. } => fields.values().any(Self::has_substituted_at),
        }
    }

    fn mark_substituted_at(&mut self) {
        match self {
            Self::Leaf { substituted_at, .. } => *substituted_at = true,
            Self::Record { fields, .. } => {
                for child in fields.values_mut() {
                    child.mark_substituted_at();
                }
            }
        }
    }

    fn same_shape(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Leaf { .. }, Self::Leaf { .. }) => true,
            (Self::Record { fields: a, .. }, Self::Record { fields: b, .. }) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|((ka, va), (kb, vb))| ka == kb && va.same_shape(vb))
            }
            _ => false,
        }
    }

    fn matches_schema(&self, schema: &RecordSchema) -> bool {
        match (self, schema) {
            (Self::Leaf { .. }, RecordSchema::Leaf) => true,
            (Self::Record { fields: fs, .. }, RecordSchema::Record(sfs)) => {
                fs.len() == sfs.len() && fs.iter().zip(sfs.iter()).all(|((k, v), (sk, sv))| k == sk && v.matches_schema(sv))
            }
            _ => false,
        }
    }
}

/// Static decomposition of a fixed-key record expression.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct DecomposedRecord {
    pub(in crate::optimize::phase) root: DecomposedValue,
    /// Branch conditions (`IF` / `CASE`) whose values govern field selection.
    pub(in crate::optimize::phase) conds: Vec<Expr>,
    /// Shadowed expressions in `@@` / `EXCEPT` still evaluated at runtime.
    pub(in crate::optimize::phase) shadowed: Vec<Expr>,
}

impl DecomposedRecord {
    pub(in crate::optimize::phase) fn get_leaf(&self, path: &[Arc<str>]) -> Option<&Expr> {
        self.root.get_leaf(path)
    }

    pub(in crate::optimize::phase) fn leaves(&self) -> Vec<(FieldPath, &Expr)> {
        self.root.leaves()
    }

    /// Top-level field map materialized as expressions (for constant-folding
    /// consumers inspecting a single record level).
    pub(in crate::optimize::phase) fn top_fields(&self, span: Span) -> Option<BTreeMap<Arc<str>, Expr>> {
        let DecomposedValue::Record { fields, .. } = &self.root else { return None };
        Some(fields.iter().map(|(k, v)| (k.clone(), v.to_expr(span))).collect())
    }

    pub(in crate::optimize::phase) fn top_field_substituted_at(&self, field: &str) -> bool {
        let DecomposedValue::Record { fields, .. } = &self.root else { return false };
        fields.get(field).is_some_and(DecomposedValue::has_substituted_at)
    }
}

/// Per-branch record-variable binding for a fixed-schema variable.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) enum RecordBranchBinding {
    Unchanged,
    Assign { term_idx: usize, decomposed: DecomposedRecord },
}

fn guard_form(cond: &Expr, body: Expr, span: Span) -> Expr {
    Expr::new(ExprKind::Builtin { op: B::Implies, args: vec![cond.clone(), body] }, span)
}

fn guard_shadowed(cond: &Expr, sh: Expr, span: Span) -> Expr {
    Expr::new(ExprKind::If { cond: cond.clone(), then: sh, els: Expr::new(ExprKind::Bool(true), span) }, span)
}

fn negate_form(cond: &Expr, span: Span) -> Expr {
    Expr::new(ExprKind::Builtin { op: B::Not, args: vec![cond.clone()] }, span)
}

fn merge_values(span: Span, arm_vals: &[(Expr, &DecomposedValue)], fb_val: &DecomposedValue, is_if: bool) -> Option<DecomposedValue> {
    match fb_val {
        DecomposedValue::Leaf { expr: fb_expr, substituted_at: fb_sat, from_base_expansion: fb_base } => {
            let mut arms = Vec::with_capacity(arm_vals.len());
            for (g, v) in arm_vals {
                let DecomposedValue::Leaf { expr, substituted_at, from_base_expansion } = v else { return None };
                arms.push((g, expr, *substituted_at, *from_base_expansion));
            }
            let all_same = arms.iter().all(|(_, e, _, _)| expr_structurally_eq(e, fb_expr));
            if all_same {
                let (expr, sat, base) = if is_if {
                    (arms[0].1.clone(), arms[0].2, arms[0].3 && *fb_base)
                } else {
                    (fb_expr.clone(), *fb_sat, *fb_base && arms.iter().all(|a| a.3))
                };
                return Some(DecomposedValue::Leaf { expr, substituted_at: sat, from_base_expansion: base });
            }
            let sat = *fb_sat || arms.iter().any(|a| a.2);
            let merged_expr = if is_if {
                Expr::new(ExprKind::If { cond: arms[0].0.clone(), then: arms[0].1.clone(), els: fb_expr.clone() }, span)
            } else {
                let field_arms = arms.iter().map(|(g, e, _, _)| ((*g).clone(), (*e).clone())).collect();
                Expr::new(ExprKind::Case { arms: field_arms, other: Some(fb_expr.clone()) }, span)
            };
            Some(DecomposedValue::Leaf { expr: merged_expr, substituted_at: sat, from_base_expansion: false })
        }
        DecomposedValue::Record { fields: fb_fields, .. } => {
            let mut arm_maps = Vec::with_capacity(arm_vals.len());
            for (g, v) in arm_vals {
                let DecomposedValue::Record { fields: m, .. } = v else { return None };
                if m.len() != fb_fields.len() || !m.keys().eq(fb_fields.keys()) {
                    return None;
                }
                arm_maps.push((g.clone(), m));
            }
            let mut merged = BTreeMap::new();
            for (k, fb_child) in fb_fields {
                let child_arms: Vec<(Expr, &DecomposedValue)> = arm_maps.iter().map(|(g, m)| (g.clone(), &m[k])).collect();
                merged.insert(k.clone(), merge_values(span, &child_arms, fb_child, is_if)?);
            }
            Some(DecomposedValue::record(merged))
        }
    }
}

fn merge_conditional_records(
    span: Span,
    cond_arms: Vec<(Expr, DecomposedRecord)>,
    fallback: DecomposedRecord,
    is_if: bool,
) -> Option<DecomposedRecord> {
    let mut conds = Vec::new();
    let mut shadowed = Vec::new();
    for (guard, rec) in &cond_arms {
        if !rec.root.same_shape(&fallback.root) {
            return None;
        }
        conds.push(guard.clone());
        for c in &rec.conds {
            conds.push(guard_form(guard, c.clone(), span));
        }
        for sh in &rec.shadowed {
            shadowed.push(guard_shadowed(guard, sh.clone(), span));
        }
    }
    let fb_guard = if is_if || cond_arms.len() == 1 {
        negate_form(&cond_arms[0].0, span)
    } else {
        Expr::new(ExprKind::And(cond_arms.iter().map(|(g, _)| negate_form(g, span)).collect()), span)
    };
    for c in fallback.conds {
        conds.push(guard_form(&fb_guard, c, span));
    }
    for sh in fallback.shadowed {
        shadowed.push(guard_shadowed(&fb_guard, sh, span));
    }
    let arm_roots: Vec<(Expr, &DecomposedValue)> = cond_arms.iter().map(|(g, r)| (g.clone(), &r.root)).collect();
    let root = merge_values(span, &arm_roots, &fallback.root, is_if)?;
    Some(DecomposedRecord { root, conds, shadowed })
}

/// Apply one `EXCEPT` update `(except_path, rhs)` onto a decomposed record tree,
/// descending through fixed record keys and handling updates into opaque leaves
/// as well as nested `@` substitutions.
#[allow(clippy::too_many_arguments)]
fn apply_except_update(
    cur: &mut DecomposedValue,
    except_path: &[ExceptKey],
    rhs: &Expr,
    target_schema: Option<&RecordSchema>,
    known_schemas: Option<&BTreeMap<VarId, RecordSchema>>,
    conds: &mut Vec<Expr>,
    shadowed: &mut Vec<Expr>,
    span: Span,
    depth: usize,
) -> Option<()> {
    if except_path.is_empty() || depth >= MAX_DECOMPOSE_DEPTH {
        return None;
    }
    match cur {
        DecomposedValue::Leaf { expr: old_expr, substituted_at, from_base_expansion } => {
            // The update descends INTO an opaque leaf (e.g. map/sequence/non-fixed
            // record field `rec.map[p] = v`). Preserve as an `EXCEPT` on the leaf.
            *old_expr = Expr::new(ExprKind::Except { base: old_expr.clone(), updates: vec![(except_path.to_vec(), rhs.clone())] }, span);
            *substituted_at = false;
            *from_base_expansion = false;
            Some(())
        }
        DecomposedValue::Record { fields, base_ref } => {
            *base_ref = None;
            let field = ProjStep::from_except_key(&except_path[0]).field_or_str_key()?.clone();
            let child = fields.get_mut(&field)?;
            let child_schema = match target_schema {
                Some(RecordSchema::Record(sfs)) => Some(sfs.get(&field)?),
                Some(RecordSchema::Leaf) => return None,
                None => None,
            };
            if except_path.len() > 1 {
                return apply_except_update(child, &except_path[1..], rhs, child_schema, known_schemas, conds, shadowed, span, depth + 1);
            }
            // Final step of `except_path` lands directly on `child`.
            match child {
                DecomposedValue::Leaf { expr: old_expr, substituted_at, from_base_expansion } => {
                    let (resolved, did_subst) = try_subst_at_bounded_tracked(rhs, old_expr, MAX_SUBST_DEPTH)?;
                    if !*from_base_expansion {
                        shadowed.push(old_expr.clone());
                    }
                    *old_expr = resolved;
                    *substituted_at = did_subst;
                    *from_base_expansion = false;
                    Some(())
                }
                DecomposedValue::Record { base_ref: child_base, .. } => {
                    // When `child` is still an untouched expansion of `(u, prefix)`,
                    // substitute `u.prefix` directly for `@` so `[@ EXCEPT !.dead = 1]`
                    // and `[live |-> @.live + 1, dead |-> 0]` avoid materializing dead siblings.
                    let old_expr = match child_base {
                        Some((u, prefix)) => build_path_expr(*u, prefix, span),
                        None => child.to_expr(span),
                    };
                    let (resolved, did_subst) = try_subst_at_bounded_tracked(rhs, &old_expr, MAX_SUBST_DEPTH)?;
                    // Any non-synthetic leaves produced by an earlier update on
                    // this subtree were evaluated before entering this update.
                    child.push_shadowed_leaves(shadowed);
                    let mut sub_dec = match child_schema {
                        Some(cs) => decompose_with_schema(&resolved, cs, known_schemas, true, depth + 1)?,
                        None => {
                            let expected = child.schema();
                            decompose_with_schema(&resolved, &expected, known_schemas, true, depth + 1)?
                        }
                    };
                    if did_subst {
                        sub_dec.root.mark_substituted_at();
                    }
                    conds.extend(sub_dec.conds);
                    shadowed.extend(sub_dec.shadowed);
                    *child = sub_dec.root;
                    Some(())
                }
            }
        }
    }
}

/// Decompose `e` guided by an optional `expected_schema`. When `exact` is false
/// (inside `@@` operands), top-level key subsets of `expected_schema` are
/// permitted; when `exact` is true, every key of `expected_schema` must match.
fn decompose_with_schema(
    e: &Expr,
    expected_schema: &RecordSchema,
    known_schemas: Option<&BTreeMap<VarId, RecordSchema>>,
    exact: bool,
    depth: usize,
) -> Option<DecomposedRecord> {
    if depth >= MAX_DECOMPOSE_DEPTH {
        return None;
    }
    let RecordSchema::Record(child_schemas) = expected_schema else {
        return Some(DecomposedRecord {
            root: DecomposedValue::Leaf { expr: e.clone(), substituted_at: false, from_base_expansion: false },
            conds: Vec::new(),
            shadowed: Vec::new(),
        });
    };
    // 1. Known-schema state variable or sub-record path `u` / `u.p1...pk`.
    if let Some(ks) = known_schemas {
        if let Some(proj) = peel_projection_spine(e, ProjectionPolicy::strict_unprimed(MAX_RECORD_DEPTH)) {
            let mut fields = Vec::with_capacity(proj.steps.len());
            let mut all_fields = true;
            for step in &proj.steps {
                if let Some(f) = step.field_or_str_key() {
                    fields.push(f.clone());
                } else {
                    all_fields = false;
                    break;
                }
            }
            if all_fields {
                if let Some(sub_schema) = ks.get(&proj.root).and_then(|s| s.get_path(&fields)) {
                    if let RecordSchema::Record(sub_fields) = sub_schema {
                        let expand_schema = if exact {
                            sub_schema.refines(expected_schema).then(|| expected_schema.clone())
                        } else if sub_fields.iter().all(|(k, v)| child_schemas.get(k).is_some_and(|cs| v.refines(cs))) {
                            Some(RecordSchema::Record(sub_fields.keys().map(|k| (k.clone(), child_schemas[k].clone())).collect()))
                        } else {
                            None
                        };
                        if let Some(eff_schema) = expand_schema {
                            return Some(DecomposedRecord {
                                root: DecomposedValue::from_var_prefix(proj.root, &fields, &eff_schema, e.span),
                                conds: Vec::new(),
                                shadowed: Vec::new(),
                            });
                        }
                    }
                }
            }
        }
    }
    match &*e.kind {
        ExprKind::Record(fs) if !fs.is_empty() && fs.len() <= MAX_SCHEMA_FIELDS => {
            if exact && fs.len() != child_schemas.len() {
                return None;
            }
            let mut fields = BTreeMap::new();
            let mut conds = Vec::new();
            let mut shadowed = Vec::new();
            for (k, val) in fs {
                let cs = child_schemas.get(k)?;
                if fields.contains_key(k) {
                    return None;
                }
                let sub = decompose_with_schema(val, cs, known_schemas, true, depth + 1)?;
                conds.extend(sub.conds);
                shadowed.extend(sub.shadowed);
                fields.insert(k.clone(), sub.root);
            }
            Some(DecomposedRecord { root: DecomposedValue::record(fields), conds, shadowed })
        }
        ExprKind::Builtin { op: B::ColonGt, args } if args.len() == 2 => {
            let ExprKind::Str(field) = &*args[0].kind else { return None };
            if exact && child_schemas.len() != 1 {
                return None;
            }
            let cs = child_schemas.get(field)?;
            let sub = decompose_with_schema(&args[1], cs, known_schemas, true, depth + 1)?;
            Some(DecomposedRecord {
                root: DecomposedValue::record(BTreeMap::from([(field.clone(), sub.root)])),
                conds: sub.conds,
                shadowed: sub.shadowed,
            })
        }
        ExprKind::Builtin { op: B::AtAt, args } if args.len() == 2 => {
            let left = decompose_with_schema(&args[0], expected_schema, known_schemas, false, depth + 1)?;
            let right = decompose_with_schema(&args[1], expected_schema, known_schemas, false, depth + 1)?;
            let (DecomposedValue::Record { fields: left_fields, .. }, DecomposedValue::Record { fields: mut right_fields, .. }) =
                (left.root, right.root)
            else {
                return None;
            };
            if left_fields.len() + right_fields.len() > MAX_SCHEMA_FIELDS * 2 {
                return None;
            }
            let mut conds = left.conds;
            conds.extend(right.conds);
            let mut shadowed = left.shadowed;
            shadowed.extend(right.shadowed);
            for (k, val) in left_fields {
                if let Some(old) = right_fields.insert(k, val) {
                    old.push_shadowed_leaves(&mut shadowed);
                }
            }
            if right_fields.len() > MAX_SCHEMA_FIELDS || (exact && right_fields.len() != child_schemas.len()) {
                return None;
            }
            Some(DecomposedRecord { root: DecomposedValue::record(right_fields), conds, shadowed })
        }
        ExprKind::Except { base, updates } if !updates.is_empty() => {
            let mut rec = decompose_with_schema(base, expected_schema, known_schemas, exact, depth + 1)?;
            for (path, rhs) in updates {
                apply_except_update(
                    &mut rec.root,
                    path,
                    rhs,
                    Some(expected_schema),
                    known_schemas,
                    &mut rec.conds,
                    &mut rec.shadowed,
                    e.span,
                    depth + 1,
                )?;
            }
            Some(rec)
        }
        ExprKind::If { cond, then, els } => {
            let t = decompose_with_schema(then, expected_schema, known_schemas, exact, depth + 1)?;
            let f = decompose_with_schema(els, expected_schema, known_schemas, exact, depth + 1)?;
            merge_conditional_records(e.span, vec![(cond.clone(), t)], f, true)
        }
        ExprKind::Case { arms, other: Some(oth) } if !arms.is_empty() => {
            let oth_rec = decompose_with_schema(oth, expected_schema, known_schemas, exact, depth + 1)?;
            let mut cond_arms = Vec::with_capacity(arms.len());
            for (guard, body) in arms {
                cond_arms.push((guard.clone(), decompose_with_schema(body, expected_schema, known_schemas, exact, depth + 1)?));
            }
            merge_conditional_records(e.span, cond_arms, oth_rec, false)
        }
        _ => None,
    }
}

/// Infer the deepest candidate fixed-schema [`RecordSchema`] from an unprimed
/// expression `e` (bounded by `max_depth` and `MAX_SCHEMA_FIELDS`), without
/// relying on any state-variable schemas.
fn infer_schema_rec(e: &Expr, max_depth: usize, depth: usize) -> Option<RecordSchema> {
    if max_depth == 0 || depth >= MAX_DECOMPOSE_DEPTH {
        return None;
    }
    match &*e.kind {
        ExprKind::Record(fs) if !fs.is_empty() && fs.len() <= MAX_SCHEMA_FIELDS => {
            let mut map = BTreeMap::new();
            for (k, val) in fs {
                if map.contains_key(k) {
                    return None;
                }
                let child = infer_schema_rec(val, max_depth - 1, depth + 1).unwrap_or(RecordSchema::Leaf);
                map.insert(k.clone(), child);
            }
            Some(RecordSchema::Record(map))
        }
        ExprKind::Builtin { op: B::ColonGt, args } if args.len() == 2 => {
            let ExprKind::Str(field) = &*args[0].kind else { return None };
            let child = infer_schema_rec(&args[1], max_depth - 1, depth + 1).unwrap_or(RecordSchema::Leaf);
            Some(RecordSchema::Record(BTreeMap::from([(field.clone(), child)])))
        }
        ExprKind::Builtin { op: B::AtAt, args } if args.len() == 2 => {
            let RecordSchema::Record(left) = infer_schema_rec(&args[0], max_depth, depth + 1)? else { return None };
            let RecordSchema::Record(mut right) = infer_schema_rec(&args[1], max_depth, depth + 1)? else { return None };
            if left.len() + right.len() > MAX_SCHEMA_FIELDS * 2 {
                return None;
            }
            for (k, v) in left {
                right.insert(k, v);
            }
            (right.len() <= MAX_SCHEMA_FIELDS).then_some(RecordSchema::Record(right))
        }
        ExprKind::Except { base, updates } if !updates.is_empty() => {
            let mut schema = infer_schema_rec(base, max_depth, depth + 1)?;
            for (path, rhs) in updates {
                if !apply_schema_except_infer(&mut schema, path, rhs, max_depth, depth + 1) {
                    return None;
                }
            }
            Some(schema)
        }
        ExprKind::If { then, els, .. } => {
            let t = infer_schema_rec(then, max_depth, depth + 1)?;
            let f = infer_schema_rec(els, max_depth, depth + 1)?;
            let merged = t.meet(&f);
            merged.is_record().then_some(merged)
        }
        ExprKind::Case { arms, other: Some(oth) } if !arms.is_empty() => {
            let mut acc = infer_schema_rec(oth, max_depth, depth + 1)?;
            for (_, body) in arms {
                let arm_s = infer_schema_rec(body, max_depth, depth + 1)?;
                acc = acc.meet(&arm_s);
                if !acc.is_record() {
                    return None;
                }
            }
            Some(acc)
        }
        _ => None,
    }
}

fn apply_schema_except_infer(schema: &mut RecordSchema, except_path: &[ExceptKey], rhs: &Expr, rem_depth: usize, depth: usize) -> bool {
    if except_path.is_empty() {
        return false;
    }
    match schema {
        RecordSchema::Leaf => true,
        RecordSchema::Record(fs) => {
            let Some(field) = ProjStep::from_except_key(&except_path[0]).field_or_str_key() else {
                return false;
            };
            let Some(child) = fs.get_mut(field) else {
                return false;
            };
            if except_path.len() > 1 {
                return apply_schema_except_infer(child, &except_path[1..], rhs, rem_depth.saturating_sub(1), depth + 1);
            }
            if child.is_record() {
                if let Some(rhs_schema) = infer_schema_rec(rhs, rem_depth.saturating_sub(1), depth + 1) {
                    *child = child.meet(&rhs_schema);
                } else {
                    *child = RecordSchema::Leaf;
                }
            }
            true
        }
    }
}

/// Statically decompose a schema-less closed record expression `e` (used by
/// `const_fold` for `Record`, `:>`, `@@`, `EXCEPT`, `IF`, `CASE`).
pub(in crate::optimize::phase) fn decompose_fixed_record(e: &Expr) -> Option<DecomposedRecord> {
    let schema = infer_schema_rec(e, MAX_RECORD_DEPTH, 0)?.fit_leaf_budget(MAX_SCHEMA_FIELDS);
    if !schema.is_record() {
        return None;
    }
    decompose_with_schema(e, &schema, None, true, 0)
}

/// Decompose `e` and verify its exact nested prefix-tree schema matches `expected_schema`.
pub(in crate::optimize::phase) fn decompose_exact_record(
    e: &Expr,
    expected_schema: &RecordSchema,
    known_schemas: Option<&BTreeMap<VarId, RecordSchema>>,
) -> Option<DecomposedRecord> {
    let rec = decompose_with_schema(e, expected_schema, known_schemas, true, 0)?;
    rec.root.matches_schema(expected_schema).then_some(rec)
}

/// Extract the unique deterministic record binding of `v` on `branch` matching
/// `expected_schema`.
pub(in crate::optimize::phase) fn branch_record_binding(
    branch: &Branch,
    v: VarId,
    expected_schema: &RecordSchema,
    known_schemas: Option<&BTreeMap<VarId, RecordSchema>>,
    primed: bool,
) -> Option<RecordBranchBinding> {
    match scan_unique_branch_binding(branch, v, primed, ReversedEqPolicy::Reject)? {
        UniqueBranchBinding::Unchanged { ordinary } => (primed && ordinary).then_some(RecordBranchBinding::Unchanged),
        UniqueBranchBinding::Assign { term_idx, rhs, .. } => {
            if !primed && (mentions_var(&rhs, v) || mentions_phase_var(&rhs, true)) {
                return None;
            }
            let decomposed = decompose_exact_record(&rhs, expected_schema, known_schemas)?;
            Some(RecordBranchBinding::Assign { term_idx, decomposed })
        }
    }
}

/// Coarsen `schema` to the maximal sub-schema that `e` conforms to (returning
/// `RecordSchema::Leaf` if `e` does not even match the root keys of `schema`).
fn coarsen_schema_against_expr(
    e: &Expr,
    schema: &RecordSchema,
    known_schemas: Option<&BTreeMap<VarId, RecordSchema>>,
    depth: usize,
) -> RecordSchema {
    if depth >= MAX_DECOMPOSE_DEPTH || !schema.is_record() {
        return RecordSchema::Leaf;
    }
    if decompose_exact_record(e, schema, known_schemas).is_some() {
        return schema.clone();
    }
    let RecordSchema::Record(child_schemas) = schema else {
        return RecordSchema::Leaf;
    };
    // Try coarsening level by level: decompose `e` with every child treated as
    // `Leaf` to verify top-level exact key preservation first.
    let shallow = RecordSchema::Record(child_schemas.keys().map(|k| (k.clone(), RecordSchema::Leaf)).collect());
    let Some(shallow_dec) = decompose_exact_record(e, &shallow, known_schemas) else {
        return RecordSchema::Leaf;
    };
    let DecomposedValue::Record { fields: shallow_fields, .. } = shallow_dec.root else {
        return RecordSchema::Leaf;
    };
    let mut refined = BTreeMap::new();
    for (k, cs) in child_schemas {
        let next_cs = if cs.is_record() {
            let DecomposedValue::Leaf { expr: field_expr, .. } = &shallow_fields[k] else {
                return RecordSchema::Leaf;
            };
            coarsen_schema_against_expr(field_expr, cs, known_schemas, depth + 1)
        } else {
            RecordSchema::Leaf
        };
        refined.insert(k.clone(), next_cs);
    }
    let candidate = RecordSchema::Record(refined);
    if decompose_exact_record(e, &candidate, known_schemas).is_some() {
        candidate
    } else {
        RecordSchema::Leaf
    }
}

/// Discover every state variable `v` whose value is inductively proven to be a
/// nested fixed-schema record (with depth `<= max_depth`, total leaves
/// `1..=MAX_SCHEMA_FIELDS`) across all `Init` and `Next` branches via greatest
/// fixed point.
pub(in crate::optimize::phase) fn discover_fixed_record_schemas_with_depth(
    program: &Program,
    initial: &[Branch],
    steps: &[Branch],
    max_depth: usize,
) -> BTreeMap<VarId, RecordSchema> {
    if initial.is_empty() || steps.is_empty() || max_depth == 0 {
        return BTreeMap::new();
    }
    let bounded_depth = max_depth.min(MAX_RECORD_DEPTH);
    let mut schemas = BTreeMap::new();
    for vi in 0..program.vars.len() {
        let v = VarId(vi as u32);
        let Some(first_init) = find_unique_init_rhs(&initial[0], v) else { continue };
        if mentions_var(&first_init, v) || mentions_phase_var(&first_init, true) {
            continue;
        }
        let Some(raw) = infer_schema_rec(&first_init, bounded_depth, 0) else { continue };
        let schema = raw.fit_leaf_budget(MAX_SCHEMA_FIELDS);
        if schema.is_record() {
            schemas.insert(v, schema);
        }
    }

    // Greatest-fixed-point coarsening across all `Init` and `Next` branches.
    loop {
        let snapshot = schemas.clone();
        let mut changed = false;
        for (v, cur) in &snapshot {
            let mut refined = cur.clone();
            for (branches, primed) in [(initial, false), (steps, true)] {
                let ks = primed.then_some(&snapshot);
                for b in branches {
                    match scan_unique_branch_binding(b, *v, primed, ReversedEqPolicy::Reject) {
                        Some(UniqueBranchBinding::Unchanged { ordinary }) if primed && ordinary => {}
                        Some(UniqueBranchBinding::Assign { rhs, .. }) => {
                            if !primed && (mentions_var(&rhs, *v) || mentions_phase_var(&rhs, true)) {
                                refined = RecordSchema::Leaf;
                                break;
                            }
                            refined = coarsen_schema_against_expr(&rhs, &refined, ks, 0);
                            if !refined.is_record() {
                                refined = RecordSchema::Leaf;
                                break;
                            }
                        }
                        _ => {
                            refined = RecordSchema::Leaf;
                            break;
                        }
                    }
                }
                if !refined.is_record() {
                    break;
                }
            }
            if refined != *cur {
                changed = true;
                if refined.is_record() {
                    schemas.insert(*v, refined);
                } else {
                    schemas.remove(v);
                }
            }
        }
        if !changed {
            break;
        }
    }
    schemas
}

/// Discover fixed-schema nested record variables up to [`MAX_RECORD_DEPTH`].
pub(in crate::optimize::phase) fn discover_fixed_record_schemas(
    program: &Program,
    initial: &[Branch],
    steps: &[Branch],
) -> BTreeMap<VarId, RecordSchema> {
    discover_fixed_record_schemas_with_depth(program, initial, steps, MAX_RECORD_DEPTH)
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

fn build_narrowed_value(tree: &RetentionTree, val: &DecomposedValue, span: Span) -> Expr {
    match (tree, val) {
        (RetentionTree::Leaf { live: true }, DecomposedValue::Leaf { expr, .. }) => expr.clone(),
        (RetentionTree::Record(t_children), DecomposedValue::Record { fields: v_children, .. }) => {
            let entries = t_children
                .iter()
                .filter(|(_, tc)| tc.has_live())
                .map(|(k, tc)| (k.clone(), build_narrowed_value(tc, &v_children[k], span)))
                .collect();
            Expr::new(ExprKind::Record(entries), span)
        }
        _ => val.to_expr(span),
    }
}

/// Narrow a fixed-schema record variable's assignment `v = rhs` / `v' = rhs` to
/// its retained nested live leaves according to `plan.tree`.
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
    let rhs = build_narrowed_value(&plan.tree, &decomposed.root, span);
    Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![lhs, rhs] }, span)
}
