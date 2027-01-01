//! Fixed-schema record decomposition and field-level backward liveness for
//! `ErasureRule` and `ErasedEquivRule`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use crate::{
    builtins::{Builtin as B, Effect},
    hir::*,
    visit, Program,
};

use super::super::{
    expr_structurally_eq, mentions_phase_var, mentions_var, ordinary_unchanged, peel_projection_spine, try_subst_at_bounded_tracked,
    variable, Branch, ProjectionPolicy, MAX_SUBST_DEPTH,
};

const MAX_DECOMPOSE_DEPTH: usize = 64;
pub(in crate::optimize::phase) const MAX_SCHEMA_FIELDS: usize = 64;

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
    /// Surviving fields whose value incorporates an actual free-`@`
    /// substitution from an `EXCEPT` update, which may expose newly foldable
    /// constant expressions inside those fields only.
    pub(in crate::optimize::phase) substituted_at_fields: BTreeSet<Arc<str>>,
}

/// Per-branch record-variable binding for a fixed-schema variable.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) enum RecordBranchBinding {
    Unchanged,
    Assign { term_idx: usize, decomposed: DecomposedRecord },
}

fn extract_var_field_read_with_policy(e: &Expr, policy: ProjectionPolicy) -> Option<(VarId, &Arc<str>, bool)> {
    let path = peel_projection_spine(e, policy)?;
    let [step] = path.steps.as_slice() else { return None };
    let field = step.field_or_str_key()?;
    Some((path.root, field, path.root_primed))
}

/// Check if `e` is `v.field` or `v["field"]` for the given state variable `v`.
pub(in crate::optimize::phase) fn is_var_field_read(e: &Expr, var: Option<VarId>, field: &str) -> bool {
    let Some(v) = var else { return false };
    extract_var_field_read_with_policy(e, ProjectionPolicy::strict_unprimed(1)).is_some_and(|(u, f, _)| u == v && &**f == field)
}

/// Check if `e` is `v'.field` or `v'["field"]` (single prime on the root variable)
/// for the given state variable `v`.
pub(in crate::optimize::phase) fn is_primed_var_field_read(e: &Expr, var: VarId, field: &str) -> bool {
    extract_var_field_read_with_policy(e, ProjectionPolicy::strict_allow_root_prime(1))
        .is_some_and(|(u, f, primed)| primed && u == var && &**f == field)
}

/// Extract `(var, field)` if `e` is `v.field` or `v["field"]` (unprimed).
pub(in crate::optimize::phase) fn extract_var_field_read(e: &Expr) -> Option<(VarId, Arc<str>)> {
    let (v, field, _) = extract_var_field_read_with_policy(e, ProjectionPolicy::strict_unprimed(1))?;
    Some((v, field.clone()))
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

fn merge_conditional_records(
    span: Span,
    cond_arms: Vec<(Expr, DecomposedRecord)>,
    fallback: DecomposedRecord,
    is_if: bool,
) -> Option<DecomposedRecord> {
    let mut conds = Vec::new();
    let mut shadowed = fallback.shadowed;
    let mut arm_records = Vec::with_capacity(cond_arms.len());
    for (guard, rec) in cond_arms {
        if rec.fields.len() != fallback.fields.len() || !rec.fields.keys().eq(fallback.fields.keys()) {
            return None;
        }
        conds.push(guard.clone());
        conds.extend(rec.conds);
        shadowed.extend(rec.shadowed);
        arm_records.push((guard, rec.fields, rec.substituted_at_fields));
    }
    conds.extend(fallback.conds);
    let mut fields = BTreeMap::new();
    let mut substituted_at_fields = BTreeSet::new();
    for (k, fb_val) in fallback.fields {
        let all_same = arm_records.iter().all(|(_, m, _)| expr_structurally_eq(&m[&k], &fb_val));
        let (merged, has_subst) = if all_same {
            let sat = if is_if { arm_records[0].2.contains(&k) } else { fallback.substituted_at_fields.contains(&k) };
            let val = if is_if { arm_records[0].1[&k].clone() } else { fb_val };
            (val, sat)
        } else {
            let sat = fallback.substituted_at_fields.contains(&k) || arm_records.iter().any(|(_, _, s)| s.contains(&k));
            let expr = if is_if {
                let (cond, m, _) = &arm_records[0];
                Expr::new(ExprKind::If { cond: cond.clone(), then: m[&k].clone(), els: fb_val }, span)
            } else {
                let field_arms = arm_records.iter().map(|(g, m, _)| (g.clone(), m[&k].clone())).collect();
                Expr::new(ExprKind::Case { arms: field_arms, other: Some(fb_val) }, span)
            };
            (expr, sat)
        };
        if has_subst {
            substituted_at_fields.insert(k.clone());
        }
        fields.insert(k, merged);
    }
    Some(DecomposedRecord { fields, conds, shadowed, substituted_at_fields })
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
            Some(DecomposedRecord { fields, conds: Vec::new(), shadowed: Vec::new(), substituted_at_fields: BTreeSet::new() })
        }
        ExprKind::Record(fs) if !fs.is_empty() && fs.len() <= MAX_SCHEMA_FIELDS => {
            let mut fields = BTreeMap::new();
            for (k, val) in fs {
                if fields.insert(k.clone(), val.clone()).is_some() {
                    return None;
                }
            }
            Some(DecomposedRecord { fields, conds: Vec::new(), shadowed: Vec::new(), substituted_at_fields: BTreeSet::new() })
        }
        ExprKind::Builtin { op: B::ColonGt, args } if args.len() == 2 => {
            let ExprKind::Str(field) = &*args[0].kind else { return None };
            Some(DecomposedRecord {
                fields: BTreeMap::from([(field.clone(), args[1].clone())]),
                conds: Vec::new(),
                shadowed: Vec::new(),
                substituted_at_fields: BTreeSet::new(),
            })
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
            let mut substituted_at_fields = right.substituted_at_fields;
            for (k, val) in left.fields {
                if let Some(old) = right.fields.insert(k.clone(), val) {
                    if !is_var_field_read(&old, base_id, &k) {
                        shadowed.push(old);
                    }
                }
                if left.substituted_at_fields.contains(&k) {
                    substituted_at_fields.insert(k);
                } else {
                    substituted_at_fields.remove(&k);
                }
            }
            if right.fields.len() > MAX_SCHEMA_FIELDS {
                return None;
            }
            Some(DecomposedRecord { fields: right.fields, conds, shadowed, substituted_at_fields })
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
                let (resolved, did_subst) = try_subst_at_bounded_tracked(rhs, &old, MAX_SUBST_DEPTH)?;
                if did_subst {
                    rec.substituted_at_fields.insert(field.clone());
                } else {
                    rec.substituted_at_fields.remove(&field);
                }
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
            merge_conditional_records(e.span, vec![(cond.clone(), t)], f, true)
        }
        ExprKind::Case { arms, other: Some(oth) } if !arms.is_empty() => {
            let oth_rec = decompose_rec(oth, base_var, depth + 1)?;
            let mut cond_arms = Vec::with_capacity(arms.len());
            for (guard, body) in arms {
                cond_arms.push((guard.clone(), decompose_rec(body, base_var, depth + 1)?));
            }
            merge_conditional_records(e.span, cond_arms, oth_rec, false)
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
    match super::super::scan_unique_branch_binding(branch, v, primed, super::super::ReversedEqPolicy::Reject)? {
        super::super::UniqueBranchBinding::Unchanged { ordinary } => (primed && ordinary).then_some(RecordBranchBinding::Unchanged),
        super::super::UniqueBranchBinding::Assign { term_idx, rhs, .. } => {
            if !primed && (mentions_var(&rhs, v) || mentions_phase_var(&rhs, true)) {
                return None;
            }
            let decomposed = decompose_exact_record(&rhs, expected_schema, primed.then_some(v))?;
            Some(RecordBranchBinding::Assign { term_idx, decomposed })
        }
    }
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
    let empty_scratch = BTreeMap::new();
    let mut unused = BTreeSet::new();
    collect_reads_rec(e, schemas, opaque_vars, allow_output, false, &empty_scratch, &mut unused, out, 0)
}

#[allow(clippy::too_many_arguments)]
fn collect_reads_with_scratch(
    e: &Expr,
    schemas: &BTreeMap<VarId, BTreeSet<Arc<str>>>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    allow_output: bool,
    scratch: &BTreeMap<VarId, BTreeSet<ReadCoord>>,
    used_scratch: &mut BTreeSet<VarId>,
    out: &mut BTreeSet<ReadCoord>,
) -> bool {
    collect_reads_rec(e, schemas, opaque_vars, allow_output, false, scratch, used_scratch, out, 0)
}

fn var_unwrapped_prime(e: &Expr) -> Option<VarId> {
    var_with_prime_flag(e, false).map(|(v, _)| v)
}

fn var_with_prime_flag(e: &Expr, in_prime: bool) -> Option<(VarId, bool)> {
    match &*e.kind {
        ExprKind::Var(v) => Some((*v, in_prime)),
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => match &*args[0].kind {
            ExprKind::Var(v) => Some((*v, true)),
            _ => None,
        },
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_reads_rec(
    e: &Expr,
    schemas: &BTreeMap<VarId, BTreeSet<Arc<str>>>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    allow_output: bool,
    in_prime: bool,
    scratch: &BTreeMap<VarId, BTreeSet<ReadCoord>>,
    used_scratch: &mut BTreeSet<VarId>,
    out: &mut BTreeSet<ReadCoord>,
    depth: usize,
) -> bool {
    if depth >= 192 {
        return false;
    }
    match &*e.kind {
        ExprKind::Var(v) => {
            if in_prime {
                if let Some(rhs_reads) = scratch.get(v) {
                    used_scratch.insert(*v);
                    out.extend(rhs_reads.iter().cloned());
                    return true;
                }
            }
            out.insert(ReadCoord::Whole(*v));
            true
        }
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => {
            collect_reads_rec(&args[0], schemas, opaque_vars, allow_output, true, scratch, used_scratch, out, depth + 1)
        }
        ExprKind::Field { record, field } => {
            if let Some((v, is_primed)) = var_with_prime_flag(record, in_prime) {
                if is_primed {
                    if let Some(rhs_reads) = scratch.get(&v) {
                        used_scratch.insert(v);
                        out.extend(rhs_reads.iter().cloned());
                        return true;
                    }
                }
                if let Some(schema) = schemas.get(&v) {
                    if schema.contains(field) {
                        out.insert(ReadCoord::Field(v, field.clone()));
                    } else {
                        out.insert(ReadCoord::Whole(v));
                    }
                    return true;
                }
            }
            collect_reads_rec(record, schemas, opaque_vars, allow_output, in_prime, scratch, used_scratch, out, depth + 1)
        }
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            if let Some((v, is_primed)) = var_with_prime_flag(func, in_prime) {
                if is_primed {
                    if let Some(rhs_reads) = scratch.get(&v) {
                        used_scratch.insert(v);
                        out.extend(rhs_reads.iter().cloned());
                        return collect_reads_rec(
                            &args[0],
                            schemas,
                            opaque_vars,
                            allow_output,
                            in_prime,
                            scratch,
                            used_scratch,
                            out,
                            depth + 1,
                        );
                    }
                }
                if let Some(schema) = schemas.get(&v) {
                    if let ExprKind::Str(field) = &*args[0].kind {
                        if schema.contains(field) {
                            out.insert(ReadCoord::Field(v, field.clone()));
                            return true;
                        }
                    }
                    out.insert(ReadCoord::Whole(v));
                    return collect_reads_rec(
                        &args[0],
                        schemas,
                        opaque_vars,
                        allow_output,
                        in_prime,
                        scratch,
                        used_scratch,
                        out,
                        depth + 1,
                    );
                }
            }
            collect_reads_rec(func, schemas, opaque_vars, allow_output, in_prime, scratch, used_scratch, out, depth + 1)
                && args
                    .iter()
                    .all(|a| collect_reads_rec(a, schemas, opaque_vars, allow_output, in_prime, scratch, used_scratch, out, depth + 1))
        }
        ExprKind::Builtin { op: B::Domain, args } if args.len() == 1 => {
            if let Some((v, is_primed)) = var_with_prime_flag(&args[0], in_prime) {
                if is_primed {
                    if let Some(rhs_reads) = scratch.get(&v) {
                        used_scratch.insert(v);
                        out.extend(rhs_reads.iter().cloned());
                        return true;
                    }
                }
                if schemas.contains_key(&v) {
                    return true;
                }
            }
            collect_reads_rec(&args[0], schemas, opaque_vars, allow_output, in_prime, scratch, used_scratch, out, depth + 1)
        }
        ExprKind::Builtin { op, args } => {
            let eff = op.metadata().effect;
            let ok = eff == Effect::Pure || (allow_output && eff == Effect::Output);
            ok && args
                .iter()
                .all(|a| collect_reads_rec(a, schemas, opaque_vars, allow_output, in_prime, scratch, used_scratch, out, depth + 1))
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
            args.iter().all(|a| collect_reads_rec(a, schemas, opaque_vars, allow_output, in_prime, scratch, used_scratch, out, depth + 1))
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
                    ok &= collect_reads_rec(c, schemas, opaque_vars, allow_output, in_prime, scratch, used_scratch, out, depth + 1);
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
    /// Whole variables whose primed value `v'` was read by a subsequent conjunct
    /// on at least one `Next` branch (requiring intra-step scratch substitution).
    pub(in crate::optimize::phase) scratch_read_vars: BTreeSet<VarId>,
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
        let mut scratch_read_vars = BTreeSet::new();

        for obs in observations {
            if !collect_reads(obs, &schemas, opaque_vars, true, &mut base_live) {
                return None;
            }
        }

        // Track whole variables that have a unique deterministic binding on
        // every Init/Next branch (allowing primed reads of other variables on
        // Next branches for intra-step scratch bindings).
        let mut whole_single_bound = vec![true; program.vars.len()];
        for (vi, slot) in whole_single_bound.iter_mut().enumerate() {
            let v = VarId(vi as u32);
            if schemas.contains_key(&v) {
                continue;
            }
            let ok = initial.iter().all(|b| super::branch_hidden_binding_with_prime(b, v, false, false).is_some())
                && steps.iter().all(|b| super::branch_hidden_binding_with_prime(b, v, true, true).is_some());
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
                let mut record_assigns: BTreeMap<usize, (VarId, DecomposedRecord, Expr)> = BTreeMap::new();
                for (&v, schema) in &schemas {
                    match branch_record_binding(b, v, schema, primed)? {
                        RecordBranchBinding::Unchanged => {}
                        RecordBranchBinding::Assign { term_idx, decomposed } => {
                            let ExprKind::Builtin { op: B::Eq, args } = &*b.terms[term_idx].kind else { return None };
                            record_assigns.insert(term_idx, (v, decomposed, args[1].clone()));
                        }
                    }
                }
                let mut whole_assigns: BTreeMap<usize, (VarId, Expr)> = BTreeMap::new();
                for (vi, &ok) in whole_single_bound.iter().enumerate() {
                    let v = VarId(vi as u32);
                    if !ok || schemas.contains_key(&v) {
                        continue;
                    }
                    if let Some(super::HiddenBinding::Assign { term_idx, rhs }) =
                        super::branch_hidden_binding_with_prime(b, v, primed, primed)
                    {
                        whole_assigns.insert(term_idx, (v, rhs));
                    }
                }

                // Walk branch terms left-to-right so scratch bindings `v' = rhs`
                // only intercept primed reads `v'` in strictly later conjuncts.
                let mut active_scratch: BTreeMap<VarId, BTreeSet<ReadCoord>> = BTreeMap::new();
                for (idx, term) in b.terms.iter().enumerate() {
                    if let Some((v, decomposed, raw_rhs)) = record_assigns.get(&idx) {
                        let mut all_reads = BTreeSet::new();
                        let mut all_pure = true;
                        for c in &decomposed.conds {
                            if !collect_reads_with_scratch(
                                c,
                                &schemas,
                                opaque_vars,
                                true,
                                &active_scratch,
                                &mut scratch_read_vars,
                                &mut base_live,
                            ) {
                                return None;
                            }
                            all_pure &= collect_reads_with_scratch(
                                c,
                                &schemas,
                                opaque_vars,
                                false,
                                &active_scratch,
                                &mut scratch_read_vars,
                                &mut all_reads,
                            );
                        }
                        for sh in &decomposed.shadowed {
                            if !collect_reads_with_scratch(
                                sh,
                                &schemas,
                                opaque_vars,
                                true,
                                &active_scratch,
                                &mut scratch_read_vars,
                                &mut base_live,
                            ) {
                                return None;
                            }
                            all_pure &= collect_reads_with_scratch(
                                sh,
                                &schemas,
                                opaque_vars,
                                false,
                                &active_scratch,
                                &mut scratch_read_vars,
                                &mut all_reads,
                            );
                        }
                        for (field, rhs) in &decomposed.fields {
                            let coord = ReadCoord::Field(*v, field.clone());
                            let mut rhs_reads = BTreeSet::new();
                            if !collect_reads_with_scratch(
                                rhs,
                                &schemas,
                                opaque_vars,
                                false,
                                &active_scratch,
                                &mut scratch_read_vars,
                                &mut rhs_reads,
                            ) {
                                all_pure = false;
                                base_live.insert(coord);
                                if !collect_reads_with_scratch(
                                    rhs,
                                    &schemas,
                                    opaque_vars,
                                    true,
                                    &active_scratch,
                                    &mut scratch_read_vars,
                                    &mut base_live,
                                ) {
                                    return None;
                                }
                            } else {
                                all_reads.extend(rhs_reads.iter().cloned());
                                deps.entry(coord).or_default().extend(rhs_reads);
                            }
                        }
                        if primed && all_pure && !mentions_var(raw_rhs, *v) {
                            active_scratch.insert(*v, all_reads);
                        }
                        continue;
                    }
                    if let Some((v, rhs)) = whole_assigns.get(&idx) {
                        let mut rhs_reads = BTreeSet::new();
                        if !collect_reads_with_scratch(
                            rhs,
                            &schemas,
                            opaque_vars,
                            false,
                            &active_scratch,
                            &mut scratch_read_vars,
                            &mut rhs_reads,
                        ) {
                            base_live.insert(ReadCoord::Whole(*v));
                            if !collect_reads_with_scratch(
                                rhs,
                                &schemas,
                                opaque_vars,
                                true,
                                &active_scratch,
                                &mut scratch_read_vars,
                                &mut base_live,
                            ) {
                                return None;
                            }
                        } else {
                            deps.entry(ReadCoord::Whole(*v)).or_default().extend(rhs_reads.iter().cloned());
                            if primed && !mentions_var(rhs, *v) {
                                active_scratch.insert(*v, rhs_reads);
                            }
                        }
                        continue;
                    }
                    if let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind {
                        if primed && args.len() == 1 && ordinary_unchanged(&args[0]) {
                            continue;
                        }
                    }
                    if !collect_reads_with_scratch(
                        term,
                        &schemas,
                        opaque_vars,
                        true,
                        &active_scratch,
                        &mut scratch_read_vars,
                        &mut base_live,
                    ) {
                        return None;
                    }
                }
            }
        }

        Some(Self { num_vars: program.vars.len(), schemas, base_live, deps, scratch_read_vars })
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
                } else if !self.scratch_read_vars.contains(&v) {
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

    fn ex(kind: ExprKind) -> Expr {
        Expr::new(kind, Span::default())
    }

    fn var(id: u32) -> Expr {
        ex(ExprKind::Var(VarId(id)))
    }

    fn field(record: Expr, name: &str) -> Expr {
        ex(ExprKind::Field { record, field: name.into() })
    }

    fn idx(func: Expr, args: Vec<Expr>) -> Expr {
        ex(ExprKind::FnApp { func, args })
    }

    fn prime(inner: Expr) -> Expr {
        ex(ExprKind::Builtin { op: B::Prime, args: vec![inner] })
    }

    fn tlc_eval(inner: Expr) -> Expr {
        ex(ExprKind::Builtin { op: B::TLCEval, args: vec![inner] })
    }

    fn str_lit(s: &str) -> Expr {
        ex(ExprKind::Str(s.into()))
    }

    #[test]
    fn field_read_helpers_preserve_exact_spelling_prime_wrapper_and_depth_boundaries() {
        let dot = field(var(0), "live");
        let bracket = idx(var(0), vec![str_lit("live")]);
        let primed_dot = field(prime(var(0)), "live");
        let primed_bracket = idx(prime(var(0)), vec![str_lit("live")]);

        // Unprimed direct reads (`v.f` and `v["f"]`).
        for expr in [&dot, &bracket] {
            assert!(is_var_field_read(expr, Some(VarId(0)), "live"));
            assert!(!is_var_field_read(expr, Some(VarId(1)), "live"));
            assert!(!is_var_field_read(expr, Some(VarId(0)), "dead"));
            assert!(!is_var_field_read(expr, None, "live"));
            assert!(!is_primed_var_field_read(expr, VarId(0), "live"));
            assert_eq!(extract_var_field_read(expr), Some((VarId(0), Arc::from("live"))));
        }

        // Single-primed root reads (`v'.f` and `v'["f"]`) match only `is_primed_var_field_read`.
        for expr in [&primed_dot, &primed_bracket] {
            assert!(!is_var_field_read(expr, Some(VarId(0)), "live"));
            assert!(extract_var_field_read(expr).is_none());
            assert!(is_primed_var_field_read(expr, VarId(0), "live"));
            assert!(!is_primed_var_field_read(expr, VarId(1), "live"));
            assert!(!is_primed_var_field_read(expr, VarId(0), "dead"));
        }

        // Scalar (depth 0), deeper paths (depth 2), non-string or multi-arg keys, outer/double primes,
        // `TLCEval` wrappers, and computed roots are rejected by all three helpers.
        let rejected = [
            var(0),
            prime(var(0)),
            field(field(var(0), "a"), "live"),
            field(idx(var(0), vec![ex(ExprKind::Local(LocalId(0)))]), "live"),
            idx(var(0), vec![str_lit("live"), str_lit("extra")]),
            idx(var(0), vec![ex(ExprKind::Local(LocalId(0)))]),
            idx(var(0), vec![prime(var(1))]),
            prime(dot.clone()),
            prime(bracket.clone()),
            field(prime(prime(var(0))), "live"),
            idx(prime(prime(var(0))), vec![str_lit("live")]),
            tlc_eval(dot),
            field(tlc_eval(var(0)), "live"),
            idx(var(0), vec![tlc_eval(str_lit("live"))]),
            tlc_eval(primed_dot),
            field(prime(tlc_eval(var(0))), "live"),
            field(ex(ExprKind::Local(LocalId(0))), "live"),
            field(ex(ExprKind::Record(vec![("live".into(), ex(ExprKind::Num(0)))])), "live"),
        ];
        for expr in &rejected {
            assert!(!is_var_field_read(expr, Some(VarId(0)), "live"), "is_var_field_read must reject {expr:?}");
            assert!(!is_primed_var_field_read(expr, VarId(0), "live"), "is_primed_var_field_read must reject {expr:?}");
            assert!(extract_var_field_read(expr).is_none(), "extract_var_field_read must reject {expr:?}");
        }
    }
}
