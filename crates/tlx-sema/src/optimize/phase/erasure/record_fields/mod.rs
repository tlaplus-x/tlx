//! Fixed-schema nested record decomposition and path-level backward liveness
//! for `ErasureRule`, `ErasedEquivRule`, `DerivedStateRule`, and sequential
//! compositions.

mod decompose;
mod schema;

pub(in crate::optimize::phase) use decompose::{
    branch_record_binding, build_narrowed_record_assign, decompose_exact_record, decompose_fixed_record, discover_fixed_record_schemas,
    discover_fixed_record_schemas_with_depth, DecomposedRecord, RecordBranchBinding,
};
pub(in crate::optimize::phase) use schema::{
    build_projected_record_expr, extract_var_field_path, extract_var_field_read, format_field_path, is_primed_var_field_read,
    is_var_field_path_read, is_var_field_read, narrow_sema_scalarset_layout, parse_erased_view, resolve_schema_domain_target,
    rewrite_record_domains, HiddenSlot, ParsedErasedView, PartialRecordPlan, ReadCoord, RecordSchema, RetentionTree, MAX_RECORD_DEPTH,
    MAX_SCHEMA_FIELDS,
};
pub use schema::{parse_projected_record_view_item, ParsedRecordView};

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::{
    builtins::{Builtin as B, Effect},
    hir::*,
    visit, Program,
};

use super::super::{hir_util::MAX_PROJECTION_STEPS, ordinary_unchanged, peel_projection_spine, Branch, ProjStep, ProjectionPolicy};

/// Collect all state-coordinate reads in `e`, treating `DOMAIN v` / `DOMAIN v.a`
/// as schema-only for interior fixed-schema record nodes in `schemas`,
/// `v.a.b` / `v["a"]["b"]` as nested field-path reads (stopping at `Leaf` and
/// scanning remaining index arguments), opaque `RECURSIVE` calls via
/// `opaque_vars` as whole-variable reads, and any bare `Var(v)` or enclosing
/// sub-record read `v.a` as a prefix read marking every descendant leaf live.
///
/// Returns `false` if an unknown opaque def, non-pure/non-output effect, or
/// unsupported construct prevents sound dependency tracking.
pub(in crate::optimize::phase) fn collect_reads(
    e: &Expr,
    schemas: &BTreeMap<VarId, RecordSchema>,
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
    schemas: &BTreeMap<VarId, RecordSchema>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    allow_output: bool,
    scratch: &BTreeMap<VarId, BTreeSet<ReadCoord>>,
    used_scratch: &mut BTreeSet<VarId>,
    out: &mut BTreeSet<ReadCoord>,
) -> bool {
    collect_reads_rec(e, schemas, opaque_vars, allow_output, false, scratch, used_scratch, out, 0)
}

#[allow(clippy::too_many_arguments)]
fn collect_projection_spine_reads(
    e: &Expr,
    schemas: &BTreeMap<VarId, RecordSchema>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    allow_output: bool,
    in_prime: bool,
    scratch: &BTreeMap<VarId, BTreeSet<ReadCoord>>,
    used_scratch: &mut BTreeSet<VarId>,
    out: &mut BTreeSet<ReadCoord>,
    depth: usize,
) -> Option<bool> {
    let policy = if in_prime {
        ProjectionPolicy::strict_unprimed(MAX_PROJECTION_STEPS)
    } else {
        ProjectionPolicy::strict_allow_root_prime(MAX_PROJECTION_STEPS)
    };
    let proj = peel_projection_spine(e, policy)?;
    let v = proj.root;
    let is_primed = in_prime || proj.root_primed;

    // Helper to scan any index arguments in `steps`.
    let scan_steps = |steps: &[ProjStep<'_>], used: &mut BTreeSet<VarId>, out: &mut BTreeSet<ReadCoord>| -> bool {
        for step in steps {
            if let ProjStep::Index(args) = step {
                for a in *args {
                    if !collect_reads_rec(a, schemas, opaque_vars, allow_output, in_prime, scratch, used, out, depth + 1) {
                        return false;
                    }
                }
            }
        }
        true
    };

    if is_primed {
        if let Some(rhs_reads) = scratch.get(&v) {
            used_scratch.insert(v);
            out.extend(rhs_reads.iter().cloned());
            return Some(scan_steps(&proj.steps, used_scratch, out));
        }
    }

    let Some(mut node) = schemas.get(&v) else {
        out.insert(ReadCoord::whole(v));
        return Some(scan_steps(&proj.steps, used_scratch, out));
    };

    let mut resolved = Vec::new();
    let mut consumed = 0usize;
    for (idx, step) in proj.steps.iter().enumerate() {
        let RecordSchema::Record(children) = node else {
            break;
        };
        let Some(fname) = step.field_or_str_key() else {
            // Dynamic/non-string selector into a fixed record node: marks the
            // enclosing sub-record live and scans this and all trailing index args.
            out.insert(ReadCoord::path(v, resolved));
            return Some(scan_steps(&proj.steps[idx..], used_scratch, out));
        };
        let Some(next) = children.get(fname) else {
            // Out-of-schema field selector: force enclosing sub-record live to
            // preserve TLC's runtime error.
            out.insert(ReadCoord::path(v, resolved));
            return Some(scan_steps(&proj.steps[idx + 1..], used_scratch, out));
        };
        resolved.push(fname.clone());
        node = next;
        consumed = idx + 1;
    }

    out.insert(ReadCoord::path(v, resolved));
    Some(scan_steps(&proj.steps[consumed..], used_scratch, out))
}

#[allow(clippy::too_many_arguments)]
fn collect_reads_rec(
    e: &Expr,
    schemas: &BTreeMap<VarId, RecordSchema>,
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
            out.insert(ReadCoord::whole(*v));
            true
        }
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => {
            collect_reads_rec(&args[0], schemas, opaque_vars, allow_output, true, scratch, used_scratch, out, depth + 1)
        }
        ExprKind::Field { .. } | ExprKind::FnApp { .. } => {
            if let Some(ok) =
                collect_projection_spine_reads(e, schemas, opaque_vars, allow_output, in_prime, scratch, used_scratch, out, depth)
            {
                return ok;
            }
            match &*e.kind {
                ExprKind::Field { record, .. } => {
                    collect_reads_rec(record, schemas, opaque_vars, allow_output, in_prime, scratch, used_scratch, out, depth + 1)
                }
                ExprKind::FnApp { func, args } => {
                    collect_reads_rec(func, schemas, opaque_vars, allow_output, in_prime, scratch, used_scratch, out, depth + 1)
                        && args.iter().all(|a| {
                            collect_reads_rec(a, schemas, opaque_vars, allow_output, in_prime, scratch, used_scratch, out, depth + 1)
                        })
                }
                _ => unreachable!(),
            }
        }
        ExprKind::Builtin { op: B::Domain, args } if args.len() == 1 => {
            if let Some((v, _, is_primed, _)) = resolve_schema_domain_target(&args[0], schemas, in_prime) {
                if is_primed {
                    if let Some(rhs_reads) = scratch.get(&v) {
                        used_scratch.insert(v);
                        out.extend(rhs_reads.iter().cloned());
                    }
                }
                return true;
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
                        out.insert(ReadCoord::whole(v));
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

/// Backward liveness graph over nested fixed-schema record leaf paths (and whole
/// variables) constructed directly from normalized `Init`/`Next` branches and
/// checked observations.
pub(in crate::optimize::phase) struct FieldLivenessGraph {
    num_vars: usize,
    schemas: BTreeMap<VarId, RecordSchema>,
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
        schemas: BTreeMap<VarId, RecordSchema>,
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

        // Track whole variables with a unique deterministic binding on every
        // Init/Next branch (allowing primed reads of other variables on Next).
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
                base_live.insert(ReadCoord::whole(v));
            }
        }

        for (branches, primed) in [(initial, false), (steps, true)] {
            let ks = primed.then_some(&schemas);
            for b in branches {
                if !record_branch_liveness(
                    b,
                    primed,
                    &schemas,
                    ks,
                    &whole_single_bound,
                    opaque_vars,
                    &mut base_live,
                    &mut deps,
                    &mut scratch_read_vars,
                ) {
                    return None;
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
            // An enclosing read (whole variable `[]` or interior sub-record `["a"]`)
            // marks every direct child live, transitively reaching all leaves.
            if let Some(RecordSchema::Record(children)) = self.schemas.get(&c.var).and_then(|s| s.get_path(&c.path)) {
                for f in children.keys() {
                    let mut child_path = c.path.clone();
                    child_path.push(f.clone());
                    let fc = ReadCoord::path(c.var, child_path);
                    if live.insert(fc.clone()) {
                        work.push(fc);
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
                if live.contains(&ReadCoord::whole(v)) {
                    continue;
                }
                let tree = RetentionTree::from_schema_with(schema, &|path| live.contains(&ReadCoord::path(v, path.to_vec())));
                if !tree.has_dead() {
                    continue;
                }
                if !tree.has_live() {
                    dead_whole.push(v);
                } else if !self.scratch_read_vars.contains(&v) {
                    partial.insert(v, PartialRecordPlan { var: v, tree });
                }
            } else if !live.contains(&ReadCoord::whole(v)) {
                dead_whole.push(v);
            }
        }
        (dead_whole, partial)
    }
}

#[allow(clippy::too_many_arguments)]
fn record_branch_liveness(
    b: &Branch,
    primed: bool,
    schemas: &BTreeMap<VarId, RecordSchema>,
    ks: Option<&BTreeMap<VarId, RecordSchema>>,
    whole_single_bound: &[bool],
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    base_live: &mut BTreeSet<ReadCoord>,
    deps: &mut BTreeMap<ReadCoord, BTreeSet<ReadCoord>>,
    scratch_read_vars: &mut BTreeSet<VarId>,
) -> bool {
    for bnd in &b.bounds {
        if !collect_reads(&bnd.set, schemas, opaque_vars, true, base_live) {
            return false;
        }
    }
    let mut record_assigns: BTreeMap<usize, (VarId, DecomposedRecord, Expr)> = BTreeMap::new();
    for (&v, schema) in schemas {
        let Some(binding) = branch_record_binding(b, v, schema, ks, primed) else {
            return false;
        };
        if let RecordBranchBinding::Assign { term_idx, decomposed } = binding {
            let ExprKind::Builtin { op: B::Eq, args } = &*b.terms[term_idx].kind else { return false };
            record_assigns.insert(term_idx, (v, decomposed, args[1].clone()));
        }
    }
    let mut whole_assigns: BTreeMap<usize, (VarId, Expr)> = BTreeMap::new();
    for (vi, &ok) in whole_single_bound.iter().enumerate() {
        let v = VarId(vi as u32);
        if !ok || schemas.contains_key(&v) {
            continue;
        }
        if let Some(super::HiddenBinding::Assign { term_idx, rhs }) = super::branch_hidden_binding_with_prime(b, v, primed, primed) {
            whole_assigns.insert(term_idx, (v, rhs));
        }
    }

    // Walk branch terms left-to-right so scratch bindings `v' = rhs` only
    // intercept primed reads `v'` in strictly later conjuncts.
    let mut active_scratch: BTreeMap<VarId, BTreeSet<ReadCoord>> = BTreeMap::new();
    for (idx, term) in b.terms.iter().enumerate() {
        if let Some((v, decomposed, raw_rhs)) = record_assigns.get(&idx) {
            let mut all_reads = BTreeSet::new();
            let mut all_pure = true;
            for expr in decomposed.conds.iter().chain(decomposed.shadowed.iter()) {
                if !collect_reads_with_scratch(expr, schemas, opaque_vars, true, &active_scratch, scratch_read_vars, base_live) {
                    return false;
                }
                all_pure &=
                    collect_reads_with_scratch(expr, schemas, opaque_vars, false, &active_scratch, scratch_read_vars, &mut all_reads);
            }
            for (path, rhs) in decomposed.leaves() {
                let coord = ReadCoord::path(*v, path);
                let mut rhs_reads = BTreeSet::new();
                if !collect_reads_with_scratch(rhs, schemas, opaque_vars, false, &active_scratch, scratch_read_vars, &mut rhs_reads) {
                    all_pure = false;
                    base_live.insert(coord);
                    if !collect_reads_with_scratch(rhs, schemas, opaque_vars, true, &active_scratch, scratch_read_vars, base_live) {
                        return false;
                    }
                } else {
                    all_reads.extend(rhs_reads.iter().cloned());
                    deps.entry(coord).or_default().extend(rhs_reads);
                }
            }
            if primed && all_pure && !super::super::mentions_var(raw_rhs, *v) {
                active_scratch.insert(*v, all_reads);
            }
            continue;
        }
        if let Some((v, rhs)) = whole_assigns.get(&idx) {
            let mut rhs_reads = BTreeSet::new();
            if !collect_reads_with_scratch(rhs, schemas, opaque_vars, false, &active_scratch, scratch_read_vars, &mut rhs_reads) {
                base_live.insert(ReadCoord::whole(*v));
                if !collect_reads_with_scratch(rhs, schemas, opaque_vars, true, &active_scratch, scratch_read_vars, base_live) {
                    return false;
                }
            } else {
                deps.entry(ReadCoord::whole(*v)).or_default().extend(rhs_reads.iter().cloned());
                if primed && !super::super::mentions_var(rhs, *v) {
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
        if !collect_reads_with_scratch(term, schemas, opaque_vars, true, &active_scratch, scratch_read_vars, base_live) {
            return false;
        }
    }
    true
}

/// True iff `e` reads no whole-omitted variable in `omitted_whole` and no
/// enclosing or dead subtree of any partially erased fixed-schema record in
/// `partial` (treating `DOMAIN` on schema nodes as schema-only), preserving
/// caller-chosen `opaque_vars` and `allow_output` policies.
pub(in crate::optimize::phase) fn expr_reads_independent_of_hidden(
    e: &Expr,
    omitted_whole: &[VarId],
    partial: &BTreeMap<VarId, PartialRecordPlan>,
    schemas: &BTreeMap<VarId, RecordSchema>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    allow_output: bool,
) -> bool {
    let mut reads = BTreeSet::new();
    if !collect_reads(e, schemas, opaque_vars, allow_output, &mut reads) {
        return false;
    }
    for r in reads {
        if omitted_whole.contains(&r.var) {
            return false;
        }
        if let Some(plan) = partial.get(&r.var) {
            if r.is_whole() || plan.subtree_has_dead(&r.path) {
                return false;
            }
        }
    }
    true
}

/// Caller-specific policy knobs for [`prepare_erased_branch_hir`].
pub(in crate::optimize::phase) struct ErasedBranchHirPolicy<'a> {
    pub omitted_whole: &'a [VarId],
    pub partial: &'a BTreeMap<VarId, PartialRecordPlan>,
    pub all_schemas: &'a BTreeMap<VarId, RecordSchema>,
    pub schemas: &'a BTreeMap<VarId, RecordSchema>,
    pub opaque_vars: &'a HashMap<DefId, Option<BTreeSet<VarId>>>,
    pub primed: bool,
    pub allow_output: bool,
    /// Check `omitted_whole` exclusion via [`expr_reads_independent_of_hidden`] on
    /// retained bounds/terms (`true` for standalone/sequential erasure; `false` for
    /// `equiv_sym`, where `lower_erased_branch_ir` checks retained-variable scope).
    pub reject_omitted_in_retained: bool,
    /// Preserve `v = rhs` / `v' = rhs` terms for `omitted_whole` variables in
    /// `rewritten_branch.terms` (`true` for `equiv_sym`; `false` for erasure).
    pub keep_omitted_eq: bool,
    /// Validate partial-record shadowed/conditional expressions against hidden reads.
    pub validate_partial_shadowed_indep: bool,
}

/// Pure HIR result of decomposing partial and whole-omitted fixed-schema record
/// bindings, collecting `DOMAIN`-rewritten shadowed/conditional proof obligations,
/// and narrowing retained record assignments on one branch (before atom interning).
pub(in crate::optimize::phase) struct PreparedErasedBranchHir {
    pub partial_bindings: BTreeMap<VarId, RecordBranchBinding>,
    pub whole_record_bindings: BTreeMap<VarId, RecordBranchBinding>,
    pub shadowed: Vec<Expr>,
    pub rewritten_branch: Branch,
}

/// Shared pure HIR branch erasure work used by both `erasure/emit.rs` and
/// `equiv_sym/mod.rs`. Caller-local scratch resolution, whole-variable slot
/// selection, `UNCHANGED` frame rewriting, and Lean rendering stay with the caller.
pub(in crate::optimize::phase) fn prepare_erased_branch_hir(
    eff_branch: &Branch,
    orig_branch: Option<&Branch>,
    policy: &ErasedBranchHirPolicy<'_>,
    mut rewrite_unchanged: impl FnMut(&Expr) -> Option<Expr>,
) -> Option<PreparedErasedBranchHir> {
    let ks = policy.primed.then_some(policy.all_schemas);
    let retained_omitted: &[VarId] = if policy.reject_omitted_in_retained { policy.omitted_whole } else { &[] };
    let indep_retained = |e: &Expr| {
        expr_reads_independent_of_hidden(e, retained_omitted, policy.partial, policy.schemas, policy.opaque_vars, policy.allow_output)
    };

    let mut partial_bindings = BTreeMap::new();
    let mut shadowed = Vec::new();
    for (&v, plan) in policy.partial {
        let schema = plan.schema();
        let bind = branch_record_binding(eff_branch, v, &schema, ks, policy.primed)?;
        if let RecordBranchBinding::Assign { decomposed, .. } = &bind {
            if policy.validate_partial_shadowed_indep {
                let indep_sh = |e: &Expr| {
                    expr_reads_independent_of_hidden(
                        e,
                        policy.omitted_whole,
                        policy.partial,
                        policy.schemas,
                        policy.opaque_vars,
                        policy.allow_output,
                    )
                };
                if !decomposed.conds.iter().all(indep_sh) || !decomposed.shadowed.iter().all(indep_sh) {
                    return None;
                }
            }
            shadowed.extend(decomposed.shadowed.iter().map(|e| rewrite_record_domains(e, policy.schemas)));
            shadowed.extend(decomposed.conds.iter().map(|e| rewrite_record_domains(e, policy.schemas)));
        }
        partial_bindings.insert(v, bind);
    }

    let mut whole_record_bindings = BTreeMap::new();
    for &v in policy.omitted_whole {
        if let Some(schema) = policy.schemas.get(&v) {
            if let Some(bind) = branch_record_binding(eff_branch, v, schema, ks, policy.primed) {
                if let RecordBranchBinding::Assign { decomposed, .. } = &bind {
                    shadowed.extend(decomposed.shadowed.iter().map(|e| rewrite_record_domains(e, policy.schemas)));
                    shadowed.extend(decomposed.conds.iter().map(|e| rewrite_record_domains(e, policy.schemas)));
                }
                whole_record_bindings.insert(v, bind);
            } else if let Some(orig) = orig_branch {
                if let Some(RecordBranchBinding::Assign { decomposed, .. }) = branch_record_binding(orig, v, schema, ks, policy.primed) {
                    shadowed.extend(decomposed.shadowed.iter().map(|e| rewrite_record_domains(e, policy.schemas)));
                    shadowed.extend(decomposed.conds.iter().map(|e| rewrite_record_domains(e, policy.schemas)));
                }
            }
        }
    }

    if policy.schemas.is_empty() && !policy.reject_omitted_in_retained {
        return Some(PreparedErasedBranchHir { partial_bindings, whole_record_bindings, shadowed, rewritten_branch: eff_branch.clone() });
    }

    let mut rewritten_bounds = Vec::with_capacity(eff_branch.bounds.len());
    for bnd in &eff_branch.bounds {
        if !indep_retained(&bnd.set) {
            return None;
        }
        rewritten_bounds.push(Bound { vars: bnd.vars.clone(), set: rewrite_record_domains(&bnd.set, policy.schemas) });
    }

    let mut terms = Vec::with_capacity(eff_branch.terms.len());
    for term in &eff_branch.terms {
        match &*term.kind {
            ExprKind::Builtin { op: B::Eq, args }
                if args.len() == 2
                    && super::super::variable(&args[0], policy.primed).is_some_and(|v| policy.omitted_whole.contains(&v)) =>
            {
                if policy.keep_omitted_eq {
                    terms.push(term.clone());
                }
            }
            ExprKind::Builtin { op: B::Eq, args }
                if args.len() == 2 && super::super::variable(&args[0], policy.primed).is_some_and(|v| policy.partial.contains_key(&v)) =>
            {
                let v = super::super::variable(&args[0], policy.primed)?;
                let plan = &policy.partial[&v];
                match &partial_bindings[&v] {
                    RecordBranchBinding::Unchanged if policy.primed && super::super::variable(&args[1], false) == Some(v) => {
                        terms.push(term.clone());
                    }
                    RecordBranchBinding::Assign { decomposed, .. } => {
                        if !plan.live_leaves().iter().all(|path| decomposed.get_leaf(path).is_some_and(indep_retained)) {
                            return None;
                        }
                        let narrowed = build_narrowed_record_assign(plan, decomposed, policy.primed, term.span);
                        terms.push(rewrite_record_domains(&narrowed, policy.schemas));
                    }
                    _ => return None,
                }
            }
            ExprKind::Builtin { op: B::Unchanged, args } if policy.primed && args.len() == 1 => {
                terms.push(rewrite_unchanged(term)?);
            }
            _ => {
                if !indep_retained(term) {
                    return None;
                }
                terms.push(rewrite_record_domains(term, policy.schemas));
            }
        }
    }

    Some(PreparedErasedBranchHir {
        partial_bindings,
        whole_record_bindings,
        shadowed,
        rewritten_branch: Branch { bounds: rewritten_bounds, terms },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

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

        for expr in [&dot, &bracket] {
            assert!(is_var_field_read(expr, Some(VarId(0)), "live"));
            assert!(!is_var_field_read(expr, Some(VarId(1)), "live"));
            assert!(!is_var_field_read(expr, Some(VarId(0)), "dead"));
            assert!(!is_var_field_read(expr, None, "live"));
            assert!(!is_primed_var_field_read(expr, VarId(0), "live"));
            assert_eq!(extract_var_field_read(expr), Some((VarId(0), Arc::from("live"))));
        }

        for expr in [&primed_dot, &primed_bracket] {
            assert!(!is_var_field_read(expr, Some(VarId(0)), "live"));
            assert!(extract_var_field_read(expr).is_none());
            assert!(is_primed_var_field_read(expr, VarId(0), "live"));
            assert!(!is_primed_var_field_read(expr, VarId(1), "live"));
            assert!(!is_primed_var_field_read(expr, VarId(0), "dead"));
        }

        // Multi-level dot and string-index paths resolve uniformly via `extract_var_field_path`.
        let nested_dot = field(field(var(0), "a"), "live");
        let nested_mix = idx(field(var(0), "a"), vec![str_lit("live")]);
        let nested_str = idx(idx(var(0), vec![str_lit("a")]), vec![str_lit("live")]);
        let expected_path = vec![Arc::from("a"), Arc::from("live")];
        for expr in [&nested_dot, &nested_mix, &nested_str] {
            assert_eq!(extract_var_field_path(expr), Some((VarId(0), expected_path.clone())));
            assert!(is_var_field_path_read(expr, Some(VarId(0)), &expected_path));
            assert!(!is_var_field_read(expr, Some(VarId(0)), "live"));
            assert!(extract_var_field_read(expr).is_none());
        }

        let rejected = [
            var(0),
            prime(var(0)),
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
            assert!(extract_var_field_path(expr).is_none(), "extract_var_field_path must reject {expr:?}");
        }
    }

    #[test]
    fn collect_reads_handles_nested_paths_enclosing_reads_leaf_indexing_and_domain() {
        let schema = RecordSchema::Record(BTreeMap::from([
            (
                Arc::from("a"),
                RecordSchema::Record(BTreeMap::from([(Arc::from("live"), RecordSchema::Leaf), (Arc::from("dead"), RecordSchema::Leaf)])),
            ),
            (Arc::from("b"), RecordSchema::Leaf),
        ]));
        let schemas = BTreeMap::from([(VarId(0), schema)]);
        let opaque = HashMap::new();

        // 1. Nested leaf read `v.a.live` and `v["a"]["live"]` -> only `["a", "live"]`.
        for expr in [field(field(var(0), "a"), "live"), idx(idx(var(0), vec![str_lit("a")]), vec![str_lit("live")])] {
            let mut reads = BTreeSet::new();
            assert!(collect_reads(&expr, &schemas, &opaque, false, &mut reads));
            assert_eq!(reads, BTreeSet::from([ReadCoord::path(VarId(0), vec![Arc::from("a"), Arc::from("live")])]));
        }

        // 2. Indexing past a leaf `v.a.live[v1]` -> leaf `["a", "live"]` + `Whole(v1)`.
        let mut reads = BTreeSet::new();
        let deep = idx(field(field(var(0), "a"), "live"), vec![var(1)]);
        assert!(collect_reads(&deep, &schemas, &opaque, false, &mut reads));
        assert_eq!(reads, BTreeSet::from([ReadCoord::path(VarId(0), vec![Arc::from("a"), Arc::from("live")]), ReadCoord::whole(VarId(1))]));

        // 3. Dynamic selector into sub-record `v.a[v1]` -> enclosing `["a"]` + `Whole(v1)`.
        let mut reads = BTreeSet::new();
        let dyn_sel = idx(field(var(0), "a"), vec![var(1)]);
        assert!(collect_reads(&dyn_sel, &schemas, &opaque, false, &mut reads));
        assert_eq!(reads, BTreeSet::from([ReadCoord::path(VarId(0), vec![Arc::from("a")]), ReadCoord::whole(VarId(1))]));

        // 4. `DOMAIN v.a` is schema-only (zero reads); `DOMAIN v.a.live` reads leaf `["a", "live"]`.
        let mut dom_sub_reads = BTreeSet::new();
        let dom_sub = ex(ExprKind::Builtin { op: B::Domain, args: vec![field(var(0), "a")] });
        assert!(collect_reads(&dom_sub, &schemas, &opaque, false, &mut dom_sub_reads));
        assert!(dom_sub_reads.is_empty());

        let mut dom_leaf_reads = BTreeSet::new();
        let dom_leaf = ex(ExprKind::Builtin { op: B::Domain, args: vec![field(field(var(0), "a"), "live")] });
        assert!(collect_reads(&dom_leaf, &schemas, &opaque, false, &mut dom_leaf_reads));
        assert_eq!(dom_leaf_reads, BTreeSet::from([ReadCoord::path(VarId(0), vec![Arc::from("a"), Arc::from("live")])]));
    }
}
