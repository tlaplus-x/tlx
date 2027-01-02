//! Connected certificates for deleting unobserved variables and unobserved
//! fields of fixed-schema record variables with proved-total pure deterministic
//! updates over structured TLA+ values.

pub(in crate::optimize::phase) mod emit;
pub(in crate::optimize::phase) mod record_fields;
mod temporal;
mod temporal_witness;

pub use record_fields::{parse_projected_record_view_item, ParsedRecordView};
pub use temporal::unobserved_temporal_projection_with_spec_avoiding;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use tlx_front::cfg::Config;

use super::{
    branches_with_if, collect_free_locals, collect_phase_vars, mentions_phase_var, mentions_var, ordinary_unchanged,
    simplify_pure_const_with,
    sym_norm::SymNormalizer,
    sym_totality::{collect_const_info, CheckEnv, ConstInfo, TotalityChecker},
    variable, Branch, CheckSpec, FieldProjection, OpenCert, ProofCertKind, ProofCertificate,
};
use crate::{builtins::Builtin as B, hir::*, visit, Program};
use emit::Emitter;
use record_fields::{
    branch_record_binding, build_projected_record_expr, discover_fixed_record_schemas_with_depth, extract_var_field_path,
    format_field_path, FieldLivenessGraph, PartialRecordPlan, ReadCoord, RecordBranchBinding, RecordSchema, MAX_RECORD_DEPTH,
};

/// Single deterministic binding of an omitted variable on one normalized branch.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) enum HiddenBinding {
    /// Deterministic `v = rhs` (`!primed`) or `v' = rhs` (`primed`) at `term_idx`,
    /// guaranteed to contain no primed reads inside `rhs`.
    Assign { term_idx: usize, rhs: Expr },
    /// Frame `UNCHANGED` covering `v` (only valid when `primed == true`).
    Unchanged,
}

/// Extract the unique deterministic binding of `v` on `branch`, rejecting
/// missing bindings, multi-bindings (`UNCHANGED v /\ v' = e`), reversed
/// equalities (`e = v'`), non-deterministic `v' \in S` / `v' \subseteq S`,
/// and primed reads inside `rhs`.
pub(in crate::optimize::phase) fn branch_hidden_binding(branch: &Branch, v: VarId, primed: bool) -> Option<HiddenBinding> {
    branch_hidden_binding_with_prime(branch, v, primed, false)
}

/// Like [`branch_hidden_binding`], optionally allowing `rhs` on `Next` branches
/// to read primed variables `u'` of *other* variables (`u != v`) for intra-step
/// primed-scratch bindings `v' = rhs(C, C')`.
pub(in crate::optimize::phase) fn branch_hidden_binding_with_prime(
    branch: &Branch,
    v: VarId,
    primed: bool,
    allow_other_primed: bool,
) -> Option<HiddenBinding> {
    let policy = if allow_other_primed { super::ReversedEqPolicy::IgnoreAfterBoundOtherPrimed } else { super::ReversedEqPolicy::Reject };
    match super::scan_unique_branch_binding(branch, v, primed, policy)? {
        super::UniqueBranchBinding::Unchanged { .. } => Some(HiddenBinding::Unchanged),
        super::UniqueBranchBinding::Assign { term_idx, rhs, .. } => {
            if allow_other_primed && primed {
                let mut pvars = BTreeSet::new();
                collect_phase_vars(&rhs, true, &mut pvars);
                if pvars.contains(&v) {
                    return None;
                }
            } else if mentions_phase_var(&rhs, true) {
                return None;
            }
            Some(HiddenBinding::Assign { term_idx, rhs })
        }
    }
}

const MAX_SCRATCH_SUBST_NODES: usize = 16_384;
const MAX_SCRATCH_SUBST_DEPTH: usize = 96;

/// Capture-avoiding, node-budgeted substitution of primed `v'` with `rhs` inside `e`.
pub(super) fn subst_primed_var(e: &Expr, v: VarId, rhs: &Expr) -> Option<Expr> {
    let mut free = BTreeSet::new();
    collect_free_locals(rhs, &mut free);
    let mut budget = MAX_SCRATCH_SUBST_NODES;
    subst_primed_rec(e, v, rhs, &free, &mut Vec::new(), false, 0, &mut budget)
}

#[allow(clippy::too_many_arguments)]
fn subst_primed_rec(
    e: &Expr,
    v: VarId,
    rhs: &Expr,
    rhs_free: &BTreeSet<LocalId>,
    shadowed: &mut Vec<LocalId>,
    in_prime: bool,
    depth: usize,
    budget: &mut usize,
) -> Option<Expr> {
    if depth >= MAX_SCRATCH_SUBST_DEPTH || *budget == 0 {
        return None;
    }
    *budget -= 1;
    match &*e.kind {
        ExprKind::Var(u) if in_prime && *u == v => {
            if rhs_free.iter().any(|lid| shadowed.contains(lid)) {
                return None;
            }
            Some(rhs.clone())
        }
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => {
            if matches!(&*args[0].kind, ExprKind::Var(u) if *u == v) {
                if rhs_free.iter().any(|lid| shadowed.contains(lid)) {
                    return None;
                }
                return Some(rhs.clone());
            }
            let inner = subst_primed_rec(&args[0], v, rhs, rhs_free, shadowed, true, depth + 1, budget)?;
            Some(Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![inner] }, e.span))
        }
        ExprKind::Let { .. } => {
            // `SymNormalizer` expands non-recursive `LET`s before erasure.
            if mentions_var(e, v) {
                return None;
            }
            Some(e.clone())
        }
        _ => {
            let mut out = Expr::new((*e.kind).clone(), e.span);
            let ok = visit::for_each_scoped_child_mut(&mut out, shadowed, &mut |child, sh| {
                if let Some(nc) = subst_primed_rec(child, v, rhs, rhs_free, sh, in_prime, depth + 1, budget) {
                    *child = nc;
                    true
                } else {
                    false
                }
            });
            ok.then_some(out)
        }
    }
}

/// Resolve intra-step primed scratch bindings (`v' = rhs(C, C')`) on a `Next`
/// branch left-to-right, substituting `rhs` for primed reads `v'` in strictly
/// later terms (including later scratch variables' RHSes).
pub(in crate::optimize::phase) fn resolve_branch_scratch(
    branch: &Branch,
    omitted_whole: &[VarId],
) -> Option<(Vec<Expr>, BTreeMap<VarId, Expr>)> {
    let mut active: Vec<(VarId, Expr)> = Vec::new();
    let mut resolved_rhs: BTreeMap<VarId, Expr> = BTreeMap::new();
    let mut out_terms = Vec::with_capacity(branch.terms.len());
    for term in &branch.terms {
        let mut cur = term.clone();
        let mut substituted = false;
        for (sv, srhs) in &active {
            if mentions_var(&cur, *sv) {
                cur = subst_primed_var(&cur, *sv, srhs)?;
                substituted = true;
            }
        }
        if substituted {
            cur = simplify_pure_const_with(&cur, &BTreeMap::new());
        }
        if let ExprKind::Builtin { op: B::Eq, args } = &*cur.kind {
            if args.len() == 2 {
                if let Some(v) = variable(&args[0], true) {
                    if omitted_whole.contains(&v) {
                        let rhs = args[1].clone();
                        resolved_rhs.insert(v, rhs.clone());
                        if !mentions_var(&rhs, v) {
                            active.push((v, rhs));
                        }
                        out_terms.push(cur);
                        continue;
                    }
                }
            }
        }
        out_terms.push(cur);
    }
    Some((out_terms, resolved_rhs))
}

fn flatten_and_conjuncts(e: &Expr, out: &mut Vec<Expr>) {
    match &*e.kind {
        ExprKind::And(es) => {
            for item in es {
                flatten_and_conjuncts(item, out);
            }
        }
        _ => out.push(e.clone()),
    }
}

/// True iff `e` mentions unprimed `v` anywhere (ignoring primed subtrees `e'`).
fn mentions_unprimed_var(e: &Expr, v: VarId) -> bool {
    match &*e.kind {
        ExprKind::Var(u) => *u == v,
        ExprKind::Builtin { op: B::Prime, .. } => false,
        _ => {
            let mut found = false;
            visit::children(e, &mut |c| {
                if !found && mentions_unprimed_var(c, v) {
                    found = true;
                }
            });
            found
        }
    }
}

/// True iff `v` is an intra-step primed-scratch variable in `steps`: unprimed
/// `v` is never read anywhere in `steps` (outside ordinary `UNCHANGED`), AND
/// primed `v'` is read in at least one term of `steps` outside `v`'s own
/// binding `v' = rhs` and `UNCHANGED`. Restricting forward-domain `TypeOK`
/// discharge to genuine intra-step scratch variables prevents stripping
/// user-authored type invariants from ordinary write-only / state-machine
/// variables (or collapsing single-variable specs) while still freeing
/// communication/scratch wires guarded by `TypeOK`.
fn is_primed_scratch_var_in_steps(v: VarId, steps: &[Branch]) -> bool {
    let mut saw_primed_read = false;
    let mut pvars = BTreeSet::new();
    for b in steps {
        if b.bounds.iter().any(|bnd| mentions_unprimed_var(&bnd.set, v)) {
            return false;
        }
        for term in &b.terms {
            match &*term.kind {
                ExprKind::Builtin { op: B::Unchanged, args } if args.len() == 1 && ordinary_unchanged(&args[0]) => {}
                ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 && variable(&args[0], true) == Some(v) => {
                    if mentions_unprimed_var(&args[1], v) {
                        return false;
                    }
                }
                _ => {
                    if mentions_unprimed_var(term, v) {
                        return false;
                    }
                    if !saw_primed_read {
                        pvars.clear();
                        collect_phase_vars(term, true, &mut pvars);
                        if pvars.contains(&v) {
                            saw_primed_read = true;
                        }
                    }
                }
            }
        }
    }
    saw_primed_read
}

/// Forward-domain discharge: strip inductively proved, closed, strictly total
/// `v \in D` / `v \subseteq D` conjuncts from state invariants for intra-step
/// primed-scratch variables `v` (zero unprimed reads and at least one primed
/// read in `Next`) so `TypeOK` guards do not keep otherwise-dead scratch wires
/// live.
pub(in crate::optimize::phase) fn discharge_inductive_type_conjuncts(
    totality: &TotalityChecker<'_>,
    invariants: &[Expr],
    steps: &[Branch],
) -> Vec<Expr> {
    let obs_env = CheckEnv::default();
    let mut out = Vec::with_capacity(invariants.len());
    for inv in invariants {
        let mut conjuncts = Vec::new();
        flatten_and_conjuncts(inv, &mut conjuncts);
        let mut kept = Vec::with_capacity(conjuncts.len());
        for c in conjuncts {
            let discharged = match &*c.kind {
                ExprKind::Builtin { op: op @ (B::In | B::SubsetEq), args } if args.len() == 2 => {
                    if let Some(v) = variable(&args[0], false) {
                        let dom = &args[1];
                        is_primed_scratch_var_in_steps(v, steps)
                            && !mentions_phase_var(dom, false)
                            && !mentions_phase_var(dom, true)
                            && totality.check_form_total(&c, false, false, &obs_env)
                            && totality.prove_var_domain_membership(v, *op == B::SubsetEq, dom)
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if !discharged {
                kept.push(c);
            }
        }
        let rebuilt = match kept.len() {
            0 => Expr::new(ExprKind::Bool(true), inv.span),
            1 => kept.into_iter().next().unwrap(),
            _ => Expr::new(ExprKind::And(kept), inv.span),
        };
        out.push(rebuilt);
    }
    out
}

/// Certified whole-variable and partial fixed-schema record erasure plan over
/// pre-normalized branches, shared by standalone `Erasure` and sequential
/// multi-stage composition.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct ErasurePlan {
    pub(in crate::optimize::phase) omitted_whole: Vec<VarId>,
    pub(in crate::optimize::phase) partial: BTreeMap<VarId, PartialRecordPlan>,
    pub(in crate::optimize::phase) schemas: BTreeMap<VarId, RecordSchema>,
    pub(in crate::optimize::phase) discharged_invs: Vec<Expr>,
}

impl ErasurePlan {
    pub(in crate::optimize::phase) fn field_labels(&self, program: &Program) -> Vec<String> {
        let mut fields = Vec::new();
        for &v in &self.omitted_whole {
            fields.push(program.vars[v.idx()].name.to_string());
        }
        for (&v, plan) in &self.partial {
            let vname = &program.vars[v.idx()].name;
            for path in plan.dead_leaves() {
                fields.push(format_field_path(vname, &path));
            }
        }
        fields
    }
}

/// Plan whole-variable and partial fixed-schema record erasure on pre-normalized
/// `(initial, steps, spec)`, excluding `excluded_vars` (variables already
/// eliminated by an upstream stage such as `DerivedState`).
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(in crate::optimize::phase) fn plan_erasure_on_branches<Prune>(
    program: &Program,
    initial: &[Branch],
    steps: &[Branch],
    norm_spec: CheckSpec<'_>,
    extra_obs: &[Expr],
    avoid_str_keys: &BTreeSet<Arc<str>>,
    excluded_vars: &BTreeSet<VarId>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    totality: &TotalityChecker<'_>,
    max_record_depth: usize,
    mut extra_prune: Prune,
) -> Option<ErasurePlan>
where
    Prune: FnMut(
        &[VarId],
        &BTreeMap<VarId, PartialRecordPlan>,
        &BTreeMap<VarId, RecordSchema>,
        &HashMap<DefId, Option<BTreeSet<VarId>>>,
        &TotalityChecker<'_>,
        &[Branch],
        &mut BTreeSet<ReadCoord>,
    ) -> Option<bool>,
{
    if initial.is_empty() || steps.is_empty() {
        return None;
    }
    let discharged_invs = discharge_inductive_type_conjuncts(totality, norm_spec.invariants, steps);
    let effective_spec = CheckSpec { invariants: &discharged_invs, ..norm_spec };

    let mut schemas = discover_fixed_record_schemas_with_depth(program, initial, steps, max_record_depth);
    schemas.retain(|v, _| !excluded_vars.contains(v));
    if !avoid_str_keys.is_empty() {
        let mut coarsened = BTreeMap::new();
        for (v, s) in schemas {
            let c = s.coarsen_avoiding_keys(avoid_str_keys);
            if c.is_record() {
                coarsened.insert(v, c);
            }
        }
        schemas = coarsened;
    }
    let mut all_obs: Vec<Expr> = effective_spec.all_exprs().cloned().collect();
    all_obs.extend(extra_obs.iter().cloned());
    let graph = FieldLivenessGraph::build(program, initial, steps, &all_obs, schemas.clone(), opaque_vars)?;

    // Seed `forced_live` with already-eliminated upstream variables so
    // `dead_plan` never tries to re-erase them (they have no deps in the
    // residual branches, so marking them in `forced_live` cannot pollute live
    // coordinates of retained variables).
    let mut forced_live: BTreeSet<ReadCoord> = excluded_vars.iter().map(|&v| ReadCoord::whole(v)).collect();
    let (omitted_whole, partial) = loop {
        let (dead_whole, dead_partial) = graph.dead_plan(&forced_live);
        if dead_whole.is_empty() && dead_partial.is_empty() {
            return None;
        }
        let mut pruned_any = false;
        for &v in &dead_whole {
            if let Some(schema) = schemas.get(&v).filter(|_| !graph.scratch_read_vars.contains(&v)) {
                for path in schema.leaf_paths() {
                    if !record_leaf_certifiable(totality, v, schema, &schemas, &path, &dead_whole, &dead_partial, initial, steps) {
                        forced_live.insert(ReadCoord::path(v, path));
                        pruned_any = true;
                    }
                }
            } else if !whole_var_certifiable(totality, v, &dead_whole, &dead_partial, &graph.scratch_read_vars, initial, steps) {
                forced_live.insert(ReadCoord::whole(v));
                pruned_any = true;
            }
        }
        for (&v, plan) in &dead_partial {
            let schema = plan.schema();
            for path in plan.dead_leaves() {
                if !record_leaf_certifiable(totality, v, &schema, &schemas, &path, &dead_whole, &dead_partial, initial, steps) {
                    forced_live.insert(ReadCoord::path(v, path));
                    pruned_any = true;
                }
            }
        }
        if !pruned_any {
            pruned_any |= extra_prune(&dead_whole, &dead_partial, &schemas, opaque_vars, totality, steps, &mut forced_live)?;
        }
        if !pruned_any {
            break (dead_whole, dead_partial);
        }
    };
    Some(ErasurePlan { omitted_whole, partial, schemas, discharged_invs })
}

/// Rewrite `(initial, steps, spec)` into the post-`Erasure` residual branches
/// and observations by reusing [`Emitter::prepare_branch`] and
/// [`record_fields::rewrite_record_domains`].
pub(in crate::optimize::phase) fn rewrite_after_erasure(
    program: &Program,
    plan: &ErasurePlan,
    initial: &[Branch],
    steps: &[Branch],
    spec: CheckSpec<'_>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
) -> Option<(Vec<Branch>, Vec<Branch>, super::OwnedCheckSpec)> {
    let mut emitter = Emitter::new(program, &plan.omitted_whole, &plan.partial, &plan.schemas, opaque_vars);
    let new_init: Vec<Branch> =
        initial.iter().map(|b| emitter.prepare_branch(b, false).map(|p| p.rewritten_branch)).collect::<Option<_>>()?;
    let new_steps: Vec<Branch> =
        steps.iter().map(|b| emitter.prepare_branch(b, true).map(|p| p.rewritten_branch)).collect::<Option<_>>()?;
    let rewrite_obs = |e: &Expr| -> Option<Expr> {
        if !emitter.independent(e) {
            return None;
        }
        Some(record_fields::rewrite_record_domains(e, &emitter.schemas))
    };
    let effective_spec = CheckSpec { invariants: &plan.discharged_invs, ..spec };
    let new_spec = super::OwnedCheckSpec {
        invariants: effective_spec.invariants.iter().map(rewrite_obs).collect::<Option<_>>()?,
        init_props: effective_spec.init_props.iter().map(rewrite_obs).collect::<Option<_>>()?,
        constraints: effective_spec.constraints.iter().map(rewrite_obs).collect::<Option<_>>()?,
        action_constraints: effective_spec.action_constraints.iter().map(rewrite_obs).collect::<Option<_>>()?,
        action_props: effective_spec.action_props.iter().map(rewrite_obs).collect::<Option<_>>()?,
    };
    Some((new_init, new_steps, new_spec))
}

/// Shared erasure planning, iterative whole/field pruning, emission, and
/// `FieldProjection` assembly used by both safety (`Erasure`) and temporal
/// (`ErasedTemporal`) erasure.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn run_erasure_pipeline<Extra, Prep, Prune, Emit>(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    avoid_str_keys: &BTreeSet<Arc<str>>,
    max_record_depth: usize,
    cert_kind: ProofCertKind,
    prepare_extra: Prep,
    mut extra_prune: Prune,
    emit: Emit,
) -> Option<FieldProjection>
where
    Prep: FnOnce(&mut SymNormalizer<'_>, &BTreeMap<ConstId, ConstInfo<'_>>, &Expr) -> Option<(Extra, Vec<Expr>)>,
    Prune: FnMut(
        &Extra,
        &[VarId],
        &BTreeMap<VarId, PartialRecordPlan>,
        &BTreeMap<VarId, RecordSchema>,
        &HashMap<DefId, Option<BTreeSet<VarId>>>,
        &TotalityChecker<'_>,
        &[Branch],
        &mut BTreeSet<ReadCoord>,
    ) -> Option<bool>,
    Emit: FnOnce(&mut Emitter<'_>, &Extra, &[Branch], &[Branch], CheckSpec<'_>, &TotalityChecker<'_>) -> Option<OpenCert>,
{
    if !super::cfg_constants_supported(program, cfg) {
        return None;
    }
    let const_info = collect_const_info(program, cfg);
    let mut expand = SymNormalizer::for_erasure_with_config(program, cfg);
    let init_norm = simplify_pure_const_with(&expand.normalize(init)?, &const_info);
    let next_norm = simplify_pure_const_with(&expand.normalize(next)?, &const_info);
    let norm = spec.try_map(|e| expand.normalize(e).map(|x| simplify_pure_const_with(&x, &const_info)))?;
    let norm_spec = norm.as_spec();
    let (extra, extra_obs) = prepare_extra(&mut expand, &const_info, &next_norm)?;
    let initial = branches_with_if(&init_norm)?;
    let steps = branches_with_if(&next_norm)?;
    if initial.is_empty() || steps.is_empty() {
        return None;
    }

    let empty_keys = super::equiv_sym::MovedKeys::default();
    let totality = TotalityChecker::with_const_info(program, &[], &empty_keys, const_info, &init_norm, &next_norm, None);
    if spec.is_constrained() && !constrained_observations_total(&totality, norm_spec) {
        return None;
    }

    let plan = plan_erasure_on_branches(
        program,
        &initial,
        &steps,
        norm_spec,
        &extra_obs,
        avoid_str_keys,
        &BTreeSet::new(),
        expand.opaque_vars_cache(),
        &totality,
        max_record_depth,
        |dw, dp, sch, ov, tot, st, fl| extra_prune(&extra, dw, dp, sch, ov, tot, st, fl),
    )?;
    let effective_spec = CheckSpec { invariants: &plan.discharged_invs, ..norm_spec };
    let mut emitter = Emitter::new(program, &plan.omitted_whole, &plan.partial, &plan.schemas, expand.opaque_vars_cache());
    let open = emit(&mut emitter, &extra, &initial, &steps, effective_spec, &totality)?;
    let certificate = expand.attach_const_subst(open)?;
    let view = build_erasure_view(program, &plan.omitted_whole, &plan.partial, init.span);
    let fields = plan.field_labels(program);
    Some(FieldProjection {
        view,
        fields,
        certificate: ProofCertificate::new(cert_kind, certificate),
        ordered: None,
        mathematical_counter_arithmetic: false,
        view_layout: None,
    })
}

/// Derive a connected `ErasureRule` projection while refusing to partially
/// erase any fixed-schema record node whose keys collide with an active
/// symmetry group (`avoid_str_keys`).
pub fn unobserved_projection_with_spec_avoiding(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    avoid_str_keys: &BTreeSet<Arc<str>>,
) -> Option<FieldProjection> {
    run_erasure_pipeline(
        program,
        cfg,
        init,
        next,
        spec,
        avoid_str_keys,
        MAX_RECORD_DEPTH,
        ProofCertKind::Erasure,
        |_, _, _| Some(((), Vec::new())),
        |_, _, _, _, _, _, _, _| Some(false),
        |emitter, _, initial, steps, effective_spec, _| emitter.emit(initial, steps, effective_spec),
    )
}

pub(super) fn build_erasure_view(
    program: &Program,
    omitted_whole: &[VarId],
    partial: &BTreeMap<VarId, PartialRecordPlan>,
    span: Span,
) -> Expr {
    let retained = program
        .vars
        .iter()
        .enumerate()
        .filter(|(i, _)| !omitted_whole.contains(&VarId(*i as u32)))
        .map(|(i, v)| {
            let vid = VarId(i as u32);
            if let Some(plan) = partial.get(&vid) {
                build_projected_record_expr(vid, &[], &plan.tree, v.span)
            } else {
                Expr::new(ExprKind::Var(vid), v.span)
            }
        })
        .collect();
    Expr::new(ExprKind::Tuple(retained), span)
}

pub(in crate::optimize::phase) fn constrained_observations_total(totality: &TotalityChecker<'_>, spec: CheckSpec<'_>) -> bool {
    let obs_env = CheckEnv::default();
    for obs in spec.init_props.iter().chain(spec.constraints.iter()) {
        if !totality.check_form_total(obs, false, false, &obs_env) {
            return false;
        }
    }
    for act in spec.action_constraints.iter().chain(spec.action_props.iter()) {
        if !totality.check_form_total(act, true, false, &obs_env) {
            return false;
        }
    }
    true
}

/// Verify that whole candidate omitted variable `v` is single-bound, pure,
/// total, 32-bit overflow-free, and unreferenced by retained terms/bounds on
/// every `Init` and `Next` branch (after resolving intra-step primed scratch
/// bindings `v' = rhs(C, C')`).
#[allow(clippy::too_many_arguments)]
pub(super) fn whole_var_certifiable(
    totality: &TotalityChecker<'_>,
    v: VarId,
    omitted_whole: &[VarId],
    partial: &BTreeMap<VarId, PartialRecordPlan>,
    scratch_read_vars: &BTreeSet<VarId>,
    initial: &[Branch],
    steps: &[Branch],
) -> bool {
    let is_scratch = scratch_read_vars.contains(&v);
    for (branches, primed) in [(initial, false), (steps, true)] {
        for b in branches {
            let Some(bind) = branch_hidden_binding_with_prime(b, v, primed, primed) else {
                return false;
            };
            if b.bounds.iter().any(|bnd| mentions_var(&bnd.set, v)) {
                return false;
            }
            let (check_terms, resolved_rhs_map) = if primed {
                let Some(res) = resolve_branch_scratch(b, omitted_whole) else {
                    return false;
                };
                res
            } else {
                (b.terms.clone(), BTreeMap::new())
            };
            for term in &check_terms {
                match &*term.kind {
                    ExprKind::Builtin { op: B::Eq, args }
                        if args.len() == 2 && variable(&args[0], primed).is_some_and(|u| omitted_whole.contains(&u)) => {}
                    ExprKind::Builtin { op: B::Unchanged, args } if primed && args.len() == 1 => {
                        if mentions_var(&args[0], v) && !ordinary_unchanged(&args[0]) {
                            return false;
                        }
                    }
                    _ => {
                        if mentions_var(term, v) {
                            return false;
                        }
                    }
                }
            }
            if let HiddenBinding::Assign { term_idx, rhs } = bind {
                let eff_rhs = if primed { resolved_rhs_map.get(&v).unwrap_or(&rhs) } else { &rhs };
                if is_scratch && primed && mentions_var(eff_rhs, v) {
                    return false;
                }
                let check_branch = Branch { bounds: b.bounds.clone(), terms: check_terms };
                if !check_hidden_term_total(totality, &check_branch, term_idx, eff_rhs, primed, primed, false, omitted_whole, partial) {
                    return false;
                }
            }
        }
    }
    true
}

/// Verify that candidate dead leaf `(v, path)` of fixed-schema nested record
/// `v` has a proved-total, 32-bit overflow-free pure RHS on every `Init` and
/// `Next` branch (including direct copies of proven fixed-schema paths and
/// deterministic reads of earlier-bound retained primed variables `u'`).
#[allow(clippy::too_many_arguments)]
pub(in crate::optimize::phase) fn record_leaf_certifiable(
    totality: &TotalityChecker<'_>,
    v: VarId,
    schema: &RecordSchema,
    schemas: &BTreeMap<VarId, RecordSchema>,
    path: &[Arc<str>],
    omitted_whole: &[VarId],
    partial: &BTreeMap<VarId, PartialRecordPlan>,
    initial: &[Branch],
    steps: &[Branch],
) -> bool {
    for (branches, primed) in [(initial, false), (steps, true)] {
        let ks = primed.then_some(schemas);
        for b in branches {
            let Some(bind) = branch_record_binding(b, v, schema, ks, primed) else {
                return false;
            };
            let RecordBranchBinding::Assign { term_idx, decomposed } = bind else {
                continue;
            };
            let Some(rhs) = decomposed.get_leaf(path) else {
                return false;
            };
            // Any shadowed expression (overwritten by `@@` or sequential `EXCEPT`)
            // and any branch condition (`IF` / `CASE`) whose live arms collapsed
            // are still evaluated eagerly in concrete `Next`, so they must be
            // proved total before narrowing `v`'s assignment.
            for sh in &decomposed.shadowed {
                if !check_hidden_term_total(totality, b, term_idx, sh, primed, primed, false, omitted_whole, partial) {
                    return false;
                }
            }
            for cond in &decomposed.conds {
                if !check_hidden_term_total(totality, b, term_idx, cond, primed, primed, true, omitted_whole, partial) {
                    return false;
                }
            }
            // Direct read of a proven fixed-schema path in `Next` (self-copy,
            // sibling swap, or cross-variable fixed-record copy) is always total.
            if primed {
                if let Some((u, ref p)) = extract_var_field_path(rhs) {
                    if schemas.get(&u).and_then(|s| s.get_path(p)).is_some() {
                        continue;
                    }
                }
            }
            if !check_hidden_term_total(totality, b, term_idx, rhs, primed, primed, false, omitted_whole, partial) {
                return false;
            }
        }
    }
    true
}

/// Verify totality and `i32` overflow freedom of a hidden variable/field RHS
/// (or boolean `IF`/`CASE` condition when `is_form` is true) at `term_idx`
/// within `branch`, respecting TLC's left-to-right short-circuiting evaluation
/// order (only preceding guards/bindings in `branch.terms[..term_idx]` are
/// available as facts/bound variables).
#[allow(clippy::too_many_arguments)]
fn check_hidden_term_total(
    totality: &TotalityChecker<'_>,
    branch: &Branch,
    term_idx: usize,
    rhs: &Expr,
    primed: bool,
    allow_retained_prime: bool,
    is_form: bool,
    omitted_whole: &[VarId],
    partial: &BTreeMap<VarId, PartialRecordPlan>,
) -> bool {
    let has_primed = mentions_phase_var(rhs, true);
    if has_primed && !allow_retained_prime {
        return false;
    }
    if has_primed {
        // Every primed variable read by a hidden field RHS must be a fully
        // retained coordinate (never whole-omitted or partially erased) so
        // `update : C -> C -> W -> H -> H` reads it purely from successor `d : C`.
        let mut primed_vars = BTreeSet::new();
        super::collect_phase_vars(rhs, true, &mut primed_vars);
        if primed_vars.iter().any(|u| omitted_whole.contains(u) || partial.contains_key(u)) {
            return false;
        }
    }
    let mut env = if primed {
        if has_primed {
            CheckEnv::with_var_tracking(true)
        } else {
            CheckEnv::default()
        }
    } else {
        CheckEnv::with_var_tracking(false)
    };
    if totality.bind_branch_bounds(&branch.bounds, &mut env).is_none() {
        return false;
    }
    for term in &branch.terms[..term_idx] {
        if !primed {
            match &*term.kind {
                ExprKind::Builtin { op: B::Eq | B::In, args } if args.len() == 2 => {
                    if let Some(u) = variable(&args[0], false) {
                        env.mark_var_bound(u);
                    }
                }
                _ => {}
            }
            totality.apply_positive_fact(term, false, &mut env);
        } else if !mentions_phase_var(term, true) {
            totality.apply_positive_fact(term, false, &mut env);
        } else if has_primed {
            totality.apply_primed_branch_term(term, &mut env);
        }
    }
    if is_form {
        totality.check_form_total(rhs, has_primed, false, &env)
    } else {
        totality.check_expr_total_shape_with_prime(rhs, has_primed, &env).is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const SPEC: &str = r#"---- MODULE Erase ----
EXTENDS Integers
VARIABLE x, a, b
Init == x = 0 /\ a = 1 /\ b = 2
Next == x' = 1 - x /\ a' = b /\ b' = a
Inv == x \in {0, 1}
===="#;

    fn candidate(source: &str) -> Option<FieldProjection> {
        let dir = tlx_testkit::TempDir::with_spec("erasure-proof", source, "");
        let mut program = Program::load(&dir.join("Erase.tla"), &[]).unwrap();
        program.resolve_all_root();
        let expr = |name: &str| {
            let def = program.defs.iter().find(|d| &*d.name == name).unwrap();
            let DefKind::Op(e) = &def.kind else { panic!() };
            e.clone()
        };
        let invs = [expr("Inv")];
        unobserved_projection_with_spec_avoiding(
            &program,
            &Config::default(),
            &expr("Init"),
            &expr("Next"),
            CheckSpec::invariants_only(&invs),
            &BTreeSet::new(),
        )
    }

    #[test]
    fn certificate_contains_actual_literals_and_simultaneous_copy_cycle() {
        let projection = candidate(SPEC).unwrap();
        assert_eq!(projection.fields, ["a", "b"]);
        let proof = &projection.certificate;
        assert!(proof.contains("sem.number (1)"));
        assert!(proof.contains("sem.number (2)"));
        assert!(proof.contains("| 0 => h ⟨1, by decide⟩"));
        assert!(proof.contains("| 1 => h ⟨0, by decide⟩"));
        assert!(proof.contains("GeneratedErasure"));
        assert!(proof.contains("theorem certificate : Certificate"));
        assert!(proof.contains("theorem reduced_automorphism_of_concrete"));
    }

    #[test]
    fn structured_total_expressions_are_erased_and_partial_or_overflowing_refuse() {
        let structured = r#"---- MODULE Erase ----
EXTENDS Naturals, Sequences
VARIABLE x, log, stats, audit
Init == x = 0 /\ log = <<>> /\ stats = [k \in {0, 1} |-> FALSE] /\ audit = {}
Next == /\ x' = 1 - x
        /\ log' = IF Len(log) < 2 THEN Append(log, [kind |-> "flip", v |-> x]) ELSE <<>>
        /\ stats' = [stats EXCEPT ![x] = TRUE]
        /\ audit' = audit \cup {[who |-> x, ok |-> stats[x]]}
Inv == x \in {0, 1}
===="#;
        let proj = candidate(structured).expect("total structured ghost updates must certify");
        assert_eq!(proj.fields, ["log", "stats", "audit"]);
        let proof = &proj.certificate;
        assert!(proof.contains("sem.initExpr"));
        assert!(proof.contains("sem.updateExpr"));

        let primed_scratch = "---- MODULE Erase ----\nEXTENDS Naturals\nVARIABLE x, scratch\nInit == x = 0 /\\ scratch = 0\nNext == x' = 1 - x /\\ scratch' = x'\nInv == x \\in {0, 1}\n====";
        let scratch_proj = candidate(primed_scratch).expect("total primed retained-var RHS must certify");
        assert_eq!(scratch_proj.fields, ["scratch"]);

        for bad in [
            "---- MODULE Erase ----\nEXTENDS Integers\nVARIABLE x, bad\nInit == x = 0 /\\ bad = 0\nNext == x' = 1 - x /\\ bad' = 1 \\div 0\nInv == x \\in {0, 1}\n====",
            "---- MODULE Erase ----\nEXTENDS Naturals, Sequences\nVARIABLE x, bad\nInit == x = 0 /\\ bad = <<>>\nNext == x' = 1 - x /\\ bad' = bad[1]\nInv == x \\in {0, 1}\n====",
            "---- MODULE Erase ----\nEXTENDS Naturals\nVARIABLE x, bad\nInit == x = 0 /\\ bad = 0\nNext == x' = 1 - x /\\ bad' = bad + 1\nInv == x \\in {0, 1}\n====",
            "---- MODULE Erase ----\nEXTENDS Naturals\nVARIABLE x, bad\nInit == x = 0 /\\ bad = 0\nNext == x' = 1 - x /\\ bad' = bad'\nInv == x \\in {0, 1}\n====",
            "---- MODULE Erase ----\nEXTENDS Naturals, Sequences\nVARIABLE x, bad\nInit == x = 0 /\\ bad = 0\nNext == x' = 1 - x /\\ bad' = <<1>>[x']\nInv == x \\in {0, 1}\n====",
        ] {
            assert!(candidate(bad).is_none(), "must refuse: {bad}");
        }
    }

    #[test]
    fn iterative_pruning_erases_certifiable_dead_vars_and_retains_uncertifiable_cone() {
        let spec = r#"---- MODULE Erase ----
EXTENDS Naturals
VARIABLE x, bad, dep, good
Init == x = 0 /\ bad = 0 /\ dep = 1 /\ good = {}
Next == x' = 1 - x /\ bad' = bad + dep /\ dep' = 1 /\ good' = good \cup {[v |-> x]}
Inv == x \in {0, 1}
===="#;
        let proj = candidate(spec).expect("good should survive pruning of bad/dep");
        assert_eq!(proj.fields, ["good"]);
    }

    #[test]
    fn incomplete_updates_and_observed_cycles_cannot_be_erased() {
        for spec in [
            SPEC.replace("Next ==", "Next == UNCHANGED x \\/ (").replace("\nInv ==", ")\nInv =="),
            SPEC.replace("Inv ==", "Inv == a = b /\\"),
            SPEC.replace("b' = a", "b' = a /\\ UNCHANGED b"),
        ] {
            assert!(candidate(&spec).is_none(), "{spec}");
        }
    }

    #[test]
    fn shape_inference_tracks_implies_forall_and_action_subscript_writes() {
        for write_x in ["(x >= 1 => x' = 2)", "(\\A i \\in {1} : x' = 2)", "([x' = 2]_x)", "(<<x' = 2>>_x)"] {
            let spec = format!(
                "---- MODULE Erase ----\nEXTENDS Naturals\nVARIABLES x, h\n\
                 Init == x = 1 /\\ h = 1\n\
                 Next == \\/ ({write_x} /\\ h' = x)\n\
                         \\/ (UNCHANGED x /\\ h' = <<1>>[h])\n\
                 Inv == x \\in {{1, 2}}\n===="
            );
            assert!(candidate(&spec).is_none(), "must refuse out-of-bounds lookup via {write_x}");
        }
    }

    #[test]
    fn fixed_schema_record_field_erasure_across_merges_and_negative_controls() {
        // Positive: @@/:>, EXCEPT, Record, IF, CASE, DOMAIN rec, and opaque RECURSIVE helper.
        let spec = r#"---- MODULE Erase ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x, meta
RECURSIVE SumSeq(_)
SumSeq(s) == IF Len(s) = 0 THEN 0 ELSE s[1] + SumSeq(Tail(s))
Init == x = 0 /\ meta = [cnt |-> 0, tag |-> <<"init">>, aux |-> 0]
StepAtAt ==
    /\ x = 0 /\ x' = 1
    /\ "cnt" \in DOMAIN meta
    /\ SumSeq(<<x, 1>>) >= 0
    /\ meta' = ("cnt" :> (IF meta.cnt < 2 THEN meta.cnt + 1 ELSE 0)) @@ ("tag" :> <<"step", x>>) @@ meta
StepExcept ==
    /\ x = 1 /\ x' = 0
    /\ meta' = [meta EXCEPT !.tag = <<"back", x>>, !.aux = x']
StepCase ==
    /\ x' = x
    /\ meta' = CASE x = 0 -> [cnt |-> meta.cnt, tag |-> <<"c0">>, aux |-> 0]
               []   OTHER -> IF meta.cnt = 0
                             THEN [cnt |-> 0, tag |-> <<"c1">>, aux |-> 1]
                             ELSE meta
Next == StepAtAt \/ StepExcept \/ StepCase
Inv == x \in {0, 1} /\ meta.cnt \in 0..2
===="#;
        let proj = candidate(spec).expect("dead fields tag and aux should erase");
        assert_eq!(proj.fields, ["meta.aux", "meta.tag"]);
        let proof = &proj.certificate;
        assert!(proof.contains("meta.tag"));
        assert!(proof.contains("meta.aux"));
        assert!(proof.contains("theorem reduced_automorphism_of_concrete"));

        // Negative 1: @@ merges an out-of-schema key (changes DOMAIN meta).
        let extra_key = r#"---- MODULE Erase ----
EXTENDS Naturals, TLC
VARIABLE x, meta
Init == x = 0 /\ meta = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ meta' = ("extra" :> 1) @@ ("dead" :> x) @@ meta
Inv == x \in {0, 1} /\ ("extra" \in DOMAIN meta \/ meta.live = 0)
===="#;
        assert!(candidate(extra_key).is_none(), "out-of-schema @@ key must refuse");

        // Negative 2: dead field RHS can error (division by zero).
        let err_rhs = r#"---- MODULE Erase ----
EXTENDS Integers, TLC
VARIABLE x, meta
Init == x = 0 /\ meta = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ meta' = ("dead" :> (1 \div 0)) @@ meta
Inv == x \in {0, 1} /\ meta.live = 0
===="#;
        assert!(candidate(err_rhs).is_none(), "partial dead field RHS must refuse");

        // Negative 3: opaque RECURSIVE helper transitively reads meta.dead.
        let rec_reads = r#"---- MODULE Erase ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x, meta
RECURSIVE Peek(_)
Peek(n) == IF n = 0 THEN meta.dead ELSE Peek(n - 1)
Init == x = 0 /\ meta = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ Peek(1) >= 0 /\ meta' = ("dead" :> x) @@ meta
Inv == x \in {0, 1} /\ meta.live = 0
===="#;
        assert!(candidate(rec_reads).is_none(), "opaque RECURSIVE reading meta must force all fields live");

        // Negative 4: bare record equality or dynamic index forces all fields live.
        for bad_read in ["meta = [live |-> 0, dead |-> 0]", "meta[IF x = 0 THEN \"live\" ELSE \"dead\"] = 0"] {
            let bare = format!(
                "---- MODULE Erase ----\nEXTENDS Naturals, TLC\nVARIABLE x, meta\n\
                 Init == x = 0 /\\ meta = [live |-> 0, dead |-> 0]\n\
                 Next == x' = 1 - x /\\ meta' = (\"dead\" :> x) @@ meta\n\
                 Inv == x \\in {{0, 1}} /\\ {bad_read}\n===="
            );
            assert!(candidate(&bare).is_none(), "must refuse bare/dynamic read: {bad_read}");
        }

        // Negative 5: a trailing primed bound cannot hide an earlier out-of-domain dead field RHS.
        let trailing_bound_err = r#"---- MODULE Erase ----
EXTENDS Naturals, TLC
VARIABLE x, meta
Init == x = 0 /\ meta = [live |-> 0, dead |-> 0]
Next == (x' = x + 1 \/ x' = 0)
        /\ meta' = [meta EXCEPT !.dead = [i \in 0..2 |-> TRUE][x']]
        /\ x' <= 2
Inv == x \in 0..2 /\ meta.live = 0
===="#;
        assert!(candidate(trailing_bound_err).is_none(), "trailing bound must not hide dead-field lookup error");

        // Positive control for Negative 5: placing the bound before the dead field RHS allows erasure.
        let leading_bound_ok = r#"---- MODULE Erase ----
EXTENDS Naturals, TLC
VARIABLE x, meta
Init == x = 0 /\ meta = [live |-> 0, dead |-> 0]
Next == (x' = x + 1 \/ x' = 0)
        /\ x' <= 2
        /\ meta' = [meta EXCEPT !.dead = [i \in 0..2 |-> TRUE][x']]
Inv == x \in 0..2 /\ meta.live = 0
===="#;
        let proj_ok = candidate(leading_bound_ok).expect("bound before dead-field lookup should erase");
        assert_eq!(proj_ok.fields, ["meta.dead"]);
    }
}
