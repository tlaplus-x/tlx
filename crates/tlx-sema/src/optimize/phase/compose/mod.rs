//! Sequential composition of `DerivedState -> Erasure -> PhaseField`
//! projections (and with `OrbitQuotient` via `sym.rs`) using
//! `TlxOptimization.compose` and `TlxOptimization.composeConstrained`.

mod bridge;
mod emit;
pub(in crate::optimize::phase) mod sym;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use tlx_front::cfg::Config;

use crate::{builtins::Builtin as B, hir::*, Program};

use super::{
    branches, branches_positioned, branches_with_if, branches_with_if_positioned,
    derived::{analyze_derived, plan_eliminates_compound_slot, rewrite_after_derived, CoreCoord, DerivedPlan},
    domain::{Domain, Domains},
    erasure::{
        constrained_observations_total,
        emit::Emitter as ErasureEmitter,
        plan_erasure_on_branches,
        record_fields::{build_projected_record_expr, PartialRecordPlan, RecordSchema, RetentionTree, MAX_RECORD_DEPTH},
        rewrite_after_erasure, ErasurePlan,
    },
    liveness::{
        control_candidates, derive_analysis,
        lean::{prepare_field_stage, PreparedFieldStage},
        Analysis,
    },
    simplify_pure_const_with,
    sym_norm::SymNormalizer,
    sym_totality::{collect_const_info, TotalityChecker},
    variable, Branch, CheckSpec, FieldProjection, OpenCert, ProofCertKind, ProofCertificate,
};

/// Result of the sequential `DerivedState -> Erasure -> PhaseField` planner,
/// carrying stage-activity flags so `tlx-eval` can report the exact applied
/// rule name and apply merge-witness gating only when `PhaseField` is the sole
/// state-merging stage.
pub struct SequentialProjectionResult {
    pub projection: FieldProjection,
    pub has_derived: bool,
    pub has_erasure: bool,
    pub has_field: bool,
}

impl SequentialProjectionResult {
    /// Canonical reduction-stage rule name for diagnostics and proof records.
    pub fn rule_name(&self) -> &'static str {
        let count = usize::from(self.has_derived) + usize::from(self.has_erasure) + usize::from(self.has_field);
        if count >= 2 {
            "sequential-state-projection"
        } else if self.has_derived {
            "derived-state-projection"
        } else if self.has_erasure {
            "unobserved-state-projection"
        } else {
            "phase-field-projection"
        }
    }
}

pub(super) struct ComposedViewParts {
    pub(super) view: Expr,
    pub(super) fields: Vec<String>,
    pub(super) retained_order: Vec<VarId>,
    pub(super) expected_by_var: BTreeMap<VarId, Expr>,
    pub(super) masked_by_var: BTreeMap<VarId, Expr>,
}

/// Construct ONE composed `VIEW` tuple combining omitted whole variables,
/// narrowed fixed-schema records (from `DerivedState` and/or `Erasure`), and
/// `PhaseField`-masked expressions over original `VarId`s. Returns `None` if a
/// `PhaseField` mask collides with a partially-erased nested sub-record.
pub(super) fn build_composed_view_parts(
    program: &Program,
    derived: Option<&DerivedPlan>,
    erasure: Option<&ErasurePlan>,
    field_masked: Option<(&BTreeMap<VarId, Expr>, &[String])>,
    span: Span,
) -> Option<ComposedViewParts> {
    let mut omitted = BTreeSet::new();
    if let Some(dp) = derived {
        omitted.extend(dp.derived_whole_vars.iter().copied());
    }
    if let Some(ep) = erasure {
        omitted.extend(ep.omitted_whole.iter().copied());
    }

    let mut fields = Vec::new();
    if let Some(dp) = derived {
        fields.extend(dp.field_labels(program));
    }
    if let Some(ep) = erasure {
        fields.extend(ep.field_labels(program));
    }
    if let Some((_, f_labels)) = field_masked {
        fields.extend(f_labels.iter().cloned());
    }

    let mut retained_order = Vec::new();
    let mut expected_by_var = BTreeMap::new();
    let mut masked_by_var = BTreeMap::new();
    let mut items = Vec::new();

    for (i, var) in program.vars.iter().enumerate() {
        let vid = VarId(i as u32);
        if omitted.contains(&vid) {
            continue;
        }
        // Compute surviving record retention tree if `vid` was partially
        // narrowed by `DerivedState` and/or `Erasure`. When both fire on `vid`,
        // `Erasure` ran on `DerivedState`'s already-narrowed branches, so its
        // `RetentionTree` already omits both derived top-level fields and any
        // erased nested leaves.
        let surviving_tree: Option<RetentionTree> = {
            let from_erasure = erasure.and_then(|ep| ep.partial.get(&vid)).map(|p| p.tree.clone());
            let from_derived = derived.and_then(|dp| dp.partial_records.get(&vid)).map(|(schema, dfs)| {
                RetentionTree::Record(schema.iter().map(|f| (f.clone(), RetentionTree::Leaf { live: !dfs.contains(f) })).collect())
            });
            match (from_derived, from_erasure) {
                (_, Some(et)) => Some(et),
                (Some(dt), None) => Some(dt),
                (None, None) => None,
            }
        };

        let item = if let Some(masked) = field_masked.and_then(|(m, _)| m.get(&vid)) {
            let expr =
                if let Some(tree) = &surviving_tree { narrow_masked_record_base(vid, masked, tree, var.span)? } else { masked.clone() };
            masked_by_var.insert(vid, expr.clone());
            expr
        } else if let Some(tree) = &surviving_tree {
            build_projected_record_expr(vid, &[], tree, var.span)
        } else {
            Expr::new(ExprKind::Var(vid), var.span)
        };

        retained_order.push(vid);
        expected_by_var.insert(vid, item.clone());
        items.push(item);
    }

    Some(ComposedViewParts { view: Expr::new(ExprKind::Tuple(items), span), fields, retained_order, expected_by_var, masked_by_var })
}

fn narrow_masked_record_base(vid: VarId, masked: &Expr, tree: &RetentionTree, span: Span) -> Option<Expr> {
    let RetentionTree::Record(children) = tree else {
        return (!tree.has_dead()).then(|| masked.clone());
    };
    if let ExprKind::Except { base, updates } = &*masked.kind {
        if matches!(&*base.kind, ExprKind::Var(u) if *u == vid) {
            let mut upd_map: BTreeMap<Arc<str>, Expr> = BTreeMap::new();
            for (path, rhs) in updates {
                let [ExceptKey::Field(f)] = path.as_slice() else { return None };
                if children.get(f).is_some_and(RetentionTree::has_dead) {
                    return None;
                }
                upd_map.insert(f.clone(), rhs.clone());
            }
            let entries = children
                .iter()
                .filter(|(_, child)| child.has_live())
                .map(|(f, child)| {
                    let val =
                        upd_map.get(f).cloned().unwrap_or_else(|| build_projected_record_expr(vid, std::slice::from_ref(f), child, span));
                    (f.clone(), val)
                })
                .collect();
            return Some(Expr::new(ExprKind::Record(entries), span));
        }
    }
    None
}

pub(super) fn remap_bound_pos(orig_terms: &[Expr], dropped_vars: &BTreeSet<VarId>, old_pos: &[usize]) -> Vec<usize> {
    old_pos
        .iter()
        .map(|&p| {
            orig_terms
                .iter()
                .take(p)
                .filter(|t| {
                    !matches!(
                        &*t.kind,
                        ExprKind::Builtin { op: B::Eq, args }
                            if args.len() == 2
                                && (variable(&args[0], true).is_some_and(|v| dropped_vars.contains(&v))
                                    || variable(&args[1], true).is_some_and(|v| {
                                        dropped_vars.contains(&v) && variable(&args[0], true).is_none()
                                    }))
                    )
                })
                .count()
        })
        .collect()
}

/// Convert normalized residual branches back into a single HIR `Expr` (`Or` of
/// `\E bounds : And(terms)`) for `TotalityChecker` and `EquivRule` lowering.
pub(super) fn branches_to_expr(branches: &[Branch], span: Span) -> Expr {
    let mut disjuncts = Vec::with_capacity(branches.len());
    for b in branches {
        let body = match b.terms.len() {
            0 => Expr::new(ExprKind::Bool(true), span),
            1 => b.terms[0].clone(),
            _ => Expr::new(ExprKind::And(b.terms.clone()), span),
        };
        let branch_expr = if b.bounds.is_empty() {
            body
        } else {
            Expr::new(ExprKind::Quant { kind: QuantKind::Exists, bounds: b.bounds.clone(), body }, span)
        };
        disjuncts.push(branch_expr);
    }
    match disjuncts.len() {
        0 => Expr::new(ExprKind::Bool(false), span),
        1 => disjuncts.into_iter().next().unwrap(),
        _ => Expr::new(ExprKind::Or(disjuncts), span),
    }
}

/// Check that every `DerivedPlan` dependency lives outside `PhaseField`'s
/// managed (control + projected) variables, so `DerivedState` frame conditions
/// depend strictly on `FieldRule`'s unprojected core state `C`.
pub(super) fn derived_deps_disjoint_from_field(derived: &DerivedPlan, field: &Analysis<'_>) -> bool {
    let dep_in_field = |v: VarId| field.is_control_or_projected_var(v);
    let core_ok = derived.core_coords.iter().all(|cc| match cc {
        CoreCoord::WholeVar(v) | CoreCoord::RecordField(v, _) => !dep_in_field(*v),
    });
    let kmap_ok = derived.kmap_vars.iter().all(|&v| !dep_in_field(v));
    core_ok && kmap_ok
}

pub(super) fn zero_excluded_domains(domains: &mut Domains, excluded: &BTreeSet<VarId>) {
    for &v in excluded {
        if let Some(slot) = domains.vars.get_mut(v.idx()) {
            *slot = Domain::Bottom;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn find_best_field_stage(
    program: &Program,
    domains: &Domains,
    initial: &[Branch],
    steps: &[Branch],
    step_pos: &[(Branch, Vec<usize>)],
    spec: CheckSpec<'_>,
    avoid_keys: Option<&BTreeSet<Arc<str>>>,
    avoid_ints: Option<&BTreeSet<i32>>,
    derived_opt: Option<&DerivedPlan>,
    span: Span,
) -> Option<FieldStageResult> {
    let mut best: Option<FieldStageResult> = None;
    for (control, phases, keys) in control_candidates(domains, span) {
        let Some(a) = derive_analysis(domains, control, phases, keys, (initial, step_pos), spec) else {
            continue;
        };
        if let Some(dp) = derived_opt {
            if !derived_deps_disjoint_from_field(dp, &a) {
                continue;
            }
        }
        let Some((masked, fields)) = a.view_masked_vars(program, initial, avoid_keys, avoid_ints) else {
            continue;
        };
        let Some(prepared) = prepare_field_stage(&a, initial, steps, spec) else {
            continue;
        };
        // Prefer more forgotten fields (matching `phase_projection_with_spec_avoiding_keys`),
        // so a valid but constant-forgetting control flag never preempts a merging phase control.
        if best.as_ref().is_none_or(|(_, _, old_fields)| fields.len() > old_fields.len()) {
            best = Some((prepared, masked, fields));
        }
    }
    best
}

fn downstream_slot_count(ep: Option<&ErasurePlan>, field: Option<&FieldStageResult>) -> usize {
    let e_count = ep.map_or(0, |p| {
        p.omitted_whole.iter().map(|v| p.schemas.get(v).map_or(1, RecordSchema::leaf_count)).sum::<usize>()
            + p.partial.values().map(PartialRecordPlan::dead_leaf_count).sum::<usize>()
    });
    let f_count = field.map_or(0, |(_, _, labels)| labels.len());
    e_count + f_count
}

/// Residual normalized specification threaded through the sequential
/// `DerivedState -> Erasure -> PhaseField` stages (shared by both standalone
/// projection planning and composed symmetry certification).
#[derive(Clone)]
pub(super) struct ResidualStageState {
    pub(super) init: Vec<Branch>,
    pub(super) steps: Vec<Branch>,
    pub(super) step_pos: Vec<(Branch, Vec<usize>)>,
    pub(super) spec: super::OwnedCheckSpec,
    pub(super) excluded: BTreeSet<VarId>,
}

/// Run Stage 1 (`DerivedState`) on `state`, returning the accepted plan and
/// rewritten residual state (or `(None, state.clone())` if analysis or rewrite
/// declines).
#[allow(clippy::too_many_arguments)]
pub(super) fn run_derived_stage(
    program: &Program,
    state: &ResidualStageState,
    const_info: &BTreeMap<ConstId, super::sym_totality::ConstInfo<'_>>,
    opaque_vars: &std::collections::HashMap<DefId, Option<BTreeSet<VarId>>>,
    totality: &TotalityChecker<'_>,
    avoid_keys: &BTreeSet<Arc<str>>,
) -> (Option<DerivedPlan>, ResidualStageState) {
    let spec_ref = state.spec.as_spec();
    let Some(dp) =
        analyze_derived(program, &state.init, &state.steps, spec_ref, const_info, opaque_vars, totality, avoid_keys, &state.excluded)
    else {
        return (None, state.clone());
    };
    let Some((init, steps, spec)) = rewrite_after_derived(program, &dp, &state.init, &state.steps, spec_ref, const_info) else {
        return (None, state.clone());
    };
    let step_pos = state
        .step_pos
        .iter()
        .zip(steps.iter())
        .map(|((ob, opos), nb)| (nb.clone(), remap_bound_pos(&ob.terms, &dp.derived_whole_vars, opos)))
        .collect();
    let mut excluded = state.excluded.clone();
    excluded.extend(dp.derived_whole_vars.iter().copied());
    (Some(dp), ResidualStageState { init, steps, step_pos, spec, excluded })
}

/// Run Stage 2 (`Erasure`) on `state`, rebuilding [`TotalityChecker`] over the
/// residual branches when `rebuild_totality` is `true` (i.e. when Stage 1
/// rewrote the spec).
#[allow(clippy::too_many_arguments)]
pub(super) fn run_erasure_stage(
    program: &Program,
    state: &ResidualStageState,
    const_info: &BTreeMap<ConstId, super::sym_totality::ConstInfo<'_>>,
    opaque_vars: &std::collections::HashMap<DefId, Option<BTreeSet<VarId>>>,
    base_totality: &TotalityChecker<'_>,
    rebuild_totality: bool,
    avoid_keys: &BTreeSet<Arc<str>>,
    init_span: Span,
    next_span: Span,
) -> (Option<ErasurePlan>, ResidualStageState) {
    let empty_keys = super::equiv_sym::MovedKeys::default();
    let rebuilt_tot = if rebuild_totality {
        let i_expr = branches_to_expr(&state.init, init_span);
        let n_expr = branches_to_expr(&state.steps, next_span);
        Some(TotalityChecker::with_const_info(program, &[], &empty_keys, const_info.clone(), &i_expr, &n_expr, None))
    } else {
        None
    };
    let tot = rebuilt_tot.as_ref().unwrap_or(base_totality);
    let spec_ref = state.spec.as_spec();
    let Some(ep) = plan_erasure_on_branches(
        program,
        &state.init,
        &state.steps,
        spec_ref,
        &[],
        avoid_keys,
        &state.excluded,
        opaque_vars,
        tot,
        MAX_RECORD_DEPTH,
        |_, _, _, _, _, _, _| Some(false),
    ) else {
        return (None, state.clone());
    };
    let Some((init, steps, spec)) = rewrite_after_erasure(program, &ep, &state.init, &state.steps, spec_ref, opaque_vars) else {
        return (None, state.clone());
    };
    let dropped: BTreeSet<VarId> = ep.omitted_whole.iter().copied().collect();
    let step_pos =
        state.step_pos.iter().zip(steps.iter()).map(|((ob, opos), nb)| (nb.clone(), remap_bound_pos(&ob.terms, &dropped, opos))).collect();
    let mut excluded = state.excluded.clone();
    excluded.extend(ep.omitted_whole.iter().copied());
    (Some(ep), ResidualStageState { init, steps, step_pos, spec, excluded })
}

/// Infer forward domains on `state`'s residual branches while zeroing out
/// variables already dropped by earlier stages.
pub(super) fn infer_residual_domains(program: &Program, cfg: &Config, state: &ResidualStageState) -> Option<Domains> {
    let mut domains = Domains::infer(program, cfg, &state.init, &state.steps)?;
    zero_excluded_domains(&mut domains, &state.excluded);
    Some(domains)
}

/// Run the sequential `DerivedState -> Erasure -> PhaseField` projection
/// pipeline on one shared normalized specification, emitting a single-stage
/// certificate when 1 stage fires or ONE composed `GeneratedSequentialProjection`
/// (`TlxOptimization.compose` / `composeConstrained`) when 2+ stages fire.
type FieldStageResult = (PreparedFieldStage, BTreeMap<VarId, Expr>, Vec<String>);

#[allow(clippy::too_many_arguments)]
fn run_erasure_and_field_stages(
    program: &Program,
    cfg: &Config,
    state: &ResidualStageState,
    const_info: &BTreeMap<ConstId, super::sym_totality::ConstInfo<'_>>,
    derived_plan: Option<&DerivedPlan>,
    base_totality: &TotalityChecker<'_>,
    opaque_vars: &std::collections::HashMap<DefId, Option<BTreeSet<VarId>>>,
    avoid_keys: &BTreeSet<Arc<str>>,
    avoid_ints: &BTreeSet<i32>,
    init_span: Span,
    next_span: Span,
) -> (Option<ErasurePlan>, Option<FieldStageResult>) {
    let (erasure_plan, state2) =
        run_erasure_stage(program, state, const_info, opaque_vars, base_totality, derived_plan.is_some(), avoid_keys, init_span, next_span);
    // Downstream `PhaseField` composition wraps a flat `ErasureRule.Model`
    // product and does not bridge partial fixed-record splits; skip chaining
    // `PhaseField` when `Erasure` carries partial record splits so certified
    // `RecordModel` erasure (or `DerivedState -> Erasure`) installs cleanly.
    if erasure_plan.as_ref().is_some_and(|ep| !ep.partial.is_empty()) {
        return (erasure_plan, None);
    }
    let spec2 = state2.spec.as_spec();
    let avoid_k_opt = (!avoid_keys.is_empty()).then_some(avoid_keys);
    let avoid_i_opt = (!avoid_ints.is_empty()).then_some(avoid_ints);
    let domains_opt = infer_residual_domains(program, cfg, &state2);
    let field_res = domains_opt.as_ref().and_then(|domains| {
        find_best_field_stage(
            program,
            domains,
            &state2.init,
            &state2.steps,
            &state2.step_pos,
            spec2,
            avoid_k_opt,
            avoid_i_opt,
            derived_plan,
            init_span,
        )
    });
    (erasure_plan, field_res)
}

/// Decide whether to retain Stage 1 (`DerivedState`) or fall back to running
/// `Erasure -> PhaseField` directly on `state0`.
///
/// Standalone `DerivedState` only installs when eliminating at least one
/// state-dependent compound/heap-allocated slot. When composed with
/// `Erasure`/`PhaseField`, drops `DerivedState` if:
/// 1. it would eliminate every remaining state variable (empty `VIEW` tuple), or
/// 2. it contains no state-dependent compound slot and does not strictly unlock
///    more downstream `Erasure`/`PhaseField` slots than running on `state0`
///    without `DerivedState`.
#[allow(clippy::too_many_arguments)]
fn resolve_derived_stage_retention(
    program: &Program,
    cfg: &Config,
    state0: &ResidualStageState,
    const_info: &BTreeMap<ConstId, super::sym_totality::ConstInfo<'_>>,
    totality0: &TotalityChecker<'_>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    avoid_keys: &BTreeSet<Arc<str>>,
    avoid_ints: &BTreeSet<i32>,
    init_span: Span,
    next_span: Span,
    derived_plan: &mut Option<DerivedPlan>,
    state1: &mut ResidualStageState,
    erasure_plan: &mut Option<ErasurePlan>,
    field_res: &mut Option<FieldStageResult>,
) -> bool {
    let Some(dp) = derived_plan.as_ref() else {
        return true;
    };
    let active_count = 1 + usize::from(erasure_plan.is_some()) + usize::from(field_res.is_some());
    let orig_domains = Domains::infer(program, cfg, &state0.init, &state0.steps);
    let compound_derived = plan_eliminates_compound_slot(dp, orig_domains.as_ref());
    let empty_view = active_count > 1 && {
        let field_view_ref = field_res.as_ref().map(|(_, m, ls)| (m, ls.as_slice()));
        build_composed_view_parts(program, derived_plan.as_ref(), erasure_plan.as_ref(), field_view_ref, init_span)
            .is_none_or(|p| p.retained_order.is_empty())
    };
    let run_fallback = || {
        run_erasure_and_field_stages(
            program,
            cfg,
            state0,
            const_info,
            None,
            totality0,
            opaque_vars,
            avoid_keys,
            avoid_ints,
            init_span,
            next_span,
        )
    };
    let fallback_opt = if (active_count == 1 && !compound_derived) || empty_view {
        Some(run_fallback())
    } else if active_count > 1 && !compound_derived {
        let (fb_ep, fb_field) = run_fallback();
        (downstream_slot_count(erasure_plan.as_ref(), field_res.as_ref()) <= downstream_slot_count(fb_ep.as_ref(), fb_field.as_ref()))
            .then_some((fb_ep, fb_field))
    } else {
        None
    };
    if let Some((fb_ep, fb_field)) = fallback_opt {
        *derived_plan = None;
        *state1 = state0.clone();
        *erasure_plan = fb_ep;
        *field_res = fb_field;
        return erasure_plan.is_some() || field_res.is_some();
    }
    true
}

/// Emit either a single-stage certificate (`DerivedState`, `Erasure`, or
/// `PhaseField`) or a composed `GeneratedSequentialProjection` certificate.
#[allow(clippy::too_many_arguments)]
fn emit_single_or_composed_open_cert(
    program: &Program,
    state0: &ResidualStageState,
    state1: &ResidualStageState,
    derived_plan: Option<&DerivedPlan>,
    erasure_plan: Option<&ErasurePlan>,
    field_res: Option<&FieldStageResult>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    constrained: bool,
) -> Option<(ProofCertKind, OpenCert)> {
    let active_count = usize::from(derived_plan.is_some()) + usize::from(erasure_plan.is_some()) + usize::from(field_res.is_some());
    let spec0 = state0.spec.as_spec();
    let spec1 = state1.spec.as_spec();
    if active_count == 1 {
        if let Some(dp) = derived_plan {
            let open = super::derived::emit::emit_standalone(program, dp, &state0.init, &state0.steps, spec0)?;
            Some((ProofCertKind::DerivedState, open))
        } else if let Some(ep) = erasure_plan {
            let eff_spec = CheckSpec { invariants: &ep.discharged_invs, ..spec1 };
            let mut em = ErasureEmitter::new(program, &ep.omitted_whole, &ep.partial, &ep.schemas, opaque_vars);
            let open = em.emit(&state1.init, &state1.steps, eff_spec)?;
            Some((ProofCertKind::Erasure, open))
        } else {
            let (prep, _, _) = field_res?;
            let mut out = String::from(include_str!("../../FieldCertificate.lean"));
            out.push_str("\nnamespace TlxOptimization.GeneratedField\nopen TlxOptimization FieldRule\nnoncomputable section\nset_option linter.unusedVariables false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\nattribute [local instance] Classical.propDecidable\n");
            out.push_str(&prep.body);
            Some((ProofCertKind::PhaseField, OpenCert::standard(out, "GeneratedField", "State C Key Phase Field V", prep.constrained)))
        }
    } else if let Some(dp) = derived_plan {
        let erasure_arg = erasure_plan
            .map(|ep| (ep, state1.init.as_slice(), state1.steps.as_slice(), CheckSpec { invariants: &ep.discharged_invs, ..spec1 }));
        let field_arg = field_res.map(|(p, _, _)| p);
        let open = emit::emit_derived_composed(program, dp, erasure_arg, opaque_vars, field_arg, constrained)?;
        Some((ProofCertKind::SequentialProjection, open))
    } else {
        // Erasure + PhaseField
        let ep = erasure_plan?;
        let (prep, _, _) = field_res?;
        let open = emit::emit_erasure_field(program, ep, &state1.init, &state1.steps, opaque_vars, prep)?;
        Some((ProofCertKind::SequentialProjection, open))
    }
}

#[allow(clippy::too_many_arguments)]
pub fn sequential_projection_with_spec_avoiding_keys(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    avoid_keys: &BTreeSet<Arc<str>>,
    avoid_ints: &BTreeSet<i32>,
) -> Option<SequentialProjectionResult> {
    if !super::cfg_constants_supported(program, cfg) {
        return None;
    }
    let const_info = collect_const_info(program, cfg);
    let mut expand = SymNormalizer::for_erasure_with_config(program, cfg);
    let init_norm = simplify_pure_const_with(&expand.normalize(init)?, &const_info);
    let next_norm = simplify_pure_const_with(&expand.normalize(next)?, &const_info);
    let norm = spec.try_map(|e| expand.normalize(e).map(|x| simplify_pure_const_with(&x, &const_info)))?;
    let norm_spec = norm.as_spec();

    let initial0 = branches_with_if(&init_norm).or_else(|| branches(&init_norm))?;
    let step_pos0 = branches_with_if_positioned(&next_norm).or_else(|| branches_positioned(&next_norm))?;
    let steps0: Vec<Branch> = step_pos0.iter().map(|(b, _)| b.clone()).collect();
    if initial0.is_empty() || steps0.is_empty() {
        return None;
    }

    let empty_keys = super::equiv_sym::MovedKeys::default();
    let totality0 = TotalityChecker::with_const_info(program, &[], &empty_keys, const_info.clone(), &init_norm, &next_norm, None);
    if spec.is_constrained() && !constrained_observations_total(&totality0, norm_spec) {
        return None;
    }

    let state0 = ResidualStageState { init: initial0, steps: steps0, step_pos: step_pos0, spec: norm, excluded: BTreeSet::new() };
    let (mut derived_plan, mut state1) =
        run_derived_stage(program, &state0, &const_info, expand.opaque_vars_cache(), &totality0, avoid_keys);
    let (mut erasure_plan, mut field_res) = run_erasure_and_field_stages(
        program,
        cfg,
        &state1,
        &const_info,
        derived_plan.as_ref(),
        &totality0,
        expand.opaque_vars_cache(),
        avoid_keys,
        avoid_ints,
        init.span,
        next.span,
    );
    if derived_plan.is_none() && erasure_plan.is_none() && field_res.is_none() {
        return None;
    }
    if !resolve_derived_stage_retention(
        program,
        cfg,
        &state0,
        &const_info,
        &totality0,
        expand.opaque_vars_cache(),
        avoid_keys,
        avoid_ints,
        init.span,
        next.span,
        &mut derived_plan,
        &mut state1,
        &mut erasure_plan,
        &mut field_res,
    ) {
        return None;
    }

    let field_view_ref = field_res.as_ref().map(|(_, m, ls)| (m, ls.as_slice()));
    let parts = build_composed_view_parts(program, derived_plan.as_ref(), erasure_plan.as_ref(), field_view_ref, init.span)?;
    if parts.retained_order.is_empty() {
        return None;
    }
    let (cert_kind, open) = emit_single_or_composed_open_cert(
        program,
        &state0,
        &state1,
        derived_plan.as_ref(),
        erasure_plan.as_ref(),
        field_res.as_ref(),
        expand.opaque_vars_cache(),
        spec.is_constrained(),
    )?;
    let certificate = expand.attach_const_subst(open)?;
    Some(SequentialProjectionResult {
        projection: FieldProjection {
            view: parts.view,
            fields: parts.fields,
            certificate: ProofCertificate::new(cert_kind, certificate),
            ordered: None,
            mathematical_counter_arithmetic: false,
            view_layout: None,
        },
        has_derived: derived_plan.is_some(),
        has_erasure: erasure_plan.is_some(),
        has_field: field_res.is_some(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::optimize::phase::{symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle, SymGroup};

    fn load_spec(source: &str, cfg_src: &str) -> (tlx_testkit::TempDir, Program, Config, Expr, Expr, Vec<Expr>) {
        let dir = tlx_testkit::TempDir::with_spec("compose-seq", source, cfg_src);
        let mut program = Program::load(&dir.join("Compose.tla"), &[]).unwrap();
        program.resolve_all_root();
        let cfg = if cfg_src.is_empty() { Config::default() } else { tlx_front::cfg::parse_cfg(cfg_src).unwrap() };
        let expr = |name: &str| {
            let def = program.defs.iter().find(|d| &*d.name == name).unwrap();
            let DefKind::Op(e) = &def.kind else { panic!("missing {name}") };
            e.clone()
        };
        let init = expr("Init");
        let next = expr("Next");
        let invs = vec![expr("Inv")];
        (dir, program, cfg, init, next, invs)
    }

    fn verify_lean_if_available(lean_body: &str, tag: &str) {
        let full = format!("{}\n{}", include_str!("../../Rules.lean"), lean_body);
        let dir = tlx_testkit::TempDir::new(tag);
        let file = dir.write("Cert.lean", &full);
        let out = std::process::Command::new("lean").args(["-t0", "-DwarningAsError=true"]).arg(&file).output();
        if let Ok(o) = out {
            assert!(
                o.status.success(),
                "lean failed for {tag}:\nSTDOUT:\n{}\nSTDERR:\n{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            );
        }
    }

    const ZAB_SHAPE: &str = r#"---- MODULE Compose ----
EXTENDS Naturals, FiniteSets
CONSTANT Server
VARIABLES state, learners, recorder
Init ==
    /\ state = [s \in Server |-> "ELECTION"]
    /\ learners = [s \in Server |-> {}]
    /\ recorder = [nTimeout |-> 0, pc |-> "init", maxEpoch |-> 0]
Elect(s) ==
    /\ state[s] = "ELECTION"
    /\ state' = [state EXCEPT ![s] = "LEADING"]
    /\ learners' = [learners EXCEPT ![s] = {s}]
    /\ recorder' = [recorder EXCEPT !.pc = "elect", !.maxEpoch = 1]
AddLearner(s, p) ==
    /\ state[s] = "LEADING"
    /\ state' = state
    /\ learners' = [learners EXCEPT ![s] = learners[s] \cup {p}]
    /\ recorder' = [recorder EXCEPT !.pc = "add"]
StepDown(s) ==
    /\ state[s] = "LEADING"
    /\ state' = [state EXCEPT ![s] = "ELECTION"]
    /\ UNCHANGED learners
    /\ recorder' = [recorder EXCEPT !.pc = "down"]
Next ==
    \/ \E s \in Server : Elect(s)
    \/ \E s \in Server, p \in Server : AddLearner(s, p)
    \/ \E s \in Server : StepDown(s)
Inv ==
    /\ recorder.nTimeout = 0
    /\ \A s \in Server : state[s] = "LEADING" => s \in learners[s]
===="#;

    #[test]
    fn zab_shape_composes_derived_erasure_phasefield_and_symmetry_and_verifies_in_lean() {
        let cfg_src = "CONSTANT Server = {s1, s2, s3}\n";
        let (_dir, program, cfg, init, next, invs) = load_spec(ZAB_SHAPE, cfg_src);
        let spec = CheckSpec::invariants_only(&invs);
        let avoid_keys: BTreeSet<Arc<str>> = ["s1", "s2", "s3"].into_iter().map(Arc::from).collect();

        let res = sequential_projection_with_spec_avoiding_keys(&program, &cfg, &init, &next, spec, &avoid_keys, &BTreeSet::new())
            .expect("Zab shape should compose all 3 stages");
        assert!(res.has_derived, "expected DerivedState active");
        assert!(res.has_erasure, "expected Erasure active");
        assert!(res.has_field, "expected PhaseField active");
        assert_eq!(res.rule_name(), "sequential-state-projection");
        assert_eq!(res.projection.certificate.kind, ProofCertKind::SequentialProjection);
        verify_lean_if_available(&res.projection.certificate.lean, "zab-seq-proj");

        let groups = [SymGroup::model(vec!["s1".into(), "s2".into(), "s3".into()])];
        let sym = symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
            &program,
            &cfg,
            &init,
            &next,
            spec,
            &groups,
            &res.projection.view,
            None,
        )
        .expect("Zab shape should compose all 3 stages + OrbitQuotient");
        assert_eq!(sym.kind, ProofCertKind::SequentialSymmetry);
        verify_lean_if_available(&sym.certificate, "zab-seq-sym");
    }

    #[test]
    fn erasure_plus_phasefield_and_derived_plus_erasure_verify_in_lean() {
        // 2-stage: Erasure + PhaseField (no DerivedState)
        let ef_spec = r#"---- MODULE Compose ----
EXTENDS Naturals
CONSTANT Server
VARIABLES state, payload, log
Init == state = [s \in Server |-> "IDLE"] /\ payload = [s \in Server |-> 0] /\ log = 0
Start(s) == state[s] = "IDLE" /\ state' = [state EXCEPT ![s] = "BUSY"] /\ payload' = [payload EXCEPT ![s] = 1] /\ log' = log
Done(s) == state[s] = "BUSY" /\ state' = [state EXCEPT ![s] = "IDLE"] /\ UNCHANGED payload /\ log' = 1 - log
Next == (\E s \in Server : Start(s)) \/ (\E s \in Server : Done(s))
Inv == \A s \in Server : state[s] = "BUSY" => payload[s] \in {0, 1}
===="#;
        let (_d1, p1, c1, i1, n1, inv1) = load_spec(ef_spec, "CONSTANT Server = {s1, s2}\n");
        let ak: BTreeSet<Arc<str>> = ["s1", "s2"].into_iter().map(Arc::from).collect();
        let res1 =
            sequential_projection_with_spec_avoiding_keys(&p1, &c1, &i1, &n1, CheckSpec::invariants_only(&inv1), &ak, &BTreeSet::new())
                .expect("Erasure + PhaseField should compose");
        assert!(!res1.has_derived && res1.has_erasure && res1.has_field);
        verify_lean_if_available(&res1.projection.certificate.lean, "ef-seq-proj");

        let groups = [SymGroup::model(vec!["s1".into(), "s2".into()])];
        let sym1 = symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
            &p1,
            &c1,
            &i1,
            &n1,
            CheckSpec::invariants_only(&inv1),
            &groups,
            &res1.projection.view,
            None,
        )
        .expect("Erasure + PhaseField + Symmetry should certify");
        assert_eq!(sym1.kind, ProofCertKind::SequentialSymmetry);
        verify_lean_if_available(&sym1.certificate, "ef-seq-sym");
    }

    #[test]
    fn derived_planner_folds_leading_identities_before_short_circuit_and_refuses_partial_prefix() {
        let and_spec = r#"---- MODULE Compose ----
VARIABLES a, b, c, cache
Init == a = TRUE /\ b = FALSE /\ c \in {TRUE, FALSE} /\ cache = <<FALSE>>
Next == a' = ~a /\ b' = ~b /\ c' = ~c /\ cache' = <<a' /\ b' /\ c'>>
Inv == cache = <<a /\ b /\ c>>
===="#;
        let (_d1, p1, c1, i1, n1, inv1) = load_spec(and_spec, "");
        let res_and = sequential_projection_with_spec_avoiding_keys(
            &p1,
            &c1,
            &i1,
            &n1,
            CheckSpec::invariants_only(&inv1),
            &BTreeSet::new(),
            &BTreeSet::new(),
        )
        .expect("AND with leading TRUE before FALSE should select derived-state-projection");
        assert!(res_and.has_derived && !res_and.has_erasure && !res_and.has_field);
        assert_eq!(res_and.rule_name(), "derived-state-projection");

        let or_spec = r#"---- MODULE Compose ----
VARIABLES a, b, c, cache
Init == a = FALSE /\ b = TRUE /\ c \in {TRUE, FALSE} /\ cache = <<TRUE>>
Next == a' = ~a /\ b' = ~b /\ c' = ~c /\ cache' = <<a' \/ b' \/ c'>>
Inv == cache = <<a \/ b \/ c>>
===="#;
        let (_d2, p2, c2, i2, n2, inv2) = load_spec(or_spec, "");
        let res_or = sequential_projection_with_spec_avoiding_keys(
            &p2,
            &c2,
            &i2,
            &n2,
            CheckSpec::invariants_only(&inv2),
            &BTreeSet::new(),
            &BTreeSet::new(),
        )
        .expect("OR with leading FALSE before TRUE should select derived-state-projection");
        assert!(res_or.has_derived && !res_or.has_erasure && !res_or.has_field);
        assert_eq!(res_or.rule_name(), "derived-state-projection");

        // Partial-prefix refusal controls: a potentially partial operand (`m[x]` where
        // `x = 0` is out of domain `{1}`) preceding `FALSE` / `TRUE` must NOT be
        // short-circuited away, so `derived-state-projection` must decline.
        let and_partial = r#"---- MODULE Compose ----
EXTENDS Naturals
VARIABLES a, b, x, m, cache
Init == a = TRUE /\ b = FALSE /\ x \in {0, 1} /\ m \in {[k \in {1} |-> TRUE], [k \in {1} |-> FALSE]} /\ cache = <<FALSE>>
Next == a' = ~a /\ b' = ~b /\ x' = 1 - x /\ m' = [k \in {1} |-> ~m[1]] /\ cache' = <<a' /\ m'[x'] /\ b'>>
Inv == cache = <<a /\ m[x] /\ b>>
===="#;
        let (_d3, p3, c3, i3, n3, inv3) = load_spec(and_partial, "");
        assert!(
            sequential_projection_with_spec_avoiding_keys(
                &p3,
                &c3,
                &i3,
                &n3,
                CheckSpec::invariants_only(&inv3),
                &BTreeSet::new(),
                &BTreeSet::new(),
            )
            .is_none(),
            "AND with partial operand before FALSE must not short-circuit or derive cache"
        );

        let or_partial = r#"---- MODULE Compose ----
EXTENDS Naturals
VARIABLES a, b, x, m, cache
Init == a = FALSE /\ b = TRUE /\ x \in {0, 1} /\ m \in {[k \in {1} |-> TRUE], [k \in {1} |-> FALSE]} /\ cache = <<TRUE>>
Next == a' = ~a /\ b' = ~b /\ x' = 1 - x /\ m' = [k \in {1} |-> ~m[1]] /\ cache' = <<a' \/ m'[x'] \/ b'>>
Inv == cache = <<a \/ m[x] \/ b>>
===="#;
        let (_d4, p4, c4, i4, n4, inv4) = load_spec(or_partial, "");
        assert!(
            sequential_projection_with_spec_avoiding_keys(
                &p4,
                &c4,
                &i4,
                &n4,
                CheckSpec::invariants_only(&inv4),
                &BTreeSet::new(),
                &BTreeSet::new(),
            )
            .is_none(),
            "OR with partial operand before TRUE must not short-circuit or derive cache"
        );
    }
}
