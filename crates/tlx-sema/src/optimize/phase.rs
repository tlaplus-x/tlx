//! Structural state projections: field liveness, sequence length and finite
//! history summaries. These reuse normalized branches and forward domains.
//!
//! The module root keeps the projection entry points and re-exports the
//! supporting items its children import from `super`: check specifications and
//! retained views (`spec`), `.cfg` substitutions and definition-override redirects (`const_subst`), Lean
//! certificate bodies and symmetry dispatch (`cert`), disjunctive branch
//! splitting (`branch`), multi-dimensional action dependency analysis
//! (`action_dep`), and shared structural HIR walkers (`hir_util`).

pub(in crate::optimize::phase) mod action_dep;
mod age;
mod branch;
pub(in crate::optimize) mod cert;
mod cfg_override;
mod choose_sym;
mod compose;
mod confluence;
mod const_eval;
mod const_fold;
mod const_subst;
mod derived;
mod domain;
mod equiv_sym;
mod erasure;
mod fresh_alloc_sym;
mod hir_util;
mod history;
mod liveness;
mod msg_count;
mod nonneg;
mod ordered;
mod por;
mod sequence;
mod spec;
mod sweepline;
pub(crate) mod sym_norm;
mod sym_totality;
mod temporal_sym;
mod temporal_util;
mod threshold;

pub use age::age_projection_with_spec;
pub use cert::{
    symmetry_certificate_with_typed_groups_and_layout_with_oracle, symmetry_projection_certificate_with_typed_groups,
    symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle,
    temporal_symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle,
};
pub use choose_sym::choose_symmetry_certificate_with_typed_groups;
pub use compose::{sequential_projection_with_spec_avoiding_keys, SequentialProjectionResult};
pub use confluence::{
    confluence_reduction_avoiding, confluence_subgroup_symmetry_certificate, confluence_symmetry_certificate, ConfluenceActionInput,
};
pub use derived::derived_projection_with_spec_avoiding;
pub use equiv_sym::{
    is_closed_expr,
    partial_symmetry_certificate_with_typed_groups_and_layout_with_oracle as partial_equiv_symmetry_certificate_with_typed_groups_and_layout_with_oracle,
    subgroup_symmetry_certificate_with_spec_and_layout_with_oracle, ConstOracle, IntLeafCollector, PosStep, RawConst, MAX_CONST_DEPTH,
    MAX_CONST_NODES, MAX_SET_CARD,
};
pub use erasure::{
    parse_projected_record_view_item, unobserved_projection_with_spec_avoiding, unobserved_temporal_projection_with_spec_avoiding,
    ParsedRecordView,
};
pub use fresh_alloc_sym::{fresh_alloc_subgroup_symmetry_certificate_with_spec, fresh_alloc_symmetry_certificate_with_spec};
pub use hir_util::unwrap_tlc_eval;
pub use history::history_projection_with_spec;
pub use msg_count::{message_count_projection_with_spec, message_count_temporal_projection_with_spec};
pub use ordered::{ordered_projection_with_spec, OrderedHistory, OrderedPlan, OrderedShape};
pub use por::{synthesize_por_plan, PorCmpOp, PorGuardAtom, PorGuardPred, PorPlan, PorSlotStep, MAX_POR_ACTIONS};
pub use sequence::sequence_length_projection_with_spec;
pub use spec::{
    bounded_perm_group_order, CertifiedSymmetry, CheckSpec, FieldProjection, ProofCertKind, ProofCertificate, ScalarsetLayout, SymGroup,
    SymGroupKind, SymSubgroup, TemporalFairness, TemporalSpec, AUTOSYM_MAX_GROUPS, AUTOSYM_MAX_KEYS, AUTOSYM_MAX_ORDER, SUBGROUP_MAX_ORDER,
    SUBGROUP_MAX_UNIVERSE,
};
pub use sweepline::{synthesize_progress_plan, ProgressPlan, ProgressTerm, SweepLineFilter, SweepLinePlan, SweepLineSymContext};
pub use sym_norm::{classify_ac_op_body, match_rec_fold_let, SymNormalizer};
pub use sym_totality::{cfg_constants_supported, cfg_constants_supported_with_value_defs};
pub use temporal_sym::{
    partial_temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle,
    partial_temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle,
    temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle,
    temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle,
};

pub use threshold::threshold_counter_projection_with_spec;

// Supporting items the `phase` submodules import from `super`.
pub(in crate::optimize::phase) use branch::{
    binding, binding_with_index, branches, branches_positioned, branches_with_hooks, branches_with_if, branches_with_if_positioned,
    collect_phase_vars, is_short_circuit_hoist_barrier, is_state_modal_barrier, map_hoist_children_guarded, mentions_phase_var,
    scan_unique_branch_binding, split_aliased_branches, unchanged, variable, visit_except_hoist_children, AliasedBranch, Branch,
    BranchBindings, BranchSplitHooks, ExceptChild, ExceptPos, ExistsHandling, ReversedEqPolicy, UniqueBranchBinding,
};
pub(in crate::optimize::phase) use cert::OpenCert;
pub(in crate::optimize::phase) use cfg_override::{
    cfg_def_redirects, resolve_const_subst_chain, resolve_const_subst_name, resolve_const_subst_target, resolve_override_name,
    CfgOverrideResolver, CfgRedirects, ConstSubstTarget,
};
pub(in crate::optimize::phase) use const_eval::{eval_const_atom, eval_const_exact_set, EvalCtx};
pub(in crate::optimize::phase) use const_fold::simplify_pure_const_with;
pub(in crate::optimize) use hir_util::flatten_conjuncts;
pub(in crate::optimize::phase) use hir_util::{
    atom_nat, collect_free_locals, collect_unchanged_excluding, collect_unchanged_vars, compute_dag_ranks, def_body, def_is_recursive,
    expr_alpha_eq, expr_alpha_eq_with_bindings, expr_alpha_eq_with_locals, expr_has_choose, expr_structurally_eq, max_local,
    mentions_any_local, mentions_any_var, mentions_free_local, mentions_local, mentions_prime_or_unchanged, mentions_var,
    mentions_var_where, mentions_vars, next_fresh_local, ordinary_unchanged, peel_projection_spine, subst_primed_var, try_subst_at_bounded,
    try_subst_at_bounded_tracked, try_subst_local, try_subst_locals, ProjStep, ProjectionPolicy, MAX_SUBST_DEPTH,
};
pub(in crate::optimize::phase) use nonneg::{
    detect_nat_counter_vars, guards_imply_ge_matching, guards_imply_upper_bound_matching, is_inductively_nonneg, is_scalar_add_sub_matching,
};
pub(in crate::optimize::phase) use spec::{ObsBundle, OwnedCheckSpec};
pub(in crate::optimize) use sym_norm::block_non_target;

use std::collections::BTreeSet;
use std::sync::Arc;

use tlx_front::cfg::Config;

use crate::hir::{Expr, ExprKind, Span, VarId};
use crate::Program;

use domain::Domains;

/// Derive one field projection while avoiding any model or opaque string key in
/// `avoid_keys` as a dead-field sentinel, so the resulting `VIEW` remains
/// equivariant under permutations moving `avoid_keys`.
pub fn phase_projection_with_spec_avoiding(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    avoid_keys: &BTreeSet<Arc<str>>,
) -> Option<FieldProjection> {
    phase_projection_with_spec_avoiding_keys(program, cfg, init, next, spec, avoid_keys, &BTreeSet::new())
}

pub fn phase_projection_with_spec_avoiding_keys(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    avoid_keys: &BTreeSet<Arc<str>>,
    avoid_ints: &BTreeSet<i32>,
) -> Option<FieldProjection> {
    if !cfg_constants_supported(program, cfg) {
        return None;
    }
    let mut expand = SymNormalizer::for_phase_with_config(program, cfg);
    let init_norm = expand.normalize(init)?;
    let next_norm = expand.normalize(next)?;
    let init_pos = branches_with_if_positioned(&init_norm).or_else(|| branches_positioned(&init_norm))?;
    let step_pos = branches_with_if_positioned(&next_norm).or_else(|| branches_positioned(&next_norm))?;
    let initial: Vec<Branch> = init_pos.iter().map(|(b, _)| b.clone()).collect();
    let steps: Vec<Branch> = step_pos.iter().map(|(b, _)| b.clone()).collect();
    let norm = spec.try_map(|e| expand.normalize(e))?;
    let norm_spec = norm.as_spec();
    let domains = Domains::infer(program, cfg, &initial, &steps)?;
    let avoid = (!avoid_keys.is_empty()).then_some(avoid_keys);
    let avoid_int = (!avoid_ints.is_empty()).then_some(avoid_ints);
    let mut best: Option<(Expr, Vec<String>, OpenCert)> = None;
    for (control, phases, keys) in liveness::control_candidates(&domains, init.span) {
        if let Some((view, fields, cert)) =
            liveness::derive(program, &domains, control, phases, keys, (&initial, &step_pos), norm_spec, avoid, avoid_int)
        {
            // A Boolean flag can be a valid but unhelpful control field.
            // Prefer more forgotten fields; the proof is independent of this
            // selection heuristic.
            if best.as_ref().is_none_or(|(_, old_fields, _)| fields.len() > old_fields.len()) {
                best = Some((view, fields, cert));
            }
        }
    }
    let (view, fields, cert) = best?;
    if spec.is_constrained() && !sym_totality::check_projection_observations_total(program, cfg, init, next, spec) {
        return None;
    }
    let certificate = ProofCertificate::new(ProofCertKind::PhaseField, expand.attach_const_subst(cert)?);
    Some(FieldProjection { ordered: None, view, fields, certificate, mathematical_counter_arithmetic: false, view_layout: None })
}

/// Certify a declared tuple `VIEW`, described by the exact retained variable
/// list its cfg-aware resolver produced, composed with a disjoint product of
/// typed `Model` and opaque `Str` full permutation groups. A `VIEW` that retains
/// every state variable uses the plain symmetry certificate (the view is a
/// bijection on states); one that omits variables composes unobserved-variable
/// erasure (`ErasedEquivCertificate`) with the orbit quotient over the exact
/// retained tuple. Fails closed on an empty list, a repeated variable, an
/// out-of-range variable, or an omitted variable that is not certified erasable
/// by the shared erasure walkers.
#[allow(clippy::too_many_arguments)] // mirrors the certificate dispatch signatures; `span` only locates the flat view
pub fn symmetry_view_certificate_with_typed_groups(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    retained: &[VarId],
    span: Span,
) -> Option<ProofCertificate> {
    let unique =
        !retained.is_empty() && retained.iter().enumerate().all(|(i, v)| v.idx() < program.vars.len() && !retained[..i].contains(v));
    if !unique {
        return None;
    }
    if retained.len() == program.vars.len() {
        return symmetry_certificate_with_typed_groups_and_layout_with_oracle(program, cfg, init, next, spec, groups, None)
            .map(|c| ProofCertificate::new(c.kind, c.certificate));
    }
    let flat = Expr::new(ExprKind::Tuple(retained.iter().map(|&v| Expr::new(ExprKind::Var(v), span)).collect()), span);
    symmetry_projection_certificate_with_typed_groups(program, cfg, init, next, spec, groups, &flat)
}
