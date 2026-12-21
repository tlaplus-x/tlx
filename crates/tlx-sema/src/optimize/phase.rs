//! Structural state projections: field liveness, sequence length and finite
//! history summaries. These reuse normalized branches and forward domains.
//!
//! The module root keeps the projection entry points and re-exports the
//! supporting items its children import from `super`: check specifications and
//! retained views (`spec`), `.cfg` substitutions and definition-override redirects (`const_subst`), Lean
//! certificate bodies and symmetry dispatch (`cert`), disjunctive branch
//! splitting (`branch`), and shared structural HIR walkers (`hir_util`).

mod age;
mod branch;
mod cert;
mod cfg_override;
mod choose_sym;
mod confluence;
mod const_eval;
mod const_subst;
mod domain;
mod equiv_sym;
mod erasure;
mod fresh_alloc_sym;
mod hir_util;
mod history;
mod keyed;
mod liveness;
mod nonneg;
mod normalize;
mod ordered;
mod sequence;
mod spec;
mod sym_groups;
pub(crate) mod sym_norm;
mod sym_totality;
mod temporal_sym;
mod threshold;

pub use age::{age_projection, age_projection_with_spec};
pub use cert::{
    symmetry_certificate, symmetry_certificate_with_spec, symmetry_certificate_with_typed_groups,
    symmetry_certificate_with_typed_groups_and_layout, symmetry_certificate_with_typed_groups_and_layout_with_oracle,
    symmetry_projection_certificate, symmetry_projection_certificate_with_spec, symmetry_projection_certificate_with_typed_groups,
};
pub use choose_sym::{choose_symmetry_certificate, choose_symmetry_certificate_with_spec, choose_symmetry_certificate_with_typed_groups};
pub use confluence::{
    confluence_reduction, confluence_reduction_avoiding, confluence_subgroup_symmetry_certificate, confluence_symmetry_certificate,
    ConfluenceActionInput, ConfluencePlan,
};
pub use equiv_sym::{
    is_closed_expr, partial_symmetry_certificate_with_spec as partial_equiv_symmetry_certificate_with_spec,
    partial_symmetry_certificate_with_typed_groups_and_layout_with_oracle as partial_equiv_symmetry_certificate_with_typed_groups_and_layout_with_oracle,
    subgroup_symmetry_certificate_with_spec, subgroup_symmetry_certificate_with_spec_and_layout,
    subgroup_symmetry_certificate_with_spec_and_layout_with_oracle, symmetry_certificate as equiv_symmetry_certificate,
    symmetry_certificate_with_spec as equiv_symmetry_certificate_with_spec,
    symmetry_certificate_with_typed_groups as equiv_symmetry_certificate_with_typed_groups,
    symmetry_certificate_with_typed_groups_and_layout as equiv_symmetry_certificate_with_typed_groups_and_layout,
    symmetry_certificate_with_typed_groups_and_layout_with_oracle as equiv_symmetry_certificate_with_typed_groups_and_layout_with_oracle,
    ConstOracle, IntLeafCollector, PosStep, RawConst, MAX_CONST_DEPTH, MAX_CONST_NODES, MAX_SET_CARD,
};
pub use erasure::{unobserved_projection, unobserved_projection_with_spec, unobserved_projection_with_spec_avoiding};
pub use fresh_alloc_sym::{fresh_alloc_subgroup_symmetry_certificate_with_spec, fresh_alloc_symmetry_certificate_with_spec};
pub use hir_util::{classify_extrema_ite, unwrap_tlc_eval, ExtremaKind};
pub use history::{history_projection, history_projection_with_spec};
pub use ordered::{ordered_projection, ordered_projection_with_spec, OrderedHistory, OrderedPlan, OrderedShape};
pub use sequence::{sequence_length_projection, sequence_length_projection_with_spec};
pub use spec::{
    CertifiedSymmetry, CheckSpec, FieldProjection, ProofCertKind, ProofCertificate, ScalarsetLayout, SymGroup, SymGroupKind, SymSubgroup,
    TemporalFairness, TemporalSpec, AUTOSYM_MAX_GROUPS, AUTOSYM_MAX_KEYS, AUTOSYM_MAX_ORDER, SUBGROUP_MAX_ORDER, SUBGROUP_MAX_UNIVERSE,
};
pub use sym_groups::bounded_perm_group_order;
pub use sym_norm::{
    classify_ac_op_body, infer_var_domains, match_rec_fold_let, proves_var_membership, AcOpKind, RecFoldStep, SymNormalizer,
};
pub use sym_totality::{cfg_constants_supported, cfg_constants_supported_with_value_defs};
pub use temporal_sym::{
    temporal_subgroup_symmetry_certificate_with_spec, temporal_subgroup_symmetry_certificate_with_spec_and_layout,
    temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle, temporal_symmetry_certificate_with_spec,
    temporal_symmetry_certificate_with_typed_groups, temporal_symmetry_certificate_with_typed_groups_and_layout,
    temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle,
};

pub use threshold::{threshold_counter_projection, threshold_counter_projection_with_spec};

// Supporting items the `phase` submodules import from `super`.
pub(in crate::optimize::phase) use branch::{
    binding, binding_with_index, branches, branches_positioned, branches_with_hooks, branches_with_if, branches_with_if_positioned,
    mentions_phase_var, split_aliased_branches, unchanged, variable, AliasedBranch, Branch, BranchBindings, BranchSplitHooks,
    ExistsHandling,
};
pub(in crate::optimize::phase) use cert::OpenCert;
pub(in crate::optimize::phase) use cfg_override::{
    cfg_def_redirects, resolve_const_subst_chain, resolve_const_subst_name, resolve_const_subst_target, resolve_override_name,
    CfgOverrideResolver, CfgRedirects, ConstSubstTarget,
};
pub(in crate::optimize::phase) use const_eval::{eval_const_atom, eval_const_exact_set, EvalCtx};
pub(in crate::optimize) use hir_util::flatten_conjuncts;
pub(in crate::optimize::phase) use hir_util::{
    atom_nat, collect_unchanged_excluding, collect_unchanged_vars, compute_dag_ranks, def_body, def_is_recursive, expr_alpha_eq,
    expr_alpha_eq_with_bindings, expr_alpha_eq_with_locals, expr_structurally_eq, max_local, mentions_any_local, mentions_any_var,
    mentions_free_local, mentions_local, mentions_prime_or_unchanged, mentions_var, mentions_var_where, mentions_vars, next_fresh_local,
    ordinary_unchanged, subst_primed_var, try_subst_at_bounded, try_subst_local, try_subst_locals, MAX_SUBST_DEPTH,
};
pub(in crate::optimize::phase) use nonneg::{
    detect_nat_counter_vars, guards_imply_ge, guards_imply_upper_bound, is_inductively_nonneg, is_scalar_add_sub,
};
pub(in crate::optimize::phase) use spec::{model_groups, parse_retained_view, ObsBundle, OwnedCheckSpec};

use std::collections::BTreeSet;
use std::sync::Arc;

use tlx_front::cfg::Config;

use crate::hir::{Expr, ExprKind, Span, VarId};
use crate::Program;

use domain::Domains;

/// Derive one field projection. An unknown transfer, observation, effect or
/// exhausted analysis budget cannot authorize dropping information. The caller
/// supplies all observations, excludes overrides and liveness, and checks
/// equivariance before composing the result with symmetry.
pub fn phase_projection(program: &Program, cfg: &Config, init: &Expr, next: &Expr, observations: &[Expr]) -> Option<FieldProjection> {
    phase_projection_with_spec(program, cfg, init, next, CheckSpec::invariants_only(observations))
}

/// Derive one field projection covering invariants, state constraints, and init properties.
pub fn phase_projection_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
) -> Option<FieldProjection> {
    phase_projection_with_spec_avoiding(program, cfg, init, next, spec, &BTreeSet::new())
}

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
    if !cfg_constants_supported(program, cfg) {
        return None;
    }
    let mut expand = normalize::Normalizer::with_config(program, cfg);
    let init_norm = expand.root(init)?;
    let next_norm = expand.root(next)?;
    let init_pos = branches_with_if_positioned(&init_norm).or_else(|| branches_positioned(&init_norm))?;
    let step_pos = branches_with_if_positioned(&next_norm).or_else(|| branches_positioned(&next_norm))?;
    let initial: Vec<Branch> = init_pos.iter().map(|(b, _)| b.clone()).collect();
    let steps: Vec<Branch> = step_pos.iter().map(|(b, _)| b.clone()).collect();
    let norm = spec.try_map(|e| expand.root(e))?;
    let norm_spec = norm.as_spec();
    let domains = Domains::infer(program, cfg, &initial, &steps)?;
    let avoid = (!avoid_keys.is_empty()).then_some(avoid_keys);
    let mut best: Option<(FieldProjection, Option<OpenCert>)> = None;
    for (control, phases, keys) in liveness::control_candidates(&domains, init.span) {
        if let Some((projection, cert)) =
            liveness::derive(program, &domains, control, phases, keys, (&initial, &step_pos), norm_spec, avoid)
        {
            // A Boolean flag can be a valid but unhelpful control field.
            // Prefer certified candidates, then more forgotten fields;
            // the proof is independent of this selection heuristic.
            if best
                .as_ref()
                .is_none_or(|(old, old_cert)| (cert.is_some(), projection.fields.len()) > (old_cert.is_some(), old.fields.len()))
            {
                best = Some((projection, cert));
            }
        }
    }
    let (mut p, cert) = best?;
    if spec.is_constrained() && !sym_totality::check_projection_observations_total(program, cfg, init, next, spec) {
        return None;
    }
    if let Some(c) = cert {
        p.certificate = Some(expand.attach_const_subst(c)?);
        p.cert_kind = Some(ProofCertKind::PhaseField);
    }
    Some(p)
}

/// Certify a declared tuple `VIEW`, described by the exact retained variable
/// list its cfg-aware resolver produced, composed with a disjoint product of
/// full permutation groups. A `VIEW` that retains every state variable uses
/// the plain symmetry certificate (the view is a bijection on states); one
/// that omits variables composes unobserved-variable erasure
/// (`ErasedKeyedCertificate` / `ErasedEquivCertificate`) with the orbit
/// quotient over the exact retained tuple. Fails closed on an empty list, a
/// repeated variable, an out-of-range variable, or an omitted variable that is
/// not certified erasable by the shared erasure walkers.
#[allow(clippy::too_many_arguments)] // mirrors the certificate dispatch signatures; `span` only locates the flat view
pub fn symmetry_view_certificate_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[Vec<String>],
    retained: &[VarId],
    span: Span,
) -> Option<String> {
    let typed = model_groups(groups);
    symmetry_view_certificate_with_typed_groups(program, cfg, init, next, spec, &typed, retained, span).map(|c| c.lean)
}

/// Typed-group counterpart of [`symmetry_view_certificate_with_spec`]. Both
/// full-retention views and views omitting variables support typed `Model` and
/// opaque `Str` scalarset groups.
#[allow(clippy::too_many_arguments)]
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
        return symmetry_certificate_with_typed_groups_and_layout(program, cfg, init, next, spec, groups)
            .map(|c| ProofCertificate::new(c.kind, c.certificate));
    }
    let flat = Expr::new(ExprKind::Tuple(retained.iter().map(|&v| Expr::new(ExprKind::Var(v), span)).collect()), span);
    symmetry_projection_certificate_with_typed_groups(program, cfg, init, next, spec, groups, &flat)
}
