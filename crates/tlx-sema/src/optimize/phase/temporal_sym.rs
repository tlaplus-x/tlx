//! Emerson–Sistla equivariant temporal symmetry certificate emitter.
//!
//! Reuses `SymNormalizer`, `TotalityChecker`, `equiv_sym::lower::LowerCtx`,
//! `ConstOracle`, and `OpenCert` to certify full-product (`GeneratedTemporalSymmetry`)
//! and constant-stabilizing subgroup (`GeneratedTemporalSubgroupSymmetry`) temporal
//! symmetry over `OrbitQuotient.lean` + `TemporalSymCertificate.lean`.

use std::fmt::Write;

use tlx_front::cfg::Config;

use super::equiv_sym::{
    collect_const_bindings, ir::FormId, lower::LowerCtx, lower_safety_forms, output as equiv_out, sort_check, validate_subgroup,
    validate_typed_groups, ConstOracle, GroupInfo, GroupMask, MovedKeys,
};
use super::spec::{CertifiedSymmetry, CheckSpec, OwnedTemporalSpec, ScalarsetLayout, SymGroup, SymGroupKind, SymSubgroup, TemporalSpec};
use super::sym_norm::SymNormalizer;
use super::sym_totality::{self, CheckEnv, TotalityChecker};
use super::{expr_alpha_eq, OpenCert};
use crate::builtins::Builtin as B;
use crate::hir::{Expr, ExprKind};
use crate::optimize::lean::literal;
use crate::Program;

/// Lowered temporal atoms and fairness obligations stored as shared `RuleIr`
/// [`FormId`]s so sort checking and Lean rendering consume one representation.
struct LoweredTemporal {
    state_atoms: Vec<LoweredStateAtom>,
    action_atoms: Vec<FormId>,
    fairness: Vec<LoweredFair>,
}

enum LoweredStateAtom {
    Pred(FormId),
    Enabled(FormId),
}

impl LoweredStateAtom {
    fn form_id(&self) -> FormId {
        match self {
            Self::Pred(id) | Self::Enabled(id) => *id,
        }
    }

    fn render_lean(&self, ctx: &mut LowerCtx<'_>) -> Option<String> {
        match self {
            Self::Pred(id) => Some(format!("(StateAtomForm.pred {})", ctx.render_form_committed(*id)?)),
            Self::Enabled(id) => Some(format!("(StateAtomForm.enabled {})", ctx.render_form_committed(*id)?)),
        }
    }
}

enum LoweredFairEnabled {
    GraphStep,
    RawAction,
    RawOther(FormId),
    StatePred(FormId),
}

impl LoweredFairEnabled {
    fn form_id(&self) -> Option<FormId> {
        match self {
            Self::GraphStep | Self::RawAction => None,
            Self::RawOther(id) | Self::StatePred(id) => Some(*id),
        }
    }

    fn render_lean(&self, ctx: &mut LowerCtx<'_>) -> Option<String> {
        match self {
            Self::GraphStep => Some("FairEnabledForm.graphStep".to_string()),
            Self::RawAction => Some("FairEnabledForm.rawAction".to_string()),
            Self::RawOther(id) => Some(format!("(FairEnabledForm.rawOther {})", ctx.render_form_committed(*id)?)),
            Self::StatePred(id) => Some(format!("(FairEnabledForm.statePred {})", ctx.render_form_committed(*id)?)),
        }
    }
}

struct LoweredFair {
    strong: bool,
    step_form: FormId,
    enabled_form: LoweredFairEnabled,
}

impl LoweredTemporal {
    fn extra_form_ids(&self) -> Vec<FormId> {
        let mut out = Vec::with_capacity(self.state_atoms.len() + self.action_atoms.len() + self.fairness.len() * 2);
        out.extend(self.state_atoms.iter().map(LoweredStateAtom::form_id));
        out.extend(self.action_atoms.iter().copied());
        for fair in &self.fairness {
            out.push(fair.step_form);
            if let Some(id) = fair.enabled_form.form_id() {
                out.push(id);
            }
        }
        out
    }

    fn render_lean(&self, ctx: &mut LowerCtx<'_>) -> Option<RenderedTemporal> {
        let state_atoms = self.state_atoms.iter().map(|sa| sa.render_lean(ctx)).collect::<Option<Vec<_>>>()?;
        let action_atoms = self.action_atoms.iter().map(|&id| ctx.render_form_committed(id)).collect::<Option<Vec<_>>>()?;
        let fairness = self
            .fairness
            .iter()
            .map(|f| {
                let step = ctx.render_form_committed(f.step_form)?;
                let enabled = f.enabled_form.render_lean(ctx)?;
                Some(format!("{{ strong := {}, stepForm := {step}, enabledForm := {enabled} }}", f.strong))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(RenderedTemporal { state_atoms, action_atoms, fairness })
    }
}

struct RenderedTemporal {
    state_atoms: Vec<String>,
    action_atoms: Vec<String>,
    fairness: Vec<String>,
}

/// Generate a connected `GeneratedTemporalSymmetry` Lean certificate covering
/// safety, admission constraints, temporal state/action atoms, individual
/// `WF`/`SF` obligations, and finite-orbit lasso lifting for `Model`, opaque
/// `Str`, and sort-separated `Int` scalarset groups, using `oracle` when
/// provided to evaluate closed constant subexpressions via `tlx-eval`.
#[allow(clippy::too_many_arguments)] // mirrors equiv_sym oracle entrypoint + temporal spec
pub fn temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    groups: &[SymGroup],
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    let (groups, all_keys) = validate_typed_groups(groups)?;
    certify_temporal_core(program, cfg, init, next, spec, temporal, &groups, &all_keys, None, oracle, false)
}

/// Generate a connected `GeneratedTemporalSubgroupSymmetry` Lean certificate for
/// a constant-stabilizing permutation subgroup up to [`super::SUBGROUP_MAX_ORDER`],
/// returning per-variable [`ScalarsetLayout`]s whenever any `SymGroupKind::Int`
/// group is present and using `oracle` when provided to evaluate closed constant
/// subexpressions via `tlx-eval`.
#[allow(clippy::too_many_arguments)] // mirrors subgroup oracle entrypoint + temporal spec
pub fn temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    subgroup: &SymSubgroup,
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    let (groups, all_keys, generators) = validate_subgroup(subgroup)?;
    certify_temporal_core(program, cfg, init, next, spec, temporal, &groups, &all_keys, Some(&generators), oracle, false)
}

/// Error-equivariant (`PartialTemporalSymRule`) full-product temporal symmetry
/// certificate (`GeneratedPartialTemporalSymmetry`) for specs with provably
/// error-equivariant partial operations (such as unchecked integer arithmetic or
/// partial record/function lookups under inductive invariants).
#[allow(clippy::too_many_arguments)] // mirrors equiv_sym oracle entrypoint + temporal spec
pub fn partial_temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    groups: &[SymGroup],
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    let (groups, all_keys) = validate_typed_groups(groups)?;
    certify_temporal_core(program, cfg, init, next, spec, temporal, &groups, &all_keys, None, oracle, true)
}

/// Error-equivariant (`PartialTemporalSymRule`) constant-stabilizing subgroup
/// temporal symmetry certificate (`GeneratedPartialTemporalSubgroupSymmetry`).
#[allow(clippy::too_many_arguments)] // mirrors subgroup oracle entrypoint + temporal spec
pub fn partial_temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    subgroup: &SymSubgroup,
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    let (groups, all_keys, generators) = validate_subgroup(subgroup)?;
    certify_temporal_core(program, cfg, init, next, spec, temporal, &groups, &all_keys, Some(&generators), oracle, true)
}

#[allow(clippy::too_many_arguments)]
fn certify_temporal_core(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    generators: Option<&[Vec<Vec<usize>>]>,
    oracle: Option<&dyn ConstOracle>,
    partial: bool,
) -> Option<CertifiedSymmetry> {
    let const_bindings = collect_const_bindings(program, cfg)?;
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    norm.install_int_source_defs(groups, &const_bindings, oracle)?;
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize_with_current_state(next)?;
    let owned_spec = spec.try_map(|e| norm.normalize_with_current_state(e))?;
    let norm_spec = owned_spec.as_spec();
    let owned_temporal = temporal.try_map(|e| norm.normalize_with_current_state(e))?;

    let const_info = sym_totality::collect_const_info(program, cfg);
    let totality = TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
        program,
        groups,
        all_keys,
        const_info,
        &init_norm,
        &next_norm,
        None,
        norm.rec_ops.clone(),
        generators,
        oracle,
    );
    let init_plan = if partial {
        let plan = totality.check_all_error_equiv_with_spec(&init_norm, &next_norm, norm_spec, &[])?;
        if !check_temporal_totality(&totality, &next_norm, &owned_temporal, true) {
            return None;
        }
        Some(plan)
    } else {
        if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &[])
            || !check_temporal_totality(&totality, &next_norm, &owned_temporal, false)
        {
            return None;
        }
        None
    };

    let has_int = groups.iter().any(|g| g.kind == SymGroupKind::Int);
    let var_layouts: Option<Vec<ScalarsetLayout>> = if has_int { Some(totality.extract_var_layouts()?) } else { None };

    let mut ctx = match generators {
        Some(gens) => LowerCtx::for_subgroup(program, groups, all_keys, &const_bindings, &totality, gens, oracle),
        None => LowerCtx::new_with_oracle(program, groups, all_keys, &const_bindings, &totality, oracle),
    };
    if let Some(plan) = init_plan {
        ctx.enable_partial_mode(plan);
    }
    let form_ids = lower_safety_forms(&mut ctx, &init_norm, &next_norm, norm_spec)?;
    let lowered_temporal = lower_temporal(&mut ctx, &next_norm, &owned_temporal, partial)?;

    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    let open = render_temporal(program, groups, generators, &mut ctx, init, &form_ids, &lowered_temporal, var_layouts.as_deref(), partial)?;
    let cert = norm.attach_const_subst(open)?;
    let kind = match (partial, generators.is_some()) {
        (false, false) => super::ProofCertKind::TemporalSymmetry,
        (false, true) => super::ProofCertKind::TemporalSubgroupSymmetry,
        (true, false) => super::ProofCertKind::PartialTemporalSymmetry,
        (true, true) => super::ProofCertKind::PartialTemporalSubgroupSymmetry,
    };
    Some(CertifiedSymmetry { kind, certificate: cert, var_layouts, view_layout: None })
}

fn unwrap_enabled(e: &Expr) -> Option<&Expr> {
    match &*e.kind {
        ExprKind::Builtin { op: B::Enabled, args } if args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

fn action_covered_by_next(action: &Expr, next_norm: &Expr) -> bool {
    if expr_alpha_eq(action, next_norm) {
        return true;
    }
    match &*next_norm.kind {
        ExprKind::Or(arms) => arms.iter().any(|arm| action_covered_by_next(action, arm)),
        // In `(A_1 \/ ... \/ A_k) /\ P_primed`, the leading conjunct is evaluated
        // unconditionally on every `Next(s)` call, so every disjunct inside it is
        // covered by `stepErr s`.
        ExprKind::And(cs) if !cs.is_empty() => action_covered_by_next(action, &cs[0]),
        _ => false,
    }
}

fn expr_mentions_prime(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Builtin { op: B::Prime | B::Unchanged, .. } => true,
        _ => {
            let mut found = false;
            crate::visit::children(e, &mut |c| {
                if !found && expr_mentions_prime(c) {
                    found = true;
                }
            });
            found
        }
    }
}

/// True iff `e` has at most one deterministic successor witness per state (no
/// `Or`, no `BoxAction`, no quantifiers, no non-deterministic primed `v' \in S`
/// / `v' \subseteq S`), so short-circuiting `Interp::enabled(e)` evaluates in
/// the exact same order and raises the exact same errors as
/// `PartialTemporalSymCertificate.evalActionP`.
fn is_deterministic_enabled_action(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::AngleAction { action, .. } => is_deterministic_enabled_action(action),
        ExprKind::And(es) => es.iter().all(is_deterministic_enabled_action),
        ExprKind::If { cond, then, els } => {
            !expr_mentions_prime(cond) && is_deterministic_enabled_action(then) && is_deterministic_enabled_action(els)
        }
        ExprKind::Case { arms, other } => {
            arms.iter().all(|(c, b)| !expr_mentions_prime(c) && is_deterministic_enabled_action(b))
                && other.as_ref().is_some_and(is_deterministic_enabled_action)
        }
        ExprKind::Builtin { op: B::Implies, args } if args.len() == 2 => {
            !expr_mentions_prime(&args[0]) && is_deterministic_enabled_action(&args[1])
        }
        ExprKind::Or(_) | ExprKind::BoxAction { .. } | ExprKind::Quant { .. } | ExprKind::Let { .. } => false,
        ExprKind::Builtin { op: B::In | B::SubsetEq, args } if !args.is_empty() && expr_mentions_prime(&args[0]) => false,
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => !expr_mentions_prime(e) || super::variable(&args[0], true).is_some(),
        ExprKind::Builtin { op: B::Unchanged, .. } => true,
        _ => !expr_mentions_prime(e),
    }
}

/// Whether `ENABLED(inner)` may use partial-error mode (`partial_key_free = true`):
/// `Interp::enabled` stops at the first witness, so non-total actions are safe
/// only when either (a) the action is deterministic single-branch (at most one
/// witness, matching `evalActionP` exactly), or (b) this is a fairness-only
/// `ENABLED` (never evaluated in `PROPERTY` tableaux) whose unwrapped action is
/// covered by exhaustive `Next` enumeration (so `¬ stepErr s` rules out errors
/// on every witness of the body, while `check_enabled_action_with_mode` still
/// enforces strict totality on any `<<A>>_sub` subscript and its comparison).
/// Otherwise strict totality (`false`) is required.
fn enabled_allows_partial(inner: &Expr, next_norm: &Expr, is_fair_only: bool, partial: bool) -> bool {
    if !partial {
        return false;
    }
    if is_deterministic_enabled_action(inner) {
        return true;
    }
    if is_fair_only {
        let body = match &*inner.kind {
            ExprKind::AngleAction { action, .. } => action,
            _ => inner,
        };
        return action_covered_by_next(body, next_norm);
    }
    false
}

pub(in crate::optimize::phase) fn check_temporal_totality(
    totality: &TotalityChecker<'_>,
    next_norm: &Expr,
    temporal: &OwnedTemporalSpec,
    partial: bool,
) -> bool {
    let obs_env = if partial { CheckEnv::partial_default() } else { CheckEnv::default() };
    for sa in &temporal.state_atoms {
        let ok = match unwrap_enabled(sa) {
            Some(inner) => totality.check_enabled_action_with_mode(inner, enabled_allows_partial(inner, next_norm, false, partial)),
            None => totality.check_form_total(sa, false, false, &obs_env),
        };
        if !ok {
            return false;
        }
    }
    let check_action_atom = |e: &Expr| -> bool {
        if totality.check_form_total(e, true, false, &obs_env) {
            return true;
        }
        if partial {
            let inner = match &*e.kind {
                ExprKind::AngleAction { action, .. } => action,
                _ => e,
            };
            return action_covered_by_next(inner, next_norm) && totality.check_enabled_action_with_mode(e, true);
        }
        false
    };
    for aa in &temporal.action_atoms {
        if !check_action_atom(aa) {
            return false;
        }
    }
    for fair in &temporal.fairness {
        if !check_action_atom(&fair.step) {
            return false;
        }
        if let Some(ep) = &fair.enabled_pred {
            let ok = match unwrap_enabled(ep) {
                Some(inner) => totality.check_enabled_action_with_mode(inner, enabled_allows_partial(inner, next_norm, true, partial)),
                None => totality.check_form_total(ep, false, false, &obs_env),
            };
            if !ok {
                return false;
            }
        }
    }
    true
}

fn lower_temporal(ctx: &mut LowerCtx<'_>, next_norm: &Expr, temporal: &OwnedTemporalSpec, partial: bool) -> Option<LoweredTemporal> {
    let mut state_atoms = Vec::with_capacity(temporal.state_atoms.len());
    for sa in &temporal.state_atoms {
        let lowered = match unwrap_enabled(sa) {
            Some(inner) => {
                let allow_partial = enabled_allows_partial(inner, next_norm, false, partial);
                let id = ctx.lower_enabled_ir(inner, allow_partial)?;
                LoweredStateAtom::Enabled(id)
            }
            None => LoweredStateAtom::Pred(ctx.lower_form_ir(sa, false)?),
        };
        state_atoms.push(lowered);
    }

    let is_covered = |e: &Expr| -> bool {
        let inner = match &*e.kind {
            ExprKind::AngleAction { action, .. } => action,
            _ => e,
        };
        action_covered_by_next(inner, next_norm)
    };

    let mut action_atoms = Vec::with_capacity(temporal.action_atoms.len());
    for aa in &temporal.action_atoms {
        let id = if partial { ctx.lower_liveness_action_atom_ir(aa, is_covered(aa))? } else { ctx.lower_action_pred_ir(aa)? };
        action_atoms.push(id);
    }

    let mut fairness = Vec::with_capacity(temporal.fairness.len());
    for fair in &temporal.fairness {
        let step_form = if partial {
            ctx.lower_liveness_action_atom_ir(&fair.step, is_covered(&fair.step))?
        } else {
            ctx.lower_action_pred_ir(&fair.step)?
        };
        let enabled_form = match &fair.enabled_pred {
            None => LoweredFairEnabled::GraphStep,
            Some(ep) => match unwrap_enabled(ep) {
                Some(inner) if !partial && expr_alpha_eq(inner, &fair.step) => LoweredFairEnabled::RawAction,
                Some(inner) => {
                    let allow_partial = enabled_allows_partial(inner, next_norm, true, partial);
                    let id = ctx.lower_enabled_ir(inner, allow_partial)?;
                    LoweredFairEnabled::RawOther(id)
                }
                None => LoweredFairEnabled::StatePred(ctx.lower_form_ir(ep, false)?),
            },
        };
        fairness.push(LoweredFair { strong: fair.strong, step_form, enabled_form });
    }

    Some(LoweredTemporal { state_atoms, action_atoms, fairness })
}

fn write_list_def(out: &mut String, decl: &str, items: &[String]) {
    if items.is_empty() {
        writeln!(out, "{decl} := []").unwrap();
        return;
    }
    writeln!(out, "{decl} := [").unwrap();
    for (i, item) in items.iter().enumerate() {
        let comma = if i + 1 < items.len() { "," } else { "" };
        writeln!(out, "  {item}{comma}").unwrap();
    }
    out.push_str("]\n");
}

fn write_temporal_defs(out: &mut String, var_ty: &str, temporal: &RenderedTemporal) {
    write_list_def(out, &format!("def stateAtoms : List (StateAtomForm GroupCount {var_ty})"), &temporal.state_atoms);
    write_list_def(out, &format!("def actionAtoms : List (Form GroupCount {var_ty})"), &temporal.action_atoms);
    write_list_def(out, &format!("def fairness : List (FairObligation GroupCount {var_ty})"), &temporal.fairness);
}

fn write_temporal_sorts_valid(out: &mut String, is_subgroup: bool, constrained: bool) {
    let extra = if constrained {
        "initObsForm constraintForm actionConstraintForm actionObsForm"
    } else {
        "(Form.truth true) (Form.truth true) (Form.truth true) (Form.truth true)"
    };
    if is_subgroup {
        writeln!(
            out,
            "theorem sorts_valid :\n\
             \x20 consts.all (fun c => !(constValSort groupIsInt c).isTop) &&\n\
             \x20 checkTemporalModelSorts groupIsInt atomPos (extVarSort groupIsInt varSort consts)\n\
             \x20   initForm nextForm obsForm {extra} stateAtoms actionAtoms fairness = true := by decide"
        )
        .unwrap();
    } else {
        writeln!(
            out,
            "theorem sorts_valid :\n\
             \x20 checkTemporalModelSorts groupIsInt atomPos varSort\n\
             \x20   initForm nextForm obsForm {extra} stateAtoms actionAtoms fairness = true := by decide"
        )
        .unwrap();
    }
    out.push_str("#print axioms sorts_valid\n");
}

#[allow(clippy::too_many_arguments)]
fn render_temporal(
    program: &Program,
    groups: &[GroupInfo],
    generators: Option<&[Vec<Vec<usize>>]>,
    ctx: &mut LowerCtx<'_>,
    initial: &Expr,
    form_ids: &equiv_out::SafetyFormIds,
    temporal: &LoweredTemporal,
    var_layouts: Option<&[ScalarsetLayout]>,
    partial: bool,
) -> Option<OpenCert> {
    let lowered_consts = if generators.is_some() { ctx.lowered_consts.clone() } else { Vec::new() };
    let rendered_consts: Vec<String> = lowered_consts.iter().map(|c| c.to_lean(&mut |k| ctx.atom_id_of(k))).collect();
    let var_sorts = equiv_out::build_var_sorts(var_layouts, ctx)?;
    if let Some(ref vs) = var_sorts {
        let extra = temporal.extra_form_ids();
        let consts = generators.is_some().then_some(lowered_consts.as_slice());
        if !sort_check::check_model_sorts(&ctx.ir, groups, &ctx.atoms, vs, consts, form_ids, &extra) {
            return None;
        }
    }
    let owned_forms = ctx.render_safety_forms(form_ids)?;
    let forms = owned_forms.as_forms();
    let rendered_temporal = temporal.render_lean(ctx)?;

    let mut out = String::from(include_str!("../EquivSymCertificate.lean"));
    out.push_str(include_str!("../OrbitQuotient.lean"));
    if partial {
        out.push_str(include_str!("../PartialEval.lean"));
        out.push_str(include_str!("../PartialEquivSymCertificate.lean"));
    }
    let is_subgroup = generators.is_some();
    if is_subgroup {
        out.push_str(include_str!("../SubgroupSymCertificate.lean"));
    }
    out.push_str(include_str!("../TemporalLogic.lean"));
    out.push_str(include_str!("../TemporalSymCertificate.lean"));
    if partial {
        out.push_str(include_str!("../PartialTemporalSymCertificate.lean"));
    }

    let namespace = match (partial, is_subgroup) {
        (false, false) => "GeneratedTemporalSymmetry",
        (false, true) => "GeneratedTemporalSubgroupSymmetry",
        (true, false) => "GeneratedPartialTemporalSymmetry",
        (true, true) => "GeneratedPartialTemporalSubgroupSymmetry",
    };
    writeln!(out, "\nnamespace TlxOptimization.{namespace}").unwrap();
    match (partial, is_subgroup) {
        (false, false) => out.push_str("open TlxOptimization EquivRule TemporalSymRule\n"),
        (false, true) => out.push_str("open TlxOptimization EquivRule SubgroupSymRule TemporalSymRule\n"),
        (true, false) => out.push_str("open TlxOptimization EquivRule TemporalSymRule PartialTemporalSymRule\n"),
        (true, true) => out.push_str("open TlxOptimization EquivRule SubgroupSymRule TemporalSymRule PartialTemporalSymRule\n"),
    }
    out.push_str(
        "noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );

    equiv_out::write_common_header(&mut out, groups, program.vars.len(), ctx, initial);
    if let Some(ref vs) = var_sorts {
        equiv_out::write_sort_defs(&mut out, groups, vs, &ctx.atoms);
    }
    if let Some(gens) = generators {
        writeln!(
            out,
            "def subgroupLayout : String := {}",
            literal(&format!(
                "Constant-stabilizing temporal subgroup over {} sort(s) {:?} with {} generator(s) and {} invariant constant(s)",
                groups.len(),
                groups.iter().map(|g| (g.kind, &g.keys)).collect::<Vec<_>>(),
                gens.len(),
                rendered_consts.len(),
            ))
        )
        .unwrap();
    }
    if partial {
        out.push_str(
            "-- A contains key-free atoms only (integers, strings, booleans, unmoved model values).\n\
             -- Lowering, leaf atom interpretation, error-equivariance gating, group closure,\n\
             -- and runtime canonicalization remain trusted.\n\
             abbrev Semantics (A : Type) := EquivRule.PartialAtomOps A\n",
        );
    } else {
        out.push_str(
            "-- A contains key-free atoms only (integers, strings, booleans, unmoved model values).\n\
             -- Lowering, leaf atom interpretation, totality, group closure and runtime\n\
             -- canonicalization remain trusted.\n\
             abbrev Semantics (A : Type) := EquivRule.AtomOps A\n",
        );
    }

    let var_ty = if is_subgroup { "ExtVar" } else { "VarId" };
    if let Some(gens) = generators {
        equiv_out::write_subgroup_consts_and_generators(&mut out, &rendered_consts, gens);
    }
    equiv_out::write_safety_forms(&mut out, var_ty, &forms);
    write_temporal_defs(&mut out, var_ty, &rendered_temporal);
    if var_sorts.is_some() {
        write_temporal_sorts_valid(&mut out, is_subgroup, forms.constrained);
    }
    if is_subgroup {
        out.push_str("theorem generators_valid : generatorsValid consts generators = true := by decide\n");
    }

    out.push_str("variable {A : Type} [HasNatAtom A] (sem : Semantics A)\n");
    if partial {
        writeln!(out, "def model : PartialTemporalSymRule.PartialFormModel groupSizes (State VarId groupSizes A) {var_ty} A where")
            .unwrap();
        if is_subgroup {
            out.push_str(
                "  subgroup := generatedSubgroup generators\n\
                 \x20 rename := renameState\n\
                 \x20 rename_identity := renameState_identity\n\
                 \x20 rename_then := renameState_then\n\
                 \x20 rename_inverse := renameState_inverse\n\
                 \x20 ops := sem\n\
                 \x20 lift := liftState consts sem.toAtomOps\n\
                 \x20 lift_rename := fun _ hp s => liftState_rename sem.toAtomOps (generatedMem_fixesConsts generators_valid hp) s\n",
            );
        } else {
            out.push_str(
                "  subgroup := PermSubgroup.full groupSizes\n\
                 \x20 rename := renameState\n\
                 \x20 rename_identity := renameState_identity\n\
                 \x20 rename_then := renameState_then\n\
                 \x20 rename_inverse := renameState_inverse\n\
                 \x20 ops := sem\n\
                 \x20 lift := id\n\
                 \x20 lift_rename := fun _ _ _ => rfl\n",
            );
        }
        out.push_str("  initForm := initForm\n  nextForm := nextForm\n  obsForm := obsForm\n");
        if forms.constrained {
            out.push_str(
                "  initObsForm := initObsForm\n\
                 \x20 constraintForm := constraintForm\n\
                 \x20 actionConstraintForm := actionConstraintForm\n\
                 \x20 actionObsForm := actionObsForm\n",
            );
        }
        out.push_str("  stateAtoms := stateAtoms\n  actionAtoms := actionAtoms\n  fairness := fairness\n");
    } else {
        if is_subgroup {
            out.push_str("def baseModel : SubgroupSymRule.Model GroupCount groupSizes VarId A consts where\n");
        } else {
            out.push_str("def baseModel : EquivRule.Model GroupCount groupSizes VarId A where\n");
        }
        out.push_str("  ops := sem\n  initForm := initForm\n  nextForm := nextForm\n  obsForm := obsForm\n");
        if forms.constrained {
            out.push_str(
                "  initObsForm := initObsForm\n\
                 \x20 constraintForm := constraintForm\n\
                 \x20 actionConstraintForm := actionConstraintForm\n\
                 \x20 actionObsForm := actionObsForm\n",
            );
        }
        if is_subgroup {
            out.push_str(
                "def model : TemporalSymRule.FormModel groupSizes (State VarId groupSizes A) ExtVar A where\n\
                 \x20 oq := (baseModel sem).generatedOrbitQuotient generators generators_valid\n\
                 \x20 ops := sem\n\
                 \x20 lift := liftState consts sem\n\
                 \x20 lift_rename := fun _ hp s => liftState_rename sem (generatedMem_fixesConsts generators_valid hp) s\n\
                 \x20 stateAtoms := stateAtoms\n\
                 \x20 actionAtoms := actionAtoms\n\
                 \x20 fairness := fairness\n",
            );
        } else {
            out.push_str(
                "def model : TemporalSymRule.FormModel groupSizes (State VarId groupSizes A) VarId A where\n\
                 \x20 oq := (baseModel sem).orbitQuotient\n\
                 \x20 ops := sem\n\
                 \x20 lift := id\n\
                 \x20 lift_rename := fun _ _ _ => rfl\n\
                 \x20 stateAtoms := stateAtoms\n\
                 \x20 actionAtoms := actionAtoms\n\
                 \x20 fairness := fairness\n",
            );
        }
    }

    let mut cert = OpenCert::standard(out, namespace, "State VarId groupSizes A", forms.constrained)
        .with_project("def project (_sem : Semantics A) := (model _sem).project")
        .with_extra(
            TEMPORAL_COMMON_DECLS,
            &["trace_projects", "quotient_trace_lifts", "temporal_optimization_correct", "quotient_lasso_lifts", "orbit_finite"],
        );
    if partial {
        cert = cert.with_extra(
            PARTIAL_TEMPORAL_DECLS,
            &[
                "init_error_preserved",
                "error_preserved",
                "error_reachable_preserved",
                "temporal_error_reachable_preserved",
                "error_free_temporal_optimization_correct",
            ],
        );
        if forms.constrained {
            cert = cert.with_extra(PARTIAL_TEMPORAL_CONSTRAINED_DECL, &["constrained_error_reachable_preserved"]);
        }
    }
    cert = if is_subgroup {
        cert.with_extra(TEMPORAL_SUBGROUP_DECLS, &["generators_valid", "generated_subgroup_sound", "orbit_key_equivalent"])
    } else {
        cert.with_extra(TEMPORAL_FULL_DECL, &["orbit_key_equivalent"])
    };
    Some(cert)
}

const TEMPORAL_COMMON_DECLS: &str = "\
theorem trace_projects (σ : Nat → State VarId groupSizes A)
    (hσ : (model sem).toTemporalSystem.ConcreteFairTrace σ) :
    let τ := fun n => project sem (σ n)
    let lbl := fun n => (model sem).toTemporalSystem.concreteLabel (σ n) (σ (n + 1))
    (model sem).toTemporalSystem.QuotientFairTrace τ lbl ∧
      ∀ φ n, (model sem).toTemporalSystem.evalConcreteLtl φ σ n ↔
        (model sem).toTemporalSystem.evalQuotientLtl φ τ lbl n :=
  (model sem).trace_projects σ hσ
theorem quotient_trace_lifts (τ : Nat → QState (model sem).oq)
    (lbl : Nat → StepLabel actionAtoms.length fairness.length)
    (hτ : (model sem).toTemporalSystem.QuotientFairTrace τ lbl) :
    ∃ σ : Nat → State VarId groupSizes A,
      (model sem).toTemporalSystem.ConcreteFairTrace σ ∧
      (∀ n, project sem (σ n) = τ n) ∧
      (∀ n, (model sem).toTemporalSystem.stepMatchesLabel (σ n) (σ (n + 1)) (lbl n)) ∧
      (∀ φ n, (model sem).toTemporalSystem.evalConcreteLtl φ σ n ↔
        (model sem).toTemporalSystem.evalQuotientLtl φ τ lbl n) :=
  (model sem).quotient_trace_lifts τ lbl hτ
theorem temporal_optimization_correct (φ : LtlFormula stateAtoms.length actionAtoms.length) :
    (∀ σ, (model sem).toTemporalSystem.ConcreteFairTrace σ →
      (model sem).toTemporalSystem.evalConcreteLtl φ σ 0) ↔
    (∀ τ lbl, (model sem).toTemporalSystem.QuotientFairTrace τ lbl →
      (model sem).toTemporalSystem.evalQuotientLtl φ τ lbl 0) :=
  (model sem).temporal_optimization_correct φ
theorem quotient_lasso_lifts
    (lasso : QuotientLasso (model sem).toTemporalSystem)
    (hfair : (model sem).toTemporalSystem.QuotientFairTrace lasso.trace lasso.labels)
    (orbit_cover : List (State VarId groupSizes A))
    (hcover : ∀ s', project sem s' = lasso.cycleEntry → s' ∈ orbit_cover) :
    ∃ (cl : ConcreteLasso (State VarId groupSizes A)) (i j : Nat),
      i < j ∧
      j ≤ orbit_cover.length ∧
      cl.prefixLen = lasso.pref.length + i * lasso.cyc.length ∧
      cl.cycleLen = (j - i) * lasso.cyc.length ∧
      (model sem).toTemporalSystem.ConcreteFairTrace cl.trace ∧
      (∀ n, project sem (cl.trace n) = lasso.trace n) ∧
      (∀ φ, (model sem).toTemporalSystem.evalConcreteLtl φ cl.trace 0 ↔
        (model sem).toTemporalSystem.evalQuotientLtl φ lasso.trace lasso.labels 0) :=
  (model sem).quotient_lasso_lifts lasso hfair orbit_cover hcover
theorem orbit_finite (q : QState (model sem).oq) :
    ∃ orbit_cover : List (State VarId groupSizes A),
      ∀ s', project sem s' = q → s' ∈ orbit_cover :=
  (model sem).orbit_finite q
";

const PARTIAL_TEMPORAL_DECLS: &str = "\
theorem init_error_preserved :
    (∃ s, (model sem).initErr s) ↔ (∃ a, (model sem).reducedInitErr a) :=
  (model sem).init_error_preserved
theorem error_preserved (s : State VarId groupSizes A) :
    (model sem).errorAt s ↔ (model sem).reducedErrorAt (project sem s) :=
  (model sem).error_preserved s
theorem error_reachable_preserved :
    (∃ s, Reachable (before sem) s ∧ (model sem).errorAt s) ↔
    (∃ a, Reachable (after sem) a ∧ (model sem).reducedErrorAt a) :=
  (model sem).error_reachable_preserved
theorem temporal_error_reachable_preserved :
    (∃ s, AdmittedReachable (model sem).constrainedConcrete s ∧ (model sem).temporalErr s) ↔
    (∃ a, AdmittedReachable (model sem).constrainedReduced a ∧ (model sem).reducedTemporalErr a) :=
  (model sem).temporal_error_reachable_preserved
theorem error_free_temporal_optimization_correct (φ : LtlFormula stateAtoms.length actionAtoms.length) :
    (∀ σ, (model sem).toTemporalSystem.ConcreteFairTrace σ → (∀ n, ¬ (model sem).errorAt (σ n)) →
      (model sem).toTemporalSystem.evalConcreteLtl φ σ 0) ↔
    (∀ τ lbl, (model sem).toTemporalSystem.QuotientFairTrace τ lbl → (∀ n, ¬ (model sem).reducedErrorAt (τ n)) →
      (model sem).toTemporalSystem.evalQuotientLtl φ τ lbl 0) :=
  (model sem).error_free_temporal_optimization_correct φ
";

const PARTIAL_TEMPORAL_CONSTRAINED_DECL: &str = "\
theorem constrained_error_reachable_preserved :
    ((∃ s, (model sem).initErr s) ∨
     (∃ s, (before sem).initial s ∧ (model sem).initCheckErr s) ∨
     (∃ s, AdmittedReachable (model sem).constrainedConcrete s ∧ (model sem).constrainedStepErr s)) ↔
    ((∃ a, (model sem).reducedInitErr a) ∨
     (∃ a, (after sem).initial a ∧ (model sem).reducedInitCheckErr a) ∨
     (∃ a, AdmittedReachable (model sem).constrainedReduced a ∧ (model sem).reducedConstrainedStepErr a)) :=
  (model sem).constrained_error_reachable_preserved
";

const TEMPORAL_SUBGROUP_DECLS: &str = "\
theorem generated_subgroup_sound (word : List (FinPerm groupSizes)) (hw : ∀ fp ∈ word, fp ∈ generators)
    (s : State VarId groupSizes A) :
    ∃ p : GroupPerm groupSizes, GeneratedMem generators p ∧ SubgroupSymRule.fixesConsts consts p = true ∧
      (∀ k, p.toFun k = word.foldl (fun acc fp => fp.apply acc) k) ∧
      project sem (renameState p s) = project sem s := by
  obtain ⟨p, hmem, hfun⟩ := generated_word_in_generatedSubgroup generators_valid word hw
  exact ⟨p, hmem, generatedMem_fixesConsts generators_valid hmem, hfun,
    (model sem).oq.symProject_rename hmem s⟩
theorem orbit_key_equivalent (s t : State VarId groupSizes A) :
    project sem s = project sem t ↔ GeneratedOrbit generators s t :=
  (model sem).orbit_key_equivalent s t
";

const TEMPORAL_FULL_DECL: &str = "\
theorem orbit_key_equivalent (s t : State VarId groupSizes A) :
    project sem s = project sem t ↔ EquivRule.Orbit s t :=
  ((model sem).orbit_key_equivalent s t).trans
    ⟨fun ⟨p, _, h⟩ => ⟨p, h⟩, fun ⟨p, h⟩ => ⟨p, trivial, h⟩⟩
";
