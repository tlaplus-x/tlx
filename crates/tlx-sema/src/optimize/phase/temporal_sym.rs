//! Emerson–Sistla equivariant temporal symmetry certificate emitter.
//!
//! Reuses `SymNormalizer`, `TotalityChecker`, `equiv_sym::lower::LowerCtx`,
//! `ConstOracle`, and `OpenCert` to certify full-product (`GeneratedTemporalSymmetry`)
//! and constant-stabilizing subgroup (`GeneratedTemporalSubgroupSymmetry`) temporal
//! symmetry over `OrbitQuotient.lean` + `TemporalSymCertificate.lean`.

use std::fmt::Write;

use tlx_front::cfg::Config;

use super::equiv_sym::{
    collect_const_bindings, lower::LowerCtx, lower_safety_forms, output as equiv_out, validate_subgroup, validate_typed_groups,
    ConstOracle, GroupInfo, GroupMask, MovedKeys,
};
use super::spec::{
    model_groups, CertifiedSymmetry, CheckSpec, OwnedTemporalSpec, ScalarsetLayout, SymGroup, SymGroupKind, SymSubgroup, TemporalSpec,
};
use super::sym_norm::SymNormalizer;
use super::sym_totality::{self, CheckEnv, TotalityChecker};
use super::{expr_alpha_eq, OpenCert};
use crate::builtins::Builtin as B;
use crate::hir::{Expr, ExprKind};
use crate::optimize::lean::literal;
use crate::Program;

/// Lowered temporal atoms and fairness obligations ready for Lean rendering.
struct LoweredTemporal {
    state_atoms: Vec<String>,
    action_atoms: Vec<String>,
    fairness: Vec<LoweredFair>,
}

struct LoweredFair {
    strong: bool,
    step_form: String,
    enabled_form: String,
}

/// Generate a connected `GeneratedTemporalSymmetry` Lean certificate covering
/// safety, admission constraints, temporal state/action atoms, individual
/// `WF`/`SF` obligations, and finite-orbit lasso lifting for `ModelValue` groups.
pub fn temporal_symmetry_certificate_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    groups: &[Vec<String>],
) -> Option<String> {
    let typed = model_groups(groups);
    temporal_symmetry_certificate_with_typed_groups(program, cfg, init, next, spec, temporal, &typed)
}

/// Typed-group counterpart of [`temporal_symmetry_certificate_with_spec`]
/// supporting `Model`, opaque `Str`, and sort-separated `Int` scalarset groups.
pub fn temporal_symmetry_certificate_with_typed_groups(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    groups: &[SymGroup],
) -> Option<String> {
    temporal_symmetry_certificate_with_typed_groups_and_layout(program, cfg, init, next, spec, temporal, groups).map(|c| c.certificate)
}

/// Like [`temporal_symmetry_certificate_with_typed_groups`], also returning the
/// certified per-variable [`ScalarsetLayout`] whenever any `SymGroupKind::Int`
/// group is present.
pub fn temporal_symmetry_certificate_with_typed_groups_and_layout(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    groups: &[SymGroup],
) -> Option<CertifiedSymmetry> {
    temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle(program, cfg, init, next, spec, temporal, groups, None)
}

/// Like [`temporal_symmetry_certificate_with_typed_groups_and_layout`], using
/// `oracle` when provided to evaluate closed constant subexpressions via `tlx-eval`.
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
    certify_temporal_core(program, cfg, init, next, spec, temporal, &groups, &all_keys, None, oracle)
}

/// Generate a connected `GeneratedTemporalSubgroupSymmetry` Lean certificate for
/// a constant-stabilizing permutation subgroup up to [`super::SUBGROUP_MAX_ORDER`].
pub fn temporal_subgroup_symmetry_certificate_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    subgroup: &SymSubgroup,
) -> Option<String> {
    temporal_subgroup_symmetry_certificate_with_spec_and_layout(program, cfg, init, next, spec, temporal, subgroup).map(|c| c.certificate)
}

/// Like [`temporal_subgroup_symmetry_certificate_with_spec`], also returning
/// per-variable [`ScalarsetLayout`]s whenever any `SymGroupKind::Int` group is present.
pub fn temporal_subgroup_symmetry_certificate_with_spec_and_layout(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    subgroup: &SymSubgroup,
) -> Option<CertifiedSymmetry> {
    temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(program, cfg, init, next, spec, temporal, subgroup, None)
}

/// Like [`temporal_subgroup_symmetry_certificate_with_spec_and_layout`], using
/// `oracle` when provided to evaluate closed constant subexpressions via `tlx-eval`.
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
    certify_temporal_core(program, cfg, init, next, spec, temporal, &groups, &all_keys, Some(&generators), oracle)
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
) -> Option<CertifiedSymmetry> {
    let const_bindings = collect_const_bindings(program, cfg)?;
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    norm.install_int_source_defs(groups, &const_bindings, oracle)?;
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize(next)?;
    let owned_spec = spec.try_map(|e| norm.normalize(e))?;
    let norm_spec = owned_spec.as_spec();
    let owned_temporal = temporal.try_map(|e| norm.normalize(e))?;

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
    if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &[]) || !check_temporal_totality(&totality, &owned_temporal) {
        return None;
    }

    let has_int = groups.iter().any(|g| g.kind == SymGroupKind::Int);
    let var_layouts: Option<Vec<ScalarsetLayout>> = if has_int { Some(totality.extract_var_layouts()?) } else { None };

    let mut ctx = match generators {
        Some(gens) => LowerCtx::for_subgroup(program, groups, all_keys, &const_bindings, &totality, gens, oracle),
        None => LowerCtx::new_with_oracle(program, groups, all_keys, &const_bindings, &totality, oracle),
    };
    let owned_forms = lower_safety_forms(&mut ctx, &init_norm, &next_norm, norm_spec)?;
    let lowered_temporal = lower_temporal(&mut ctx, &owned_temporal)?;

    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    let forms = owned_forms.as_forms();
    let open = render_temporal(program, groups, generators, &mut ctx, init, &forms, &lowered_temporal, var_layouts.as_deref())?;
    let cert = norm.attach_const_subst(open)?;
    let kind = if generators.is_some() { super::ProofCertKind::TemporalSubgroupSymmetry } else { super::ProofCertKind::TemporalSymmetry };
    Some(CertifiedSymmetry { kind, certificate: cert, var_layouts })
}

fn unwrap_enabled(e: &Expr) -> Option<&Expr> {
    match &*e.kind {
        ExprKind::Builtin { op: B::Enabled, args } if args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

fn check_temporal_totality(totality: &TotalityChecker<'_>, temporal: &OwnedTemporalSpec) -> bool {
    let obs_env = CheckEnv::default();
    for sa in &temporal.state_atoms {
        let ok = match unwrap_enabled(sa) {
            Some(inner) => totality.check_enabled_action(inner),
            None => totality.check_form_total(sa, false, false, &obs_env),
        };
        if !ok {
            return false;
        }
    }
    for aa in &temporal.action_atoms {
        if !totality.check_form_total(aa, true, false, &obs_env) {
            return false;
        }
    }
    for fair in &temporal.fairness {
        if !totality.check_form_total(&fair.step, true, false, &obs_env) {
            return false;
        }
        if let Some(ep) = &fair.enabled_pred {
            let ok = match unwrap_enabled(ep) {
                Some(inner) => totality.check_enabled_action(inner),
                None => totality.check_form_total(ep, false, false, &obs_env),
            };
            if !ok {
                return false;
            }
        }
    }
    true
}

fn lower_temporal(ctx: &mut LowerCtx<'_>, temporal: &OwnedTemporalSpec) -> Option<LoweredTemporal> {
    let mut state_atoms = Vec::with_capacity(temporal.state_atoms.len());
    for sa in &temporal.state_atoms {
        let rendered = match unwrap_enabled(sa) {
            Some(inner) => format!("(StateAtomForm.enabled {})", ctx.lower_action_pred(inner)?),
            None => format!("(StateAtomForm.pred {})", ctx.lower_form(sa, false)?),
        };
        state_atoms.push(rendered);
    }

    let mut action_atoms = Vec::with_capacity(temporal.action_atoms.len());
    for aa in &temporal.action_atoms {
        action_atoms.push(ctx.lower_action_pred(aa)?);
    }

    let mut fairness = Vec::with_capacity(temporal.fairness.len());
    for fair in &temporal.fairness {
        let step_form = ctx.lower_action_pred(&fair.step)?;
        let enabled_form = match &fair.enabled_pred {
            None => "FairEnabledForm.graphStep".to_string(),
            Some(ep) => match unwrap_enabled(ep) {
                Some(inner) if expr_alpha_eq(inner, &fair.step) => "FairEnabledForm.rawAction".to_string(),
                Some(inner) => format!("(FairEnabledForm.rawOther {})", ctx.lower_action_pred(inner)?),
                None => format!("(FairEnabledForm.statePred {})", ctx.lower_form(ep, false)?),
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

fn write_temporal_defs(out: &mut String, var_ty: &str, temporal: &LoweredTemporal) {
    write_list_def(out, &format!("def stateAtoms : List (StateAtomForm GroupCount {var_ty})"), &temporal.state_atoms);
    write_list_def(out, &format!("def actionAtoms : List (Form GroupCount {var_ty})"), &temporal.action_atoms);
    let fair_items: Vec<String> = temporal
        .fairness
        .iter()
        .map(|f| format!("{{ strong := {}, stepForm := {}, enabledForm := {} }}", f.strong, f.step_form, f.enabled_form))
        .collect();
    write_list_def(out, &format!("def fairness : List (FairObligation GroupCount {var_ty})"), &fair_items);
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
    forms: &equiv_out::Forms<'_>,
    temporal: &LoweredTemporal,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> Option<OpenCert> {
    let rendered_consts: Vec<String> = if generators.is_some() {
        let lowered_consts = ctx.lowered_consts.clone();
        lowered_consts.iter().map(|c| c.to_lean(&mut |k| ctx.atom_id_of(k))).collect()
    } else {
        Vec::new()
    };
    let rendered_var_sorts: Option<Vec<String>> = match var_layouts {
        Some(ls) => Some(ls.iter().map(|l| equiv_out::render_sort_ty(l, ctx)).collect::<Option<Vec<_>>>()?),
        None => None,
    };

    let mut out = String::from(include_str!("../EquivSymCertificate.lean"));
    out.push_str(include_str!("../OrbitQuotient.lean"));
    let is_subgroup = generators.is_some();
    if is_subgroup {
        out.push_str(include_str!("../SubgroupSymCertificate.lean"));
    }
    out.push_str(include_str!("../TemporalSymCertificate.lean"));

    let namespace = if is_subgroup { "GeneratedTemporalSubgroupSymmetry" } else { "GeneratedTemporalSymmetry" };
    writeln!(out, "\nnamespace TlxOptimization.{namespace}").unwrap();
    if is_subgroup {
        out.push_str("open TlxOptimization EquivRule SubgroupSymRule TemporalSymRule\n");
    } else {
        out.push_str("open TlxOptimization EquivRule TemporalSymRule\n");
    }
    out.push_str(
        "noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );

    equiv_out::write_common_header(&mut out, groups, program.vars.len(), ctx, initial);
    if let Some(ref vs) = rendered_var_sorts {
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
    out.push_str(
        "-- A contains key-free atoms only (integers, strings, booleans, unmoved model values).\n\
         -- Lowering, leaf atom interpretation, totality, group closure and runtime\n\
         -- canonicalization remain trusted.\n\
         abbrev Semantics (A : Type) := EquivRule.AtomOps A\n",
    );

    let var_ty = if is_subgroup { "ExtVar" } else { "VarId" };
    if let Some(gens) = generators {
        equiv_out::write_subgroup_consts_and_generators(&mut out, &rendered_consts, gens);
    }
    equiv_out::write_safety_forms(&mut out, var_ty, forms);
    write_temporal_defs(&mut out, var_ty, temporal);
    if rendered_var_sorts.is_some() {
        write_temporal_sorts_valid(&mut out, is_subgroup, forms.constrained);
    }
    if is_subgroup {
        out.push_str("theorem generators_valid : generatorsValid consts generators = true := by decide\n");
    }

    out.push_str("variable {A : Type} [HasNatAtom A] (sem : Semantics A)\n");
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

    let mut tail = String::from(include_str!("temporal_sym/common.lean"));
    if is_subgroup {
        tail.push_str(include_str!("temporal_sym/subgroup.lean"));
    } else {
        tail.push_str(include_str!("temporal_sym/certificate.lean"));
    }
    Some(OpenCert::new(out, &tail, namespace, forms.constrained, false, false))
}
