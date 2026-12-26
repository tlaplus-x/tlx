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
    certify_temporal_core(program, cfg, init, next, spec, temporal, &groups, &all_keys, None, oracle)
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
    let form_ids = lower_safety_forms(&mut ctx, &init_norm, &next_norm, norm_spec)?;
    let lowered_temporal = lower_temporal(&mut ctx, &owned_temporal)?;

    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    let open = render_temporal(program, groups, generators, &mut ctx, init, &form_ids, &lowered_temporal, var_layouts.as_deref())?;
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
        let lowered = match unwrap_enabled(sa) {
            Some(inner) => LoweredStateAtom::Enabled(ctx.lower_action_pred_ir(inner)?),
            None => LoweredStateAtom::Pred(ctx.lower_form_ir(sa, false)?),
        };
        state_atoms.push(lowered);
    }

    let mut action_atoms = Vec::with_capacity(temporal.action_atoms.len());
    for aa in &temporal.action_atoms {
        action_atoms.push(ctx.lower_action_pred_ir(aa)?);
    }

    let mut fairness = Vec::with_capacity(temporal.fairness.len());
    for fair in &temporal.fairness {
        let step_form = ctx.lower_action_pred_ir(&fair.step)?;
        let enabled_form = match &fair.enabled_pred {
            None => LoweredFairEnabled::GraphStep,
            Some(ep) => match unwrap_enabled(ep) {
                Some(inner) if expr_alpha_eq(inner, &fair.step) => LoweredFairEnabled::RawAction,
                Some(inner) => LoweredFairEnabled::RawOther(ctx.lower_action_pred_ir(inner)?),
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
    equiv_out::write_safety_forms(&mut out, var_ty, &forms);
    write_temporal_defs(&mut out, var_ty, &rendered_temporal);
    if var_sorts.is_some() {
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

    let mut cert = OpenCert::standard(out, namespace, "State VarId groupSizes A", forms.constrained)
        .with_project("def project (_sem : Semantics A) := (model _sem).project")
        .with_extra(
            TEMPORAL_COMMON_DECLS,
            &["trace_projects", "quotient_trace_lifts", "temporal_optimization_correct", "quotient_lasso_lifts", "orbit_finite"],
        );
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
