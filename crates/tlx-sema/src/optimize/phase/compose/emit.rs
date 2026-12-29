//! Lean `GeneratedSequentialProjection` emitter composing `DerivedState`,
//! `Erasure`, and `PhaseField` sequentially via `TlxOptimization.compose` and
//! `TlxOptimization.composeConstrained` (zero pairwise certificate files).

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;

use crate::{
    hir::{DefId, VarId},
    Program,
};

use super::super::{
    cert::CONSTRAINED_AXIOMS, derived::DerivedPlan, erasure::ErasurePlan, liveness::lean::PreparedFieldStage, Branch, CheckSpec, OpenCert,
};
use super::bridge::{
    prepare_erasure_stage, prepare_erasure_stage_with_obs, write_cert_footer, write_derived_frame_cond, write_derived_model_body,
    write_derived_stage_namespace, write_erasure_as_top_level, write_erasure_atom_defs, write_erasure_downstream_bridge,
    write_erasure_seed_and_update, write_framed_field_model, DerivedModelSpec, ErasureBridgeSpec, PreparedErasureObs, PreparedErasureStage,
    FIELD_INIT_IFF_CURRIED, FIELD_INIT_IFF_PROD,
};

const SEQ_PROJ_PREAMBLE: &str = "\
noncomputable section
set_option linter.unusedVariables false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
";

fn pad_field_branch_map(field: &PreparedFieldStage) -> Vec<usize> {
    let mut branch_to_orig = field.case_branches.clone();
    while branch_to_orig.len() < field.branch_count {
        branch_to_orig.push(0);
    }
    branch_to_orig
}

/// Emit `GeneratedSequentialProjection` for `Erasure -> PhaseField` (2 stages).
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_erasure_field(
    program: &Program,
    erasure_plan: &ErasurePlan,
    erasure_initial: &[Branch],
    erasure_steps: &[Branch],
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    field: &PreparedFieldStage,
) -> Option<OpenCert> {
    let erasure = prepare_erasure_stage(program, erasure_plan, erasure_initial, erasure_steps, opaque_vars)?;
    let constrained = field.constrained;
    let mut out = String::from(include_str!("../../ErasureCertificate.lean"));
    out.push_str(include_str!("../../FieldCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedSequentialProjection\nopen TlxOptimization ErasureRule FieldRule\n");
    out.push_str(SEQ_PROJ_PREAMBLE);
    out.push_str("namespace FieldStage\n");
    out.push_str(&field.body);
    out.push_str("end FieldStage\n");

    out.push_str("abbrev FState (C V : Type) := FieldRule.State C FieldStage.Key FieldStage.Phase FieldStage.Field V\n");
    write_erasure_atom_defs(&mut out, &erasure);
    out.push_str(
        "structure Semantics (C V W : Type) where\n\
         \x20 field : FieldStage.Semantics C V W\n\
         \x20 value : Nat → FState C V → V\n\
         \x20 initExpr : Nat → FState C V → W → V\n\
         \x20 updateExpr : Nat → FState C V → FState C V → W → (Fin HiddenCount → V) → V\n\
         \x20 number : Int → V\n\
         \x20 string : String → V\n\
         \x20 boolean : Bool → V\n",
    );
    let params = "{C V W : Type} (sem : Semantics C V W)";
    writeln!(out, "variable {params}").unwrap();
    write_erasure_downstream_bridge(
        &mut out,
        &erasure,
        &ErasureBridgeSpec {
            params,
            state_ty: "FState C V",
            seed_choice_ty: "FieldStage.BranchId × W",
            update_choice_ty: "FieldStage.BranchId × W",
            step_case_branches: Some(&field.case_branches),
            model_choice_ty: "FieldStage.BranchId × W",
            model_initial: "fun f w => (FieldStage.model sem.field).initial f.1 w.1 w.2 ∧ f = (FieldStage.model sem.field).seed f.1 w.1 w.2",
            model_seed: "erasureSeed sem",
            model_step: "fun f f' w => (FieldStage.model sem.field).enabled f f'.1 w.1 w.2 ∧ f' = (FieldStage.model sem.field).advance f f'.1 w.1 w.2",
            model_update: "erasureUpdate sem",
            downstream_model: "(FieldStage.model sem.field)",
            downstream_proj: "(FieldStage.model sem.field).project",
            bridge_suffix: "field",
            composed_proj_name: "erasureFieldProject",
            composed_cert_name: "erasure_field_cert",
            composed_ccert_name: "erasure_field_constrained_cert",
            init_iff_proof: FIELD_INIT_IFF_PROD,
            step_iff_proof: "fun _ _ => Prod.exists",
            constrained,
        },
    );
    write_erasure_as_top_level(
        &mut out,
        "(FieldStage.model sem.field)",
        "erasureFieldProject",
        "erasure_field_cert",
        "erasure_field_constrained_cert",
        constrained,
    );
    let mut decls = String::new();
    write_cert_footer(&mut decls, "FState C V × (Fin HiddenCount → V)", constrained, false);
    let axioms: &[&str] = if constrained { &CONSTRAINED_AXIOMS } else { &[] };
    Some(OpenCert::derived(out, &decls, axioms, "GeneratedSequentialProjection", constrained))
}

/// Emit `GeneratedSequentialProjection` with `DerivedState` wrapping
/// `Erasure`, `PhaseField`, or `Erasure -> PhaseField`.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_derived_composed(
    program: &Program,
    derived_plan: &DerivedPlan,
    erasure: Option<(&ErasurePlan, &[Branch], &[Branch], CheckSpec<'_>)>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    field: Option<&PreparedFieldStage>,
    constrained: bool,
) -> Option<OpenCert> {
    if derived_plan.is_empty() {
        return None;
    }
    match (erasure, field) {
        (Some((eplan, e_init, e_steps, e_spec)), None) => {
            emit_derived_erasure(program, derived_plan, eplan, e_init, e_steps, e_spec, opaque_vars, constrained)
        }
        (None, Some(f)) => emit_derived_field(program, derived_plan, f, constrained),
        (Some((eplan, e_init, e_steps, _)), Some(f)) => {
            emit_derived_erasure_field(program, derived_plan, eplan, e_init, e_steps, opaque_vars, f, constrained)
        }
        (None, None) => None,
    }
}

fn write_standalone_erasure_for_derived(
    out: &mut String,
    erasure: &PreparedErasureStage,
    obs: &PreparedErasureObs,
    params: &str,
    frame_clause: &str,
    constrained: bool,
) {
    writeln!(out, "def erasureInitial {params} (c : C) (choice : Fin DerivedStage.InitCount × W) : Prop :=\n  match choice.1.val with")
        .unwrap();
    for (i, g) in erasure.init_guards.iter().enumerate() {
        writeln!(out, "  | {i} => {g}").unwrap();
    }
    out.push_str("  | _ => False\n");
    writeln!(out, "def erasureStep {params} (c d : C) (choice : Fin DerivedStage.StepCount × W) : Prop :=\n  (match choice.1.val with")
        .unwrap();
    for (i, g) in erasure.step_guards.iter().enumerate() {
        writeln!(out, "  | {i} => {g}").unwrap();
    }
    writeln!(out, "  | _ => False){frame_clause}").unwrap();
    write_erasure_seed_and_update(out, erasure, params, "C", "Fin DerivedStage.InitCount × W", "Fin DerivedStage.StepCount × W", None);

    let join_conj = |xs: &[String]| if xs.is_empty() { "True".to_string() } else { xs.join(" ∧ ") };
    writeln!(out, "def erasureObserve {params} (c : C) : Prop := {}", join_conj(&obs.obs)).unwrap();
    if constrained {
        writeln!(out, "def erasureInitObserve {params} (c : C) : Prop := {}", join_conj(&obs.init_obs)).unwrap();
        writeln!(out, "def erasureConstraint {params} (c : C) : Prop := {}", join_conj(&obs.constraints)).unwrap();
        writeln!(out, "def erasureActionConstraint {params} (c d : C) : Prop := {}", join_conj(&obs.action_constraints)).unwrap();
        writeln!(out, "def erasureActionObserve {params} (c d : C) : Prop := {}", join_conj(&obs.action_obs)).unwrap();
    }

    out.push_str(
        "abbrev EChoice (W : Type) := (Fin DerivedStage.InitCount × W) ⊕ (Fin DerivedStage.StepCount × W)\n\
         def erasureModel : ErasureRule.Model C (Fin HiddenCount → V) (EChoice W) where\n\
         \x20 initial := fun c ch => match ch with | .inl w => erasureInitial sem c w | .inr _ => False\n\
         \x20 seed := fun c ch => match ch with | .inl w => erasureSeed sem c w | .inr _ => fun _ => sem.boolean false\n\
         \x20 step := fun c d ch => match ch with | .inl _ => False | .inr w => erasureStep sem c d w\n\
         \x20 update := fun c d ch h => match ch with | .inl _ => h | .inr w => erasureUpdate sem c d w h\n\
         \x20 observe := erasureObserve sem\n",
    );
    if constrained {
        out.push_str(
            "  initObserve := erasureInitObserve sem\n\
             \x20 constraint := erasureConstraint sem\n\
             \x20 actionConstraint := erasureActionConstraint sem\n\
             \x20 actionObserve := erasureActionObserve sem\n",
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_derived_erasure(
    program: &Program,
    derived_plan: &DerivedPlan,
    eplan: &ErasurePlan,
    e_init: &[Branch],
    e_steps: &[Branch],
    e_spec: CheckSpec<'_>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    constrained: bool,
) -> Option<OpenCert> {
    let (erasure, obs) = prepare_erasure_stage_with_obs(program, eplan, e_init, e_steps, e_spec, opaque_vars)?;
    let has_deps = !derived_plan.core_coords.is_empty() || !derived_plan.kmap_vars.is_empty();

    let mut out = String::from(include_str!("../../PipelineCertificate.lean"));
    out.push_str(include_str!("../../DerivedStateCertificate.lean"));
    out.push_str(include_str!("../../ErasureCertificate.lean"));
    out.push_str(
        "\nnamespace TlxOptimization.GeneratedSequentialProjection\nopen TlxOptimization PipelineRule DerivedStateRule ErasureRule\n",
    );
    out.push_str(SEQ_PROJ_PREAMBLE);

    let step_map: Vec<usize> = (0..e_steps.len()).collect();
    let step_pfx = write_derived_stage_namespace(&mut out, program, derived_plan, e_init.len(), e_steps.len(), &step_map);
    write_erasure_atom_defs(&mut out, &erasure);
    out.push_str(
        "structure Semantics (C K V W : Type) where\n\
         \x20 defaultVal : V\n\
         \x20 actor : Fin DerivedStage.StepCount → W → K\n\
         \x20 evalScalar : Fin DerivedStage.SCount → (Fin DerivedStage.CoreCount → V) → (Fin DerivedStage.KMapCount → K → V) → V\n\
         \x20 evalMap : Fin DerivedStage.MCount → (Fin DerivedStage.CoreCount → V) → (Fin DerivedStage.KMapCount → K → V) → K → V\n\
         \x20 test : Nat → C → C → W → Prop\n\
         \x20 value : Nat → C → V\n\
         \x20 initExpr : Nat → C → W → V\n\
         \x20 updateExpr : Nat → C → C → W → (Fin HiddenCount → V) → V\n\
         \x20 observe : Nat → C → Prop\n",
    );
    if constrained {
        out.push_str("  actionObserve : Nat → C → C → Prop\n");
    }
    if has_deps {
        out.push_str("  readScalar : C → Fin DerivedStage.CoreCount → V\n  readKMap : C → Fin DerivedStage.KMapCount → K → V\n");
    }
    out.push_str("  number : Int → V\n  string : String → V\n  boolean : Bool → V\n");

    let params = "{C K V W : Type} (sem : Semantics C K V W)";
    writeln!(out, "variable {params}").unwrap();
    let frame_clause = if has_deps {
        write_derived_frame_cond(&mut out, step_pfx);
        " ∧ derivedFrameCond sem choice.1 c d choice.2"
    } else {
        ""
    };
    write_standalone_erasure_for_derived(&mut out, &erasure, &obs, params, frame_clause, constrained);

    let frame_from_step = if has_deps { "hs.2" } else { "⟨fun idx _ => Fin.elim0 idx, fun idx _ _ _ => Fin.elim0 idx⟩" };
    write_derived_model_body(
        &mut out,
        &DerivedModelSpec {
            step_pfx,
            core_state_ty: "C × (Fin HiddenCount → V)",
            key_ty: "K",
            val_ty: "V",
            witness_ty: "W",
            default_val: "sem.defaultVal",
            read_scalar: if has_deps { "fun s idx => sem.readScalar s.1 idx" } else { "fun _ idx => Fin.elim0 idx" },
            read_kmap: if has_deps { "fun s idx k => sem.readKMap s.1 idx k" } else { "fun _ idx _ => Fin.elim0 idx" },
            actor: "sem.actor",
            core_init_expr: "erasureInitial sem c.1 (ib, w) ∧ c.2 = erasureSeed sem c.1 (ib, w)",
            core_step_expr: "erasureStep sem c.1 d.1 (sb, w) ∧ d.2 = erasureUpdate sem c.1 d.1 (sb, w) c.2",
            downstream_sys: "(erasureModel sem).concrete",
            downstream_after: "(erasureModel sem).reduced",
            downstream_proj: "(erasureModel sem).project",
            downstream_cert: "(erasureModel sem).certificate",
            downstream_csys: "(erasureModel sem).constrainedConcrete",
            downstream_cafter: "(erasureModel sem).constrainedReduced",
            downstream_ccert: "(erasureModel sem).constrained_certificate",
            init_iff_proof: "fun _ => ⟨fun ⟨ib, w, hi, hs⟩ => ⟨Sum.inl (ib, w), hi, hs⟩, fun ⟨(ch : _ ⊕ _), hi, hs⟩ => match ch with | Sum.inl (ib, w) => ⟨ib, w, hi, hs⟩ | Sum.inr _ => False.elim hi⟩",
            step_iff_proof: &format!("fun _ _ => ⟨fun ⟨sb, w, ⟨hs, hu⟩, _⟩ => ⟨Sum.inr (sb, w), hs, hu⟩, fun ⟨(ch : _ ⊕ _), hs, hu⟩ => match ch with | Sum.inl _ => False.elim hs | Sum.inr (sb, w) => ⟨sb, w, ⟨hs, hu⟩, {frame_from_step}⟩⟩"),
            constrained,
        },
    );
    let mut decls = String::new();
    write_cert_footer(&mut decls, "(derivedModel sem).DState", constrained, true);
    let axioms: &[&str] = if constrained { &CONSTRAINED_AXIOMS } else { &[] };
    Some(OpenCert::derived(out, &decls, axioms, "GeneratedSequentialProjection", constrained))
}

fn emit_derived_field(program: &Program, derived_plan: &DerivedPlan, field: &PreparedFieldStage, constrained: bool) -> Option<OpenCert> {
    let has_deps = !derived_plan.core_coords.is_empty() || !derived_plan.kmap_vars.is_empty();
    let mut out = String::from(include_str!("../../PipelineCertificate.lean"));
    out.push_str(include_str!("../../DerivedStateCertificate.lean"));
    out.push_str(include_str!("../../FieldCertificate.lean"));
    out.push_str(
        "\nnamespace TlxOptimization.GeneratedSequentialProjection\nopen TlxOptimization PipelineRule DerivedStateRule FieldRule\n",
    );
    out.push_str(SEQ_PROJ_PREAMBLE);
    out.push_str("namespace FieldStage\n");
    out.push_str(&field.body);
    out.push_str("end FieldStage\n");

    let branch_to_orig = pad_field_branch_map(field);
    let step_pfx = write_derived_stage_namespace(&mut out, program, derived_plan, field.branch_count, field.branch_count, &branch_to_orig);
    out.push_str("abbrev FState (C V : Type) := FieldRule.State C FieldStage.Key FieldStage.Phase FieldStage.Field V\n");
    out.push_str(
        "structure Semantics (C K V W : Type) where\n\
         \x20 defaultVal : V\n\
         \x20 actor : Fin DerivedStage.StepCount → W → K\n\
         \x20 field : FieldStage.Semantics C V W\n\
         \x20 evalScalar : Fin DerivedStage.SCount → (Fin DerivedStage.CoreCount → V) → (Fin DerivedStage.KMapCount → K → V) → V\n\
         \x20 evalMap : Fin DerivedStage.MCount → (Fin DerivedStage.CoreCount → V) → (Fin DerivedStage.KMapCount → K → V) → K → V\n",
    );
    if has_deps {
        out.push_str("  readScalar : C → Fin DerivedStage.CoreCount → V\n  readKMap : C → Fin DerivedStage.KMapCount → K → V\n");
    }
    writeln!(out, "variable {{C K V W : Type}} (sem : Semantics C K V W)").unwrap();
    write_framed_field_model(&mut out, step_pfx, has_deps);

    let frame_from_step = if has_deps { "he.2.2" } else { "⟨fun idx _ => Fin.elim0 idx, fun idx _ _ _ => Fin.elim0 idx⟩" };
    write_derived_model_body(
        &mut out,
        &DerivedModelSpec {
            step_pfx,
            core_state_ty: "FState C V",
            key_ty: "K",
            val_ty: "V",
            witness_ty: "W",
            default_val: "sem.defaultVal",
            read_scalar: if has_deps { "fun s idx => sem.readScalar s.1 idx" } else { "fun _ idx => Fin.elim0 idx" },
            read_kmap: if has_deps { "fun s idx k => sem.readKMap s.1 idx k" } else { "fun _ idx _ => Fin.elim0 idx" },
            actor: "sem.actor",
            core_init_expr: "(framedFieldModel sem).initial c.1 ib w ∧ c = (framedFieldModel sem).seed c.1 ib w",
            core_step_expr: "(framedFieldModel sem).enabled c d.1 sb w ∧ d = (framedFieldModel sem).advance c d.1 sb w",
            downstream_sys: "(framedFieldModel sem).concrete",
            downstream_after: "(framedFieldModel sem).reduced",
            downstream_proj: "(framedFieldModel sem).project",
            downstream_cert: "(framedFieldModel sem).certificate",
            downstream_csys: "(framedFieldModel sem).constrainedConcrete",
            downstream_cafter: "(framedFieldModel sem).constrainedReduced",
            downstream_ccert: "(framedFieldModel sem).constrained_certificate",
            init_iff_proof: FIELD_INIT_IFF_CURRIED,
            step_iff_proof: &format!(
                "fun _ _ => ⟨fun ⟨sb, w, ⟨he, ha⟩, _⟩ => ⟨sb, w, he, ha⟩, fun ⟨sb, w, he, ha⟩ => ⟨sb, w, ⟨he, ha⟩, {frame_from_step}⟩⟩"
            ),
            constrained,
        },
    );
    let mut decls = String::new();
    write_cert_footer(&mut decls, "(derivedModel sem).DState", constrained, true);
    let axioms: &[&str] = if constrained { &CONSTRAINED_AXIOMS } else { &[] };
    Some(OpenCert::derived(out, &decls, axioms, "GeneratedSequentialProjection", constrained))
}

#[allow(clippy::too_many_arguments)]
fn emit_derived_erasure_field(
    program: &Program,
    derived_plan: &DerivedPlan,
    eplan: &ErasurePlan,
    e_init: &[Branch],
    e_steps: &[Branch],
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    field: &PreparedFieldStage,
    constrained: bool,
) -> Option<OpenCert> {
    let erasure = prepare_erasure_stage(program, eplan, e_init, e_steps, opaque_vars)?;
    let has_deps = !derived_plan.core_coords.is_empty() || !derived_plan.kmap_vars.is_empty();
    let mut out = String::from(include_str!("../../PipelineCertificate.lean"));
    out.push_str(include_str!("../../DerivedStateCertificate.lean"));
    out.push_str(include_str!("../../ErasureCertificate.lean"));
    out.push_str(include_str!("../../FieldCertificate.lean"));
    out.push_str(
        "\nnamespace TlxOptimization.GeneratedSequentialProjection\n\
         open TlxOptimization PipelineRule DerivedStateRule ErasureRule FieldRule\n",
    );
    out.push_str(SEQ_PROJ_PREAMBLE);
    out.push_str("namespace FieldStage\n");
    out.push_str(&field.body);
    out.push_str("end FieldStage\n");

    let branch_to_orig = pad_field_branch_map(field);
    let step_pfx = write_derived_stage_namespace(&mut out, program, derived_plan, field.branch_count, field.branch_count, &branch_to_orig);
    out.push_str("abbrev FState (C V : Type) := FieldRule.State C FieldStage.Key FieldStage.Phase FieldStage.Field V\n");
    write_erasure_atom_defs(&mut out, &erasure);
    out.push_str(
        "structure Semantics (C K V W : Type) where\n\
         \x20 defaultVal : V\n\
         \x20 actor : Fin DerivedStage.StepCount → W → K\n\
         \x20 field : FieldStage.Semantics C V W\n\
         \x20 evalScalar : Fin DerivedStage.SCount → (Fin DerivedStage.CoreCount → V) → (Fin DerivedStage.KMapCount → K → V) → V\n\
         \x20 evalMap : Fin DerivedStage.MCount → (Fin DerivedStage.CoreCount → V) → (Fin DerivedStage.KMapCount → K → V) → K → V\n\
         \x20 value : Nat → FState C V → V\n\
         \x20 initExpr : Nat → FState C V → W → V\n\
         \x20 updateExpr : Nat → FState C V → FState C V → W → (Fin HiddenCount → V) → V\n\
         \x20 number : Int → V\n\
         \x20 string : String → V\n\
         \x20 boolean : Bool → V\n",
    );
    if has_deps {
        out.push_str("  readScalar : C → Fin DerivedStage.CoreCount → V\n  readKMap : C → Fin DerivedStage.KMapCount → K → V\n");
    }
    let params = "{C K V W : Type} (sem : Semantics C K V W)";
    writeln!(out, "variable {params}").unwrap();
    write_framed_field_model(&mut out, step_pfx, has_deps);
    write_erasure_downstream_bridge(
        &mut out,
        &erasure,
        &ErasureBridgeSpec {
            params,
            state_ty: "FState C V",
            seed_choice_ty: "FieldStage.BranchId × W",
            update_choice_ty: "FieldStage.BranchId × W",
            step_case_branches: Some(&field.case_branches),
            model_choice_ty: "FieldStage.BranchId × W",
            model_initial: "fun f w => (framedFieldModel sem).initial f.1 w.1 w.2 ∧ f = (framedFieldModel sem).seed f.1 w.1 w.2",
            model_seed: "erasureSeed sem",
            model_step: "fun f f' w => (framedFieldModel sem).enabled f f'.1 w.1 w.2 ∧ f' = (framedFieldModel sem).advance f f'.1 w.1 w.2",
            model_update: "erasureUpdate sem",
            downstream_model: "(framedFieldModel sem)",
            downstream_proj: "(framedFieldModel sem).project",
            bridge_suffix: "field",
            composed_proj_name: "erasureFieldProject",
            composed_cert_name: "erasure_field_cert",
            composed_ccert_name: "erasure_field_constrained_cert",
            init_iff_proof: FIELD_INIT_IFF_PROD,
            step_iff_proof: "fun _ _ => Prod.exists",
            constrained,
        },
    );

    let frame_from_step = if has_deps { "hs.1.2.2" } else { "⟨fun idx _ => Fin.elim0 idx, fun idx _ _ _ => Fin.elim0 idx⟩" };
    write_derived_model_body(
        &mut out,
        &DerivedModelSpec {
            step_pfx,
            core_state_ty: "FState C V × (Fin HiddenCount → V)",
            key_ty: "K",
            val_ty: "V",
            witness_ty: "W",
            default_val: "sem.defaultVal",
            read_scalar: if has_deps { "fun s idx => sem.readScalar s.1.1 idx" } else { "fun _ idx => Fin.elim0 idx" },
            read_kmap: if has_deps { "fun s idx k => sem.readKMap s.1.1 idx k" } else { "fun _ idx _ => Fin.elim0 idx" },
            actor: "sem.actor",
            core_init_expr: "((framedFieldModel sem).initial c.1.1 ib w ∧ c.1 = (framedFieldModel sem).seed c.1.1 ib w) ∧ c.2 = erasureSeed sem c.1 (ib, w)",
            core_step_expr: "((framedFieldModel sem).enabled c.1 d.1.1 sb w ∧ d.1 = (framedFieldModel sem).advance c.1 d.1.1 sb w) ∧ d.2 = erasureUpdate sem c.1 d.1 (sb, w) c.2",
            downstream_sys: "(erasureModel sem).concrete",
            downstream_after: "(framedFieldModel sem).reduced",
            downstream_proj: "erasureFieldProject sem",
            downstream_cert: "erasure_field_cert sem",
            downstream_csys: "(erasureModel sem).constrainedConcrete",
            downstream_cafter: "(framedFieldModel sem).constrainedReduced",
            downstream_ccert: "erasure_field_constrained_cert sem",
            init_iff_proof: "fun _ => ⟨fun ⟨ib, w, hi, hs⟩ => ⟨(ib, w), hi, hs⟩, fun ⟨⟨ib, w⟩, hi, hs⟩ => ⟨ib, w, hi, hs⟩⟩",
            step_iff_proof: &format!("fun _ _ => ⟨fun ⟨sb, w, ⟨hs, hu⟩, _⟩ => ⟨(sb, w), hs, hu⟩, fun ⟨⟨sb, w⟩, hs, hu⟩ => ⟨sb, w, ⟨hs, hu⟩, {frame_from_step}⟩⟩"),
            constrained,
        },
    );
    let mut decls = String::new();
    write_cert_footer(&mut decls, "(derivedModel sem).DState", constrained, true);
    let axioms: &[&str] = if constrained { &CONSTRAINED_AXIOMS } else { &[] };
    Some(OpenCert::derived(out, &decls, axioms, "GeneratedSequentialProjection", constrained))
}
