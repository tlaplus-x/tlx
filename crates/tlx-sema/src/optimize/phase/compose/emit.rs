//! Lean `GeneratedSequentialProjection` emitter composing `DerivedState`,
//! `Erasure`, and `PhaseField` sequentially via `TlxOptimization.compose` and
//! `TlxOptimization.composeConstrained` (zero pairwise certificate files).

use std::fmt::Write;

use crate::{optimize::lean::literal, Program};

use super::super::{
    cert::{push_constrained_corollaries, CONSTRAINED_AXIOMS},
    derived::{emit::write_derived_spec_tables, DerivedPlan},
    erasure::{emit::Emitter as ErasureEmitter, ErasurePlan},
    liveness::lean::PreparedFieldStage,
    Branch, CheckSpec, OpenCert,
};

pub(super) const FIELD_INIT_IFF_PROD: &str =
    "fun s => ⟨fun ⟨⟨b, w⟩, hi, hs⟩ => ⟨s.1, b, w, hi, hs⟩, fun ⟨c, b, w, hi, hs⟩ => by have hc : s.1 = c := congrArg Prod.fst hs; subst hc; exact ⟨(b, w), hi, hs⟩⟩";

pub(super) const FIELD_INIT_IFF_CURRIED: &str =
    "fun s => ⟨fun ⟨b, w, hi, hs⟩ => ⟨s.1, b, w, hi, hs⟩, fun ⟨c, b, w, hi, hs⟩ => by have hc : s.1 = c := congrArg Prod.fst hs; subst hc; exact ⟨b, w, hi, hs⟩⟩";

pub(super) fn write_cert_footer(out: &mut String, state_ty: &str, constrained: bool, has_derived: bool) {
    let (opt_correct, deadlock_state_ty) = if has_derived {
        (
            "theorem optimization_correct :\n\
             \x20 (∀ s, Reachable (rawBefore sem) s → (rawBefore sem).safe s) ↔\n\
             \x20 (∀ a, Reachable (rawAfter sem) a → (rawAfter sem).safe a) :=\n\
             \x20 DerivedStateRule.reachable_optimization_correct (certificate sem)",
            format!("{{ x : {state_ty} // Reachable (rawBefore sem) x }}"),
        )
    } else {
        (
            "theorem optimization_correct :\n\
             \x20 (∀ s, Reachable (before sem) s → (before sem).safe s) ↔\n\
             \x20 (∀ a, Reachable (after sem) a → (after sem).safe a) :=\n\
             \x20 TlxOptimization.safety_iff (certificate sem)",
            state_ty.to_string(),
        )
    };
    writeln!(
        out,
        "{opt_correct}\n\
         theorem specification_correct :\n\
         \x20 (∀ s, Reachable (withStuttering (before sem)) s → (before sem).safe s) ↔\n\
         \x20 (∀ a, Reachable (withStuttering (after sem)) a → (after sem).safe a) := by\n\
         \x20 simp only [stuttering_reachable_iff]\n\
         \x20 exact TlxOptimization.safety_iff (certificate sem)\n\
         theorem counterexample_lifts {{a}} (ha : Reachable (after sem) a) (bad : ¬ (after sem).safe a) :\n\
         \x20 ∃ s, Reachable (before sem) s ∧ project sem s = a ∧ ¬ (before sem).safe s := by\n\
         \x20 obtain ⟨s, hs, hp⟩ := TlxOptimization.reachable_backward (certificate sem) ha\n\
         \x20 exact ⟨s, hs, hp, fun ok => bad (hp ▸ ((certificate sem).observe s).mp ok)⟩\n\
         theorem deadlock_preserved (s : {deadlock_state_ty}) :\n\
         \x20 (¬ ∃ t, (before sem).next s t) ↔ (¬ ∃ a, (after sem).next (project sem s) a) := by\n\
         \x20 constructor\n\
         \x20 · intro no ⟨a, ha⟩\n\
         \x20   obtain ⟨t, ht, _⟩ := ((certificate sem).next s a).mp ha\n\
         \x20   exact no ⟨t, ht⟩\n\
         \x20 · intro no ⟨t, ht⟩\n\
         \x20   exact no ⟨project sem t, ((certificate sem).next s (project sem t)).mpr ⟨t, ht, rfl⟩⟩"
    )
    .unwrap();
    if constrained {
        push_constrained_corollaries(out);
    }
}

pub(super) fn write_derived_stage_namespace(
    out: &mut String,
    program: &Program,
    derived_plan: &DerivedPlan,
    init_count: usize,
    step_count: usize,
    branch_to_orig: &[usize],
) -> &'static str {
    let step_map: Vec<usize> = if branch_to_orig.len() == step_count {
        branch_to_orig.to_vec()
    } else {
        (0..step_count).map(|i| branch_to_orig.get(i).copied().unwrap_or(0)).collect()
    };
    out.push_str("namespace DerivedStage\n");
    write_derived_spec_tables(out, program, derived_plan, "", init_count, &step_map);
    out.push_str("end DerivedStage\n");
    "DerivedStage."
}

#[allow(clippy::too_many_arguments)]
fn write_erasure_transfer_defs(
    out: &mut String,
    emitter: &mut ErasureEmitter<'_>,
    initial: &[Branch],
    steps: &[Branch],
    case_branches: &[usize],
    c_ty: &str,
    choice_ty: &str,
    params: &str,
) -> Option<()> {
    let init_pairs: Vec<(String, String)> = initial.iter().map(|b| emitter.branch(b, false)).collect::<Option<_>>()?;
    let step_pairs: Vec<(String, String)> = steps.iter().map(|b| emitter.branch(b, true)).collect::<Option<_>>()?;
    for (i, atom) in emitter.atoms.iter().enumerate() {
        writeln!(out, "def erasureAtom{i}HIR : String := {}", literal(atom)).unwrap();
    }
    writeln!(out, "def erasureSeed {params} (c : {c_ty}) (choice : {choice_ty}) : Fin HiddenCount → V :=\n  match choice.1.val with")
        .unwrap();
    for (i, (_, upd)) in init_pairs.iter().enumerate() {
        writeln!(out, "  | {i} => {upd}").unwrap();
    }
    out.push_str("  | _ => fun _ => sem.boolean false\n");

    writeln!(
        out,
        "def erasureUpdate {params} (c d : {c_ty}) (choice : {choice_ty}) (h : Fin HiddenCount → V) : Fin HiddenCount → V :=\n  match choice.1.val with"
    )
    .unwrap();
    for (ci, &orig_b) in case_branches.iter().enumerate() {
        writeln!(out, "  | {ci} => {}", step_pairs[orig_b].1).unwrap();
    }
    out.push_str("  | _ => fun _ => sem.boolean false\n");
    Some(())
}

/// Emit `GeneratedSequentialProjection` for `Erasure -> PhaseField` (2 stages).
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_erasure_field(
    program: &Program,
    erasure_plan: &ErasurePlan,
    erasure_initial: &[Branch],
    erasure_steps: &[Branch],
    opaque_vars: &std::collections::HashMap<crate::hir::DefId, Option<std::collections::BTreeSet<crate::hir::VarId>>>,
    field: &PreparedFieldStage,
) -> Option<OpenCert> {
    let mut emitter = ErasureEmitter::new(program, &erasure_plan.omitted_whole, &erasure_plan.partial, &erasure_plan.schemas, opaque_vars);
    if emitter.slots.is_empty() {
        return None;
    }
    let constrained = field.constrained;
    let mut out = String::from(include_str!("../../ErasureCertificate.lean"));
    out.push_str(include_str!("../../FieldCertificate.lean"));
    out.push_str(
        "\nnamespace TlxOptimization.GeneratedSequentialProjection\n\
         open TlxOptimization ErasureRule FieldRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n\
         set_option maxHeartbeats 0\n\
         attribute [local instance] Classical.propDecidable\n\
         namespace FieldStage\n",
    );
    out.push_str(&field.body);
    out.push_str("end FieldStage\n");

    writeln!(out, "abbrev FState (C V : Type) := FieldRule.State C FieldStage.Key FieldStage.Phase FieldStage.Field V").unwrap();
    writeln!(out, "abbrev HiddenCount : Nat := {}", emitter.slots.len()).unwrap();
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
    write_erasure_transfer_defs(
        &mut out,
        &mut emitter,
        erasure_initial,
        erasure_steps,
        &field.case_branches,
        "FState C V",
        "FieldStage.BranchId × W",
        params,
    )?;

    out.push_str(
        "def erasureModel : ErasureRule.Model (FState C V) (Fin HiddenCount → V) (FieldStage.BranchId × W) where\n\
         \x20 initial := fun f w => (FieldStage.model sem.field).initial f.1 w.1 w.2 ∧ f = (FieldStage.model sem.field).seed f.1 w.1 w.2\n\
         \x20 seed := erasureSeed sem\n\
         \x20 step := fun f f' w => (FieldStage.model sem.field).enabled f f'.1 w.1 w.2 ∧ f' = (FieldStage.model sem.field).advance f f'.1 w.1 w.2\n\
         \x20 update := erasureUpdate sem\n\
         \x20 observe := fun f => (FieldStage.model sem.field).concrete.safe f\n",
    );
    if constrained {
        out.push_str(
            "  initObserve := fun f => (FieldStage.model sem.field).constrainedConcrete.initSafe f\n\
             \x20 constraint := fun f => (FieldStage.model sem.field).constrainedConcrete.constraint f\n\
             \x20 actionConstraint := fun f f' => (FieldStage.model sem.field).constrainedConcrete.actionConstraint f f'\n\
             \x20 actionObserve := fun f f' => (FieldStage.model sem.field).constrainedConcrete.actionSafe f f'\n",
        );
    }
    writeln!(
        out,
        "theorem erasure_to_field_cert :\n\
         \x20 Certificate (erasureModel sem).reduced (FieldStage.model sem.field).concrete id :=\n\
         \x20 iffCertificate ({FIELD_INIT_IFF_PROD}) (fun _ _ => Prod.exists) (fun _ => Iff.rfl)\n\
         def before := (erasureModel sem).concrete\n\
         def after := (FieldStage.model sem.field).reduced\n\
         abbrev project (s : FState C V × (Fin HiddenCount → V)) : FState C V :=\n\
         \x20 (FieldStage.model sem.field).project (id ((erasureModel sem).project s))\n\
         theorem certificate : Certificate (before sem) (after sem) (project sem) := by\n\
         \x20 let c := compose (erasureModel sem).certificate (compose (erasure_to_field_cert sem) (FieldStage.model sem.field).certificate)\n\
         \x20 exact c"
    )
    .unwrap();
    if constrained {
        writeln!(
            out,
            "theorem erasure_to_field_constrained_cert :\n\
             \x20 ConstrainedCertificate (erasureModel sem).constrainedReduced (FieldStage.model sem.field).constrainedConcrete id :=\n\
             \x20 iffConstrainedCertificate ({FIELD_INIT_IFF_PROD}) (fun _ _ => Prod.exists) (fun _ => Iff.rfl)\n\
             \x20   (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)\n\
             def constrainedBefore := (erasureModel sem).constrainedConcrete\n\
             def constrainedAfter := (FieldStage.model sem.field).constrainedReduced\n\
             theorem constrained_certificate :\n\
             \x20 ConstrainedCertificate (constrainedBefore sem) (constrainedAfter sem) (project sem) := by\n\
             \x20 let c := composeConstrained (erasureModel sem).constrained_certificate\n\
             \x20   (composeConstrained (erasure_to_field_constrained_cert sem) (FieldStage.model sem.field).constrained_certificate)\n\
             \x20 exact c"
        )
        .unwrap();
    }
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
    opaque_vars: &std::collections::HashMap<crate::hir::DefId, Option<std::collections::BTreeSet<crate::hir::VarId>>>,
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

#[allow(clippy::too_many_arguments)]
fn emit_derived_erasure(
    program: &Program,
    derived_plan: &DerivedPlan,
    eplan: &ErasurePlan,
    e_init: &[Branch],
    e_steps: &[Branch],
    e_spec: CheckSpec<'_>,
    opaque_vars: &std::collections::HashMap<crate::hir::DefId, Option<std::collections::BTreeSet<crate::hir::VarId>>>,
    constrained: bool,
) -> Option<OpenCert> {
    let mut emitter = ErasureEmitter::new(program, &eplan.omitted_whole, &eplan.partial, &eplan.schemas, opaque_vars);
    if emitter.slots.is_empty() {
        return None;
    }
    let has_deps = !derived_plan.core_coords.is_empty() || !derived_plan.kmap_vars.is_empty();
    let init_pairs: Vec<(String, String)> = e_init.iter().map(|b| emitter.branch(b, false)).collect::<Option<_>>()?;
    let step_pairs: Vec<(String, String)> = e_steps.iter().map(|b| emitter.branch(b, true)).collect::<Option<_>>()?;
    let obs_terms: Vec<String> =
        e_spec.invariants.iter().map(|e| Some(format!("sem.observe {} c", emitter.atom(e)?))).collect::<Option<_>>()?;
    let init_obs_terms: Vec<String> =
        e_spec.init_props.iter().map(|e| Some(format!("sem.observe {} c", emitter.atom(e)?))).collect::<Option<_>>()?;
    let constr_terms: Vec<String> =
        e_spec.constraints.iter().map(|e| Some(format!("sem.observe {} c", emitter.atom(e)?))).collect::<Option<_>>()?;
    let aconstr_terms: Vec<String> =
        e_spec.action_constraints.iter().map(|e| Some(format!("sem.actionObserve {} c d", emitter.atom(e)?))).collect::<Option<_>>()?;
    let aobs_terms: Vec<String> =
        e_spec.action_props.iter().map(|e| Some(format!("sem.actionObserve {} c d", emitter.atom(e)?))).collect::<Option<_>>()?;

    let mut out = String::from(include_str!("../../PipelineCertificate.lean"));
    out.push_str(include_str!("../../DerivedStateCertificate.lean"));
    out.push_str(include_str!("../../ErasureCertificate.lean"));
    out.push_str(
        "\nnamespace TlxOptimization.GeneratedSequentialProjection\n\
         open TlxOptimization PipelineRule DerivedStateRule ErasureRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n\
         set_option maxHeartbeats 0\n\
         attribute [local instance] Classical.propDecidable\n",
    );
    let step_map: Vec<usize> = (0..e_steps.len()).collect();
    let step_pfx = write_derived_stage_namespace(&mut out, program, derived_plan, e_init.len(), e_steps.len(), &step_map);
    writeln!(out, "abbrev HiddenCount : Nat := {}", emitter.slots.len()).unwrap();
    for (i, atom) in emitter.atoms.iter().enumerate() {
        writeln!(out, "def erasureAtom{i}HIR : String := {}", literal(atom)).unwrap();
    }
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
        out.push_str(
            "  readScalar : C → Fin DerivedStage.CoreCount → V\n\
             \x20 readKMap : C → Fin DerivedStage.KMapCount → K → V\n",
        );
    }
    out.push_str("  number : Int → V\n  string : String → V\n  boolean : Bool → V\n");

    let params = "{C K V W : Type} (sem : Semantics C K V W)";
    writeln!(out, "variable {params}").unwrap();
    let frame_clause = if has_deps {
        writeln!(
            out,
            "def derivedFrameCond (sb : Fin DerivedStage.StepCount) (c d : C) (w : W) : Prop :=\n\
             \x20 (∀ idx : Fin DerivedStage.CoreCount, {step_pfx}coreWrites sb idx = false → sem.readScalar d idx = sem.readScalar c idx) ∧\n\
             \x20 (∀ idx : Fin DerivedStage.KMapCount, ∀ k : K,\n\
             \x20   {step_pfx}kmapWritesGlobal sb idx = false → (k ≠ sem.actor sb w ∨ {step_pfx}kmapWritesActor sb idx = false) →\n\
             \x20   sem.readKMap d idx k = sem.readKMap c idx k)"
        )
        .unwrap();
        " ∧ derivedFrameCond sem choice.1 c d choice.2"
    } else {
        ""
    };

    writeln!(out, "def erasureInitial {params} (c : C) (choice : Fin DerivedStage.InitCount × W) : Prop :=\n  match choice.1.val with")
        .unwrap();
    for (i, (g, _)) in init_pairs.iter().enumerate() {
        writeln!(out, "  | {i} => {g}").unwrap();
    }
    out.push_str("  | _ => False\n");
    writeln!(
        out,
        "def erasureSeed {params} (c : C) (choice : Fin DerivedStage.InitCount × W) : Fin HiddenCount → V :=\n  match choice.1.val with"
    )
    .unwrap();
    for (i, (_, u)) in init_pairs.iter().enumerate() {
        writeln!(out, "  | {i} => {u}").unwrap();
    }
    out.push_str("  | _ => fun _ => sem.boolean false\n");
    writeln!(out, "def erasureStep {params} (c d : C) (choice : Fin DerivedStage.StepCount × W) : Prop :=\n  (match choice.1.val with")
        .unwrap();
    for (i, (g, _)) in step_pairs.iter().enumerate() {
        writeln!(out, "  | {i} => {g}").unwrap();
    }
    writeln!(out, "  | _ => False){frame_clause}").unwrap();
    writeln!(out, "def erasureUpdate {params} (c d : C) (choice : Fin DerivedStage.StepCount × W) (h : Fin HiddenCount → V) : Fin HiddenCount → V :=\n  match choice.1.val with").unwrap();
    for (i, (_, u)) in step_pairs.iter().enumerate() {
        writeln!(out, "  | {i} => {u}").unwrap();
    }
    out.push_str("  | _ => fun _ => sem.boolean false\n");

    let join_conj = |xs: &[String]| if xs.is_empty() { "True".to_string() } else { xs.join(" ∧ ") };
    writeln!(out, "def erasureObserve {params} (c : C) : Prop := {}", join_conj(&obs_terms)).unwrap();
    if constrained {
        writeln!(out, "def erasureInitObserve {params} (c : C) : Prop := {}", join_conj(&init_obs_terms)).unwrap();
        writeln!(out, "def erasureConstraint {params} (c : C) : Prop := {}", join_conj(&constr_terms)).unwrap();
        writeln!(out, "def erasureActionConstraint {params} (c d : C) : Prop := {}", join_conj(&aconstr_terms)).unwrap();
        writeln!(out, "def erasureActionObserve {params} (c d : C) : Prop := {}", join_conj(&aobs_terms)).unwrap();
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
        "\nnamespace TlxOptimization.GeneratedSequentialProjection\n\
         open TlxOptimization PipelineRule DerivedStateRule FieldRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n\
         set_option maxHeartbeats 0\n\
         attribute [local instance] Classical.propDecidable\n\
         namespace FieldStage\n",
    );
    out.push_str(&field.body);
    out.push_str("end FieldStage\n");

    let mut branch_to_orig = field.case_branches.clone();
    while branch_to_orig.len() < field.branch_count {
        branch_to_orig.push(0);
    }
    let step_pfx = write_derived_stage_namespace(&mut out, program, derived_plan, field.branch_count, field.branch_count, &branch_to_orig);
    writeln!(out, "abbrev FState (C V : Type) := FieldRule.State C FieldStage.Key FieldStage.Phase FieldStage.Field V").unwrap();
    out.push_str(
        "structure Semantics (C K V W : Type) where\n\
         \x20 defaultVal : V\n\
         \x20 actor : Fin DerivedStage.StepCount → W → K\n\
         \x20 field : FieldStage.Semantics C V W\n\
         \x20 evalScalar : Fin DerivedStage.SCount → (Fin DerivedStage.CoreCount → V) → (Fin DerivedStage.KMapCount → K → V) → V\n\
         \x20 evalMap : Fin DerivedStage.MCount → (Fin DerivedStage.CoreCount → V) → (Fin DerivedStage.KMapCount → K → V) → K → V\n",
    );
    if has_deps {
        out.push_str(
            "  readScalar : C → Fin DerivedStage.CoreCount → V\n\
             \x20 readKMap : C → Fin DerivedStage.KMapCount → K → V\n",
        );
    }
    let params = "{C K V W : Type} (sem : Semantics C K V W)";
    writeln!(out, "variable {params}").unwrap();

    if has_deps {
        writeln!(
            out,
            "def derivedFrameCond (sb : Fin DerivedStage.StepCount) (c d : C) (w : W) : Prop :=\n\
             \x20 (∀ idx : Fin DerivedStage.CoreCount, {step_pfx}coreWrites sb idx = false → sem.readScalar d idx = sem.readScalar c idx) ∧\n\
             \x20 (∀ idx : Fin DerivedStage.KMapCount, ∀ k : K,\n\
             \x20   {step_pfx}kmapWritesGlobal sb idx = false → (k ≠ sem.actor sb w ∨ {step_pfx}kmapWritesActor sb idx = false) →\n\
             \x20   sem.readKMap d idx k = sem.readKMap c idx k)\n\
             def framedFieldModel : FieldRule.Model C FieldStage.Key FieldStage.Phase FieldStage.Field V FieldStage.BranchId W :=\n\
             \x20 {{ FieldStage.model sem.field with\n\
             \x20   guard := fun b c d w p inp => (FieldStage.model sem.field).guard b c d w p inp ∧ derivedFrameCond sem b c d w }}"
        )
        .unwrap();
    } else {
        out.push_str("def framedFieldModel := FieldStage.model sem.field\n");
    }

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
    opaque_vars: &std::collections::HashMap<crate::hir::DefId, Option<std::collections::BTreeSet<crate::hir::VarId>>>,
    field: &PreparedFieldStage,
    constrained: bool,
) -> Option<OpenCert> {
    let mut emitter = ErasureEmitter::new(program, &eplan.omitted_whole, &eplan.partial, &eplan.schemas, opaque_vars);
    if emitter.slots.is_empty() {
        return None;
    }
    let has_deps = !derived_plan.core_coords.is_empty() || !derived_plan.kmap_vars.is_empty();
    let mut out = String::from(include_str!("../../PipelineCertificate.lean"));
    out.push_str(include_str!("../../DerivedStateCertificate.lean"));
    out.push_str(include_str!("../../ErasureCertificate.lean"));
    out.push_str(include_str!("../../FieldCertificate.lean"));
    out.push_str(
        "\nnamespace TlxOptimization.GeneratedSequentialProjection\n\
         open TlxOptimization PipelineRule DerivedStateRule ErasureRule FieldRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n\
         set_option maxHeartbeats 0\n\
         attribute [local instance] Classical.propDecidable\n\
         namespace FieldStage\n",
    );
    out.push_str(&field.body);
    out.push_str("end FieldStage\n");

    let mut branch_to_orig = field.case_branches.clone();
    while branch_to_orig.len() < field.branch_count {
        branch_to_orig.push(0);
    }
    let step_pfx = write_derived_stage_namespace(&mut out, program, derived_plan, field.branch_count, field.branch_count, &branch_to_orig);
    writeln!(out, "abbrev FState (C V : Type) := FieldRule.State C FieldStage.Key FieldStage.Phase FieldStage.Field V").unwrap();
    writeln!(out, "abbrev HiddenCount : Nat := {}", emitter.slots.len()).unwrap();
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
        out.push_str(
            "  readScalar : C → Fin DerivedStage.CoreCount → V\n\
             \x20 readKMap : C → Fin DerivedStage.KMapCount → K → V\n",
        );
    }
    let params = "{C K V W : Type} (sem : Semantics C K V W)";
    writeln!(out, "variable {params}").unwrap();
    write_erasure_transfer_defs(
        &mut out,
        &mut emitter,
        e_init,
        e_steps,
        &field.case_branches,
        "FState C V",
        "FieldStage.BranchId × W",
        params,
    )?;

    if has_deps {
        writeln!(
            out,
            "def derivedFrameCond (sb : Fin DerivedStage.StepCount) (c d : C) (w : W) : Prop :=\n\
             \x20 (∀ idx : Fin DerivedStage.CoreCount, {step_pfx}coreWrites sb idx = false → sem.readScalar d idx = sem.readScalar c idx) ∧\n\
             \x20 (∀ idx : Fin DerivedStage.KMapCount, ∀ k : K,\n\
             \x20   {step_pfx}kmapWritesGlobal sb idx = false → (k ≠ sem.actor sb w ∨ {step_pfx}kmapWritesActor sb idx = false) →\n\
             \x20   sem.readKMap d idx k = sem.readKMap c idx k)\n\
             def framedFieldModel : FieldRule.Model C FieldStage.Key FieldStage.Phase FieldStage.Field V FieldStage.BranchId W :=\n\
             \x20 {{ FieldStage.model sem.field with\n\
             \x20   guard := fun b c d w p inp => (FieldStage.model sem.field).guard b c d w p inp ∧ derivedFrameCond sem b c d w }}"
        )
        .unwrap();
    } else {
        out.push_str("def framedFieldModel := FieldStage.model sem.field\n");
    }

    out.push_str(
        "def erasureModel : ErasureRule.Model (FState C V) (Fin HiddenCount → V) (FieldStage.BranchId × W) where\n\
         \x20 initial := fun f w => (framedFieldModel sem).initial f.1 w.1 w.2 ∧ f = (framedFieldModel sem).seed f.1 w.1 w.2\n\
         \x20 seed := erasureSeed sem\n\
         \x20 step := fun f f' w => (framedFieldModel sem).enabled f f'.1 w.1 w.2 ∧ f' = (framedFieldModel sem).advance f f'.1 w.1 w.2\n\
         \x20 update := erasureUpdate sem\n\
         \x20 observe := fun f => (framedFieldModel sem).concrete.safe f\n",
    );
    if constrained {
        out.push_str(
            "  initObserve := fun f => (framedFieldModel sem).constrainedConcrete.initSafe f\n\
             \x20 constraint := fun f => (framedFieldModel sem).constrainedConcrete.constraint f\n\
             \x20 actionConstraint := fun f f' => (framedFieldModel sem).constrainedConcrete.actionConstraint f f'\n\
             \x20 actionObserve := fun f f' => (framedFieldModel sem).constrainedConcrete.actionSafe f f'\n",
        );
    }
    writeln!(
        out,
        "theorem erasure_to_field_cert :\n\
         \x20 Certificate (erasureModel sem).reduced (framedFieldModel sem).concrete id :=\n\
         \x20 iffCertificate ({FIELD_INIT_IFF_PROD}) (fun _ _ => Prod.exists) (fun _ => Iff.rfl)\n\
         abbrev erasureFieldProject (s : FState C V × (Fin HiddenCount → V)) : FState C V :=\n\
         \x20 (framedFieldModel sem).project (id ((erasureModel sem).project s))\n\
         theorem erasure_field_cert :\n\
         \x20 Certificate (erasureModel sem).concrete (framedFieldModel sem).reduced (erasureFieldProject sem) := by\n\
         \x20 let c := compose (erasureModel sem).certificate (compose (erasure_to_field_cert sem) (framedFieldModel sem).certificate)\n\
         \x20 exact c"
    )
    .unwrap();
    if constrained {
        writeln!(
            out,
            "theorem erasure_to_field_constrained_cert :\n\
             \x20 ConstrainedCertificate (erasureModel sem).constrainedReduced (framedFieldModel sem).constrainedConcrete id :=\n\
             \x20 iffConstrainedCertificate ({FIELD_INIT_IFF_PROD}) (fun _ _ => Prod.exists) (fun _ => Iff.rfl)\n\
             \x20   (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)\n\
             theorem erasure_field_constrained_cert :\n\
             \x20 ConstrainedCertificate (erasureModel sem).constrainedConcrete (framedFieldModel sem).constrainedReduced (erasureFieldProject sem) := by\n\
             \x20 let c := composeConstrained (erasureModel sem).constrained_certificate\n\
             \x20   (composeConstrained (erasure_to_field_constrained_cert sem) (framedFieldModel sem).constrained_certificate)\n\
             \x20 exact c"
        )
        .unwrap();
    }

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

pub(super) struct DerivedModelSpec<'a> {
    pub(super) step_pfx: &'a str,
    pub(super) core_state_ty: &'a str,
    pub(super) key_ty: &'a str,
    pub(super) val_ty: &'a str,
    pub(super) witness_ty: &'a str,
    pub(super) default_val: &'a str,
    pub(super) read_scalar: &'a str,
    pub(super) read_kmap: &'a str,
    pub(super) actor: &'a str,
    pub(super) core_init_expr: &'a str,
    pub(super) core_step_expr: &'a str,
    pub(super) downstream_sys: &'a str,
    pub(super) downstream_after: &'a str,
    pub(super) downstream_proj: &'a str,
    pub(super) downstream_cert: &'a str,
    pub(super) downstream_csys: &'a str,
    pub(super) downstream_cafter: &'a str,
    pub(super) downstream_ccert: &'a str,
    pub(super) init_iff_proof: &'a str,
    pub(super) step_iff_proof: &'a str,
    pub(super) constrained: bool,
}

pub(super) fn write_derived_model_body(out: &mut String, s: &DerivedModelSpec<'_>) {
    writeln!(
        out,
        "def derivedModel : DerivedStateRule.Model ({}) ({}) ({}) ({})\n\
         \x20   DerivedStage.CoreCount DerivedStage.KMapCount DerivedStage.SCount DerivedStage.MCount\n\
         \x20   DerivedStage.InitCount DerivedStage.StepCount where\n\
         \x20 scalarDeps := DerivedStage.scalarDeps\n\
         \x20 scalarKMapDeps := DerivedStage.scalarKMapDeps\n\
         \x20 mapScalarDeps := DerivedStage.mapScalarDeps\n\
         \x20 mapKeyedDeps := DerivedStage.mapKeyedDeps\n\
         \x20 mapGlobalKMapDeps := DerivedStage.mapGlobalKMapDeps\n\
         \x20 initScalarOk := DerivedStage.initScalarOk\n\
         \x20 initMapOk := DerivedStage.initMapOk\n\
         \x20 coreWrites := {}coreWrites\n\
         \x20 kmapWritesActor := {}kmapWritesActor\n\
         \x20 kmapWritesGlobal := {}kmapWritesGlobal\n\
         \x20 stepScalarUpd := {}stepScalarUpd\n\
         \x20 stepMapUpd := {}stepMapUpd\n\
         \x20 nonEmpty := by decide\n\
         \x20 initScalarPreserved := by decide\n\
         \x20 initMapPreserved := by decide\n\
         \x20 stepScalarPreserved := by decide\n\
         \x20 stepMapPreserved := by decide\n\
         \x20 defaultVal := {}\n\
         \x20 readScalar := {}\n\
         \x20 readKMap := {}\n\
         \x20 evalScalar := sem.evalScalar\n\
         \x20 evalMap := sem.evalMap\n\
         \x20 initGuard := fun ib c w => {}\n\
         \x20 stepGuard := fun sb c d w => {}\n\
         \x20 actor := {}\n\
         \x20 observe := fun c _ => ({}).safe c",
        s.core_state_ty,
        s.key_ty,
        s.val_ty,
        s.witness_ty,
        s.step_pfx,
        s.step_pfx,
        s.step_pfx,
        s.step_pfx,
        s.step_pfx,
        s.default_val,
        s.read_scalar,
        s.read_kmap,
        s.core_init_expr,
        s.core_step_expr,
        s.actor,
        s.downstream_sys,
    )
    .unwrap();
    if s.constrained {
        writeln!(
            out,
            "  initObserve := fun c _ => ({}).initSafe c\n\
             \x20 constraint := fun c _ => ({}).constraint c\n\
             \x20 actionConstraint := fun c d _ _ => ({}).actionConstraint c d\n\
             \x20 actionObserve := fun c d _ _ => ({}).actionSafe c d",
            s.downstream_csys, s.downstream_csys, s.downstream_csys, s.downstream_csys,
        )
        .unwrap();
    }
    writeln!(
        out,
        "theorem derived_to_downstream_raw :\n\
         \x20 Certificate (derivedModel sem).reduced ({}) id :=\n\
         \x20 iffCertificate ({}) ({}) (fun _ => Iff.rfl)\n\
         def rawBefore := (derivedModel sem).concrete\n\
         def before := PipelineRule.reachableSystem (rawBefore sem)\n\
         def rawAfter := {}\n\
         def after := PipelineRule.reachableSystem (rawAfter sem)\n\
         theorem stageDownstreamCert : Certificate (derivedModel sem).reduced (rawAfter sem) (fun c => ({}) (id c)) := by\n\
         \x20 let c := compose (derived_to_downstream_raw sem) ({})\n\
         \x20 exact c\n\
         abbrev project (s : {{ x : (derivedModel sem).DState // Reachable (rawBefore sem) x }}) :\n\
         \x20   {{ y // Reachable (rawAfter sem) y }} :=\n\
         \x20 PipelineRule.liftProject (stageDownstreamCert sem) ((derivedModel sem).reachProject s)\n\
         theorem certificate : Certificate (before sem) (after sem) (project sem) := by\n\
         \x20 let c := compose (derivedModel sem).certificate (PipelineRule.liftReachableCertificate (stageDownstreamCert sem))\n\
         \x20 exact c",
        s.downstream_sys, s.init_iff_proof, s.step_iff_proof, s.downstream_after, s.downstream_proj, s.downstream_cert,
    )
    .unwrap();
    if s.constrained {
        writeln!(
            out,
            "theorem derived_to_downstream_constrained_raw :\n\
             \x20 ConstrainedCertificate (derivedModel sem).constrainedReduced ({}) id :=\n\
             \x20 iffConstrainedCertificate ({}) ({}) (fun _ => Iff.rfl)\n\
             \x20   (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)\n\
             def constrainedBefore := PipelineRule.reachableConstrainedSystem (derivedModel sem).constrainedConcrete\n\
             def constrainedRawAfter := {}\n\
             def constrainedAfter := PipelineRule.reachableConstrainedSystem (constrainedRawAfter sem)\n\
             theorem stageDownstreamCCert :\n\
             \x20 ConstrainedCertificate (derivedModel sem).constrainedReduced (constrainedRawAfter sem) (fun c => ({}) (id c)) := by\n\
             \x20 let c := composeConstrained (derived_to_downstream_constrained_raw sem) ({})\n\
             \x20 exact c\n\
             theorem constrained_certificate :\n\
             \x20 ConstrainedCertificate (constrainedBefore sem) (constrainedAfter sem) (project sem) := by\n\
             \x20 let c := composeConstrained (derivedModel sem).constrained_certificate\n\
             \x20   (PipelineRule.liftReachableConstrainedCertificate (stageDownstreamCCert sem))\n\
             \x20 exact c",
            s.downstream_csys, s.init_iff_proof, s.step_iff_proof, s.downstream_cafter, s.downstream_proj, s.downstream_ccert,
        )
        .unwrap();
    }
}
