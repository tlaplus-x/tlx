//! Shared Lean 4 stage-bridge builders for sequential `DerivedState`,
//! `Erasure`, `PhaseField`, and `OrbitQuotient` composition.
//!
//! Owns the single implementation of:
//! - [`PreparedErasureStage`] and [`ErasureBridgeSpec`] (`erasureAtom{i}HIR`,
//!   `erasureSeed`, `erasureUpdate`, `erasureModel`, and downstream
//!   `iffCertificate` / `iffConstrainedCertificate` bridge theorems),
//! - [`DerivedModelSpec`] (`derivedModel`, `stageDownstreamCert`, and
//!   `PipelineRule.liftReachableCertificate` composition),
//! - shared `DerivedStage` namespace, `derivedFrameCond` / `framedFieldModel`,
//!   and common certificate footers.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;

use crate::{
    hir::{DefId, VarId},
    optimize::lean::literal,
    Program,
};

use super::super::{
    cert::push_constrained_corollaries,
    derived::{emit::write_derived_spec_tables, DerivedPlan},
    erasure::{emit::Emitter as ErasureEmitter, ErasurePlan},
    Branch, CheckSpec,
};

pub(super) const FIELD_INIT_IFF_PROD: &str =
    "fun s => ⟨fun ⟨⟨b, w⟩, hi, hs⟩ => ⟨s.1, b, w, hi, hs⟩, fun ⟨c, b, w, hi, hs⟩ => by have hc : s.1 = c := congrArg Prod.fst hs; subst hc; exact ⟨(b, w), hi, hs⟩⟩";

pub(super) const FIELD_INIT_IFF_CURRIED: &str =
    "fun s => ⟨fun ⟨b, w, hi, hs⟩ => ⟨s.1, b, w, hi, hs⟩, fun ⟨c, b, w, hi, hs⟩ => by have hc : s.1 = c := congrArg Prod.fst hs; subst hc; exact ⟨b, w, hi, hs⟩⟩";

/// Lowered erasure stage data shared across standalone and composed Lean
/// certificate emitters.
pub(super) struct PreparedErasureStage {
    pub(super) slot_count: usize,
    pub(super) atoms: Vec<String>,
    pub(super) init_guards: Vec<String>,
    pub(super) init_updates: Vec<String>,
    pub(super) step_guards: Vec<String>,
    pub(super) step_updates: Vec<String>,
}

/// Lowered observation/constraint atom calls paired with a
/// [`PreparedErasureStage`] when `Erasure` is the innermost stage.
pub(super) struct PreparedErasureObs {
    pub(super) obs: Vec<String>,
    pub(super) init_obs: Vec<String>,
    pub(super) constraints: Vec<String>,
    pub(super) action_constraints: Vec<String>,
    pub(super) action_obs: Vec<String>,
}

fn prepare_erasure_stage_inner(
    program: &Program,
    eplan: &ErasurePlan,
    initial: &[Branch],
    steps: &[Branch],
    spec: Option<CheckSpec<'_>>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
) -> Option<(PreparedErasureStage, Option<PreparedErasureObs>)> {
    let mut emitter = ErasureEmitter::new(program, &eplan.omitted_whole, &eplan.partial, &eplan.schemas, opaque_vars);
    if emitter.slots.is_empty() {
        return None;
    }
    let init_pairs: Vec<(String, String)> = initial.iter().map(|b| emitter.branch(b, false)).collect::<Option<_>>()?;
    let step_pairs: Vec<(String, String)> = steps.iter().map(|b| emitter.branch(b, true)).collect::<Option<_>>()?;
    let obs = if let Some(s) = spec {
        let lower_state = |em: &mut ErasureEmitter<'_>, es: &[crate::hir::Expr]| -> Option<Vec<String>> {
            es.iter().map(|e| Some(format!("sem.observe {} c", em.atom(e)?))).collect()
        };
        let lower_action = |em: &mut ErasureEmitter<'_>, es: &[crate::hir::Expr]| -> Option<Vec<String>> {
            es.iter().map(|e| Some(format!("sem.actionObserve {} c d", em.atom(e)?))).collect()
        };
        Some(PreparedErasureObs {
            obs: lower_state(&mut emitter, s.invariants)?,
            init_obs: lower_state(&mut emitter, s.init_props)?,
            constraints: lower_state(&mut emitter, s.constraints)?,
            action_constraints: lower_action(&mut emitter, s.action_constraints)?,
            action_obs: lower_action(&mut emitter, s.action_props)?,
        })
    } else {
        None
    };
    let (init_guards, init_updates) = init_pairs.into_iter().unzip();
    let (step_guards, step_updates) = step_pairs.into_iter().unzip();
    let stage = PreparedErasureStage {
        slot_count: emitter.slots.len(),
        atoms: emitter.atoms,
        init_guards,
        init_updates,
        step_guards,
        step_updates,
    };
    Some((stage, obs))
}

pub(super) fn prepare_erasure_stage(
    program: &Program,
    eplan: &ErasurePlan,
    initial: &[Branch],
    steps: &[Branch],
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
) -> Option<PreparedErasureStage> {
    prepare_erasure_stage_inner(program, eplan, initial, steps, None, opaque_vars).map(|(stage, _)| stage)
}

pub(super) fn prepare_erasure_stage_with_obs(
    program: &Program,
    eplan: &ErasurePlan,
    initial: &[Branch],
    steps: &[Branch],
    spec: CheckSpec<'_>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
) -> Option<(PreparedErasureStage, PreparedErasureObs)> {
    let (stage, obs) = prepare_erasure_stage_inner(program, eplan, initial, steps, Some(spec), opaque_vars)?;
    Some((stage, obs?))
}

pub(super) fn write_erasure_atom_defs(out: &mut String, erasure: &PreparedErasureStage) {
    writeln!(out, "abbrev HiddenCount : Nat := {}", erasure.slot_count).unwrap();
    for (i, atom) in erasure.atoms.iter().enumerate() {
        writeln!(out, "def erasureAtom{i}HIR : String := {}", literal(atom)).unwrap();
    }
}

pub(super) fn write_erasure_seed_and_update(
    out: &mut String,
    erasure: &PreparedErasureStage,
    params: &str,
    state_ty: &str,
    seed_choice_ty: &str,
    update_choice_ty: &str,
    step_case_branches: Option<&[usize]>,
) {
    writeln!(
        out,
        "def erasureSeed {params} (c : {state_ty}) (choice : {seed_choice_ty}) : Fin HiddenCount → V :=\n  match choice.1.val with"
    )
    .unwrap();
    for (i, upd) in erasure.init_updates.iter().enumerate() {
        writeln!(out, "  | {i} => {upd}").unwrap();
    }
    out.push_str("  | _ => fun _ => sem.boolean false\n");

    writeln!(
        out,
        "def erasureUpdate {params} (c d : {state_ty}) (choice : {update_choice_ty}) (h : Fin HiddenCount → V) : Fin HiddenCount → V :=\n  match choice.1.val with"
    )
    .unwrap();
    if let Some(case_branches) = step_case_branches {
        for (ci, &orig_b) in case_branches.iter().enumerate() {
            writeln!(out, "  | {ci} => {}", erasure.step_updates[orig_b]).unwrap();
        }
    } else {
        for (i, upd) in erasure.step_updates.iter().enumerate() {
            writeln!(out, "  | {i} => {upd}").unwrap();
        }
    }
    out.push_str("  | _ => fun _ => sem.boolean false\n");
}

/// Parameters describing how an upstream [`PreparedErasureStage`] wraps a
/// downstream Lean stage (`FieldStage`, `FieldSymStage`, or `EquivStage`).
pub(super) struct ErasureBridgeSpec<'a> {
    pub(super) params: &'a str,
    pub(super) state_ty: &'a str,
    pub(super) seed_choice_ty: &'a str,
    pub(super) update_choice_ty: &'a str,
    pub(super) step_case_branches: Option<&'a [usize]>,
    pub(super) model_choice_ty: &'a str,
    pub(super) model_initial: &'a str,
    pub(super) model_seed: &'a str,
    pub(super) model_step: &'a str,
    pub(super) model_update: &'a str,
    pub(super) downstream_model: &'a str,
    pub(super) downstream_proj: &'a str,
    pub(super) bridge_suffix: &'a str,
    pub(super) composed_proj_name: &'a str,
    pub(super) composed_cert_name: &'a str,
    pub(super) composed_ccert_name: &'a str,
    pub(super) init_iff_proof: &'a str,
    pub(super) step_iff_proof: &'a str,
    pub(super) constrained: bool,
}

/// Emit `erasureSeed`, `erasureUpdate`, `erasureModel`, and the downstream
/// `iffCertificate` / `iffConstrainedCertificate` bridge theorems once for any
/// downstream stage (`FieldStage`, `FieldSymStage`, or `EquivStage`).
pub(super) fn write_erasure_downstream_bridge(out: &mut String, erasure: &PreparedErasureStage, spec: &ErasureBridgeSpec<'_>) {
    write_erasure_seed_and_update(
        out,
        erasure,
        spec.params,
        spec.state_ty,
        spec.seed_choice_ty,
        spec.update_choice_ty,
        spec.step_case_branches,
    );
    writeln!(
        out,
        "def erasureModel : ErasureRule.Model ({}) (Fin HiddenCount → V) ({}) where\n\
         \x20 initial := {}\n\
         \x20 seed := {}\n\
         \x20 step := {}\n\
         \x20 update := {}\n\
         \x20 observe := fun s => {}.concrete.safe s",
        spec.state_ty, spec.model_choice_ty, spec.model_initial, spec.model_seed, spec.model_step, spec.model_update, spec.downstream_model,
    )
    .unwrap();
    if spec.constrained {
        writeln!(
            out,
            "  initObserve := fun s => {}.constrainedConcrete.initSafe s\n\
             \x20 constraint := fun s => {}.constrainedConcrete.constraint s\n\
             \x20 actionConstraint := fun s t => {}.constrainedConcrete.actionConstraint s t\n\
             \x20 actionObserve := fun s t => {}.constrainedConcrete.actionSafe s t",
            spec.downstream_model, spec.downstream_model, spec.downstream_model, spec.downstream_model,
        )
        .unwrap();
    }
    writeln!(
        out,
        "theorem erasure_to_{}_cert :\n\
         \x20 Certificate (erasureModel sem).reduced {}.concrete id :=\n\
         \x20 iffCertificate ({}) ({}) (fun _ => Iff.rfl)\n\
         abbrev {} (s : {} × (Fin HiddenCount → V)) := {} (id ((erasureModel sem).project s))\n\
         theorem {} :\n\
         \x20 Certificate (erasureModel sem).concrete {}.reduced ({} sem) := by\n\
         \x20 let c := compose (erasureModel sem).certificate (compose (erasure_to_{}_cert sem) {}.certificate)\n\
         \x20 exact c",
        spec.bridge_suffix,
        spec.downstream_model,
        spec.init_iff_proof,
        spec.step_iff_proof,
        spec.composed_proj_name,
        spec.state_ty,
        spec.downstream_proj,
        spec.composed_cert_name,
        spec.downstream_model,
        spec.composed_proj_name,
        spec.bridge_suffix,
        spec.downstream_model,
    )
    .unwrap();
    if spec.constrained {
        writeln!(
            out,
            "theorem erasure_to_{}_constrained_cert :\n\
             \x20 ConstrainedCertificate (erasureModel sem).constrainedReduced {}.constrainedConcrete id :=\n\
             \x20 iffConstrainedCertificate ({}) ({}) (fun _ => Iff.rfl)\n\
             \x20   (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)\n\
             theorem {} :\n\
             \x20 ConstrainedCertificate (erasureModel sem).constrainedConcrete {}.constrainedReduced ({} sem) := by\n\
             \x20 let c := composeConstrained (erasureModel sem).constrained_certificate\n\
             \x20   (composeConstrained (erasure_to_{}_constrained_cert sem) {}.constrained_certificate)\n\
             \x20 exact c",
            spec.bridge_suffix,
            spec.downstream_model,
            spec.init_iff_proof,
            spec.step_iff_proof,
            spec.composed_ccert_name,
            spec.downstream_model,
            spec.composed_proj_name,
            spec.bridge_suffix,
            spec.downstream_model,
        )
        .unwrap();
    }
}

/// Expose an erasure-fronted composition directly as the top-level `before` /
/// `after` / `project` / `certificate` declarations (when no `DerivedState`
/// stage wraps it).
pub(super) fn write_erasure_as_top_level(
    out: &mut String,
    downstream_model: &str,
    composed_proj_name: &str,
    composed_cert_name: &str,
    composed_ccert_name: &str,
    constrained: bool,
) {
    writeln!(
        out,
        "def before := (erasureModel sem).concrete\n\
         def after := {downstream_model}.reduced\n\
         abbrev project := {composed_proj_name} sem\n\
         theorem certificate : Certificate (before sem) (after sem) (project sem) := {composed_cert_name} sem"
    )
    .unwrap();
    if constrained {
        writeln!(
            out,
            "def constrainedBefore := (erasureModel sem).constrainedConcrete\n\
             def constrainedAfter := {downstream_model}.constrainedReduced\n\
             theorem constrained_certificate :\n\
             \x20 ConstrainedCertificate (constrainedBefore sem) (constrainedAfter sem) (project sem) :=\n\
             \x20 {composed_ccert_name} sem"
        )
        .unwrap();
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

pub(super) fn write_derived_frame_cond(out: &mut String, step_pfx: &str) {
    writeln!(
        out,
        "def derivedFrameCond (sb : Fin DerivedStage.StepCount) (c d : C) (w : W) : Prop :=\n\
         \x20 (∀ idx : Fin DerivedStage.CoreCount, {step_pfx}coreWrites sb idx = false → sem.readScalar d idx = sem.readScalar c idx) ∧\n\
         \x20 (∀ idx : Fin DerivedStage.KMapCount, ∀ k : K,\n\
         \x20   {step_pfx}kmapWritesGlobal sb idx = false → (k ≠ sem.actor sb w ∨ {step_pfx}kmapWritesActor sb idx = false) →\n\
         \x20   sem.readKMap d idx k = sem.readKMap c idx k)"
    )
    .unwrap();
}

pub(super) fn write_framed_field_model(out: &mut String, step_pfx: &str, has_deps: bool) {
    if has_deps {
        write_derived_frame_cond(out, step_pfx);
        out.push_str(
            "def framedFieldModel : FieldRule.Model C FieldStage.Key FieldStage.Phase FieldStage.Field V FieldStage.BranchId W :=\n\
             \x20 { FieldStage.model sem.field with\n\
             \x20   guard := fun b c d w p inp => (FieldStage.model sem.field).guard b c d w p inp ∧ derivedFrameCond sem b c d w }\n",
        );
    } else {
        out.push_str("def framedFieldModel := FieldStage.model sem.field\n");
    }
}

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
