//! Standalone `GeneratedMessageCount` Lean 4 certificate emitter over
//! `PipelineCertificate.lean`, `TemporalLogic.lean`, and
//! `MessageCountCertificate.lean`.

use std::fmt::Write;

use crate::{optimize::lean::literal, Program};

use super::super::cert::OpenCert;
use super::{BufShape, MessageCountPlan};

const TEMPORAL_AXIOMS: [&str; 4] = ["trace_projects", "reduced_trace_lifts", "temporal_optimization_correct", "reduced_lasso_lifts"];

const CONSTRAINED_AXIOMS: [&str; 2] = ["constrained_certificate", "constrained_optimization_correct"];

/// Emit a standalone `GeneratedMessageCount` certificate covering safety,
/// optional constrained safety, and optional `WF`/`SF`/LTL temporal liveness
/// with 2-round concrete periodic lasso lifting.
pub(super) fn emit_standalone(program: &Program, plan: &MessageCountPlan) -> Option<OpenCert> {
    let idx_count = match &plan.buf_shape {
        BufShape::Scalar => 1usize,
        BufShape::Indexed { idx_atoms, .. } => idx_atoms.len(),
    };
    let tag_count = plan.tag_domain_cardinality();
    let ident_count = plan.hidden_domain_cardinality();
    let init_count = plan.init_branches.len();
    let step_count = plan.step_branches.len();
    let state_atom_count = plan.state_atoms.len();
    let action_atom_count = plan.action_atoms.len();
    let fair_count = plan.fairness.len();
    let constrained = plan.is_constrained();

    let mut out = String::new();
    out.push('\n');
    out.push_str(include_str!("../../PipelineCertificate.lean"));
    out.push('\n');
    out.push_str(include_str!("../../TemporalLogic.lean"));
    out.push('\n');
    out.push_str(include_str!("../../MessageCountCertificate.lean"));
    out.push_str(
        "\nnamespace TlxOptimization.GeneratedMessageCount\n\
         open TlxOptimization PipelineRule MessageCountRule\n\
         noncomputable section\n\n",
    );

    let buf_name = &program.vars[plan.buf_var.idx()].name;
    let tag_names: Vec<String> = plan.tag_fields.iter().map(|k| k.display_name()).collect();
    let hidden_names: Vec<String> = plan.hidden_fields.iter().map(|k| k.display_name()).collect();

    writeln!(out, "def bufferVarName : String := {}", literal(buf_name)).unwrap();
    writeln!(out, "def tagFieldsDesc : String := {}", literal(&tag_names.join(", "))).unwrap();
    writeln!(out, "def hiddenFieldsDesc : String := {}", literal(&hidden_names.join(", "))).unwrap();
    writeln!(out, "def poolHIR : String := {}", literal(&format!("{:?}", plan.pool))).unwrap();
    writeln!(out, "abbrev IdxCount : Nat := {idx_count}").unwrap();
    writeln!(out, "abbrev TagCount : Nat := {tag_count}").unwrap();
    writeln!(out, "abbrev IdentCount : Nat := {ident_count}").unwrap();
    writeln!(out, "abbrev InitCount : Nat := {init_count}").unwrap();
    writeln!(out, "abbrev StepCount : Nat := {step_count}").unwrap();
    writeln!(out, "abbrev StateAtomCount : Nat := {state_atom_count}").unwrap();
    writeln!(out, "abbrev ActionAtomCount : Nat := {action_atom_count}").unwrap();
    writeln!(out, "abbrev FairCount : Nat := {fair_count}").unwrap();
    out.push_str(
        "\nabbrev Elem := Fin TagCount × Fin IdentCount\n\
         def allElems : List Elem := prodList (List.finRange TagCount) (List.finRange IdentCount)\n\
         theorem allElems_nodup : allElems.Nodup :=\n\
         \x20 prodList_nodup (List.nodup_finRange TagCount) (List.nodup_finRange IdentCount)\n\
         theorem allElems_complete : ∀ e : Elem, e ∈ allElems :=\n\
         \x20 fun e => mem_prodList (List.mem_finRange e.1) (List.mem_finRange e.2)\n\n",
    );

    write_plan_tables(&mut out, plan);
    write_standalone_hir_strings(&mut out, plan);
    write_semantics_and_model(&mut out, plan);

    let mut decls = String::new();
    let mut axioms: Vec<&'static str> = Vec::new();
    decls.push_str(
        "def rawBefore := (model sem).concrete\n\
         def rawAfter := (model sem).reduced\n\
         def before := reachableSystem (model sem).concrete\n\
         def after := reachableSystem (model sem).reduced\n\
         def project := (model sem).application.project\n\
         theorem certificate : Certificate (before sem) (after sem) (project sem) :=\n\
         \x20 (model sem).certificate\n\
         theorem optimization_correct :\n\
         \x20 (∀ s, Reachable (rawBefore sem) s → (rawBefore sem).safe s) ↔\n\
         \x20 (∀ a, Reachable (rawAfter sem) a → (rawAfter sem).safe a) :=\n\
         \x20 (model sem).optimization_correct\n\
         theorem specification_correct :\n\
         \x20 (∀ s, Reachable (withStuttering (rawBefore sem)) s → (rawBefore sem).safe s) ↔\n\
         \x20 (∀ a, Reachable (withStuttering (rawAfter sem)) a → (rawAfter sem).safe a) :=\n\
         \x20 (model sem).specification_correct\n\
         theorem counterexample_lifts {a} (ha : Reachable (rawAfter sem) a) (bad : ¬ (rawAfter sem).safe a) :\n\
         \x20 ∃ s, Reachable (rawBefore sem) s ∧ (model sem).project s = a ∧ ¬ (rawBefore sem).safe s :=\n\
         \x20 (model sem).counterexample_lifts ha bad\n\
         theorem deadlock_preserved {s : (model sem).ConcreteState} (hs : Reachable (rawBefore sem) s) :\n\
         \x20 (¬ ∃ t, (rawBefore sem).next s t) ↔ (¬ ∃ a, (rawAfter sem).next ((model sem).project s) a) :=\n\
         \x20 (model sem).deadlock_preserved hs\n",
    );

    if constrained {
        decls.push_str(
            "def constrainedBefore := reachableConstrainedSystem (model sem).constrainedConcrete\n\
             def constrainedAfter := reachableConstrainedSystem (model sem).constrainedReduced\n\
             theorem constrained_certificate :\n\
             \x20 ConstrainedCertificate (constrainedBefore sem) (constrainedAfter sem) (project sem) :=\n\
             \x20 (model sem).constrained_certificate\n\
             theorem constrained_optimization_correct :\n\
             \x20 ConstrainedSafe (model sem).constrainedConcrete ↔ ConstrainedSafe (model sem).constrainedReduced :=\n\
             \x20 (model sem).constrained_optimization_correct\n",
        );
        axioms.extend_from_slice(&CONSTRAINED_AXIOMS);
    }

    if plan.is_temporal {
        decls.push_str(
            "theorem trace_projects (σ : Nat → (model sem).ConcreteState)\n\
             \x20 (hσ : (model sem).ConcreteFairTrace σ) :\n\
             \x20 let τ : Nat → (model sem).ReducedState := fun n => (model sem).project (σ n)\n\
             \x20 (model sem).ReducedFairTrace τ ∧\n\
             \x20   ∀ φ n, (model sem).evalConcreteLtl φ σ n ↔ (model sem).evalReducedLtl φ τ n :=\n\
             \x20 (model sem).trace_projects σ hσ\n\
             theorem reduced_trace_lifts (τ : Nat → (model sem).ReducedState)\n\
             \x20 (hτ : (model sem).ReducedFairTrace τ) :\n\
             \x20 ∃ σ : Nat → (model sem).ConcreteState,\n\
             \x20   (model sem).ConcreteFairTrace σ ∧\n\
             \x20   (∀ n, (model sem).project (σ n) = τ n) ∧\n\
             \x20   (∀ φ n, (model sem).evalConcreteLtl φ σ n ↔ (model sem).evalReducedLtl φ τ n) :=\n\
             \x20 (model sem).reduced_trace_lifts τ hτ\n\
             theorem temporal_optimization_correct (φ : LtlFormula StateAtomCount ActionAtomCount) :\n\
             \x20 (∀ σ, (model sem).ConcreteFairTrace σ → (model sem).evalConcreteLtl φ σ 0) ↔\n\
             \x20 (∀ τ, (model sem).ReducedFairTrace τ → (model sem).evalReducedLtl φ τ 0) :=\n\
             \x20 (model sem).temporal_optimization_correct φ\n\
             theorem reduced_lasso_lifts (lasso : (model sem).ReducedLasso)\n\
             \x20 (hfair : (model sem).ReducedFairTrace lasso.trace) :\n\
             \x20 ∃ cl : ConcreteLasso (model sem).ConcreteState,\n\
             \x20   cl.prefixLen = lasso.prefixLen + lasso.cycleLen ∧\n\
             \x20   cl.cycleLen = lasso.cycleLen ∧\n\
             \x20   (model sem).ConcreteFairTrace cl.trace ∧\n\
             \x20   (∀ n, (model sem).project (cl.trace n) = lasso.trace n) ∧\n\
             \x20   (∀ φ, (model sem).evalConcreteLtl φ cl.trace 0 ↔ (model sem).evalReducedLtl φ lasso.trace 0) :=\n\
             \x20 (model sem).reduced_lasso_lifts lasso hfair\n",
        );
        axioms.extend_from_slice(&TEMPORAL_AXIOMS);
    }

    Some(OpenCert::derived(out, &decls, &axioms, "GeneratedMessageCount", constrained))
}

/// Emit the shared Lean branch-kind, pool-monotonicity, preservation-theorem,
/// and fairness-flag tables used by both standalone (`GeneratedMessageCount`)
/// and composed symmetry (`GeneratedMessageCountSymmetry` /
/// `GeneratedMessageCountTemporalSymmetry`) certificates.
pub(super) fn write_plan_tables(out: &mut String, plan: &MessageCountPlan) {
    out.push_str("def initKind (ib : Fin InitCount) : InitBufKind :=\n  match ib.val with\n");
    for (i, ib) in plan.init_branches.iter().enumerate() {
        writeln!(out, "  | {i} => {}", ib.kind.lean_name()).unwrap();
    }
    out.push_str("  | _ => .bad\n\n");

    out.push_str("def stepKind (sb : Fin StepCount) : StepBufKind :=\n  match sb.val with\n");
    for (i, sb) in plan.step_branches.iter().enumerate() {
        writeln!(out, "  | {i} => {}", sb.kind.lean_name()).unwrap();
    }
    out.push_str("  | _ => .bad\n\n");

    out.push_str("def poolMonotone (sb : Fin StepCount) : Bool :=\n  match sb.val with\n");
    for (i, sb) in plan.step_branches.iter().enumerate() {
        writeln!(out, "  | {i} => {}", sb.pool_monotone).unwrap();
    }
    out.push_str("  | _ => false\n\n");

    out.push_str(
        "theorem initPreserved : ∀ ib : Fin InitCount, initOk (initKind ib) = true := by decide\n\
         theorem stepPreserved : ∀ sb : Fin StepCount, stepOk (stepKind sb) (poolMonotone sb) = true := by decide\n\n",
    );

    out.push_str("def fairStrong (k : Fin FairCount) : Bool :=\n  match k.val with\n");
    for (i, f) in plan.fairness.iter().enumerate() {
        writeln!(out, "  | {i} => {}", f.strong).unwrap();
    }
    out.push_str("  | _ => false\n\n");

    out.push_str("def fairSubMentionsBuf (k : Fin FairCount) : Bool :=\n  match k.val with\n");
    for (i, f) in plan.fairness.iter().enumerate() {
        writeln!(out, "  | {i} => {}", f.sub_mentions_buf).unwrap();
    }
    out.push_str("  | _ => false\n\n");

    out.push_str("def fairEnabledIsGraph (k : Fin FairCount) : Bool :=\n  match k.val with\n");
    for (i, f) in plan.fairness.iter().enumerate() {
        writeln!(out, "  | {i} => {}", f.enabled_is_graph).unwrap();
    }
    out.push_str("  | _ => true\n\n");
}

fn write_standalone_hir_strings(out: &mut String, plan: &MessageCountPlan) {
    for (i, ib) in plan.init_branches.iter().enumerate() {
        writeln!(out, "def initBranch{i}HIR : String := {}", literal(&format!("{:?}", ib.residual_terms))).unwrap();
    }
    for (i, sb) in plan.step_branches.iter().enumerate() {
        writeln!(out, "def stepBranch{i}HIR : String := {}", literal(&format!("{:?}", sb.residual_terms))).unwrap();
    }
    out.push('\n');
}

fn write_semantics_and_model(out: &mut String, plan: &MessageCountPlan) {
    out.push_str(
        "structure Semantics (C W : Type) where\n\
         \x20 pool : C → Elem → Bool\n\
         \x20 initGuard : Fin InitCount → C → CountMap (Fin IdxCount) (Fin TagCount) → W → Prop\n\
         \x20 stepGuard : Fin StepCount → C → CountMap (Fin IdxCount) (Fin TagCount) → C → CountMap (Fin IdxCount) (Fin TagCount) → W → Prop\n\
         \x20 stepIdx : Fin StepCount → W → Fin IdxCount\n\
         \x20 stepTag : Fin StepCount → W → Fin TagCount\n\
         \x20 observe : C → CountMap (Fin IdxCount) (Fin TagCount) → Prop\n\
         \x20 initObserve : C → CountMap (Fin IdxCount) (Fin TagCount) → Prop\n\
         \x20 constraint : C → CountMap (Fin IdxCount) (Fin TagCount) → Prop\n\
         \x20 actionConstraint : C → CountMap (Fin IdxCount) (Fin TagCount) → C → CountMap (Fin IdxCount) (Fin TagCount) → Prop\n\
         \x20 actionObserve : C → CountMap (Fin IdxCount) (Fin TagCount) → C → CountMap (Fin IdxCount) (Fin TagCount) → Prop\n\
         \x20 stateAtom : Fin StateAtomCount → C → CountMap (Fin IdxCount) (Fin TagCount) → Prop\n\
         \x20 actionAtom : Fin ActionAtomCount → C → CountMap (Fin IdxCount) (Fin TagCount) → C → CountMap (Fin IdxCount) (Fin TagCount) → Prop\n\
         \x20 fairAction : Fin FairCount → C → CountMap (Fin IdxCount) (Fin TagCount) → C → CountMap (Fin IdxCount) (Fin TagCount) → Prop\n\
         \x20 fairSub : Fin FairCount → C → CountMap (Fin IdxCount) (Fin TagCount) → C → CountMap (Fin IdxCount) (Fin TagCount) → Prop\n\
         \x20 fairRawEnabled : Fin FairCount → C → CountMap (Fin IdxCount) (Fin TagCount) → Prop\n\n\
         variable {C W : Type} (sem : Semantics C W)\n\n\
         def model : MessageCountRule.Model C (Fin IdxCount) (Fin TagCount) Elem W\n\
         \x20   InitCount StepCount StateAtomCount ActionAtomCount FairCount where\n\
         \x20 allElems := allElems\n\
         \x20 allElems_nodup := allElems_nodup\n\
         \x20 allElems_complete := allElems_complete\n\
         \x20 tag := Prod.fst\n\
         \x20 pool := sem.pool\n\
         \x20 initKind := initKind\n\
         \x20 stepKind := stepKind\n\
         \x20 poolMonotone := poolMonotone\n\
         \x20 initPreserved := initPreserved\n\
         \x20 stepPreserved := stepPreserved\n\
         \x20 initGuard := sem.initGuard\n\
         \x20 stepGuard := sem.stepGuard\n\
         \x20 stepIdx := sem.stepIdx\n\
         \x20 stepTag := sem.stepTag\n\
         \x20 observe := sem.observe\n",
    );

    let write_discharged = |out: &mut String, field: &str, proof_field: &str, active: bool| {
        if active {
            writeln!(out, "  {field} := fun c R => ∀ i, subset (R i) (sem.pool c)").unwrap();
            writeln!(out, "  {proof_field} := fun _ _ hv => hv").unwrap();
        } else {
            writeln!(out, "  {field} := fun _ _ => True").unwrap();
            writeln!(out, "  {proof_field} := fun _ _ _ => trivial").unwrap();
        }
    };
    write_discharged(out, "dischargedSafe", "dischargedSafe_of_valid", plan.discharged_safe);
    out.push_str("  initObserve := sem.initObserve\n");
    write_discharged(out, "dischargedInitSafe", "dischargedInitSafe_of_valid", plan.discharged_init_safe);
    out.push_str("  constraint := sem.constraint\n");
    write_discharged(out, "dischargedConstraint", "dischargedConstraint_of_valid", plan.discharged_constraint);
    out.push_str(
        "  actionConstraint := sem.actionConstraint\n\
         \x20 actionObserve := sem.actionObserve\n\
         \x20 stateAtom := sem.stateAtom\n\
         \x20 actionAtom := sem.actionAtom\n\
         \x20 fairStrong := fairStrong\n\
         \x20 fairAction := sem.fairAction\n\
         \x20 fairSub := sem.fairSub\n\
         \x20 fairSubMentionsBuf := fairSubMentionsBuf\n\
         \x20 fairEnabledIsGraph := fairEnabledIsGraph\n\
         \x20 fairRawEnabled := sem.fairRawEnabled\n\n",
    );
}
