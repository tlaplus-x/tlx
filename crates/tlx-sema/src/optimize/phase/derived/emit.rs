//! Lean `GeneratedDerivedState` certificate emitter (and shared `DerivedSpec`
//! table renderer reused by sequential multi-stage composition).

use std::fmt::Write;

use crate::{optimize::lean::literal, Program};

use super::super::{Branch, CheckSpec, OpenCert};
use super::{DerivedPlan, MapStepKind, ScalarStepKind};

/// Render the finite `DerivedSpec` dimensions and boolean/update tables into
/// `out` with an optional identifier `prefix` (empty for standalone
/// `GeneratedDerivedState`), indexing per-step tables directly over
/// `0..branch_to_orig.len()` via `branch_to_orig` so no unused unmapped tables
/// are emitted.
pub(in crate::optimize::phase) fn write_derived_spec_tables(
    out: &mut String,
    program: &Program,
    plan: &DerivedPlan,
    prefix: &str,
    init_count: usize,
    branch_to_orig: &[usize],
) {
    let core_count = plan.core_coords.len();
    let kmap_count = plan.kmap_vars.len();
    let scount = plan.scalar_entries.len();
    let mcount = plan.map_entries.len();
    let step_count = branch_to_orig.len();

    writeln!(out, "abbrev {prefix}CoreCount : Nat := {core_count}").unwrap();
    writeln!(out, "abbrev {prefix}KMapCount : Nat := {kmap_count}").unwrap();
    writeln!(out, "abbrev {prefix}SCount : Nat := {scount}").unwrap();
    writeln!(out, "abbrev {prefix}MCount : Nat := {mcount}").unwrap();
    writeln!(out, "abbrev {prefix}InitCount : Nat := {init_count}").unwrap();
    writeln!(out, "abbrev {prefix}StepCount : Nat := {step_count}").unwrap();

    // Document derived slots and their HIR equations as Lean string metadata.
    let slot_desc: Vec<String> = plan
        .scalar_entries
        .iter()
        .chain(plan.map_entries.iter())
        .map(|e| format!("{} = {:#?}", e.slot.display_name(program), e.kind.as_expr()))
        .collect();
    writeln!(out, "def {prefix}derivedSummary : String := {}", literal(&slot_desc.join("; "))).unwrap();

    // scalarDeps : Fin SCount → Fin CoreCount → Bool
    writeln!(out, "def {prefix}scalarDeps (i : Fin {prefix}SCount) (c : Fin {prefix}CoreCount) : Bool :=\n  match i.val, c.val with")
        .unwrap();
    for (si, e) in plan.scalar_entries.iter().enumerate() {
        for (ci, &dep) in e.core_deps.iter().enumerate() {
            if dep {
                writeln!(out, "  | {si}, {ci} => true").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => false\n");

    // scalarKMapDeps : Fin SCount → Fin KMapCount → Bool
    writeln!(out, "def {prefix}scalarKMapDeps (i : Fin {prefix}SCount) (m : Fin {prefix}KMapCount) : Bool :=\n  match i.val, m.val with")
        .unwrap();
    for (si, e) in plan.scalar_entries.iter().enumerate() {
        for (mi, &dep) in e.kmap_keyed_deps.iter().enumerate() {
            if dep {
                writeln!(out, "  | {si}, {mi} => true").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => false\n");

    // mapScalarDeps : Fin MCount → Fin CoreCount → Bool
    writeln!(out, "def {prefix}mapScalarDeps (j : Fin {prefix}MCount) (c : Fin {prefix}CoreCount) : Bool :=\n  match j.val, c.val with")
        .unwrap();
    for (mi, e) in plan.map_entries.iter().enumerate() {
        for (ci, &dep) in e.core_deps.iter().enumerate() {
            if dep {
                writeln!(out, "  | {mi}, {ci} => true").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => false\n");

    // mapKeyedDeps : Fin MCount → Fin KMapCount → Bool
    writeln!(out, "def {prefix}mapKeyedDeps (j : Fin {prefix}MCount) (m : Fin {prefix}KMapCount) : Bool :=\n  match j.val, m.val with")
        .unwrap();
    for (mi, e) in plan.map_entries.iter().enumerate() {
        for (ki, &dep) in e.kmap_keyed_deps.iter().enumerate() {
            if dep {
                writeln!(out, "  | {mi}, {ki} => true").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => false\n");

    // mapGlobalKMapDeps : Fin MCount → Fin KMapCount → Bool
    writeln!(
        out,
        "def {prefix}mapGlobalKMapDeps (j : Fin {prefix}MCount) (m : Fin {prefix}KMapCount) : Bool :=\n  match j.val, m.val with"
    )
    .unwrap();
    for (mi, e) in plan.map_entries.iter().enumerate() {
        for (ki, &dep) in e.kmap_global_deps.iter().enumerate() {
            if dep {
                writeln!(out, "  | {mi}, {ki} => true").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => false\n");

    // initScalarOk / initMapOk
    writeln!(out, "def {prefix}initScalarOk (_ib : Fin {prefix}InitCount) (_i : Fin {prefix}SCount) : Bool := true").unwrap();
    writeln!(out, "def {prefix}initMapOk (_ib : Fin {prefix}InitCount) (_j : Fin {prefix}MCount) : Bool := true").unwrap();

    // Per-step write tables mapped directly over `branch_to_orig`.
    write_derived_step_tables(out, plan, prefix, branch_to_orig);
}

/// Render `coreWrites`, `kmapWritesActor`, `kmapWritesGlobal`, `stepScalarUpd`,
/// and `stepMapUpd` indexed by `0..branch_to_orig.len()`, mapping each emitted
/// step case `bi` back to its original `Next` branch `branch_to_orig[bi]`.
fn write_derived_step_tables(out: &mut String, plan: &DerivedPlan, prefix: &str, branch_to_orig: &[usize]) {
    writeln!(out, "def {prefix}coreWrites (sb : Fin {prefix}StepCount) (c : Fin {prefix}CoreCount) : Bool :=\n  match sb.val, c.val with")
        .unwrap();
    for (bi, &orig) in branch_to_orig.iter().enumerate() {
        if let Some(br) = plan.branches.get(orig) {
            for (ci, &w) in br.core_writes.iter().enumerate() {
                if w {
                    writeln!(out, "  | {bi}, {ci} => true").unwrap();
                }
            }
        }
    }
    out.push_str("  | _, _ => false\n");

    writeln!(
        out,
        "def {prefix}kmapWritesActor (sb : Fin {prefix}StepCount) (m : Fin {prefix}KMapCount) : Bool :=\n  match sb.val, m.val with"
    )
    .unwrap();
    for (bi, &orig) in branch_to_orig.iter().enumerate() {
        if let Some(br) = plan.branches.get(orig) {
            for (mi, &w) in br.kmap_writes_actor.iter().enumerate() {
                if w {
                    writeln!(out, "  | {bi}, {mi} => true").unwrap();
                }
            }
        }
    }
    out.push_str("  | _, _ => false\n");

    writeln!(
        out,
        "def {prefix}kmapWritesGlobal (sb : Fin {prefix}StepCount) (m : Fin {prefix}KMapCount) : Bool :=\n  match sb.val, m.val with"
    )
    .unwrap();
    for (bi, &orig) in branch_to_orig.iter().enumerate() {
        if let Some(br) = plan.branches.get(orig) {
            for (mi, &w) in br.kmap_writes_global.iter().enumerate() {
                if w {
                    writeln!(out, "  | {bi}, {mi} => true").unwrap();
                }
            }
        }
    }
    out.push_str("  | _, _ => false\n");

    writeln!(
        out,
        "def {prefix}stepScalarUpd (sb : Fin {prefix}StepCount) (i : Fin {prefix}SCount) : DerivedStateRule.ScalarUpdate :=\n  match sb.val, i.val with"
    )
    .unwrap();
    for (bi, &orig) in branch_to_orig.iter().enumerate() {
        for (si, e) in plan.scalar_entries.iter().enumerate() {
            let kind = e.scalar_updates.get(orig).copied().unwrap_or(ScalarStepKind::Recompute);
            let lean_k = match kind {
                ScalarStepKind::Recompute => ".recompute",
                ScalarStepKind::Frame => ".frame",
            };
            writeln!(out, "  | {bi}, {si} => {lean_k}").unwrap();
        }
    }
    out.push_str("  | _, _ => .recompute\n");

    writeln!(
        out,
        "def {prefix}stepMapUpd (sb : Fin {prefix}StepCount) (j : Fin {prefix}MCount) : DerivedStateRule.MapUpdate :=\n  match sb.val, j.val with"
    )
    .unwrap();
    for (bi, &orig) in branch_to_orig.iter().enumerate() {
        for (mi, e) in plan.map_entries.iter().enumerate() {
            let kind = e.map_updates.get(orig).copied().unwrap_or(MapStepKind::RecomputeAll);
            let lean_k = match kind {
                MapStepKind::RecomputeAll => ".recomputeAll",
                MapStepKind::FrameAll => ".frameAll",
                MapStepKind::PointUpdate => ".pointUpdate",
            };
            writeln!(out, "  | {bi}, {mi} => {lean_k}").unwrap();
        }
    }
    out.push_str("  | _, _ => .recomputeAll\n");
}

/// Emit a standalone `GeneratedDerivedState` certificate instantiating
/// `DerivedStateCertificate.lean` over `PipelineCertificate.lean` and `Rules.lean`.
pub(in crate::optimize::phase) fn emit_standalone(
    program: &Program,
    plan: &DerivedPlan,
    initial: &[Branch],
    steps: &[Branch],
    spec: CheckSpec<'_>,
) -> Option<OpenCert> {
    if plan.is_empty() || initial.is_empty() || steps.is_empty() {
        return None;
    }
    let constrained = spec.is_constrained();
    let mut out = String::from(include_str!("../../PipelineCertificate.lean"));
    out.push_str(include_str!("../../DerivedStateCertificate.lean"));
    out.push_str(
        "\nnamespace TlxOptimization.GeneratedDerivedState\n\
         open TlxOptimization PipelineRule DerivedStateRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );

    let identity_map: Vec<usize> = (0..steps.len()).collect();
    write_derived_spec_tables(&mut out, program, plan, "", initial.len(), &identity_map);

    // Record HIR metadata for every branch and observation.
    for (i, b) in initial.iter().enumerate() {
        writeln!(out, "def initBranch{i}HIR : String := {}", literal(&format!("bounds: {:#?}\nterms: {:#?}", b.bounds, b.terms))).unwrap();
    }
    for (i, b) in steps.iter().enumerate() {
        writeln!(out, "def stepBranch{i}HIR : String := {}", literal(&format!("bounds: {:#?}\nterms: {:#?}", b.bounds, b.terms))).unwrap();
    }
    for (i, e) in spec.invariants.iter().enumerate() {
        writeln!(out, "def inv{i}HIR : String := {}", literal(&format!("{e:#?}"))).unwrap();
    }

    out.push_str(
        "\nstructure Semantics (CoreState K V W : Type) where\n\
         \x20 defaultVal : V\n\
         \x20 readScalar : CoreState → Fin CoreCount → V\n\
         \x20 readKMap : CoreState → Fin KMapCount → K → V\n\
         \x20 evalScalar : Fin SCount → (Fin CoreCount → V) → (Fin KMapCount → K → V) → V\n\
         \x20 evalMap : Fin MCount → (Fin CoreCount → V) → (Fin KMapCount → K → V) → K → V\n\
         \x20 initGuard : Fin InitCount → CoreState → W → Prop\n\
         \x20 stepGuard : Fin StepCount → CoreState → CoreState → W → Prop\n\
         \x20 actor : Fin StepCount → W → K\n\
         \x20 observe : CoreState → DerivedVals K V SCount MCount → Prop\n",
    );
    if constrained {
        out.push_str(
            "  initObserve : CoreState → DerivedVals K V SCount MCount → Prop\n\
             \x20 constraint : CoreState → DerivedVals K V SCount MCount → Prop\n\
             \x20 actionConstraint : CoreState → CoreState → DerivedVals K V SCount MCount → DerivedVals K V SCount MCount → Prop\n\
             \x20 actionObserve : CoreState → CoreState → DerivedVals K V SCount MCount → DerivedVals K V SCount MCount → Prop\n",
        );
    }

    let params = "{CoreState K V W : Type} (sem : Semantics CoreState K V W)";
    writeln!(out, "variable {params}").unwrap();
    out.push_str(
        "def model : DerivedStateRule.Model CoreState K V W CoreCount KMapCount SCount MCount InitCount StepCount where\n\
         \x20 scalarDeps := scalarDeps\n\
         \x20 scalarKMapDeps := scalarKMapDeps\n\
         \x20 mapScalarDeps := mapScalarDeps\n\
         \x20 mapKeyedDeps := mapKeyedDeps\n\
         \x20 mapGlobalKMapDeps := mapGlobalKMapDeps\n\
         \x20 initScalarOk := initScalarOk\n\
         \x20 initMapOk := initMapOk\n\
         \x20 coreWrites := coreWrites\n\
         \x20 kmapWritesActor := kmapWritesActor\n\
         \x20 kmapWritesGlobal := kmapWritesGlobal\n\
         \x20 stepScalarUpd := stepScalarUpd\n\
         \x20 stepMapUpd := stepMapUpd\n\
         \x20 nonEmpty := by decide\n\
         \x20 initScalarPreserved := by decide\n\
         \x20 initMapPreserved := by decide\n\
         \x20 stepScalarPreserved := by decide\n\
         \x20 stepMapPreserved := by decide\n\
         \x20 defaultVal := sem.defaultVal\n\
         \x20 readScalar := sem.readScalar\n\
         \x20 readKMap := sem.readKMap\n\
         \x20 evalScalar := sem.evalScalar\n\
         \x20 evalMap := sem.evalMap\n\
         \x20 initGuard := sem.initGuard\n\
         \x20 stepGuard := sem.stepGuard\n\
         \x20 actor := sem.actor\n\
         \x20 observe := sem.observe\n",
    );
    if constrained {
        out.push_str(
            "  initObserve := sem.initObserve\n\
             \x20 constraint := sem.constraint\n\
             \x20 actionConstraint := sem.actionConstraint\n\
             \x20 actionObserve := sem.actionObserve\n",
        );
    }

    let decls = "def rawBefore := (model sem).concrete\n\
                 def rawAfter := (model sem).reduced\n\
                 def rawProject := (model sem).project\n\
                 def before := reachableSystem (rawBefore sem)\n\
                 def after := reachableSystem (rawAfter sem)\n\
                 def project := (model sem).reachProject\n\
                 theorem reconstruct_project_of_valid {s : (model sem).DState} (hv : (model sem).valid s) :\n\
                 \x20 (model sem).reconstruct (rawProject sem s) = s :=\n\
                 \x20 (model sem).reconstruct_project_of_valid hv\n\
                 theorem project_reconstruct (c : CoreState) :\n\
                 \x20 rawProject sem ((model sem).reconstruct c) = c :=\n\
                 \x20 (model sem).project_reconstruct c\n\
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
                 \x20 ∃ s, Reachable (rawBefore sem) s ∧ rawProject sem s = a ∧ ¬ (rawBefore sem).safe s :=\n\
                 \x20 (model sem).counterexample_lifts ha bad\n\
                 theorem deadlock_preserved (s : {x // Reachable (rawBefore sem) x}) :\n\
                 \x20 (¬ ∃ t, (rawBefore sem).next s.val t) ↔ (¬ ∃ a, (rawAfter sem).next (rawProject sem s.val) a) :=\n\
                 \x20 (model sem).deadlock_preserved s\n";

    let mut extra_decls = decls.to_owned();
    let mut extra_axioms: Vec<&'static str> = vec!["reconstruct_project_of_valid", "project_reconstruct"];
    if constrained {
        extra_decls.push_str(
            "def rawConstrainedBefore := (model sem).constrainedConcrete\n\
             def rawConstrainedAfter := (model sem).constrainedReduced\n\
             def constrainedBefore := reachableConstrainedSystem (rawConstrainedBefore sem)\n\
             def constrainedAfter := reachableConstrainedSystem (rawConstrainedAfter sem)\n\
             theorem constrained_certificate :\n\
             \x20 ConstrainedCertificate (constrainedBefore sem) (constrainedAfter sem) (project sem) :=\n\
             \x20 (model sem).constrained_certificate\n\
             theorem constrained_optimization_correct :\n\
             \x20 ConstrainedSafe (rawConstrainedBefore sem) ↔ ConstrainedSafe (rawConstrainedAfter sem) :=\n\
             \x20 (model sem).constrained_optimization_correct\n\
             theorem constrained_init_counterexample_lifts {a}\n\
             \x20 (ha : (rawConstrainedAfter sem).initial a)\n\
             \x20 (bad : ¬ ((rawConstrainedAfter sem).safe a ∧ (rawConstrainedAfter sem).initSafe a)) :\n\
             \x20 ∃ s, (rawConstrainedBefore sem).initial s ∧ rawProject sem s = a ∧\n\
             \x20   ¬ ((rawConstrainedBefore sem).safe s ∧ (rawConstrainedBefore sem).initSafe s) :=\n\
             \x20 (model sem).constrained_init_counterexample_lifts ha bad\n\
             theorem constrained_step_counterexample_lifts {a b}\n\
             \x20 (ha : AdmittedReachable (rawConstrainedAfter sem) a)\n\
             \x20 (hab : (rawConstrainedAfter sem).next a b)\n\
             \x20 (bad : ¬ ((rawConstrainedAfter sem).safe b ∧ (rawConstrainedAfter sem).actionSafe a b)) :\n\
             \x20 ∃ s t, AdmittedReachable (rawConstrainedBefore sem) s ∧ (rawConstrainedBefore sem).next s t ∧\n\
             \x20   rawProject sem s = a ∧ rawProject sem t = b ∧\n\
             \x20   ¬ ((rawConstrainedBefore sem).safe t ∧ (rawConstrainedBefore sem).actionSafe s t) :=\n\
             \x20 (model sem).constrained_step_counterexample_lifts ha hab bad\n\
             theorem admitted_deadlock_preserved :\n\
             \x20 (∃ s, AdmittedReachable (rawConstrainedBefore sem) s ∧ ¬ ∃ t, (rawConstrainedBefore sem).next s t) ↔\n\
             \x20 (∃ a, AdmittedReachable (rawConstrainedAfter sem) a ∧ ¬ ∃ b, (rawConstrainedAfter sem).next a b) :=\n\
             \x20 (model sem).admitted_deadlock_preserved\n",
        );
        extra_axioms.extend(super::super::cert::CONSTRAINED_AXIOMS);
    }
    Some(OpenCert::derived(out, &extra_decls, &extra_axioms, "GeneratedDerivedState", constrained))
}
