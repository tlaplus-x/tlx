//! Emit finite liveness obligations and the same branch's concrete transfers,
//! plus shared Lean finite-table emitters reused by `liveness/sym/output.rs`.
use std::fmt::Write;

use super::super::{Analysis, Atom, Slot};
use super::{conjunction, Case, Emitter, LivenessCase, Seed};
use crate::optimize::lean::literal;

#[derive(Clone, Copy)]
pub(in crate::optimize::phase::liveness) struct TableTypes<'a> {
    pub(in crate::optimize::phase::liveness) phase: &'a str,
    pub(in crate::optimize::phase::liveness) field: &'a str,
    pub(in crate::optimize::phase::liveness) branch: &'a str,
}

/// Render the shared finite liveness & step tables (`live`, `source`, `target`,
/// `readsActor`, `readsGlobal`, `writes`, `observed`) for both `FieldRule` and
/// `FieldSymRule`.
pub(in crate::optimize::phase::liveness) fn write_liveness_tables<C: LivenessCase>(
    out: &mut String,
    a: &Analysis<'_>,
    fields: &[Slot],
    phases: &[Atom],
    cases: &[C],
    observed: &[Vec<bool>],
    tys: TableTypes<'_>,
) {
    let TableTypes { phase, field, branch } = tys;
    writeln!(out, "def live (p : {phase}) (f : {field}) : Bool :=\n  match p.val, f.val with").unwrap();
    for (pi, p) in phases.iter().enumerate() {
        for (fi, slot) in fields.iter().enumerate() {
            if a.live[slot].contains(p) {
                writeln!(out, "  | {pi}, {fi} => true").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => false\n");

    for (name, get_phase) in [("source", C::source as fn(&C) -> usize), ("target", C::target as fn(&C) -> usize)] {
        writeln!(out, "def {name} (b : {branch}) : {phase} :=\n  match b.val with").unwrap();
        for (bi, c) in cases.iter().enumerate() {
            writeln!(out, "  | {bi} => ⟨{}, by decide⟩", get_phase(c)).unwrap();
        }
        out.push_str("  | _ => ⟨0, by decide⟩\n");
    }

    for name in ["readsActor", "readsGlobal", "writes"] {
        writeln!(out, "def {name} (b : {branch}) (f : {field}) : Bool :=\n  match b.val, f.val with").unwrap();
        for (bi, c) in cases.iter().enumerate() {
            for fi in 0..fields.len() {
                let value = match name {
                    "readsActor" => c.reads().actor[fi],
                    "readsGlobal" => c.reads().global[fi],
                    _ => c.writes_field(fi),
                };
                if value {
                    writeln!(out, "  | {bi}, {fi} => true").unwrap();
                }
            }
        }
        out.push_str("  | _, _ => false\n");
    }

    writeln!(out, "def observed (p : {phase}) (f : {field}) : Bool :=\n  match p.val, f.val with").unwrap();
    for (pi, row) in observed.iter().enumerate() {
        for (fi, &o) in row.iter().enumerate() {
            if o {
                writeln!(out, "  | {pi}, {fi} => true").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => false\n");
}

/// Render `seedPhase : Branch → Phase` shared by `FieldRule` and `FieldSymRule`.
pub(in crate::optimize::phase::liveness) fn write_seed_phase_table(
    out: &mut String,
    seed_phases: impl IntoIterator<Item = usize>,
    tys: TableTypes<'_>,
) {
    writeln!(out, "def seedPhase (b : {}) : {} :=\n  match b.val with", tys.branch, tys.phase).unwrap();
    for (bi, p) in seed_phases.into_iter().enumerate() {
        writeln!(out, "  | {bi} => ⟨{p}, by decide⟩").unwrap();
    }
    out.push_str("  | _ => ⟨0, by decide⟩\n");
}

impl Emitter<'_, '_> {
    #[allow(clippy::too_many_arguments)] // combines seed/step liveness tables and state-level check vectors in one emitter pass
    pub(super) fn output(
        &self,
        seeds: Vec<Seed>,
        cases: Vec<Case>,
        observed: Vec<Vec<bool>>,
        observations: Vec<String>,
        init_obs: Vec<String>,
        constraints: Vec<String>,
        action_constraints: Vec<String>,
        action_props: Vec<String>,
        constrained: bool,
    ) -> super::super::super::OpenCert {
        let keys = self.a.keys.map_or(1, |keys| keys.len());
        let mut out = String::from(include_str!("../../../FieldCertificate.lean"));
        out.push_str("\nnamespace TlxOptimization.GeneratedField\nopen TlxOptimization FieldRule\nnoncomputable section\nset_option linter.unusedVariables false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\nattribute [local instance] Classical.propDecidable\n");
        writeln!(
            out,
            "abbrev Key := Fin {keys}\nabbrev Phase := Fin {}\nabbrev Field := Fin {}\nabbrev BranchId := Fin {}",
            self.phases.len(),
            self.fields.len(),
            cases.len().max(seeds.len())
        )
        .unwrap();
        writeln!(
            out,
            "def layout : String := {}",
            literal(&format!(
                "control {:?}, keys {:?}, phases {:?}, data slots {:?}",
                self.a.control, self.a.keys, self.phases, self.fields
            ))
        )
        .unwrap();
        for (i, atom) in self.atoms.iter().enumerate() {
            writeln!(out, "def atom{i}HIR : String := {}", literal(atom)).unwrap();
        }
        for (i, case) in cases.iter().enumerate() {
            writeln!(
                out,
                "def branch{i}HIR : String := {}",
                literal(&format!("source branch {}, actor binding {:?}", case.branch, case.actor))
            )
            .unwrap();
        }
        let tys = TableTypes { phase: "Phase", field: "Field", branch: "BranchId" };
        write_liveness_tables(&mut out, self.a, &self.fields, &self.phases, &cases, &observed, tys);
        out.push_str("-- C excludes the projected control/companion slots; inputs contain only recorded reads.\n-- Source lowering, domains, totality, leaf interpretation and runtime remain trusted.\nstructure Semantics (C V W : Type) where\n  missing : Field → V\n  initial : Nat → C → W → Prop\n  seedValue : Nat → C → W → Key → V\n  actor : Nat → W → Key\n  test : Nat → C → C → W → (Key → Phase) → (Key → Field → V) → Prop\n  value : Nat → C → C → W → (Key → Phase) → (Key → Field → V) → V\n  observe : Nat → C → (Key → Phase) → (Key → Field → V) → Prop\n  actionTest : Nat → C → C → (Key → Phase) → (Key → Phase) → (Key → Field → V) → (Key → Field → V) → Prop\n");
        let params = "{C V W : Type} (sem : Semantics C V W)";
        writeln!(out, "variable {params}").unwrap();
        self.seeds(&mut out, params, &seeds, tys);
        self.steps(&mut out, params, &cases);
        writeln!(out, "def observe {params} (c : C) (p : Key → Phase) (input : Key → Field → V) : Prop := {}", conjunction(&observations))
            .unwrap();
        if constrained {
            writeln!(
                out,
                "def initObserve {params} (c : C) (p : Key → Phase) (input : Key → Field → V) : Prop := {}",
                conjunction(&init_obs)
            )
            .unwrap();
            writeln!(
                out,
                "def constraint {params} (c : C) (p : Key → Phase) (input : Key → Field → V) : Prop := {}",
                conjunction(&constraints)
            )
            .unwrap();
            writeln!(
                out,
                "def actionConstraint {params} (c d : C) (p q : Key → Phase) (input input' : Key → Field → V) : Prop := {}",
                conjunction(&action_constraints)
            )
            .unwrap();
            writeln!(
                out,
                "def actionObserve {params} (c d : C) (p q : Key → Phase) (input input' : Key → Field → V) : Prop := {}",
                conjunction(&action_props)
            )
            .unwrap();
        }
        out.push_str("def model : FieldRule.Model C Key Phase Field V BranchId W where\n  missing := sem.missing\n  live := live\n  source := source\n  target := target\n  readsActor := readsActor\n  readsGlobal := readsGlobal\n  writes := writes\n  observed := observed\n  actorLive := by decide\n  globalLive := by decide\n  frameLive := by decide\n  observedLive := by decide\n  actor := fun b w => actor sem (b, w)\n  initial := fun c b w => initial sem c (b, w)\n  seedPhase := fun _ b _ _ => seedPhase b\n  seedValue := fun c b w k f => seedValue sem c (b, w) k f\n  guard := fun b c d w p input => guard sem c d (b, w) p input\n  value := fun b c d w p input f => value sem c d (b, w) p input f\n  observe := observe sem\n");
        if constrained {
            out.push_str("  initObserve := initObserve sem\n  constraint := constraint sem\n  actionConstraint := actionConstraint sem\n  actionObserve := actionObserve sem\n");
        }
        super::super::super::OpenCert::new(out, include_str!("certificate.lean"), "GeneratedField", constrained, false, false)
    }

    fn seeds(&self, out: &mut String, params: &str, seeds: &[Seed], tys: TableTypes<'_>) {
        writeln!(out, "def initial {params} (c : C) (choice : BranchId × W) : Prop :=\n  match choice.1.val with").unwrap();
        for (i, s) in seeds.iter().enumerate() {
            writeln!(out, "  | {i} => {}", s.guard).unwrap();
        }
        out.push_str("  | _ => False\n");
        write_seed_phase_table(out, seeds.iter().map(|s| s.phase), tys);
        writeln!(out, "def seedValue {params} (c : C) (choice : BranchId × W) (k : Key) (f : Field) : V :=\n  match choice.1.val with")
            .unwrap();
        for (i, s) in seeds.iter().enumerate() {
            writeln!(out, "  | {i} => match f.val with").unwrap();
            for (j, v) in s.values.iter().enumerate() {
                writeln!(out, "    | {j} => {v}").unwrap();
            }
            out.push_str("    | _ => sem.missing f\n");
        }
        out.push_str("  | _ => sem.missing f\n");
    }

    fn steps(&self, out: &mut String, params: &str, cases: &[Case]) {
        writeln!(out, "def actor {params} (choice : BranchId × W) : Key :=\n  match choice.1.val with").unwrap();
        for (i, c) in cases.iter().enumerate() {
            writeln!(
                out,
                "  | {i} => {}",
                if c.actor.is_some() { format!("sem.actor {} choice.2", c.branch) } else { "⟨0, by decide⟩".into() }
            )
            .unwrap();
        }
        out.push_str("  | _ => ⟨0, by decide⟩\n");
        let args = "(c d : C) (choice : BranchId × W) (p : Key → Phase) (input : Key → Field → V)";
        writeln!(out, "def guard {params} {args} : Prop :=\n  match choice.1.val with").unwrap();
        for (i, c) in cases.iter().enumerate() {
            writeln!(out, "  | {i} => {}", c.guard).unwrap();
        }
        out.push_str("  | _ => False\n");
        writeln!(out, "def value {params} {args} (f : Field) : V :=\n  match choice.1.val with").unwrap();
        for (i, c) in cases.iter().enumerate() {
            writeln!(out, "  | {i} => match f.val with").unwrap();
            for (j, v) in c.values.iter().enumerate() {
                if let Some(v) = v {
                    writeln!(out, "    | {j} => {v}").unwrap();
                }
            }
            out.push_str("    | _ => sem.missing f\n");
        }
        out.push_str("  | _ => sem.missing f\n");
    }
}
