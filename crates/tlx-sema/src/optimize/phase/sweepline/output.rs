//! Lean 4 certificate emitter for zero-regress sweep-line progress measures
//! (`SweepLineCertificate.lean` + `TlxOptimization.GeneratedSweepLine`).

use std::fmt::Write;

use crate::optimize::lean::literal;

use super::super::OpenCert;
use super::analyze::{LeanDomOp, LeanNatOp, LeanSetOp, SweepLineAnalysis};

pub(super) fn emit(analysis: &SweepLineAnalysis, constrained: bool) -> Option<OpenCert> {
    if analysis.nat_count == 0 && analysis.set_count == 0 && analysis.dom_count == 0 {
        return None;
    }
    if analysis.action_names.is_empty() {
        return None;
    }

    let mut out = String::new();
    out.push_str(include_str!("../../SweepLineCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedSweepLine\n");
    out.push_str("open TlxOptimization\n");
    out.push_str("open TlxOptimization.SweepLineRule\n\n");

    emit_counts_and_tables(&mut out, analysis);
    emit_progress_spec(&mut out);
    emit_model_section(&mut out);

    Some(OpenCert::sweepline(out, SWEEPLINE_THEOREM_TAIL, SWEEPLINE_EXTRA_AXIOMS, "GeneratedSweepLine", constrained))
}

fn emit_counts_and_tables(out: &mut String, a: &SweepLineAnalysis) {
    writeln!(out, "abbrev NCount : Nat := {}", a.nat_count).unwrap();
    writeln!(out, "abbrev SCount : Nat := {}", a.set_count).unwrap();
    writeln!(out, "abbrev FCount : Nat := {}", a.dom_count).unwrap();
    writeln!(out, "abbrev DCount : Nat := {}", a.data_count).unwrap();
    writeln!(out, "abbrev ActCount : Nat := {}", a.action_names.len()).unwrap();
    writeln!(out, "abbrev GCount : Nat := {}\n", a.gen_count).unwrap();

    writeln!(out, "def actionName (a : Fin ActCount) : String :=").unwrap();
    writeln!(out, "  match a.val with").unwrap();
    for (i, name) in a.action_names.iter().enumerate() {
        writeln!(out, "  | {i} => {}", literal(name)).unwrap();
    }
    writeln!(out, "  | _ => \"\"\n").unwrap();

    // Init non-negativity table for Nat slots.
    writeln!(out, "def initNatNonNeg (k : Fin NCount) : Bool :=").unwrap();
    if a.nat_count == 0 {
        writeln!(out, "  Fin.elim0 k\n").unwrap();
    } else {
        writeln!(out, "  match k.val with").unwrap();
        for k in 0..a.nat_count {
            writeln!(out, "  | {k} => true").unwrap();
        }
        writeln!(out, "  | _ => false\n").unwrap();
    }

    // Per-action algebraic NatOp / SetOp / DomOp tables.
    emit_nat_op_matrix(out, a);
    emit_set_op_matrix(out, a);
    emit_dom_op_matrix(out, a);

    // Per-generator slot permutations and inverses.
    emit_perm_table(out, "natPerm", "NCount", a.gen_count, a.nat_count, &a.nat_perm);
    emit_perm_table(out, "natPermInv", "NCount", a.gen_count, a.nat_count, &a.nat_perm_inv);
    emit_perm_table(out, "setPerm", "SCount", a.gen_count, a.set_count, &a.set_perm);
    emit_perm_table(out, "setPermInv", "SCount", a.gen_count, a.set_count, &a.set_perm_inv);
    emit_perm_table(out, "domPerm", "FCount", a.gen_count, a.dom_count, &a.dom_perm);
    emit_perm_table(out, "domPermInv", "FCount", a.gen_count, a.dom_count, &a.dom_perm_inv);
}

fn emit_nat_op_matrix(out: &mut String, a: &SweepLineAnalysis) {
    if a.nat_count == 0 {
        writeln!(out, "def actNatOp (_a : Fin ActCount) (k : Fin NCount) : NatOp :=").unwrap();
        writeln!(out, "  Fin.elim0 k\n").unwrap();
        return;
    }
    writeln!(out, "def actNatOp (a : Fin ActCount) (k : Fin NCount) : NatOp :=").unwrap();
    writeln!(out, "  match a.val, k.val with").unwrap();
    for (ai, row) in a.act_nat_ops.iter().enumerate() {
        for (ki, &op) in row.iter().enumerate() {
            match op {
                LeanNatOp::Keep => {}
                LeanNatOp::AddConst(d) => writeln!(out, "  | {ai}, {ki} => .addConst ({d})").unwrap(),
                LeanNatOp::AddNonNeg => writeln!(out, "  | {ai}, {ki} => .addNonNeg").unwrap(),
                LeanNatOp::GuardedGe => writeln!(out, "  | {ai}, {ki} => .guardedGe").unwrap(),
                LeanNatOp::Assign => writeln!(out, "  | {ai}, {ki} => .assign").unwrap(),
            }
        }
    }
    writeln!(out, "  | _, _ => .keep\n").unwrap();
}

fn emit_set_op_matrix(out: &mut String, a: &SweepLineAnalysis) {
    if a.set_count == 0 {
        writeln!(out, "def actSetOp (_a : Fin ActCount) (j : Fin SCount) : SetOp :=").unwrap();
        writeln!(out, "  Fin.elim0 j\n").unwrap();
        return;
    }
    writeln!(out, "def actSetOp (a : Fin ActCount) (j : Fin SCount) : SetOp :=").unwrap();
    writeln!(out, "  match a.val, j.val with").unwrap();
    for (ai, row) in a.act_set_ops.iter().enumerate() {
        for (ji, &op) in row.iter().enumerate() {
            match op {
                LeanSetOp::Keep => {}
                LeanSetOp::SetUnion => writeln!(out, "  | {ai}, {ji} => .setUnion").unwrap(),
                LeanSetOp::Assign => writeln!(out, "  | {ai}, {ji} => .assign").unwrap(),
            }
        }
    }
    writeln!(out, "  | _, _ => .keep\n").unwrap();
}

fn emit_dom_op_matrix(out: &mut String, a: &SweepLineAnalysis) {
    if a.dom_count == 0 {
        writeln!(out, "def actDomOp (_a : Fin ActCount) (f : Fin FCount) : DomOp :=").unwrap();
        writeln!(out, "  Fin.elim0 f\n").unwrap();
        return;
    }
    writeln!(out, "def actDomOp (a : Fin ActCount) (f : Fin FCount) : DomOp :=").unwrap();
    writeln!(out, "  match a.val, f.val with").unwrap();
    for (ai, row) in a.act_dom_ops.iter().enumerate() {
        for (fi, &op) in row.iter().enumerate() {
            match op {
                LeanDomOp::Keep => {}
                LeanDomOp::DomGrow => writeln!(out, "  | {ai}, {fi} => .domGrow").unwrap(),
                LeanDomOp::Assign => writeln!(out, "  | {ai}, {fi} => .assign").unwrap(),
            }
        }
    }
    writeln!(out, "  | _, _ => .keep\n").unwrap();
}

fn emit_perm_table(out: &mut String, name: &str, slot_ty: &str, gen_count: usize, slot_count: usize, table: &[Vec<usize>]) {
    if gen_count == 0 {
        writeln!(out, "def {name} (g : Fin GCount) (_i : Fin {slot_ty}) : Fin {slot_ty} :=").unwrap();
        writeln!(out, "  Fin.elim0 g\n").unwrap();
        return;
    }
    if slot_count == 0 {
        writeln!(out, "def {name} (_g : Fin GCount) (i : Fin {slot_ty}) : Fin {slot_ty} :=").unwrap();
        writeln!(out, "  Fin.elim0 i\n").unwrap();
        return;
    }
    writeln!(out, "def {name} (g : Fin GCount) (i : Fin {slot_ty}) : Fin {slot_ty} :=").unwrap();
    writeln!(out, "  match g.val, i.val with").unwrap();
    for (gi, row) in table.iter().enumerate() {
        for (si, &img) in row.iter().enumerate() {
            if img != si {
                writeln!(out, "  | {gi}, {si} => ⟨{img}, by decide⟩").unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => i\n").unwrap();
}

fn emit_progress_spec(out: &mut String) {
    out.push_str(
        "def progressSpec : ProgressSpec NCount SCount FCount ActCount GCount where\n\
         \x20 initNatNonNeg := initNatNonNeg\n\
         \x20 actNatOp := actNatOp\n\
         \x20 actSetOp := actSetOp\n\
         \x20 actDomOp := actDomOp\n\
         \x20 natPerm := natPerm\n\
         \x20 natPermInv := natPermInv\n\
         \x20 setPerm := setPerm\n\
         \x20 setPermInv := setPermInv\n\
         \x20 domPerm := domPerm\n\
         \x20 domPermInv := domPermInv\n\
         \x20 nonEmptyMeasure := by decide\n\
         \x20 initNonNegOk := by decide\n\
         \x20 natMonoOk := by decide\n\
         \x20 setMonoOk := by decide\n\
         \x20 domMonoOk := by decide\n\
         \x20 natPermLeftInv := by decide\n\
         \x20 natPermRightInv := by decide\n\
         \x20 setPermLeftInv := by decide\n\
         \x20 setPermRightInv := by decide\n\
         \x20 domPermLeftInv := by decide\n\
         \x20 domPermRightInv := by decide\n\n",
    );
}

fn emit_model_section(out: &mut String) {
    out.push_str(
        "structure Semantics (V E : Type) where\n\
         \x20 initExtra : ProgressState V E NCount SCount FCount DCount → Prop\n\
         \x20 actExtra : Fin ActCount → ProgressState V E NCount SCount FCount DCount →\n\
         \x20   ProgressState V E NCount SCount FCount DCount → Prop\n\
         \x20 safe : ProgressState V E NCount SCount FCount DCount → Prop\n\
         \x20 initSafe : ProgressState V E NCount SCount FCount DCount → Prop\n\
         \x20 constraint : ProgressState V E NCount SCount FCount DCount → Prop\n\
         \x20 actionConstraint : ProgressState V E NCount SCount FCount DCount →\n\
         \x20   ProgressState V E NCount SCount FCount DCount → Prop\n\
         \x20 actionSafe : ProgressState V E NCount SCount FCount DCount →\n\
         \x20   ProgressState V E NCount SCount FCount DCount → Prop\n\
         \x20 atomPerm : Fin GCount → E → E\n\
         \x20 dataPerm : Fin GCount → (Fin DCount → V) → (Fin DCount → V)\n\n\
         section\n\
         variable {V E : Type} [DecidableEq E] (sem : Semantics V E)\n\n\
         def model : ProgressModel V E NCount SCount FCount DCount ActCount GCount where\n\
         \x20 toProgressSpec := progressSpec\n\
         \x20 initExtra := sem.initExtra\n\
         \x20 actExtra := sem.actExtra\n\
         \x20 safe := sem.safe\n\
         \x20 initSafe := sem.initSafe\n\
         \x20 constraint := sem.constraint\n\
         \x20 actionConstraint := sem.actionConstraint\n\
         \x20 actionSafe := sem.actionSafe\n\
         \x20 atomPerm := sem.atomPerm\n\
         \x20 dataPerm := sem.dataPerm\n\n",
    );
}

const SWEEPLINE_EXTRA_AXIOMS: &[&str] =
    &["sweepline_certificate", "progress_monotone", "no_regress_reachable", "stratum_closed_unreachable", "progress_orbit_invariant"];

const SWEEPLINE_THEOREM_TAIL: &str = "\
def before := (model sem).concrete
def after := (model sem).concrete
def valid := (model sem).valid
def progress := (model sem).progress
def project : (model sem).PState → (model sem).PState := id
theorem sweepline_certificate : SweepLineCert (before sem) (valid sem) (progress sem) :=
  (model sem).certificate
theorem progress_monotone (s t : (model sem).PState) (hv : valid sem s) (hnext : (before sem).next s t) :
  progress sem s ≤ progress sem t :=
  (model sem).progress_monotone s t hv hnext
theorem no_regress_reachable (s t : (model sem).PState) (hr : Reachable (before sem) s) (hnext : (before sem).next s t) :
  progress sem s ≤ progress sem t :=
  (model sem).no_regress_reachable s t hr hnext
theorem stratum_closed_unreachable (p : Nat) (s t : (model sem).PState)
  (hr : Reachable (before sem) s) (hp : progress sem s ≥ p) (hpath : ReachableFrom (before sem) s t) :
  progress sem t ≥ p :=
  (model sem).stratum_closed_unreachable p s t hr hp hpath
theorem progress_orbit_invariant (g : Fin GCount) (s : (model sem).PState) :
  progress sem ((model sem).permState g s) = progress sem s :=
  (model sem).progress_orbit_invariant g s
theorem certificate : Certificate (before sem) (after sem) (project sem) :=
  identity_certificate (before sem)
theorem optimization_correct :
  (∀ s, Reachable (before sem) s → (before sem).safe s) ↔
  (∀ a, Reachable (after sem) a → (after sem).safe a) :=
  safety_iff (certificate sem)
theorem specification_correct :
  (∀ s, Reachable (withStuttering (before sem)) s → (before sem).safe s) ↔
  (∀ a, Reachable (withStuttering (after sem)) a → (after sem).safe a) := by
  simpa only [stuttering_reachable_iff] using optimization_correct sem
theorem counterexample_lifts {a} (ha : Reachable (after sem) a) (bad : ¬ (after sem).safe a) :
  ∃ s, Reachable (before sem) s ∧ project sem s = a ∧ ¬ (before sem).safe s :=
  ⟨a, ha, rfl, bad⟩
theorem deadlock_preserved (s : (model sem).PState) :
  (¬ ∃ t, (before sem).next s t) ↔ (¬ ∃ a, (after sem).next (project sem s) a) :=
  Iff.rfl
";
