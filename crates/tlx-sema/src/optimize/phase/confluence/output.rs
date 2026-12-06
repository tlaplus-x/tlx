//! Lean 4 certificate emitter for certified tau-confluence action prioritization.

use std::fmt::Write;

use crate::optimize::lean::literal;
use crate::Program;

use super::super::OpenCert;
use super::analyze::{ConfluenceAnalysis, NatMeasureKind, PhaseExpr, TauNatOp};

pub(super) fn emit(_program: &Program, analysis: &ConfluenceAnalysis) -> Option<OpenCert> {
    let layout = &analysis.layout;
    let act_count = analysis.actions.len();
    let tau_count = analysis.tau_original_indices.len();

    if tau_count == 0 || tau_count > act_count || layout.phase_count == 0 {
        return None;
    }

    let mut out = String::new();
    emit_header_and_slot_tables(&mut out, analysis);
    emit_slot_model_section(&mut out);
    let tail = build_theorem_tail();
    Some(OpenCert::new_confluence(out, &tail, "GeneratedConfluence"))
}

fn emit_header_and_slot_tables(out: &mut String, analysis: &ConfluenceAnalysis) {
    out.push_str(include_str!("../../ConfluenceCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedConfluence\n");
    out.push_str("open TlxOptimization.ConfluenceRule\n\n");
    emit_slot_tables(out, analysis);
}

pub(super) fn emit_slot_tables(out: &mut String, analysis: &ConfluenceAnalysis) {
    let layout = &analysis.layout;
    writeln!(out, "abbrev PCount : Nat := {}", layout.phase_slot_count()).unwrap();
    writeln!(out, "abbrev PhaseCount : Nat := {}", layout.phase_count).unwrap();
    writeln!(out, "abbrev DCount : Nat := {}", layout.data_count).unwrap();
    writeln!(out, "abbrev NCount : Nat := {}", layout.nat_count).unwrap();
    writeln!(out, "abbrev ActCount : Nat := {}", analysis.actions.len()).unwrap();
    writeln!(out, "abbrev TauCount : Nat := {}", analysis.tau_original_indices.len()).unwrap();
    writeln!(out, "def defaultPhase : Fin PhaseCount := ⟨0, by decide⟩\n").unwrap();

    // Human-readable action names (indices `0 .. TauCount-1` are prioritized tau actions).
    writeln!(out, "def actionName (a : Fin ActCount) : String :=").unwrap();
    writeln!(out, "  match a.val with").unwrap();
    for (i, name) in analysis.action_names.iter().enumerate() {
        writeln!(out, "  | {i} => {}", literal(name)).unwrap();
    }
    writeln!(out, "  | _ => \"\"\n").unwrap();

    // Slot read/write masks.
    emit_bool_matrix(out, "readsPhase", "ActCount", "PCount", &analysis.actions, |rw| &rw.reads_phase);
    emit_bool_matrix(out, "writesPhase", "ActCount", "PCount", &analysis.actions, |rw| &rw.writes_phase);
    emit_bool_matrix(out, "readsData", "ActCount", "DCount", &analysis.actions, |rw| &rw.reads_data);
    emit_bool_matrix(out, "writesData", "ActCount", "DCount", &analysis.actions, |rw| &rw.writes_data);
    emit_bool_matrix(out, "readsNat", "ActCount", "NCount", &analysis.actions, |rw| &rw.reads_nat);
    emit_bool_matrix(out, "writesNat", "ActCount", "NCount", &analysis.actions, |rw| &rw.writes_nat);

    emit_guard_and_measure_tables(out, analysis);
    emit_tau_and_obs_tables(out, analysis);
}

fn emit_guard_and_measure_tables(out: &mut String, analysis: &ConfluenceAnalysis) {
    // Exact phase guards per action & phase slot.
    writeln!(out, "def guardPhase (a : Fin ActCount) (i : Fin PCount) : Option (Fin PhaseCount) :=").unwrap();
    writeln!(out, "  match a.val, i.val with").unwrap();
    for (a_idx, rw) in analysis.actions.iter().enumerate() {
        for (p_idx, &g) in rw.guard_phase.iter().enumerate() {
            if let Some(ph) = g {
                writeln!(out, "  | {a_idx}, {p_idx} => some ⟨{ph}, by decide⟩").unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => none\n").unwrap();

    // Phase ranks for well-founded termination.
    writeln!(out, "def phaseRank (i : Fin PCount) (p : Fin PhaseCount) : Nat :=").unwrap();
    writeln!(out, "  match i.val, p.val with").unwrap();
    for (p_idx, ranks) in analysis.phase_rank.iter().enumerate() {
        for (ph, &r) in ranks.iter().enumerate() {
            if r > 0 {
                writeln!(out, "  | {p_idx}, {ph} => {r}").unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => 0\n").unwrap();

    // Nat measure kinds.
    writeln!(out, "def natMeasureKind (k : Fin NCount) : NatMeasureKind :=").unwrap();
    writeln!(out, "  match k.val with").unwrap();
    for (k_idx, &kind) in analysis.nat_measure_kind.iter().enumerate() {
        match kind {
            NatMeasureKind::None => {}
            NatMeasureKind::Direct => writeln!(out, "  | {k_idx} => .direct").unwrap(),
            NatMeasureKind::ToBound(b) => writeln!(out, "  | {k_idx} => .toBound {b}").unwrap(),
        }
    }
    writeln!(out, "  | _ => .none\n").unwrap();
}

fn emit_tau_and_obs_tables(out: &mut String, analysis: &ConfluenceAnalysis) {
    // Tau phase update expressions.
    writeln!(out, "def tauPhaseExpr (t : Fin TauCount) (i : Fin PCount) : PhaseExpr PhaseCount :=").unwrap();
    writeln!(out, "  match t.val, i.val with").unwrap();
    for (t_idx, exprs) in analysis.tau_phase_exprs.iter().enumerate() {
        for (p_idx, pe) in exprs.iter().enumerate() {
            if analysis.actions[t_idx].writes_phase[p_idx] {
                writeln!(out, "  | {t_idx}, {p_idx} => {}", format_phase_expr(pe)).unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => .const defaultPhase\n").unwrap();

    // Tau nat update descriptors.
    writeln!(out, "def tauNatOp (t : Fin TauCount) (k : Fin NCount) : TauNatOp :=").unwrap();
    writeln!(out, "  match t.val, k.val with").unwrap();
    for (t_idx, ops) in analysis.tau_nat_ops.iter().enumerate() {
        for (k_idx, &op) in ops.iter().enumerate() {
            match op {
                TauNatOp::Keep => {}
                TauNatOp::Dec(d) => writeln!(out, "  | {t_idx}, {k_idx} => .dec {d}").unwrap(),
                TauNatOp::Inc(d) => writeln!(out, "  | {t_idx}, {k_idx} => .inc {d}").unwrap(),
                TauNatOp::Other => writeln!(out, "  | {t_idx}, {k_idx} => .other").unwrap(),
            }
        }
    }
    writeln!(out, "  | _, _ => .keep\n").unwrap();

    // Observation masks/classes.
    writeln!(out, "def obsPhaseClass (i : Fin PCount) (p : Fin PhaseCount) : Nat :=").unwrap();
    writeln!(out, "  match i.val, p.val with").unwrap();
    for (p_idx, classes) in analysis.obs_phase_class.iter().enumerate() {
        for (ph, &cls) in classes.iter().enumerate() {
            if cls > 0 {
                writeln!(out, "  | {p_idx}, {ph} => {cls}").unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => 0\n").unwrap();

    emit_bool_vec(out, "obsData", "DCount", &analysis.obs_data);
    emit_bool_vec(out, "obsNat", "NCount", &analysis.obs_nat);
}

pub(super) fn emit_slot_spec(out: &mut String) {
    out.push_str(
        "def slotSpec : SlotSpec PCount PhaseCount DCount NCount ActCount TauCount where\n\
         \x20 tauLe := by decide\n\
         \x20 defaultPhase := defaultPhase\n\
         \x20 readsPhase := readsPhase\n\
         \x20 writesPhase := writesPhase\n\
         \x20 readsData := readsData\n\
         \x20 writesData := writesData\n\
         \x20 readsNat := readsNat\n\
         \x20 writesNat := writesNat\n\
         \x20 guardPhase := guardPhase\n\
         \x20 phaseRank := phaseRank\n\
         \x20 natMeasureKind := natMeasureKind\n\
         \x20 tauPhaseExpr := tauPhaseExpr\n\
         \x20 tauNatOp := tauNatOp\n\
         \x20 obsPhaseClass := obsPhaseClass\n\
         \x20 obsData := obsData\n\
         \x20 obsNat := obsNat\n\
         \x20 guardReadsOk := by decide\n\
         \x20 tauNatConsistent := by decide\n\
         \x20 allCommute := by decide\n\
         \x20 allMeasureDecrease := by decide\n\
         \x20 allObsPreserved := by decide\n\n",
    );
}

fn emit_slot_model_section(out: &mut String) {
    emit_slot_spec(out);
    out.push_str(
        "structure Semantics (V W : Type) where\n\
         \x20 defaultVal : V\n\
         \x20 initial : State V PCount PhaseCount DCount NCount → Prop\n\
         \x20 tauGuard : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Prop\n\
         \x20 tauCond : Fin TauCount → Nat → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Prop\n\
         \x20 tauData : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Fin DCount → V\n\
         \x20 tauNatOther : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Fin NCount → Nat\n\
         \x20 actGuard : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Prop\n\
         \x20 actPhase : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Fin PCount → Fin PhaseCount\n\
         \x20 actData : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Fin DCount → V\n\
         \x20 actNat : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Fin NCount → Nat\n\
         \x20 observe : (Fin PCount → Nat) → (Fin DCount → V) → (Fin NCount → Nat) → Prop\n\n\
         section\n\
         variable {V W : Type} (sem : Semantics V W)\n\n\
         def model : SlotModel V W PCount PhaseCount DCount NCount ActCount TauCount where\n\
         \x20 toSlotSpec := slotSpec\n\
         \x20 defaultVal := sem.defaultVal\n\
         \x20 initial := sem.initial\n\
         \x20 tauGuard := sem.tauGuard\n\
         \x20 tauCond := sem.tauCond\n\
         \x20 tauData := sem.tauData\n\
         \x20 tauNatOther := sem.tauNatOther\n\
         \x20 actGuard := sem.actGuard\n\
         \x20 actPhase := sem.actPhase\n\
         \x20 actData := sem.actData\n\
         \x20 actNat := sem.actNat\n\
         \x20 observe := sem.observe\n\n",
    );
}

fn build_theorem_tail() -> String {
    let mut tail = String::new();
    tail.push_str("def before := (model sem).concrete\n");
    tail.push_str("def tauAll := (model sem).tauAll\n");
    tail.push_str("def tauPrio := (model sem).tauPrio\n");
    tail.push_str("def measure := (model sem).measure\n");
    tail.push_str("def after := reduced (before sem) (tauPrio sem)\n");
    tail.push_str(
        "theorem certificate : ConfluenceCert (before sem) (tauAll sem) (tauPrio sem) (measure sem) := (model sem).certificate\n",
    );
    tail.push_str(
        "theorem optimization_correct :\n\
         \x20 (∀ s, Reachable (before sem) s → (before sem).safe s) ↔\n\
         \x20 (∀ s, Reachable (after sem) s → (after sem).safe s) := confluence_safety_iff (certificate sem)\n",
    );
    tail.push_str(
        "theorem specification_correct :\n\
         \x20 (∀ s, Reachable (withStuttering (before sem)) s → (before sem).safe s) ↔\n\
         \x20 (∀ s, Reachable (withStuttering (after sem)) s → (after sem).safe s) := confluence_specification_iff (certificate sem)\n",
    );
    tail.push_str(
        "theorem counterexample_lifts {s} (hr : Reachable (after sem) s) (bad : ¬ (after sem).safe s) :\n\
         \x20 Reachable (before sem) s ∧ ¬ (before sem).safe s := confluence_counterexample_lifts (certificate sem) hr bad\n",
    );
    tail.push_str(
        "theorem deadlock_preserved :\n\
         \x20 (∃ s, Reachable (before sem) s ∧ ¬ ∃ t, (before sem).next s t) ↔\n\
         \x20 (∃ s, Reachable (after sem) s ∧ ¬ ∃ t, (after sem).next s t) := confluence_deadlock_iff (certificate sem)\n",
    );
    for thm in ["certificate", "optimization_correct", "specification_correct", "counterexample_lifts", "deadlock_preserved"] {
        writeln!(tail, "#print axioms {thm}").unwrap();
    }
    tail
}

fn format_phase_expr(pe: &PhaseExpr) -> String {
    match pe {
        PhaseExpr::Const(ph) => format!(".const ⟨{ph}, by decide⟩"),
        PhaseExpr::Ite { cond_id, yes, no } => {
            format!(".ite {cond_id} ({}) ({})", format_phase_expr(yes), format_phase_expr(no))
        }
    }
}

fn emit_bool_matrix<T>(out: &mut String, name: &str, rows_ty: &str, cols_ty: &str, items: &[T], get: impl Fn(&T) -> &[bool]) {
    writeln!(out, "def {name} (a : Fin {rows_ty}) (i : Fin {cols_ty}) : Bool :=").unwrap();
    writeln!(out, "  match a.val, i.val with").unwrap();
    for (r, item) in items.iter().enumerate() {
        for (c, &b) in get(item).iter().enumerate() {
            if b {
                writeln!(out, "  | {r}, {c} => true").unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => false\n").unwrap();
}

pub(super) fn emit_bool_vec(out: &mut String, name: &str, len_ty: &str, vals: &[bool]) {
    writeln!(out, "def {name} (i : Fin {len_ty}) : Bool :=").unwrap();
    writeln!(out, "  match i.val with").unwrap();
    for (idx, &b) in vals.iter().enumerate() {
        if b {
            writeln!(out, "  | {idx} => true").unwrap();
        }
    }
    writeln!(out, "  | _ => false\n").unwrap();
}
