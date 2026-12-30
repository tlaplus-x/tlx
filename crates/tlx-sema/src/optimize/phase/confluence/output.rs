//! Lean 4 certificate emitter for certified tau-confluence action prioritization
//! (`ConfluenceCertificate.lean` / `GeneratedConfluence`), supporting both
//! unconstrained `System` and constrained `ConstrainedSystem` models, multi-slot
//! `Phase`/`Data`/`Nat`/`Set` footprints, `SetUnion` semilattice updates,
//! upward-monotone set guards (`MonoGuard`), and anti-monotone set invariants.

use std::fmt::Write;

use crate::optimize::lean::literal;
use crate::Program;

use super::super::OpenCert;
use super::analyze::{ConfluenceAnalysis, NatMeasureKind, PhaseExpr, TauNatOp, ViewTables};
use super::mono::SetOp;

pub(super) fn emit(_program: &Program, analysis: &ConfluenceAnalysis) -> Option<OpenCert> {
    let layout = &analysis.layout;
    let act_count = analysis.actions.len();
    let tau_count = analysis.tau_original_indices.len();

    if tau_count == 0 || tau_count > act_count || layout.phase_count == 0 {
        return None;
    }

    let mut out = String::new();
    out.push_str(include_str!("../../ConfluenceCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedConfluence\n");
    out.push_str("open TlxOptimization.ConfluenceRule\n\n");
    emit_slot_tables(&mut out, analysis);
    emit_slot_spec(&mut out);
    emit_slot_model_section(&mut out, analysis);

    let (decls, extra_axioms): (String, &[&'static str]) = if analysis.constrained {
        (format!("{CONFLUENCE_THEOREM_TAIL}{CONSTRAINED_CONFLUENCE_THEOREM_TAIL}"), &CONSTRAINED_CONFLUENCE_AXIOMS)
    } else {
        (CONFLUENCE_THEOREM_TAIL.to_owned(), &[])
    };
    Some(OpenCert::confluence(out, &decls, extra_axioms, "GeneratedConfluence", analysis.constrained))
}

pub(super) fn emit_slot_tables(out: &mut String, analysis: &ConfluenceAnalysis) {
    let layout = &analysis.layout;
    writeln!(out, "abbrev PCount : Nat := {}", layout.phase_slot_count()).unwrap();
    writeln!(out, "abbrev PhaseCount : Nat := {}", layout.phase_count).unwrap();
    writeln!(out, "abbrev DCount : Nat := {}", layout.data_count).unwrap();
    writeln!(out, "abbrev NCount : Nat := {}", layout.nat_count).unwrap();
    writeln!(out, "abbrev SCount : Nat := {}", layout.set_count).unwrap();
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
    emit_bool_matrix(out, "readsPhase", "ActCount", "PCount", &analysis.actions, layout.phase_slot_count(), |fp, i| fp.reads_phase[i]);
    emit_bool_matrix(out, "writesPhase", "ActCount", "PCount", &analysis.actions, layout.phase_slot_count(), |fp, i| fp.writes_phase(i));
    emit_bool_matrix(out, "readsData", "ActCount", "DCount", &analysis.actions, layout.data_count, |fp, j| fp.reads_data[j]);
    emit_bool_matrix(out, "writesData", "ActCount", "DCount", &analysis.actions, layout.data_count, |fp, j| fp.writes_data(j));
    emit_bool_matrix(out, "readsNat", "ActCount", "NCount", &analysis.actions, layout.nat_count, |fp, k| fp.reads_nat[k]);
    emit_bool_matrix(out, "writesNat", "ActCount", "NCount", &analysis.actions, layout.nat_count, |fp, k| fp.writes_nat(k));
    emit_bool_matrix(out, "readsSet", "ActCount", "SCount", &analysis.set_infos, layout.set_count, |si, l| si.reads_set[l]);
    emit_bool_matrix(out, "monoReadsSet", "ActCount", "SCount", &analysis.set_infos, layout.set_count, |si, l| si.mono_reads_set[l]);
    emit_set_op_matrix(out, analysis);

    emit_guard_and_measure_tables(out, analysis);
    emit_tau_and_obs_tables(out, analysis);
}

pub(super) fn emit_slot_spec(out: &mut String) {
    out.push_str(
        "def slotSpec : SlotSpec PCount PhaseCount DCount NCount SCount ActCount TauCount where\n\
         \x20 tauLe := by decide\n\
         \x20 defaultPhase := defaultPhase\n\
         \x20 readsPhase := readsPhase\n\
         \x20 writesPhase := writesPhase\n\
         \x20 readsData := readsData\n\
         \x20 writesData := writesData\n\
         \x20 readsNat := readsNat\n\
         \x20 writesNat := writesNat\n\
         \x20 readsSet := readsSet\n\
         \x20 monoReadsSet := monoReadsSet\n\
         \x20 setOp := setOp\n\
         \x20 guardPhase := guardPhase\n\
         \x20 guardPhaseAllow := guardPhaseAllow\n\
         \x20 guardNatLo := guardNatLo\n\
         \x20 guardNatHi := guardNatHi\n\
         \x20 phaseRank := phaseRank\n\
         \x20 natMeasureKind := natMeasureKind\n\
         \x20 tauPhaseExpr := tauPhaseExpr\n\
         \x20 tauNatOp := tauNatOp\n\
         \x20 obsPhaseClass := obsPhaseClass\n\
         \x20 obsData := obsData\n\
         \x20 obsNat := obsNat\n\
         \x20 obsSet := obsSet\n\
         \x20 antiMonoObsSet := antiMonoObsSet\n\
         \x20 consPhaseClass := consPhaseClass\n\
         \x20 consData := consData\n\
         \x20 consNat := consNat\n\
         \x20 consSet := consSet\n\
         \x20 actConsPhaseClass := actConsPhaseClass\n\
         \x20 actConsData := actConsData\n\
         \x20 actConsNat := actConsNat\n\
         \x20 actConsSet := actConsSet\n\
         \x20 actSafePhaseClass := actSafePhaseClass\n\
         \x20 actSafeData := actSafeData\n\
         \x20 actSafeNat := actSafeNat\n\
         \x20 actSafeSet := actSafeSet\n\
         \x20 guardReadsOk := by decide\n\
         \x20 tauNatConsistent := by decide\n\
         \x20 allCommute := by decide\n\
         \x20 allMeasureDecrease := by decide\n\
         \x20 allObsPreserved := by decide\n\
         \x20 allConsPreserved := by decide\n\
         \x20 allActConsPreserved := by decide\n\
         \x20 allActSafePreserved := by decide\n\n",
    );
}

fn emit_set_op_matrix(out: &mut String, analysis: &ConfluenceAnalysis) {
    writeln!(out, "def setOp (a : Fin ActCount) (l : Fin SCount) : SetOp :=").unwrap();
    writeln!(out, "  match a.val, l.val with").unwrap();
    for (a_idx, si) in analysis.set_infos.iter().enumerate() {
        for (l_idx, &op) in si.set_ops.iter().enumerate() {
            match op {
                SetOp::Keep => {}
                SetOp::Union => writeln!(out, "  | {a_idx}, {l_idx} => .union").unwrap(),
                SetOp::Other => writeln!(out, "  | {a_idx}, {l_idx} => .other").unwrap(),
            }
        }
    }
    writeln!(out, "  | _, _ => .keep\n").unwrap();
}

fn emit_guard_and_measure_tables(out: &mut String, analysis: &ConfluenceAnalysis) {
    let p_count = analysis.layout.phase_slot_count();
    let n_count = analysis.layout.nat_count;

    // Exact phase guards per action & phase slot.
    writeln!(out, "def guardPhase (a : Fin ActCount) (i : Fin PCount) : Option (Fin PhaseCount) :=").unwrap();
    writeln!(out, "  match a.val, i.val with").unwrap();
    for (a_idx, fp) in analysis.actions.iter().enumerate() {
        for p_idx in 0..p_count {
            if let Some(ph) = fp.phase_eq_guard(p_idx) {
                writeln!(out, "  | {a_idx}, {p_idx} => some ⟨{ph}, by decide⟩").unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => none\n").unwrap();

    // Generalized allowed phase bitmask per action & phase slot (default true).
    writeln!(out, "def guardPhaseAllow (a : Fin ActCount) (i : Fin PCount) (ph : Fin PhaseCount) : Bool :=").unwrap();
    writeln!(out, "  match a.val, i.val, ph.val with").unwrap();
    for (a_idx, gs) in analysis.guard_summaries.iter().enumerate() {
        for (p_idx, allow) in gs.phase_allow.iter().enumerate() {
            for (ph, &ok) in allow.iter().enumerate() {
                if !ok {
                    writeln!(out, "  | {a_idx}, {p_idx}, {ph} => false").unwrap();
                }
            }
        }
    }
    writeln!(out, "  | _, _, _ => true\n").unwrap();

    // Nat lower/upper guard intervals per action & nat slot.
    writeln!(out, "def guardNatLo (a : Fin ActCount) (k : Fin NCount) : Nat :=").unwrap();
    writeln!(out, "  match a.val, k.val with").unwrap();
    for (a_idx, gs) in analysis.guard_summaries.iter().enumerate() {
        for (k_idx, &lo) in gs.nat_lo.iter().enumerate().take(n_count) {
            if lo > 0 {
                writeln!(out, "  | {a_idx}, {k_idx} => {lo}").unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => 0\n").unwrap();

    writeln!(out, "def guardNatHi (a : Fin ActCount) (k : Fin NCount) : Option Nat :=").unwrap();
    writeln!(out, "  match a.val, k.val with").unwrap();
    for (a_idx, gs) in analysis.guard_summaries.iter().enumerate() {
        for (k_idx, hi) in gs.nat_hi.iter().enumerate().take(n_count) {
            if let Some(bound) = hi {
                writeln!(out, "  | {a_idx}, {k_idx} => some {bound}").unwrap();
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
            if analysis.actions[t_idx].writes_phase(p_idx) {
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

    // Observation masks/classes for invariants, state constraints, action constraints, and action properties.
    emit_view_tables(out, "obs", &analysis.obs);
    emit_bool_vec(out, "antiMonoObsSet", "SCount", &analysis.obs.anti_mono_set);
    emit_view_tables(out, "cons", &analysis.cons);
    emit_view_tables(out, "actCons", &analysis.act_cons);
    emit_view_tables(out, "actSafe", &analysis.act_safe);
}

fn emit_view_tables(out: &mut String, prefix: &str, view: &ViewTables) {
    writeln!(out, "def {prefix}PhaseClass (i : Fin PCount) (p : Fin PhaseCount) : Nat :=").unwrap();
    writeln!(out, "  match i.val, p.val with").unwrap();
    for (p_idx, classes) in view.phase_class.iter().enumerate() {
        for (ph, &cls) in classes.iter().enumerate() {
            if cls > 0 {
                writeln!(out, "  | {p_idx}, {ph} => {cls}").unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => 0\n").unwrap();

    emit_bool_vec(out, &format!("{prefix}Data"), "DCount", &view.data);
    emit_bool_vec(out, &format!("{prefix}Nat"), "NCount", &view.nat);
    emit_bool_vec(out, &format!("{prefix}Set"), "SCount", &view.set);
}

fn emit_slot_model_section(out: &mut String, analysis: &ConfluenceAnalysis) {
    let act_cons_pred =
        if analysis.has_action_constraints { "fun v1 v2 => v1 = v2 ∨ sem.actionConstraintBody v1 v2" } else { "fun _ _ => True" };
    let act_cons_refl = if analysis.has_action_constraints { "fun _ => Or.inl rfl" } else { "fun _ => trivial" };
    let act_safe_pred = if analysis.has_action_props { "fun v1 v2 => v1 = v2 ∨ sem.actionSafeBody v1 v2" } else { "fun _ _ => True" };
    let act_safe_refl = if analysis.has_action_props { "fun _ => Or.inl rfl" } else { "fun _ => trivial" };

    writeln!(
        out,
        "abbrev SlotState (V : Type) := State V (V → Prop) PCount PhaseCount DCount NCount SCount\n\
         abbrev SlotView (V : Type) := ViewTuple V (V → Prop) PCount DCount NCount SCount\n\n\
         structure Semantics (V W : Type) where\n\
         \x20 defaultVal : V\n\
         \x20 initial : SlotState V → Prop\n\
         \x20 tauGuard : Fin TauCount → SlotState V → Prop\n\
         \x20 tauMonoGuard : Fin TauCount → SlotState V → MonoGuard V SCount\n\
         \x20 tauCond : Fin TauCount → Nat → SlotState V → Prop\n\
         \x20 tauData : Fin TauCount → SlotState V → Fin DCount → V\n\
         \x20 tauNatOther : Fin TauCount → SlotState V → Fin NCount → Nat\n\
         \x20 tauSetAdd : Fin TauCount → SlotState V → Fin SCount → (V → Prop)\n\
         \x20 tauSetOther : Fin TauCount → SlotState V → Fin SCount → (V → Prop)\n\
         \x20 actGuard : Fin ActCount → W → SlotState V → Prop\n\
         \x20 actMonoGuard : Fin ActCount → W → SlotState V → MonoGuard V SCount\n\
         \x20 actPhase : Fin ActCount → W → SlotState V → Fin PCount → Fin PhaseCount\n\
         \x20 actData : Fin ActCount → W → SlotState V → Fin DCount → V\n\
         \x20 actNat : Fin ActCount → W → SlotState V → Fin NCount → Nat\n\
         \x20 actSetAdd : Fin ActCount → W → SlotState V → Fin SCount → (V → Prop)\n\
         \x20 actSetOther : Fin ActCount → W → SlotState V → Fin SCount → (V → Prop)\n\
         \x20 observe : SlotView V → Prop\n\
         \x20 observeSetElem : Fin SCount → SlotView V → V → Prop\n\
         \x20 initSafe : SlotState V → Prop := fun _ => True\n\
         \x20 constraintPred : SlotView V → Prop := fun _ => True\n\
         \x20 actionConstraintBody : SlotView V → SlotView V → Prop := fun _ _ => True\n\
         \x20 actionSafeBody : SlotView V → SlotView V → Prop := fun _ _ => True\n\n\
         section\n\
         variable {{V W : Type}} (sem : Semantics V W)\n\n\
         def model : SlotModel V (V → Prop) V W PCount PhaseCount DCount NCount SCount ActCount TauCount where\n\
         \x20 toSlotSpec := slotSpec\n\
         \x20 defaultVal := sem.defaultVal\n\
         \x20 defaultSet := fun _ => False\n\
         \x20 setCup := fun a b x => a x ∨ b x\n\
         \x20 setMem := fun x s => s x\n\
         \x20 setCup_comm := fun _ _ => funext fun _ => propext Or.comm\n\
         \x20 setCup_assoc := fun _ _ _ => funext fun _ => propext\n\
         \x20   ⟨fun | .inl (.inl h) => .inl h | .inl (.inr h) => .inr (.inl h) | .inr h => .inr (.inr h),\n\
         \x20    fun | .inl h => .inl (.inl h) | .inr (.inl h) => .inl (.inr h) | .inr (.inr h) => .inr h⟩\n\
         \x20 setMem_cup_left := fun _ _ _ h => Or.inl h\n\
         \x20 initial := sem.initial\n\
         \x20 tauGuard := sem.tauGuard\n\
         \x20 tauMonoGuard := sem.tauMonoGuard\n\
         \x20 tauCond := sem.tauCond\n\
         \x20 tauData := sem.tauData\n\
         \x20 tauNatOther := sem.tauNatOther\n\
         \x20 tauSetAdd := sem.tauSetAdd\n\
         \x20 tauSetOther := sem.tauSetOther\n\
         \x20 actGuard := sem.actGuard\n\
         \x20 actMonoGuard := sem.actMonoGuard\n\
         \x20 actPhase := sem.actPhase\n\
         \x20 actData := sem.actData\n\
         \x20 actNat := sem.actNat\n\
         \x20 actSetAdd := sem.actSetAdd\n\
         \x20 actSetOther := sem.actSetOther\n\
         \x20 observe := sem.observe\n\
         \x20 observeSetElem := sem.observeSetElem\n\
         \x20 initSafe := sem.initSafe\n\
         \x20 constraintPred := sem.constraintPred\n\
         \x20 actionConstraintPred := {act_cons_pred}\n\
         \x20 actionConstraint_refl := {act_cons_refl}\n\
         \x20 actionSafePred := {act_safe_pred}\n\
         \x20 actionSafe_refl := {act_safe_refl}\n"
    )
    .unwrap();
}

const CONFLUENCE_THEOREM_TAIL: &str = "\
def before := (model sem).concrete
def tauAll := (model sem).tauAll
def tauPrio := (model sem).tauPrio
def measure := (model sem).measure
def after := reduced (before sem) (tauPrio sem)
theorem certificate : ConfluenceCert (before sem) (tauAll sem) (tauPrio sem) (measure sem) := (model sem).certificate
theorem optimization_correct :
  (∀ s, Reachable (before sem) s → (before sem).safe s) ↔
  (∀ s, Reachable (after sem) s → (after sem).safe s) := confluence_safety_iff (certificate sem)
theorem specification_correct :
  (∀ s, Reachable (withStuttering (before sem)) s → (before sem).safe s) ↔
  (∀ s, Reachable (withStuttering (after sem)) s → (after sem).safe s) := confluence_specification_iff (certificate sem)
theorem counterexample_lifts {s} (hr : Reachable (after sem) s) (bad : ¬ (after sem).safe s) :
  Reachable (before sem) s ∧ ¬ (before sem).safe s := confluence_counterexample_lifts (certificate sem) hr bad
theorem deadlock_preserved :
  (∃ s, Reachable (before sem) s ∧ ¬ ∃ t, (before sem).next s t) ↔
  (∃ s, Reachable (after sem) s ∧ ¬ ∃ t, (after sem).next s t) := confluence_deadlock_iff (certificate sem)
";

const CONSTRAINED_CONFLUENCE_THEOREM_TAIL: &str = "\
def constrainedBefore := (model sem).constrainedConcrete
def constrainedAfter := (model sem).constrainedReduced
theorem constrained_certificate :
  ConstrainedConfluenceCert (constrainedBefore sem) (tauAll sem) (tauPrio sem) (measure sem) :=
  (model sem).constrainedCertificate
theorem constrained_optimization_correct :
  ConstrainedSafe (constrainedBefore sem) ↔ ConstrainedSafe (constrainedAfter sem) :=
  (model sem).constrained_optimization_correct
theorem constrained_init_counterexample_lifts {s}
  (hs : (constrainedAfter sem).initial s)
  (bad : ¬ ((constrainedAfter sem).safe s ∧ (constrainedAfter sem).initSafe s)) :
  (constrainedBefore sem).initial s ∧ ¬ ((constrainedBefore sem).safe s ∧ (constrainedBefore sem).initSafe s) :=
  (model sem).constrained_init_counterexample_lifts hs bad
theorem constrained_step_counterexample_lifts {s t}
  (hs : AdmittedReachable (constrainedAfter sem) s)
  (hst : (constrainedAfter sem).next s t)
  (bad : ¬ ((constrainedAfter sem).safe t ∧ (constrainedAfter sem).actionSafe s t)) :
  AdmittedReachable (constrainedBefore sem) s ∧ (constrainedBefore sem).next s t ∧
    ¬ ((constrainedBefore sem).safe t ∧ (constrainedBefore sem).actionSafe s t) :=
  (model sem).constrained_step_counterexample_lifts hs hst bad
theorem admitted_deadlock_preserved :
  (∃ s, AdmittedReachable (constrainedBefore sem) s ∧ ¬ ∃ t, (constrainedBefore sem).next s t) ↔
  (∃ s, AdmittedReachable (constrainedAfter sem) s ∧ ¬ ∃ t, (constrainedAfter sem).next s t) :=
  (model sem).admitted_deadlock_preserved
";

const CONSTRAINED_CONFLUENCE_AXIOMS: [&str; 5] = [
    "constrained_certificate",
    "constrained_optimization_correct",
    "constrained_init_counterexample_lifts",
    "constrained_step_counterexample_lifts",
    "admitted_deadlock_preserved",
];

fn format_phase_expr(pe: &PhaseExpr) -> String {
    match pe {
        PhaseExpr::Const(ph) => format!(".const ⟨{ph}, by decide⟩"),
        PhaseExpr::Ite { cond_id, yes, no } => {
            format!(".ite {cond_id} ({}) ({})", format_phase_expr(yes), format_phase_expr(no))
        }
    }
}

fn emit_bool_matrix<T>(
    out: &mut String,
    name: &str,
    rows_ty: &str,
    cols_ty: &str,
    items: &[T],
    cols: usize,
    get: impl Fn(&T, usize) -> bool,
) {
    writeln!(out, "def {name} (a : Fin {rows_ty}) (i : Fin {cols_ty}) : Bool :=").unwrap();
    writeln!(out, "  match a.val, i.val with").unwrap();
    for (r, item) in items.iter().enumerate() {
        for c in 0..cols {
            if get(item, c) {
                writeln!(out, "  | {r}, {c} => true").unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => false\n").unwrap();
}

fn emit_bool_vec(out: &mut String, name: &str, len_ty: &str, vals: &[bool]) {
    writeln!(out, "def {name} (i : Fin {len_ty}) : Bool :=").unwrap();
    writeln!(out, "  match i.val with").unwrap();
    for (idx, &b) in vals.iter().enumerate() {
        if b {
            writeln!(out, "  | {idx} => true").unwrap();
        }
    }
    writeln!(out, "  | _ => false\n").unwrap();
}
