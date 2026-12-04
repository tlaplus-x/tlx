//! Lean 4 certificate emitter for certified tau-confluence action prioritization.

use std::fmt::Write;

use crate::optimize::lean::literal;
use crate::Program;

use super::super::OpenCert;
use super::analyze::ConfluenceAnalysis;
use super::layout::{NatMeasureKind, NatRange, PhaseExpr, TauNatOp, TauSetOp};
use super::observe::ObsTables;

pub(super) fn emit(_program: &Program, analysis: &ConfluenceAnalysis) -> Option<OpenCert> {
    let layout = &analysis.layout;
    let act_count = analysis.actions.len();
    let tau_count = analysis.tau_original_indices.len();

    if tau_count == 0 || tau_count > act_count || layout.phase_count == 0 || analysis.tier_count == 0 {
        return None;
    }

    let mut out = String::new();
    emit_header_and_slot_tables(&mut out, analysis);
    emit_slot_model_section(&mut out);
    let tail = build_theorem_tail();
    Some(OpenCert::new_confluence(out, &tail, "GeneratedConfluence", analysis.constrained))
}

fn emit_header_and_slot_tables(out: &mut String, analysis: &ConfluenceAnalysis) {
    let layout = &analysis.layout;
    out.push_str(include_str!("../../FinSet.lean"));
    out.push_str(include_str!("../../ConfluenceCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedConfluence\n");
    out.push_str("open TlxOptimization ConfluenceRule\n\n");

    writeln!(out, "abbrev PCount : Nat := {}", layout.phase_slot_count()).unwrap();
    writeln!(out, "abbrev PhaseCount : Nat := {}", layout.phase_count).unwrap();
    writeln!(out, "abbrev DCount : Nat := {}", layout.data_count).unwrap();
    writeln!(out, "abbrev NCount : Nat := {}", layout.nat_count).unwrap();
    writeln!(out, "abbrev SCount : Nat := {}", layout.set_count).unwrap();
    writeln!(out, "abbrev ActCount : Nat := {}", analysis.actions.len()).unwrap();
    writeln!(out, "abbrev TauCount : Nat := {}", analysis.tau_original_indices.len()).unwrap();
    writeln!(out, "abbrev TierCount : Nat := {}", analysis.tier_count).unwrap();
    writeln!(out, "def defaultPhase : Fin PhaseCount := ⟨0, by decide⟩\n").unwrap();

    writeln!(out, "def actionName (a : Fin ActCount) : String :=").unwrap();
    writeln!(out, "  match a.val with").unwrap();
    for (i, name) in analysis.action_names.iter().enumerate() {
        writeln!(out, "  | {i} => {}", literal(name)).unwrap();
    }
    writeln!(out, "  | _ => \"\"\n").unwrap();

    emit_bool_matrix(out, "readsPhase", "ActCount", "PCount", &analysis.actions, |rw| &rw.reads_phase);
    emit_bool_matrix(out, "writesPhase", "ActCount", "PCount", &analysis.actions, |rw| &rw.writes_phase);
    emit_bool_matrix(out, "readsData", "ActCount", "DCount", &analysis.actions, |rw| &rw.reads_data);
    emit_bool_matrix(out, "writesData", "ActCount", "DCount", &analysis.actions, |rw| &rw.writes_data);
    emit_bool_matrix(out, "readsNat", "ActCount", "NCount", &analysis.actions, |rw| &rw.reads_nat);
    emit_bool_matrix(out, "writesNat", "ActCount", "NCount", &analysis.actions, |rw| &rw.writes_nat);
    emit_bool_matrix(out, "readsSet", "ActCount", "SCount", &analysis.actions, |rw| &rw.reads_set);
    emit_bool_matrix(out, "writesSet", "ActCount", "SCount", &analysis.actions, |rw| &rw.writes_set);

    emit_guard_and_measure_tables(out, analysis);
    emit_tau_and_obs_tables(out, analysis);
}

fn emit_guard_and_measure_tables(out: &mut String, analysis: &ConfluenceAnalysis) {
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

    emit_nat_range_matrix(out, "guardNat", "ActCount", "NCount", &analysis.actions, |rw| &rw.guard_nat);
    emit_nat_range_matrix(out, "guardSet", "ActCount", "SCount", &analysis.actions, |rw| &rw.guard_set);

    emit_fin_vec(out, "phaseTier", "PCount", "TierCount", &analysis.phase_tier);
    emit_nat_matrix(out, "phaseRank", "PCount", "PhaseCount", &analysis.phase_rank);
    emit_fin_vec(out, "natTier", "NCount", "TierCount", &analysis.nat_tier);
    emit_measure_kind_vec(out, "natMeasureKind", "NCount", &analysis.nat_measure_kind);
    emit_fin_vec(out, "setTier", "SCount", "TierCount", &analysis.set_tier);
    emit_measure_kind_vec(out, "setMeasureKind", "SCount", &analysis.set_measure_kind);
    emit_fin_vec(out, "tauStrictTier", "TauCount", "TierCount", &analysis.tau_strict_tier);
}

fn emit_tau_and_obs_tables(out: &mut String, analysis: &ConfluenceAnalysis) {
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

    writeln!(out, "def tauNatOp (t : Fin TauCount) (k : Fin NCount) : TauNatOp :=").unwrap();
    writeln!(out, "  match t.val, k.val with").unwrap();
    for (t_idx, ops) in analysis.tau_nat_ops.iter().enumerate() {
        for (k_idx, &op) in ops.iter().enumerate() {
            match op {
                TauNatOp::Keep => {}
                TauNatOp::Dec(d) => writeln!(out, "  | {t_idx}, {k_idx} => .dec {d}").unwrap(),
                TauNatOp::Inc(d) => writeln!(out, "  | {t_idx}, {k_idx} => .inc {d}").unwrap(),
                TauNatOp::SetConst(v) => writeln!(out, "  | {t_idx}, {k_idx} => .setConst {v}").unwrap(),
                TauNatOp::Other => writeln!(out, "  | {t_idx}, {k_idx} => .other").unwrap(),
            }
        }
    }
    writeln!(out, "  | _, _ => .keep\n").unwrap();

    writeln!(out, "def tauSetOp (t : Fin TauCount) (c : Fin SCount) : TauSetOp :=").unwrap();
    writeln!(out, "  match t.val, c.val with").unwrap();
    for (t_idx, ops) in analysis.tau_set_ops.iter().enumerate() {
        for (c_idx, &op) in ops.iter().enumerate() {
            match op {
                TauSetOp::Keep => {}
                TauSetOp::Erase => writeln!(out, "  | {t_idx}, {c_idx} => .erase").unwrap(),
                TauSetOp::Clear => writeln!(out, "  | {t_idx}, {c_idx} => .clear").unwrap(),
                TauSetOp::Insert => writeln!(out, "  | {t_idx}, {c_idx} => .insert").unwrap(),
                TauSetOp::ConstCard(k) => writeln!(out, "  | {t_idx}, {c_idx} => .constCard {k}").unwrap(),
                TauSetOp::Other => writeln!(out, "  | {t_idx}, {c_idx} => .other").unwrap(),
            }
        }
    }
    writeln!(out, "  | _, _ => .keep\n").unwrap();

    emit_obs_tables(out, "obs", &analysis.obs);
    emit_obs_tables(out, "cons", &analysis.cons.view);
    emit_opt_nat_vec(out, "consNatUpper", "NCount", &analysis.cons.nat_upper);
    emit_opt_nat_vec(out, "consSetUpper", "SCount", &analysis.cons.set_upper);
    emit_obs_tables(out, "actObs", &analysis.act_obs);
}

fn emit_obs_tables(out: &mut String, prefix: &str, obs: &ObsTables) {
    emit_nat_matrix(out, &format!("{prefix}PhaseClass"), "PCount", "PhaseCount", &obs.phase_class);
    emit_bool_vec(out, &format!("{prefix}Data"), "DCount", &obs.data);
    emit_bool_vec(out, &format!("{prefix}Nat"), "NCount", &obs.nat);
    emit_bool_vec(out, &format!("{prefix}Set"), "SCount", &obs.set);
}

fn emit_slot_model_section(out: &mut String) {
    out.push_str(
        "structure Semantics (V W : Type) where\n\
         \x20 defaultVal : V\n\
         \x20 initial : State V PCount PhaseCount DCount NCount SCount → Prop\n\
         \x20 tauGuard : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Prop\n\
         \x20 tauCond : Fin TauCount → Nat → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Prop\n\
         \x20 tauData : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin DCount → V\n\
         \x20 tauNatOther : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin NCount → Nat\n\
         \x20 tauSetElem : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin SCount → V\n\
         \x20 tauSetConst : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin SCount → (k : Nat) → Fin k → V\n\
         \x20 tauSetOther : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin SCount → FinSet V\n\
         \x20 actGuard : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Prop\n\
         \x20 actPhase : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin PCount → Fin PhaseCount\n\
         \x20 actData : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin DCount → V\n\
         \x20 actNat : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin NCount → Nat\n\
         \x20 actSet : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin SCount → FinSet V\n\
         \x20 observe : View V PCount DCount NCount SCount → Prop\n\
         \x20 initObserve : State V PCount PhaseCount DCount NCount SCount → Prop\n\
         \x20 constraintPred : View V PCount DCount NCount SCount → Prop\n\
         \x20 actionObserve : Nat → View V PCount DCount NCount SCount → View V PCount DCount NCount SCount → Prop\n\
         \x20 actionSub : Nat → View V PCount DCount NCount SCount → V\n\n\
         section\n\
         variable {V W : Type} (sem : Semantics V W)\n\n\
         def model : SlotModel V W PCount PhaseCount DCount NCount SCount ActCount TauCount TierCount where\n\
         \x20 tauLe := by decide\n\
         \x20 defaultPhase := defaultPhase\n\
         \x20 defaultVal := sem.defaultVal\n\
         \x20 readsPhase := readsPhase\n\
         \x20 writesPhase := writesPhase\n\
         \x20 readsData := readsData\n\
         \x20 writesData := writesData\n\
         \x20 readsNat := readsNat\n\
         \x20 writesNat := writesNat\n\
         \x20 readsSet := readsSet\n\
         \x20 writesSet := writesSet\n\
         \x20 guardPhase := guardPhase\n\
         \x20 guardNat := guardNat\n\
         \x20 guardSet := guardSet\n\
         \x20 phaseTier := phaseTier\n\
         \x20 phaseRank := phaseRank\n\
         \x20 natTier := natTier\n\
         \x20 natMeasureKind := natMeasureKind\n\
         \x20 setTier := setTier\n\
         \x20 setMeasureKind := setMeasureKind\n\
         \x20 tauStrictTier := tauStrictTier\n\
         \x20 tauPhaseExpr := tauPhaseExpr\n\
         \x20 tauNatOp := tauNatOp\n\
         \x20 tauSetOp := tauSetOp\n\
         \x20 obsPhaseClass := obsPhaseClass\n\
         \x20 obsData := obsData\n\
         \x20 obsNat := obsNat\n\
         \x20 obsSet := obsSet\n\
         \x20 consPhaseClass := consPhaseClass\n\
         \x20 consData := consData\n\
         \x20 consNat := consNat\n\
         \x20 consSet := consSet\n\
         \x20 consNatUpper := consNatUpper\n\
         \x20 consSetUpper := consSetUpper\n\
         \x20 actObsPhaseClass := actObsPhaseClass\n\
         \x20 actObsData := actObsData\n\
         \x20 actObsNat := actObsNat\n\
         \x20 actObsSet := actObsSet\n\
         \x20 guardReadsOk := by decide\n\
         \x20 tauNatConsistent := by decide\n\
         \x20 tauSetConsistent := by decide\n\
         \x20 allCommute := by decide\n\
         \x20 allMeasureDecrease := by decide\n\
         \x20 allObsPreserved := by decide\n\
         \x20 allConsPreserved := by decide\n\
         \x20 allActObsPreserved := by decide\n\
         \x20 initial := sem.initial\n\
         \x20 tauGuard := sem.tauGuard\n\
         \x20 tauCond := sem.tauCond\n\
         \x20 tauData := sem.tauData\n\
         \x20 tauNatOther := sem.tauNatOther\n\
         \x20 tauSetElem := sem.tauSetElem\n\
         \x20 tauSetConst := sem.tauSetConst\n\
         \x20 tauSetOther := sem.tauSetOther\n\
         \x20 actGuard := sem.actGuard\n\
         \x20 actPhase := sem.actPhase\n\
         \x20 actData := sem.actData\n\
         \x20 actNat := sem.actNat\n\
         \x20 actSet := sem.actSet\n\
         \x20 observe := sem.observe\n\
         \x20 initObserve := sem.initObserve\n\
         \x20 constraintPred := sem.constraintPred\n\
         \x20 actionObserve := sem.actionObserve\n\
         \x20 actionSub := sem.actionSub\n\n",
    );
}

fn build_theorem_tail() -> String {
    let mut tail = String::new();
    tail.push_str("def before := (model sem).concrete\n");
    tail.push_str("def tauAll := (model sem).tauAll\n");
    tail.push_str("def tauPrio := (model sem).tauPrio\n");
    tail.push_str("noncomputable def measure := (model sem).measure\n");
    tail.push_str("def after := reduced (before sem) (tauPrio sem)\n");
    tail.push_str(
        "theorem certificate : ConfluenceCert (before sem) (tauAll sem) (tauPrio sem) LexTuple.lt (measure sem) := (model sem).certificate\n",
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

fn emit_fin_vec(out: &mut String, name: &str, len_ty: &str, bound_ty: &str, vals: &[usize]) {
    writeln!(out, "def {name} (i : Fin {len_ty}) : Fin {bound_ty} :=").unwrap();
    writeln!(out, "  match i.val with").unwrap();
    for (idx, &v) in vals.iter().enumerate() {
        if v > 0 {
            writeln!(out, "  | {idx} => ⟨{v}, by decide⟩").unwrap();
        }
    }
    writeln!(out, "  | _ => ⟨0, by decide⟩\n").unwrap();
}

fn emit_nat_matrix(out: &mut String, name: &str, rows_ty: &str, cols_ty: &str, mat: &[Vec<usize>]) {
    writeln!(out, "def {name} (i : Fin {rows_ty}) (p : Fin {cols_ty}) : Nat :=").unwrap();
    writeln!(out, "  match i.val, p.val with").unwrap();
    for (r, row) in mat.iter().enumerate() {
        for (c, &v) in row.iter().enumerate() {
            if v > 0 {
                writeln!(out, "  | {r}, {c} => {v}").unwrap();
            }
        }
    }
    writeln!(out, "  | _, _ => 0\n").unwrap();
}

fn emit_measure_kind_vec(out: &mut String, name: &str, len_ty: &str, kinds: &[NatMeasureKind]) {
    writeln!(out, "def {name} (k : Fin {len_ty}) : NatMeasureKind :=").unwrap();
    writeln!(out, "  match k.val with").unwrap();
    for (idx, &kind) in kinds.iter().enumerate() {
        match kind {
            NatMeasureKind::None => {}
            NatMeasureKind::Direct => writeln!(out, "  | {idx} => .direct").unwrap(),
            NatMeasureKind::ToBound(b) => writeln!(out, "  | {idx} => .toBound {b}").unwrap(),
        }
    }
    writeln!(out, "  | _ => .none\n").unwrap();
}

fn emit_opt_nat_vec(out: &mut String, name: &str, len_ty: &str, vals: &[Option<u32>]) {
    writeln!(out, "def {name} (k : Fin {len_ty}) : Option Nat :=").unwrap();
    writeln!(out, "  match k.val with").unwrap();
    for (idx, &v) in vals.iter().enumerate() {
        if let Some(b) = v {
            writeln!(out, "  | {idx} => some {b}").unwrap();
        }
    }
    writeln!(out, "  | _ => none\n").unwrap();
}

fn emit_nat_range_matrix<T>(out: &mut String, name: &str, rows_ty: &str, cols_ty: &str, items: &[T], get: impl Fn(&T) -> &[NatRange]) {
    writeln!(out, "def {name} (a : Fin {rows_ty}) (k : Fin {cols_ty}) : NatRange :=").unwrap();
    writeln!(out, "  match a.val, k.val with").unwrap();
    for (r, item) in items.iter().enumerate() {
        for (c, &rng) in get(item).iter().enumerate() {
            if rng.is_constrained() {
                match rng.hi {
                    Some(b) => writeln!(out, "  | {r}, {c} => ⟨{}, some {b}⟩", rng.lo).unwrap(),
                    None => writeln!(out, "  | {r}, {c} => ⟨{}, none⟩", rng.lo).unwrap(),
                }
            }
        }
    }
    writeln!(out, "  | _, _ => NatRange.any\n").unwrap();
}
