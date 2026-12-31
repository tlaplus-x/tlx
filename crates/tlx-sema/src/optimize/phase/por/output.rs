//! Lean 4 certificate emitter for guard-based NES/NDS stubborn sets and BFS
//! sleep-set POR (`StubbornPorCertificate.lean` + `TlxOptimization.GeneratedStubbornPor`).

use std::fmt::Write;

use crate::optimize::lean::literal;

use super::super::action_dep::CmpOp;
use super::super::OpenCert;
use super::analyze::{LeanNatOp, LeanPorGuard, LeanSetOp, PorAnalysis, SlotReadMask};

pub(super) fn emit(analysis: &PorAnalysis, constrained: bool) -> Option<OpenCert> {
    if analysis.action_names.len() < 2 {
        return None;
    }

    let mut out = String::new();
    out.push_str(include_str!("../../StubbornPorCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedStubbornPor\n");
    out.push_str("open TlxOptimization\n");
    out.push_str("open TlxOptimization.StubbornPorRule\n\n");

    emit_counts_and_tables(&mut out, analysis);
    emit_por_spec(&mut out, analysis);
    emit_model_section(&mut out);

    Some(OpenCert::stubborn_por(out, POR_THEOREM_TAIL, POR_EXTRA_AXIOMS, "GeneratedStubbornPor", constrained))
}

fn emit_counts_and_tables(out: &mut String, a: &PorAnalysis) {
    let n_acts = a.action_names.len();
    writeln!(out, "abbrev PCount : Nat := {}", a.p_count).unwrap();
    writeln!(out, "abbrev PhaseCount : Nat := {}", a.phase_count).unwrap();
    writeln!(out, "abbrev DCount : Nat := {}", a.d_count).unwrap();
    writeln!(out, "abbrev NCount : Nat := {}", a.n_count).unwrap();
    writeln!(out, "abbrev SCount : Nat := {}", a.s_count).unwrap();
    writeln!(out, "abbrev ActCount : Nat := {n_acts}").unwrap();
    writeln!(out, "abbrev GCount : Nat := {}\n", a.gen_count).unwrap();

    writeln!(out, "def actionName (a : Fin ActCount) : String :=").unwrap();
    writeln!(out, "  match a.val with").unwrap();
    for (i, name) in a.action_names.iter().enumerate() {
        writeln!(out, "  | {i} => {}", literal(name)).unwrap();
    }
    writeln!(out, "  | _ => \"\"\n").unwrap();

    emit_act_bitmasks(out, "readsPhaseMask", &a.reads_phase);
    emit_act_bitmasks(out, "writesPhaseMask", &a.writes_phase);
    emit_act_bitmasks(out, "readsDataMask", &a.reads_data);
    emit_act_bitmasks(out, "writesDataMask", &a.writes_data);
    emit_act_bitmasks(out, "readsNatMask", &a.reads_nat);
    let writes_nat: Vec<Vec<bool>> = a.nat_ops.iter().map(|row| row.iter().map(|op| *op != LeanNatOp::Keep).collect()).collect();
    emit_act_bitmasks(out, "writesNatMask", &writes_nat);
    emit_nat_ops(out, a);

    emit_act_bitmasks(out, "readsSetMask", &a.reads_set);
    let writes_set: Vec<Vec<bool>> = a.set_ops.iter().map(|row| row.iter().map(|op| !op.is_keep()).collect()).collect();
    let union_set: Vec<Vec<bool>> = a.set_ops.iter().map(|row| row.iter().map(LeanSetOp::is_union).collect()).collect();
    emit_act_bitmasks(out, "writesSetMask", &writes_set);
    emit_act_bitmasks(out, "unionSetMask", &union_set);
    emit_set_ops(out, a);
    emit_act_guards(out, a);

    emit_obs_masks(out, "obs", &a.obs);
    emit_obs_masks(out, "cons", &a.cons);
    emit_obs_masks(out, "actCons", &a.act_cons);
    emit_obs_masks(out, "actSafe", &a.act_safe);

    emit_phase_writers_mask(out, a.p_count, &a.writes_phase);
    emit_u64_table(out, "independentMask", &a.independent_masks);
    emit_u64_table(out, "interferenceMask", &a.interference_masks);
    emit_nes_masks(out, &a.nes_masks);
    writeln!(out, "def invisibleMask : Nat := {}\n", format_u64_hex(a.invisible_mask)).unwrap();

    writeln!(out, "abbrev independent (a b : Fin ActCount) : Bool := (independentMask a).testBit b.val").unwrap();
    writeln!(out, "abbrev interferenceTable (a b : Fin ActCount) : Bool := (interferenceMask a).testBit b.val").unwrap();
    writeln!(out, "abbrev nesTable (a : Fin ActCount) (gi : Nat) (b : Fin ActCount) : Bool := (nesMask a gi).testBit b.val").unwrap();
    writeln!(out, "abbrev invisible (a : Fin ActCount) : Bool := invisibleMask.testBit a.val\n").unwrap();

    emit_perm_table(out, "actPerm", a.gen_count, n_acts, &a.act_perm);
    emit_perm_table(out, "actPermInv", a.gen_count, n_acts, &a.act_perm_inv);
}

fn format_u64_hex(v: u64) -> String {
    if v == 0 {
        "0".to_owned()
    } else {
        format!("0x{v:x}")
    }
}

/// Format an arbitrary-length boolean slice as a Lean `Nat` hex literal
/// (`0` or `0x...`) with bit `i` corresponding to `bits[i]`.
fn format_bitmask_hex(bits: &[bool]) -> String {
    let Some(top) = bits.iter().rposition(|&b| b) else {
        return "0".to_owned();
    };
    let nibbles = (top / 4) + 1;
    let mut s = String::with_capacity(2 + nibbles);
    s.push_str("0x");
    for n in (0..nibbles).rev() {
        let mut val = 0u8;
        for b in 0..4 {
            let idx = n * 4 + b;
            if bits.get(idx).copied().unwrap_or(false) {
                val |= 1 << b;
            }
        }
        let ch = match val {
            0..=9 => (b'0' + val) as char,
            10..=15 => (b'a' + (val - 10)) as char,
            _ => unreachable!(),
        };
        s.push(ch);
    }
    s
}

/// Emit a balanced binary `if arg < mid then ... else ...` expression over
/// `vals[lo..hi]` (`depth <= ceil(log2(len))`), collapsing uniform subranges.
/// Returns `true` iff `arg` was referenced at least once.
fn emit_binary_dispatch(out: &mut String, arg: &str, vals: &[String], lo: usize, hi: usize) -> bool {
    debug_assert!(lo < hi);
    let first = &vals[lo];
    if vals[lo + 1..hi].iter().all(|v| v == first) {
        out.push_str(first);
        return false;
    }
    let mid = lo + (hi - lo) / 2;
    write!(out, "(if {arg} < {mid} then ").unwrap();
    emit_binary_dispatch(out, arg, vals, lo, mid);
    out.push_str(" else ");
    emit_binary_dispatch(out, arg, vals, mid, hi);
    out.push(')');
    true
}

fn emit_act_bitmasks(out: &mut String, name: &str, table: &[Vec<bool>]) {
    let vals: Vec<String> = table.iter().map(|row| format_bitmask_hex(row)).collect();
    let mut body = String::new();
    let used_a = emit_binary_dispatch(&mut body, "a.val", &vals, 0, vals.len());
    let param = if used_a { "a" } else { "_a" };
    writeln!(out, "def {name} ({param} : Fin ActCount) : Nat :=\n  {body}\n").unwrap();
}

fn emit_u64_table(out: &mut String, name: &str, masks: &[u64]) {
    let vals: Vec<String> = masks.iter().map(|&m| format_u64_hex(m)).collect();
    let mut body = String::new();
    let used_a = emit_binary_dispatch(&mut body, "a.val", &vals, 0, vals.len());
    let param = if used_a { "a" } else { "_a" };
    writeln!(out, "def {name} ({param} : Fin ActCount) : Nat :=\n  {body}\n").unwrap();
}

fn emit_phase_writers_mask(out: &mut String, p_count: usize, writes_phase: &[Vec<bool>]) {
    if p_count == 0 {
        writeln!(out, "def phaseWritersMask (i : Fin PCount) : Nat := Fin.elim0 i\n").unwrap();
        return;
    }
    let vals: Vec<String> = (0..p_count)
        .map(|pi| {
            let mut m = 0u64;
            for (ai, row) in writes_phase.iter().enumerate() {
                if row[pi] {
                    m |= 1u64 << ai;
                }
            }
            format_u64_hex(m)
        })
        .collect();
    let mut body = String::new();
    let used_i = emit_binary_dispatch(&mut body, "i.val", &vals, 0, vals.len());
    let param = if used_i { "i" } else { "_i" };
    writeln!(out, "def phaseWritersMask ({param} : Fin PCount) : Nat :=\n  {body}\n").unwrap();
}

fn emit_nat_ops(out: &mut String, a: &PorAnalysis) {
    if a.n_count == 0 {
        writeln!(out, "def natOp (_a : Fin ActCount) (k : Fin NCount) : NatOp := Fin.elim0 k\n").unwrap();
        return;
    }
    let mut used_k = false;
    let row_exprs: Vec<String> = a
        .nat_ops
        .iter()
        .map(|row| {
            let cell_exprs: Vec<String> = row
                .iter()
                .map(|op| match *op {
                    LeanNatOp::Keep => ".keep".to_owned(),
                    LeanNatOp::AddRange(lo, hi) => format!(".addRange ({lo}) ({hi})"),
                    LeanNatOp::Monotone => ".monotone".to_owned(),
                    LeanNatOp::Other => ".other".to_owned(),
                })
                .collect();
            let mut s = String::new();
            used_k |= emit_binary_dispatch(&mut s, "k.val", &cell_exprs, 0, cell_exprs.len());
            s
        })
        .collect();
    let mut body = String::new();
    let used_a = emit_binary_dispatch(&mut body, "a.val", &row_exprs, 0, row_exprs.len());
    let pa = if used_a { "a" } else { "_a" };
    let pk = if used_k { "k" } else { "_k" };
    writeln!(out, "def natOp ({pa} : Fin ActCount) ({pk} : Fin NCount) : NatOp :=\n  {body}\n").unwrap();
}

fn emit_set_ops(out: &mut String, a: &PorAnalysis) {
    if a.s_count == 0 {
        writeln!(out, "def setOp (_a : Fin ActCount) (l : Fin SCount) : SetOp := Fin.elim0 l\n").unwrap();
        return;
    }
    let mut used_l = false;
    let row_exprs: Vec<String> = a
        .set_ops
        .iter()
        .map(|row| {
            let cell_exprs: Vec<String> = row
                .iter()
                .map(|op| match op {
                    LeanSetOp::Keep => ".keep".to_owned(),
                    LeanSetOp::Union(None) => ".union none".to_owned(),
                    LeanSetOp::Union(Some(ts)) => {
                        let items: Vec<String> = ts.iter().map(ToString::to_string).collect();
                        format!(".union (some [{}])", items.join(", "))
                    }
                    LeanSetOp::Other => ".other".to_owned(),
                })
                .collect();
            let mut s = String::new();
            used_l |= emit_binary_dispatch(&mut s, "l.val", &cell_exprs, 0, cell_exprs.len());
            s
        })
        .collect();
    let mut body = String::new();
    let used_a = emit_binary_dispatch(&mut body, "a.val", &row_exprs, 0, row_exprs.len());
    let pa = if used_a { "a" } else { "_a" };
    let pl = if used_l { "l" } else { "_l" };
    writeln!(out, "def setOp ({pa} : Fin ActCount) ({pl} : Fin SCount) : SetOp :=\n  {body}\n").unwrap();
}

fn emit_act_guards(out: &mut String, a: &PorAnalysis) {
    let vals: Vec<String> = a
        .lean_guards
        .iter()
        .map(|gs| {
            if gs.is_empty() {
                "[]".to_owned()
            } else {
                let items: Vec<String> = gs.iter().map(|g| format_lean_guard(g, a.phase_count)).collect();
                format!("[{}]", items.join(", "))
            }
        })
        .collect();
    let mut body = String::new();
    let used_a = emit_binary_dispatch(&mut body, "a.val", &vals, 0, vals.len());
    let pa = if used_a { "a" } else { "_a" };
    writeln!(out, "def actGuards ({pa} : Fin ActCount) : List (PorGuard PCount PhaseCount NCount SCount) :=\n  {body}\n").unwrap();
}

fn format_lean_guard(g: &LeanPorGuard, phase_count: usize) -> String {
    match *g {
        LeanPorGuard::PhaseEq { slot, phase_idx } => format!(".phaseEq ⟨{slot}, by decide⟩ ⟨{phase_idx}, by decide⟩"),
        LeanPorGuard::PhaseNe { slot, phase_idx } => format!(".phaseNe ⟨{slot}, by decide⟩ ⟨{phase_idx}, by decide⟩"),
        LeanPorGuard::PhaseIn { slot, mask } => {
            let mut allowed = Vec::new();
            for p in 0..phase_count {
                if (mask >> p) & 1 != 0 {
                    allowed.push(p.to_string());
                }
            }
            if allowed.is_empty() {
                format!(".phaseIn ⟨{slot}, by decide⟩ (fun _ => false)")
            } else {
                format!(".phaseIn ⟨{slot}, by decide⟩ (fun p => [{}].contains p.val)", allowed.join(", "))
            }
        }
        LeanPorGuard::NatCmp { slot, op, bound } => {
            let op_str = match op {
                CmpOp::Lt => ".lt",
                CmpOp::Le => ".le",
                CmpOp::Gt => ".gt",
                CmpOp::Ge => ".ge",
                CmpOp::Eq => ".eq",
                CmpOp::Neq => ".neq",
            };
            format!(".natCmp ⟨{slot}, by decide⟩ {op_str} ({bound})")
        }
        LeanPorGuard::SetNonEmpty { slot } => format!(".setNonEmpty ⟨{slot}, by decide⟩"),
        LeanPorGuard::SetHasTag { slot, tag_id } => format!(".setHasTag ⟨{slot}, by decide⟩ {tag_id}"),
    }
}

fn emit_obs_masks(out: &mut String, prefix: &str, m: &SlotReadMask) {
    writeln!(out, "def {prefix}PhaseMask : Nat := {}", format_bitmask_hex(&m.phase)).unwrap();
    writeln!(out, "def {prefix}DataMask : Nat := {}", format_bitmask_hex(&m.data)).unwrap();
    writeln!(out, "def {prefix}NatMask : Nat := {}", format_bitmask_hex(&m.nat)).unwrap();
    writeln!(out, "def {prefix}SetMask : Nat := {}\n", format_bitmask_hex(&m.set)).unwrap();
}

fn emit_nes_masks(out: &mut String, nes: &[Vec<u64>]) {
    let mut used_gi = false;
    let row_exprs: Vec<String> = nes
        .iter()
        .map(|guards| {
            let non_zero: Vec<(usize, u64)> = guards.iter().copied().enumerate().filter(|&(_, m)| m != 0).collect();
            if non_zero.is_empty() {
                "0".to_owned()
            } else {
                used_gi = true;
                let mut s = String::from("(match gi with");
                for (gi, m) in non_zero {
                    write!(s, " | {gi} => {}", format_u64_hex(m)).unwrap();
                }
                s.push_str(" | _ => 0)");
                s
            }
        })
        .collect();
    let mut body = String::new();
    let used_a = emit_binary_dispatch(&mut body, "a.val", &row_exprs, 0, row_exprs.len());
    let pa = if used_a { "a" } else { "_a" };
    let pgi = if used_gi { "gi" } else { "_gi" };
    writeln!(out, "def nesMask ({pa} : Fin ActCount) ({pgi} : Nat) : Nat :=\n  {body}\n").unwrap();
}

fn emit_perm_table(out: &mut String, name: &str, gen_count: usize, n_acts: usize, table: &[Vec<usize>]) {
    if gen_count == 0 {
        writeln!(out, "def {name} (g : Fin GCount) (_a : Fin ActCount) : Fin ActCount := Fin.elim0 g\n").unwrap();
        return;
    }
    let mut used_a = false;
    let gen_exprs: Vec<String> = table
        .iter()
        .map(|row| {
            let act_exprs: Vec<String> = (0..n_acts)
                .map(|ai| {
                    let img = row[ai];
                    if img == ai {
                        used_a = true;
                        "a".to_owned()
                    } else {
                        format!("⟨{img}, by decide⟩")
                    }
                })
                .collect();
            let mut s = String::new();
            used_a |= emit_binary_dispatch(&mut s, "a.val", &act_exprs, 0, act_exprs.len());
            s
        })
        .collect();
    let mut body = String::new();
    let used_g = emit_binary_dispatch(&mut body, "g.val", &gen_exprs, 0, gen_exprs.len());
    let pg = if used_g { "g" } else { "_g" };
    let pa = if used_a { "a" } else { "_a" };
    writeln!(out, "def {name} ({pg} : Fin GCount) ({pa} : Fin ActCount) : Fin ActCount :=\n  {body}\n").unwrap();
}

fn emit_por_spec(out: &mut String, a: &PorAnalysis) {
    writeln!(
        out,
        "def porSpec : PorSlotSpec PCount PhaseCount DCount NCount SCount ActCount GCount where\n\
         \x20 defaultPhase := ⟨0, by decide⟩\n\
         \x20 readsPhaseMask := readsPhaseMask\n\
         \x20 writesPhaseMask := writesPhaseMask\n\
         \x20 readsDataMask := readsDataMask\n\
         \x20 writesDataMask := writesDataMask\n\
         \x20 readsNatMask := readsNatMask\n\
         \x20 writesNatMask := writesNatMask\n\
         \x20 natOp := natOp\n\
         \x20 readsSetMask := readsSetMask\n\
         \x20 writesSetMask := writesSetMask\n\
         \x20 unionSetMask := unionSetMask\n\
         \x20 setOp := setOp\n\
         \x20 actGuards := actGuards\n\
         \x20 hasConstraint := {}\n\
         \x20 hasActionConstraint := {}\n\
         \x20 hasActionSafe := {}\n\
         \x20 obsPhaseMask := obsPhaseMask\n\
         \x20 obsDataMask := obsDataMask\n\
         \x20 obsNatMask := obsNatMask\n\
         \x20 obsSetMask := obsSetMask\n\
         \x20 consPhaseMask := consPhaseMask\n\
         \x20 consDataMask := consDataMask\n\
         \x20 consNatMask := consNatMask\n\
         \x20 consSetMask := consSetMask\n\
         \x20 actConsPhaseMask := actConsPhaseMask\n\
         \x20 actConsDataMask := actConsDataMask\n\
         \x20 actConsNatMask := actConsNatMask\n\
         \x20 actConsSetMask := actConsSetMask\n\
         \x20 actSafePhaseMask := actSafePhaseMask\n\
         \x20 actSafeDataMask := actSafeDataMask\n\
         \x20 actSafeNatMask := actSafeNatMask\n\
         \x20 actSafeSetMask := actSafeSetMask\n\
         \x20 phaseWritersMask := phaseWritersMask\n\
         \x20 independentMask := independentMask\n\
         \x20 interferenceMask := interferenceMask\n\
         \x20 nesMask := nesMask\n\
         \x20 invisibleMask := invisibleMask\n\
         \x20 actPerm := actPerm\n\
         \x20 actPermInv := actPermInv\n\
         \x20 writesNatMaskOk := by decide\n\
         \x20 writesSetMaskOk := by decide\n\
         \x20 unionSetMaskOk := by decide\n\
         \x20 phaseWritersOk := by decide\n\
         \x20 hasIndepPair := by decide\n\
         \x20 indepIrrefl := by decide\n\
         \x20 indepSymm := by decide\n\
         \x20 indepSound := by decide\n\
         \x20 nesSound := by decide\n\
         \x20 interferenceSound := by decide\n\
         \x20 invisibleSound := by decide\n\
         \x20 guardReadsOk := by decide\n\
         \x20 actPermLeftInv := by decide\n\
         \x20 actPermRightInv := by decide\n\
         \x20 indepEquiv := by decide\n\
         \x20 invisibleEquiv := by decide\n",
        a.has_constraint, a.has_action_constraint, a.has_action_safe
    )
    .unwrap();
}

fn emit_model_section(out: &mut String) {
    out.push_str(
        "structure Semantics (V SV E W : Type) where\n\
         \x20 defaultVal : V\n\
         \x20 defaultSet : SV\n\
         \x20 setCup : SV → SV → SV\n\
         \x20 setMem : E → SV → Prop\n\
         \x20 elemTag : E → Nat\n\
         \x20 setCup_comm : ∀ a b, setCup a b = setCup b a\n\
         \x20 setCup_assoc : ∀ a b c, setCup (setCup a b) c = setCup a (setCup b c)\n\
         \x20 setMem_cup_iff : ∀ x a b, setMem x (setCup a b) ↔ setMem x a ∨ setMem x b\n\
         \x20 initial : PorState V SV PCount PhaseCount DCount NCount SCount → Prop\n\
         \x20 actGuard : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Prop\n\
         \x20 actPhase : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin PCount → Fin PhaseCount\n\
         \x20 actData : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin DCount → V\n\
         \x20 actNatDelta : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin NCount → Int\n\
         \x20 actNatOther : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin NCount → Int\n\
         \x20 actSetAdd : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin SCount → SV\n\
         \x20 actSetOther : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin SCount → SV\n\
         \x20 obsPred : ObsView V SV PCount PhaseCount DCount NCount SCount → Prop\n\
         \x20 initSafe : PorState V SV PCount PhaseCount DCount NCount SCount → Prop\n\
         \x20 consPred : ObsView V SV PCount PhaseCount DCount NCount SCount → Prop\n\
         \x20 actConsPred : ObsView V SV PCount PhaseCount DCount NCount SCount →\n\
         \x20   ObsView V SV PCount PhaseCount DCount NCount SCount → Prop\n\
         \x20 actCons_refl : ∀ v, actConsPred v v\n\
         \x20 actSafePred : ObsView V SV PCount PhaseCount DCount NCount SCount →\n\
         \x20   ObsView V SV PCount PhaseCount DCount NCount SCount → Prop\n\
         \x20 actSafe_refl : ∀ v, actSafePred v v\n\n\
         section\n\
         variable {V SV E W : Type} (sem : Semantics V SV E W)\n\n\
         def model : PorSlotModel V SV E W PCount PhaseCount DCount NCount SCount ActCount GCount where\n\
         \x20 toPorSlotSpec := porSpec\n\
         \x20 defaultVal := sem.defaultVal\n\
         \x20 defaultSet := sem.defaultSet\n\
         \x20 setCup := sem.setCup\n\
         \x20 setMem := sem.setMem\n\
         \x20 elemTag := sem.elemTag\n\
         \x20 setCup_comm := sem.setCup_comm\n\
         \x20 setCup_assoc := sem.setCup_assoc\n\
         \x20 setMem_cup_iff := sem.setMem_cup_iff\n\
         \x20 initial := sem.initial\n\
         \x20 actGuard := sem.actGuard\n\
         \x20 actPhase := sem.actPhase\n\
         \x20 actData := sem.actData\n\
         \x20 actNatDelta := sem.actNatDelta\n\
         \x20 actNatOther := sem.actNatOther\n\
         \x20 actSetAdd := sem.actSetAdd\n\
         \x20 actSetOther := sem.actSetOther\n\
         \x20 obsPred := sem.obsPred\n\
         \x20 initSafe := sem.initSafe\n\
         \x20 consPred := sem.consPred\n\
         \x20 actConsPred := sem.actConsPred\n\
         \x20 actCons_refl := sem.actCons_refl\n\
         \x20 actSafePred := sem.actSafePred\n\
         \x20 actSafe_refl := sem.actSafe_refl\n\n",
    );
}

const POR_EXTRA_AXIOMS: &[&str] = &[
    "independent_diamond",
    "nes_sound",
    "orbit_equivariant",
    "sleep_sets_preserve_reachable_and_deadlock",
    "stubborn_gsea_preserves_safety_and_deadlock",
    "combined_stubborn_sleep_gsea_preserves_safety_and_deadlock",
];

const POR_THEOREM_TAIL: &str = "\
def before := (model sem).concrete
def after := (model sem).concrete
def project : (model sem).MState → (model sem).MState := id
theorem independent_diamond {a b : Fin ActCount} (hind : independent a b = true)
    {s t u : (model sem).MState} (hst : (model sem).actionStep a s t) (hsu : (model sem).actionStep b s u) :
    ∃ v, (model sem).actionStep b t v ∧ (model sem).actionStep a u v :=
  (model sem).independent_diamond (a := a) (b := b) hind hst hsu
theorem nes_sound {a b : Fin ActCount} {gi : Nat} (hgi : gi < (actGuards a).length)
    {s t : (model sem).MState} (hstep : (model sem).actionStep b s t)
    (hfalse : ¬ (model sem).evalGuard ((actGuards a)[gi]'hgi) s)
    (htrue : (model sem).evalGuard ((actGuards a)[gi]'hgi) t) :
    nesTable a gi b = true :=
  (model sem).nes_sound (a := a) (b := b) (gi := gi) hgi hstep hfalse htrue
theorem orbit_equivariant (g : Fin GCount) (a b : Fin ActCount) :
    independent (actPerm g a) (actPerm g b) = independent a b ∧
    invisible (actPerm g a) = invisible a :=
  ⟨by simpa [porSpec, independent] using finAll_eq_true (finAll_eq_true (finAll_eq_true porSpec.indepEquiv g) a) b,
   by simpa [porSpec, invisible] using finAll_eq_true (finAll_eq_true porSpec.invisibleEquiv g) a⟩
theorem sleep_sets_preserve_reachable_and_deadlock
    {R : (model sem).MState → Prop} {sleep : (model sem).MState → Fin ActCount → Prop}
    {ord : (model sem).MState → Fin ActCount → Nat}
    (hc : (model sem).SleepClosed R sleep ord) :
    (∀ s, Reachable (before sem) s → R s) ∧
    ((∀ s, Reachable (before sem) s → (before sem).safe s) ↔
     (∀ s, R s → Reachable (before sem) s → (before sem).safe s)) ∧
    (∀ s, Reachable (before sem) s →
      ((¬ ∃ t, (before sem).next s t) ↔
       (¬ ∃ a t, ¬ sleep s a ∧ (model sem).actionStep a s t) ∧
       (¬ ∃ a t, sleep s a ∧ (model sem).actionStep a s t))) :=
  (model sem).sleep_sets_preserve_reachable_and_deadlock hc
theorem stubborn_gsea_preserves_safety_and_deadlock
    {Q : Type} {abs : System Q} {proj : (model sem).MState → Q}
    {cert : Certificate (before sem) abs proj}
    {R : Q → Prop} {rep : Q → (model sem).MState} {T : (model sem).MState → Fin ActCount → Prop}
    {rank : Q → Nat} {maxRank : Nat}
    (hg : (model sem).GseaClosed abs proj cert R rep T rank maxRank) :
    ((∀ s, Reachable (before sem) s → (before sem).safe s) ↔ (∀ q, R q → abs.safe q)) ∧
    ((∃ s, Reachable (before sem) s ∧ ¬ ∃ t, (before sem).next s t) ↔
     (∃ q, R q ∧ ¬ ∃ a t, T (rep q) a ∧ (model sem).actionStep a (rep q) t)) :=
  (model sem).stubborn_gsea_preserves_safety_and_deadlock hg
theorem combined_stubborn_sleep_gsea_preserves_safety_and_deadlock
    {Q : Type} {abs : System Q} {proj : (model sem).MState → Q}
    {cert : Certificate (before sem) abs proj}
    {R : Q → Prop} {rep : Q → (model sem).MState}
    {T : (model sem).MState → Fin ActCount → Prop}
    {expanded : Q → Fin ActCount → Prop}
    {sleep : Q → Fin ActCount → Prop}
    {ord : Q → Fin ActCount → Nat}
    {rank : Q → Nat} {maxRank : Nat}
    (hc : (model sem).CombinedPorClosed abs proj cert R rep T expanded sleep ord rank maxRank) :
    ((∀ s, Reachable (before sem) s → (before sem).safe s) ↔ (∀ q, R q → abs.safe q)) ∧
    ((∃ s, Reachable (before sem) s ∧ ¬ ∃ t, (before sem).next s t) ↔
     (∃ q, R q ∧
       (¬ ∃ a t, expanded q a ∧ (model sem).actionStep a (rep q) t) ∧
       (¬ ∃ a t, sleep q a ∧ (model sem).actionStep a (rep q) t))) :=
  (model sem).combined_stubborn_sleep_gsea_preserves_safety_and_deadlock hc
theorem certificate : Certificate (before sem) (after sem) (project sem) :=
  (model sem).identity_certificate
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
theorem deadlock_preserved (s : (model sem).MState) :
  (¬ ∃ t, (before sem).next s t) ↔ (¬ ∃ a, (after sem).next (project sem s) a) :=
  Iff.rfl
";
