//! Connected temporal erasure (`ErasedTemporalRule`) for unobserved whole
//! variables (including intra-step primed scratch variables `v' = rhs(C, C')`)
//! and fixed-schema record fields under temporal properties and `WF`/`SF`
//! fairness obligations.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::sync::Arc;

use tlx_front::cfg::Config;

use super::super::{
    expr_alpha_eq, simplify_pure_const_with, sym_totality::TotalityChecker, Branch, CheckSpec, FieldProjection, OpenCert, ProofCertKind,
    TemporalSpec,
};
use super::emit::{Emitter, ProjectedSlot};
use super::record_fields::{
    branch_record_binding, extract_var_field_read, is_var_field_read, HiddenSlot, PartialRecordPlan, ReadCoord, RecordBranchBinding,
};
use super::temporal_witness::{
    analyze_fair_sub, find_branch_change_witness, reads_independent_of_hidden, ChangeWitness, LeanWitness, SubAnalysis, SubAtom,
};
use super::{resolve_branch_scratch, run_erasure_pipeline};
use crate::{builtins::Builtin as B, hir::*, optimize::lean::literal, Program};

enum FairActionKind {
    WholeNext,
    Other(Expr),
}

enum FairEnabledKind {
    GraphStep,
    RawOther(Expr),
    StatePred(Expr),
}

struct AnalyzedFair {
    strong: bool,
    action: FairActionKind,
    sub: Option<Expr>,
    enabled: FairEnabledKind,
}

fn unwrap_enabled(e: &Expr) -> Option<&Expr> {
    match &*e.kind {
        ExprKind::Builtin { op: B::Enabled, args } if args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

struct PreparedTemporal {
    state_atoms: Vec<Expr>,
    action_atoms: Vec<FairActionKind>,
    fair: Vec<AnalyzedFair>,
}

/// Derive a connected `ErasedTemporalRule` projection covering temporal state
/// and action atoms, `WF`/`SF` fairness obligations (with kernel-verified
/// subscript soundness `fairSubPreserved`), and bounded 2-unrolling concrete
/// lasso closure.
pub fn unobserved_temporal_projection_with_spec_avoiding(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    avoid_str_keys: &BTreeSet<Arc<str>>,
) -> Option<FieldProjection> {
    run_erasure_pipeline(
        program,
        cfg,
        init,
        next,
        spec,
        avoid_str_keys,
        ProofCertKind::ErasedTemporal,
        |expand, const_info, next_norm| {
            let norm_temporal = temporal.try_map(|e| expand.normalize(e).map(|x| simplify_pure_const_with(&x, const_info)))?;
            let mut extra_obs = Vec::new();
            for sa in &norm_temporal.state_atoms {
                extra_obs.push(sa.clone());
            }
            let mut action_atoms = Vec::with_capacity(norm_temporal.action_atoms.len());
            for aa in &norm_temporal.action_atoms {
                let covered_by_fair = norm_temporal.fairness.iter().any(|f| expr_alpha_eq(&f.step, aa));
                match &*aa.kind {
                    ExprKind::AngleAction { action, .. } if covered_by_fair && expr_alpha_eq(action, next_norm) => {
                        // This `<<Next>>_sub` action atom is the exact taken-step of a
                        // fairness obligation whose `fairSubPreserved` is kernel-checked
                        // in `GeneratedErasedTemporal`.
                        action_atoms.push(FairActionKind::WholeNext);
                    }
                    _ => {
                        extra_obs.push(aa.clone());
                        action_atoms.push(FairActionKind::Other(aa.clone()));
                    }
                }
            }
            let mut fair = Vec::with_capacity(norm_temporal.fairness.len());
            for f in &norm_temporal.fairness {
                let (act_expr, sub_opt) = match &*f.step.kind {
                    ExprKind::AngleAction { action, sub } => (action, Some(sub.clone())),
                    _ => (&f.step, None),
                };
                let is_whole_next = expr_alpha_eq(act_expr, next_norm);
                let action = if is_whole_next {
                    FairActionKind::WholeNext
                } else {
                    extra_obs.push(act_expr.clone());
                    FairActionKind::Other(act_expr.clone())
                };
                let enabled = match &f.enabled_pred {
                    None => FairEnabledKind::GraphStep,
                    Some(ep) => match unwrap_enabled(ep) {
                        Some(inner) if is_whole_next && expr_alpha_eq(inner, &f.step) => FairEnabledKind::GraphStep,
                        Some(inner) => {
                            extra_obs.push(inner.clone());
                            FairEnabledKind::RawOther(inner.clone())
                        }
                        None => {
                            extra_obs.push(ep.clone());
                            FairEnabledKind::StatePred(ep.clone())
                        }
                    },
                };
                fair.push(AnalyzedFair { strong: f.strong, action, sub: sub_opt, enabled });
            }
            Some((PreparedTemporal { state_atoms: norm_temporal.state_atoms, action_atoms, fair }, extra_obs))
        },
        |prep, dead_whole, dead_partial, schemas, opaque_vars, totality, steps, forced_live| {
            // Memoryless check (overwrite-or-frame): every erased coordinate's Next
            // RHS must be either UNCHANGED (self-copy) or independent of all erased
            // unprimed coordinates so concrete lassos close in at most 2 unrollings.
            if prune_non_memoryless(dead_whole, dead_partial, schemas, opaque_vars, steps, forced_live) {
                return Some(true);
            }
            // Fairness subscript soundness check (`fairSubPreserved`): reject
            // computed hidden reads in fairness subscripts (forcing them live), and
            // whenever a direct-component subscript `sub` (or `<<Next>>_sub` action
            // atom) mentions an erased coordinate, require every hidden-writing
            // branch to have a source-derived `ChangeWitness` on retained `sub_C`.
            prune_fair_sub_violations(&prep.fair, dead_whole, dead_partial, schemas, opaque_vars, totality, steps, forced_live)
        },
        |emitter, prep, initial, steps, effective_spec, totality| {
            emit_erased_temporal(emitter, initial, steps, effective_spec, &prep.state_atoms, &prep.action_atoms, &prep.fair, totality)
        },
    )
}

fn prune_non_memoryless(
    dead_whole: &[VarId],
    dead_partial: &BTreeMap<VarId, PartialRecordPlan>,
    schemas: &BTreeMap<VarId, BTreeSet<Arc<str>>>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    steps: &[Branch],
    forced_live: &mut BTreeSet<ReadCoord>,
) -> bool {
    let mut pruned = false;
    for b in steps {
        let Some((eff_terms, resolved_rhs)) = resolve_branch_scratch(b, dead_whole) else {
            for &v in dead_whole {
                forced_live.insert(ReadCoord::Whole(v));
                pruned = true;
            }
            return pruned;
        };
        let eff_branch = Branch { bounds: b.bounds.clone(), terms: eff_terms };
        for &v in dead_whole {
            if let Some(rhs) = resolved_rhs.get(&v) {
                if !reads_independent_of_hidden(rhs, dead_whole, dead_partial, schemas, opaque_vars) {
                    forced_live.insert(ReadCoord::Whole(v));
                    pruned = true;
                }
            }
        }
        for (&v, plan) in dead_partial {
            let Some(bind) = branch_record_binding(&eff_branch, v, &plan.schema, true) else {
                forced_live.insert(ReadCoord::Whole(v));
                pruned = true;
                continue;
            };
            let RecordBranchBinding::Assign { decomposed, .. } = bind else { continue };
            for f in &plan.dead_fields {
                let Some(rhs) = decomposed.fields.get(f) else {
                    forced_live.insert(ReadCoord::Field(v, f.clone()));
                    pruned = true;
                    continue;
                };
                if is_var_field_read(rhs, Some(v), f) {
                    continue;
                }
                if !reads_independent_of_hidden(rhs, dead_whole, dead_partial, schemas, opaque_vars) {
                    forced_live.insert(ReadCoord::Field(v, f.clone()));
                    pruned = true;
                }
            }
        }
    }
    pruned
}

#[allow(clippy::too_many_arguments)]
fn prune_fair_sub_violations(
    fairness: &[AnalyzedFair],
    dead_whole: &[VarId],
    dead_partial: &BTreeMap<VarId, PartialRecordPlan>,
    schemas: &BTreeMap<VarId, BTreeSet<Arc<str>>>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    totality: &TotalityChecker<'_>,
    steps: &[Branch],
    forced_live: &mut BTreeSet<ReadCoord>,
) -> Option<bool> {
    let mut pruned = false;
    for sub in fairness.iter().filter_map(|f| f.sub.as_ref()) {
        let retained_atoms = match analyze_fair_sub(sub, dead_whole, dead_partial, schemas, opaque_vars) {
            SubAnalysis::Unsupported => return None,
            SubAnalysis::ComputedHidden { force_live } => {
                for coord in force_live {
                    forced_live.insert(coord);
                }
                pruned = true;
                continue;
            }
            SubAnalysis::Direct { mentions_hidden: false, .. } => continue,
            SubAnalysis::Direct { retained_atoms, mentions_hidden: true, .. } => retained_atoms,
        };
        for b in steps {
            let Some((eff_terms, resolved_rhs)) = resolve_branch_scratch(b, dead_whole) else { continue };
            let eff_branch = Branch { bounds: b.bounds.clone(), terms: eff_terms };
            let mut written_coords: Vec<ReadCoord> = Vec::new();
            for &v in dead_whole {
                if resolved_rhs.contains_key(&v) {
                    written_coords.push(ReadCoord::Whole(v));
                }
            }
            for (&v, plan) in dead_partial {
                if let Some(RecordBranchBinding::Assign { decomposed, .. }) = branch_record_binding(&eff_branch, v, &plan.schema, true) {
                    for f in &plan.dead_fields {
                        if let Some(rhs) = decomposed.fields.get(f) {
                            if !is_var_field_read(rhs, Some(v), f) {
                                written_coords.push(ReadCoord::Field(v, f.clone()));
                            }
                        }
                    }
                }
            }
            if written_coords.is_empty() {
                continue;
            }
            if find_branch_change_witness(&eff_branch, &retained_atoms, dead_partial, schemas, totality).is_none() {
                for coord in written_coords {
                    forced_live.insert(coord);
                    pruned = true;
                }
            }
        }
    }
    Some(pruned)
}

fn memoryless_slot_rhs(emitter: &mut Emitter<'_>, slot: &HiddenSlot, rhs: &Expr) -> Option<String> {
    let label = emitter.slot_name(slot);
    Some(match &*rhs.kind {
        ExprKind::Num(n) if i32::try_from(*n).is_ok() => format!("sem.number ({n})"),
        ExprKind::Str(s) => format!("sem.string {}", literal(s)),
        ExprKind::Bool(b) => format!("sem.boolean {b}"),
        ExprKind::Var(_) if emitter.independent(rhs) => format!("sem.value {} c", emitter.atom(rhs)?),
        _ if extract_var_field_read(rhs).is_some() && emitter.independent(rhs) => format!("sem.value {} c", emitter.atom(rhs)?),
        _ => {
            let id = emitter.hidden_atom(format!("Hidden temporal update expr for {label} HIR: {rhs:#?}"));
            format!("sem.updateExpr {id} c d w")
        }
    })
}

struct TemporalStepBranch {
    guard_id: usize,
    writes_hidden: bool,
    slot_updates: Vec<Option<String>>,
    eff_branch: Branch,
    witnesses: Vec<LeanWitness>,
    fair_to_witness: BTreeMap<usize, usize>,
}

fn build_temporal_step_branch(emitter: &mut Emitter<'_>, b: &Branch) -> Option<TemporalStepBranch> {
    let proj = emitter.prepare_branch(b, true)?;
    let slots = emitter.slots.clone();
    let mut slot_updates = Vec::with_capacity(slots.len());
    let mut writes_hidden = false;
    for (slot, binding) in slots.iter().zip(proj.slot_bindings) {
        let upd = match binding {
            ProjectedSlot::Frame => None,
            ProjectedSlot::Assign(rhs) => {
                writes_hidden = true;
                Some(memoryless_slot_rhs(emitter, slot, &rhs)?)
            }
        };
        slot_updates.push(upd);
    }
    Some(TemporalStepBranch {
        guard_id: proj.guard_id,
        writes_hidden,
        slot_updates,
        eff_branch: proj.eff_branch,
        witnesses: Vec::new(),
        fair_to_witness: BTreeMap::new(),
    })
}

enum FairSubEncoding {
    Opaque(usize),
    Structured { slots: Vec<usize>, extra_id: Option<usize> },
}

struct ErasedTemporalTables {
    init_branches: Vec<(String, String)>,
    step_branches: Vec<TemporalStepBranch>,
    observations: Vec<String>,
    init_obs: Vec<String>,
    constraints: Vec<String>,
    action_constraints: Vec<String>,
    action_obs: Vec<String>,
    state_atom_ids: Vec<usize>,
    action_atom_ids: Vec<usize>,
    fair_strong: Vec<bool>,
    fair_action_ids: Vec<usize>,
    fair_sub_enc: Vec<FairSubEncoding>,
    fair_sub_hidden: Vec<bool>,
    fair_enabled_is_graph: Vec<bool>,
    fair_raw_enabled_ids: Vec<Option<usize>>,
    constrained: bool,
}

fn encode_change_witness(emitter: &mut Emitter<'_>, w: ChangeWitness, atom_slots: &BTreeMap<SubAtom, usize>) -> Option<LeanWitness> {
    let slot_of = |a: &SubAtom| atom_slots.get(a).copied();
    let proj_of =
        |emitter: &mut Emitter<'_>, p: Option<String>| p.map(|desc| emitter.hidden_atom(format!("FairSub witness projection: {desc}")));
    Some(match w {
        ChangeWitness::DirectNeq { atom } => LeanWitness::DirectNeq { slot: slot_of(&atom)? },
        ChangeWitness::NegUnchangedTuple { atoms } => {
            let slots = atoms.iter().map(slot_of).collect::<Option<Vec<_>>>()?;
            LeanWitness::NegUnchangedTuple { slots }
        }
        ChangeWitness::DistinctLit { atom, proj, pre, post } => {
            LeanWitness::DistinctLit { slot: slot_of(&atom)?, proj: proj_of(emitter, proj), pre, post }
        }
        ChangeWitness::GuardNeqLit { atom, proj, lit_desc } => {
            let proj = proj_of(emitter, proj);
            let lit_id = emitter.hidden_atom(format!("FairSub witness literal: {lit_desc}"));
            LeanWitness::GuardNeqLit { slot: slot_of(&atom)?, proj, lit_id }
        }
        ChangeWitness::BoolToggle { atom, proj } => LeanWitness::BoolToggle { slot: slot_of(&atom)?, proj: proj_of(emitter, proj) },
        ChangeWitness::IntShift { atom, proj, neg_u, constant } => {
            LeanWitness::IntShift { slot: slot_of(&atom)?, proj: proj_of(emitter, proj), neg_u, constant }
        }
        ChangeWitness::SeqLenShift { atom, proj, delta } => {
            LeanWitness::SeqLenShift { slot: slot_of(&atom)?, proj: proj_of(emitter, proj), delta }
        }
        ChangeWitness::PredDistinguish { atom, proj, pre_in, desc } => {
            let proj = proj_of(emitter, proj);
            let pred_id = emitter.hidden_atom(format!("FairSub witness predicate: {desc}"));
            LeanWitness::PredDistinguish { slot: slot_of(&atom)?, proj, pre_in, pred_id }
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn build_erased_temporal_tables(
    emitter: &mut Emitter<'_>,
    initial: &[Branch],
    steps: &[Branch],
    spec: CheckSpec<'_>,
    state_atoms: &[Expr],
    action_atoms: &[FairActionKind],
    fairness: &[AnalyzedFair],
    totality: &TotalityChecker<'_>,
) -> Option<ErasedTemporalTables> {
    let init_branches = initial.iter().map(|b| emitter.branch(b, false)).collect::<Option<Vec<_>>>()?;
    let mut step_branches = steps.iter().map(|b| build_temporal_step_branch(emitter, b)).collect::<Option<Vec<_>>>()?;

    let observations = spec.invariants.iter().map(|e| Some(format!("sem.observe {} c", emitter.atom(e)?))).collect::<Option<Vec<_>>>()?;
    let init_obs = spec.init_props.iter().map(|e| Some(format!("sem.observe {} c", emitter.atom(e)?))).collect::<Option<Vec<_>>>()?;
    let constraints = spec.constraints.iter().map(|e| Some(format!("sem.observe {} c", emitter.atom(e)?))).collect::<Option<Vec<_>>>()?;
    let action_constraints =
        spec.action_constraints.iter().map(|e| Some(format!("sem.actionObserve {} c d", emitter.atom(e)?))).collect::<Option<Vec<_>>>()?;
    let action_obs =
        spec.action_props.iter().map(|e| Some(format!("sem.actionObserve {} c d", emitter.atom(e)?))).collect::<Option<Vec<_>>>()?;

    let state_atom_ids: Vec<usize> = state_atoms.iter().map(|e| emitter.atom(e)).collect::<Option<_>>()?;
    let action_atom_ids: Vec<usize> = action_atoms
        .iter()
        .map(|a| match a {
            FairActionKind::WholeNext => Some(emitter.hidden_atom("Action atom: projected <<Next>>_sub".to_string())),
            FairActionKind::Other(e) => emitter.atom(e),
        })
        .collect::<Option<_>>()?;

    let mut fair_strong = Vec::with_capacity(fairness.len());
    let mut fair_action_ids = Vec::with_capacity(fairness.len());
    let mut fair_sub_enc = Vec::with_capacity(fairness.len());
    let mut fair_sub_hidden = Vec::with_capacity(fairness.len());
    let mut fair_retained_atoms: Vec<Vec<SubAtom>> = Vec::with_capacity(fairness.len());
    let mut fair_enabled_is_graph = Vec::with_capacity(fairness.len());
    let mut fair_raw_enabled_ids = Vec::with_capacity(fairness.len());
    let mut atom_slots: BTreeMap<SubAtom, usize> = BTreeMap::new();

    for f in fairness {
        fair_strong.push(f.strong);
        let act_id = match &f.action {
            FairActionKind::WholeNext => emitter.hidden_atom("Fair action: projected Next".to_string()),
            FairActionKind::Other(e) => emitter.atom(e)?,
        };
        fair_action_ids.push(act_id);
        let (enc, mentions_hid, ret_atoms) = match &f.sub {
            None => (FairSubEncoding::Opaque(emitter.hidden_atom("No fairness subscript".to_string())), false, Vec::new()),
            Some(sub) => match analyze_fair_sub(sub, emitter.omitted_whole, emitter.partial, &emitter.schemas, emitter.opaque_vars) {
                SubAnalysis::Direct { retained_atoms, extra_retained_exprs, mentions_hidden } => {
                    if mentions_hidden {
                        let mut slots = Vec::with_capacity(retained_atoms.len());
                        for atom in &retained_atoms {
                            let next_id = atom_slots.len();
                            let slot = *atom_slots.entry(atom.clone()).or_insert_with(|| {
                                let label = match atom {
                                    SubAtom::Var(v) => emitter.program.vars[v.idx()].name.to_string(),
                                    SubAtom::Field(v, fld) => format!("{}.{fld}", emitter.program.vars[v.idx()].name),
                                };
                                emitter.hidden_atom(format!("Retained fairSub coordinate {next_id}: {label}"));
                                next_id
                            });
                            slots.push(slot);
                        }
                        let extra_id = (!extra_retained_exprs.is_empty())
                            .then(|| emitter.hidden_atom(format!("Retained fairSub extra components: {extra_retained_exprs:#?}")));
                        (FairSubEncoding::Structured { slots, extra_id }, true, retained_atoms)
                    } else {
                        let id = emitter.hidden_atom(format!("Retained fairness subscript for {sub:#?}"));
                        (FairSubEncoding::Opaque(id), false, Vec::new())
                    }
                }
                SubAnalysis::ComputedHidden { .. } | SubAnalysis::Unsupported => return None,
            },
        };
        fair_sub_enc.push(enc);
        fair_sub_hidden.push(mentions_hid);
        fair_retained_atoms.push(ret_atoms);
        match &f.enabled {
            FairEnabledKind::GraphStep => {
                fair_enabled_is_graph.push(true);
                fair_raw_enabled_ids.push(None);
            }
            FairEnabledKind::RawOther(e) | FairEnabledKind::StatePred(e) => {
                fair_enabled_is_graph.push(false);
                fair_raw_enabled_ids.push(Some(emitter.atom(e)?));
            }
        }
    }

    let hidden_fair_indices: Vec<usize> = fair_sub_hidden.iter().enumerate().filter_map(|(k, &mh)| mh.then_some(k)).collect();
    if !hidden_fair_indices.is_empty() {
        for sb in &mut step_branches {
            if !sb.writes_hidden {
                continue;
            }
            for &ki in &hidden_fair_indices {
                let raw_witness =
                    find_branch_change_witness(&sb.eff_branch, &fair_retained_atoms[ki], emitter.partial, &emitter.schemas, totality)?;
                let lean_witness = encode_change_witness(emitter, raw_witness, &atom_slots)?;
                let w_idx = if let Some(pos) = sb.witnesses.iter().position(|w| *w == lean_witness) {
                    pos
                } else {
                    sb.witnesses.push(lean_witness);
                    sb.witnesses.len() - 1
                };
                sb.fair_to_witness.insert(ki, w_idx);
            }
        }
    }

    Some(ErasedTemporalTables {
        init_branches,
        step_branches,
        observations,
        init_obs,
        constraints,
        action_constraints,
        action_obs,
        state_atom_ids,
        action_atom_ids,
        fair_strong,
        fair_action_ids,
        fair_sub_enc,
        fair_sub_hidden,
        fair_enabled_is_graph,
        fair_raw_enabled_ids,
        constrained: spec.is_constrained(),
    })
}

fn write_erased_temporal_header(out: &mut String, emitter: &Emitter<'_>, t: &ErasedTemporalTables) {
    out.push_str(
        "\nnamespace TlxOptimization.GeneratedErasedTemporal\n\
         open TlxOptimization ErasureRule ErasedTemporalRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n",
    );
    writeln!(out, "abbrev HiddenCount : Nat := {}", emitter.slots.len()).unwrap();
    writeln!(out, "abbrev BranchCount : Nat := {}", t.step_branches.len()).unwrap();
    writeln!(out, "abbrev StateAtomCount : Nat := {}", t.state_atom_ids.len()).unwrap();
    writeln!(out, "abbrev ActionAtomCount : Nat := {}", t.action_atom_ids.len()).unwrap();
    writeln!(out, "abbrev FairCount : Nat := {}", t.fair_strong.len()).unwrap();

    out.push_str(
        "\nstructure Semantics (C V W : Type) where\n\
         \x20 test : Nat → C → C → W → Prop\n\
         \x20 value : Nat → C → V\n\
         \x20 initExpr : Nat → C → W → V\n\
         \x20 updateExpr : Nat → C → C → W → V\n\
         \x20 observe : Nat → C → Prop\n\
         \x20 actionObserve : Nat → C → C → Prop\n\
         \x20 stateAtom : Nat → C → Prop\n\
         \x20 actionAtom : Nat → C → C → Prop\n\
         \x20 fairAction : Nat → C → C → Prop\n\
         \x20 fairSub : Nat → C → C → Prop\n\
         \x20 fairRawEnabled : Nat → C → Prop\n\
         \x20 varVal : Nat → C → V\n\
         \x20 projVal : Nat → C → W → V → V\n\
         \x20 litVal : Nat → V\n\
         \x20 asInt : V → Option Int\n\
         \x20 asBool : V → Option Bool\n\
         \x20 asStr : V → Option String\n\
         \x20 seqLen : V → Option Int\n\
         \x20 predVal : Nat → C → W → V → Prop\n\
         \x20 number : Int → V\n\
         \x20 string : String → V\n\
         \x20 boolean : Bool → V\n",
    );
    for (i, atom) in emitter.atoms.iter().enumerate() {
        writeln!(out, "def atom{i}HIR : String := {}", literal(atom)).unwrap();
    }
    writeln!(out, "variable {ERASED_TEMPORAL_PARAMS}").unwrap();
}

fn write_erased_temporal_transitions(out: &mut String, t: &ErasedTemporalTables) {
    let params = ERASED_TEMPORAL_PARAMS;
    writeln!(out, "def initial {params} (c : C) (choice : Nat × W) : Prop :=\n  match choice.1 with").unwrap();
    for (i, (guard, _)) in t.init_branches.iter().enumerate() {
        writeln!(out, "  | {i} => {guard}").unwrap();
    }
    out.push_str("  | _ => False\n");

    writeln!(out, "def seed {params} (c : C) (choice : Nat × W) : Fin HiddenCount → V :=\n  match choice.1 with").unwrap();
    for (i, (_, upd)) in t.init_branches.iter().enumerate() {
        writeln!(out, "  | {i} => {upd}").unwrap();
    }
    out.push_str("  | _ => fun _ => sem.boolean false\n");

    writeln!(out, "def branchWritesHidden (b : Fin BranchCount) : Bool :=\n  match b.val with").unwrap();
    for (bi, sb) in t.step_branches.iter().enumerate() {
        writeln!(out, "  | {bi} => {}", sb.writes_hidden).unwrap();
    }
    out.push_str("  | _ => false\n");

    writeln!(out, "def branchStep {params} (b : Fin BranchCount) (c d : C) (choice : Nat × W) : Prop :=\n  match b.val with").unwrap();
    for (bi, sb) in t.step_branches.iter().enumerate() {
        let base_pred = format!("sem.test {} c d choice.2", sb.guard_id);
        if sb.witnesses.is_empty() {
            writeln!(out, "  | {bi} => {base_pred}").unwrap();
        } else {
            let mut parts = vec![base_pred];
            for w in &sb.witnesses {
                parts.push(w.render_prop());
            }
            writeln!(out, "  | {bi} => {}", parts.join(" ∧ ")).unwrap();
        }
    }
    out.push_str("  | _ => False\n");

    writeln!(
        out,
        "def slotUpdate {params} (i : Fin HiddenCount) (b : Fin BranchCount) (c d : C) (choice : Nat × W) : Option V :=\n  let w := choice.2\n  match b.val with"
    )
    .unwrap();
    for (bi, sb) in t.step_branches.iter().enumerate() {
        if !sb.writes_hidden {
            writeln!(out, "  | {bi} => none").unwrap();
        } else {
            writeln!(out, "  | {bi} =>\n    match i.val with").unwrap();
            for (si, upd) in sb.slot_updates.iter().enumerate() {
                match upd {
                    None => writeln!(out, "    | {si} => none").unwrap(),
                    Some(expr) => writeln!(out, "    | {si} => some ({expr})").unwrap(),
                }
            }
            out.push_str("    | _ => none\n");
        }
    }
    out.push_str("  | _ => none\n");
}

fn write_erased_temporal_obs_and_fair(out: &mut String, t: &ErasedTemporalTables) {
    let params = ERASED_TEMPORAL_PARAMS;
    let join_conj = |parts: &[String]| if parts.is_empty() { "True".into() } else { parts.join(" ∧ ") };
    writeln!(out, "def observe {params} (c : C) : Prop := {}", join_conj(&t.observations)).unwrap();
    if t.constrained {
        writeln!(out, "def initObserve {params} (c : C) : Prop := {}", join_conj(&t.init_obs)).unwrap();
        writeln!(out, "def constraint {params} (c : C) : Prop := {}", join_conj(&t.constraints)).unwrap();
        writeln!(out, "def actionConstraint {params} (c d : C) : Prop := {}", join_conj(&t.action_constraints)).unwrap();
        writeln!(out, "def actionObserve {params} (c d : C) : Prop := {}", join_conj(&t.action_obs)).unwrap();
    }

    writeln!(out, "def stateAtom {params} (i : Fin StateAtomCount) (c : C) : Prop :=\n  match i.val with").unwrap();
    for (idx, id) in t.state_atom_ids.iter().enumerate() {
        writeln!(out, "  | {idx} => sem.stateAtom {id} c").unwrap();
    }
    out.push_str("  | _ => False\n");

    writeln!(out, "def actionAtom {params} (j : Fin ActionAtomCount) (c d : C) : Prop :=\n  match j.val with").unwrap();
    for (idx, id) in t.action_atom_ids.iter().enumerate() {
        writeln!(out, "  | {idx} => sem.actionAtom {id} c d").unwrap();
    }
    out.push_str("  | _ => False\n");

    writeln!(out, "def fairStrong (k : Fin FairCount) : Bool :=\n  match k.val with").unwrap();
    for (idx, &st) in t.fair_strong.iter().enumerate() {
        writeln!(out, "  | {idx} => {st}").unwrap();
    }
    out.push_str("  | _ => false\n");

    writeln!(out, "def fairAction {params} (k : Fin FairCount) (c d : C) : Prop :=\n  match k.val with").unwrap();
    for (idx, id) in t.fair_action_ids.iter().enumerate() {
        writeln!(out, "  | {idx} => sem.fairAction {id} c d").unwrap();
    }
    out.push_str("  | _ => False\n");

    writeln!(out, "def fairSub {params} (k : Fin FairCount) (c d : C) : Prop :=\n  match k.val with").unwrap();
    for (idx, enc) in t.fair_sub_enc.iter().enumerate() {
        match enc {
            FairSubEncoding::Opaque(id) => writeln!(out, "  | {idx} => sem.fairSub {id} c d").unwrap(),
            FairSubEncoding::Structured { slots, extra_id } => {
                let mut disj: Vec<String> = slots.iter().map(|s| format!("sem.varVal {s} c ≠ sem.varVal {s} d")).collect();
                if let Some(eid) = extra_id {
                    disj.push(format!("sem.fairSub {eid} c d"));
                }
                let body = if disj.is_empty() { "False".to_string() } else { disj.join(" ∨ ") };
                writeln!(out, "  | {idx} => {body}").unwrap();
            }
        }
    }
    out.push_str("  | _ => False\n");

    writeln!(out, "def fairSubMentionsHidden (k : Fin FairCount) : Bool :=\n  match k.val with").unwrap();
    for (idx, &mh) in t.fair_sub_hidden.iter().enumerate() {
        writeln!(out, "  | {idx} => {mh}").unwrap();
    }
    out.push_str("  | _ => false\n");

    writeln!(out, "def fairEnabledIsGraph (k : Fin FairCount) : Bool :=\n  match k.val with").unwrap();
    for (idx, &ig) in t.fair_enabled_is_graph.iter().enumerate() {
        writeln!(out, "  | {idx} => {ig}").unwrap();
    }
    out.push_str("  | _ => true\n");

    writeln!(out, "def fairRawEnabled {params} (k : Fin FairCount) (c : C) : Prop :=\n  match k.val with").unwrap();
    for (idx, id_opt) in t.fair_raw_enabled_ids.iter().enumerate() {
        match id_opt {
            Some(id) => writeln!(out, "  | {idx} => sem.fairRawEnabled {id} c").unwrap(),
            None => writeln!(out, "  | {idx} => True").unwrap(),
        }
    }
    out.push_str("  | _ => False\n");
}

fn write_erased_temporal_proofs_and_model(out: &mut String, t: &ErasedTemporalTables) {
    let params = ERASED_TEMPORAL_PARAMS;
    let branch_count = t.step_branches.len();
    let fair_count = t.fair_strong.len();

    writeln!(
        out,
        "theorem hiddenWritesConsistent {params} (i : Fin HiddenCount) (b : Fin BranchCount) (c d : C) (w : Nat × W)\n\
         \x20   (hb : branchWritesHidden b = false) : slotUpdate sem i b c d w = none := by\n\
         \x20 match b with"
    )
    .unwrap();
    for (bi, sb) in t.step_branches.iter().enumerate() {
        if !sb.writes_hidden {
            writeln!(out, "  | ⟨{bi}, _⟩ => rfl").unwrap();
        } else {
            writeln!(out, "  | ⟨{bi}, _⟩ => cases hb").unwrap();
        }
    }
    writeln!(out, "  | ⟨_ + {branch_count}, h⟩ => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))").unwrap();

    writeln!(
        out,
        "theorem fairSubPreserved {params} (k : Fin FairCount) (b : Fin BranchCount) (c d : C) (w : Nat × W)\n\
         \x20   (hmh : fairSubMentionsHidden k = true) (hstep : branchStep sem b c d w)\n\
         \x20   (_hact : fairAction sem k c d) (hnsub : ¬ fairSub sem k c d) :\n\
         \x20   branchWritesHidden b = false := by\n\
         \x20 match b with"
    )
    .unwrap();
    for (bi, sb) in t.step_branches.iter().enumerate() {
        if !sb.writes_hidden {
            writeln!(out, "  | ⟨{bi}, _⟩ => rfl").unwrap();
        } else if fair_count == 0 {
            writeln!(out, "  | ⟨{bi}, _⟩ => exact absurd k.isLt (Nat.not_lt_zero _)").unwrap();
        } else {
            writeln!(out, "  | ⟨{bi}, _⟩ =>\n    match k with").unwrap();
            for (ki, &mh) in t.fair_sub_hidden.iter().enumerate() {
                if !mh {
                    writeln!(out, "    | ⟨{ki}, _⟩ => cases hmh").unwrap();
                } else {
                    let w_idx = sb.fair_to_witness[&ki];
                    let witness = &sb.witnesses[w_idx];
                    let proj = right_assoc_and_proj(w_idx + 1, sb.witnesses.len() + 1);
                    let hw_expr = format!("hstep.{proj}");
                    let FairSubEncoding::Structured { slots, extra_id } = &t.fair_sub_enc[ki] else {
                        unreachable!("hidden fairness subscript must be structured")
                    };
                    let refutation = witness.render_refutation(&hw_expr, slots, extra_id.is_some());
                    writeln!(out, "    | ⟨{ki}, _⟩ =>\n      {refutation}").unwrap();
                }
            }
            writeln!(out, "    | ⟨_ + {fair_count}, hk⟩ => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left _ _))").unwrap();
        }
    }
    writeln!(out, "  | ⟨_ + {branch_count}, h⟩ => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))").unwrap();

    out.push_str(
        "def model : ErasedTemporalRule.Model C V (Nat × W) HiddenCount BranchCount where\n\
         \x20 initial := @initial C V W sem\n\
         \x20 seed := @seed C V W sem\n\
         \x20 branchStep := @branchStep C V W sem\n\
         \x20 slotUpdate := @slotUpdate C V W sem\n\
         \x20 branchWritesHidden := branchWritesHidden\n\
         \x20 hiddenWritesConsistent := @hiddenWritesConsistent C V W sem\n\
         \x20 observe := @observe C V W sem\n",
    );
    if t.constrained {
        out.push_str(
            "  initObserve := @initObserve C V W sem\n\
             \x20 constraint := @constraint C V W sem\n\
             \x20 actionConstraint := @actionConstraint C V W sem\n\
             \x20 actionObserve := @actionObserve C V W sem\n",
        );
    }
    out.push_str(
        "  stateAtomCount := StateAtomCount\n\
         \x20 actionAtomCount := ActionAtomCount\n\
         \x20 fairCount := FairCount\n\
         \x20 stateAtom := @stateAtom C V W sem\n\
         \x20 actionAtom := @actionAtom C V W sem\n\
         \x20 fairStrong := fairStrong\n\
         \x20 fairAction := @fairAction C V W sem\n\
         \x20 fairSub := @fairSub C V W sem\n\
         \x20 fairSubMentionsHidden := fairSubMentionsHidden\n\
         \x20 fairEnabledIsGraph := fairEnabledIsGraph\n\
         \x20 fairRawEnabled := @fairRawEnabled C V W sem\n\
         \x20 fairSubPreserved := @fairSubPreserved C V W sem\n",
    );
}

const ERASED_TEMPORAL_PARAMS: &str = "{C V W : Type} (sem : Semantics C V W)";

#[allow(clippy::too_many_arguments)]
fn emit_erased_temporal(
    emitter: &mut Emitter<'_>,
    initial: &[Branch],
    steps: &[Branch],
    spec: CheckSpec<'_>,
    state_atoms: &[Expr],
    action_atoms: &[FairActionKind],
    fairness: &[AnalyzedFair],
    totality: &TotalityChecker<'_>,
) -> Option<OpenCert> {
    if emitter.slots.is_empty() || steps.is_empty() {
        return None;
    }
    let tables = build_erased_temporal_tables(emitter, initial, steps, spec, state_atoms, action_atoms, fairness, totality)?;
    let mut out = String::from(include_str!("../../ErasureCertificate.lean"));
    out.push_str(include_str!("../../TemporalLogic.lean"));
    out.push_str(include_str!("../../ErasedTemporalCertificate.lean"));
    write_erased_temporal_header(&mut out, emitter, &tables);
    write_erased_temporal_transitions(&mut out, &tables);
    write_erased_temporal_obs_and_fair(&mut out, &tables);
    write_erased_temporal_proofs_and_model(&mut out, &tables);

    Some(OpenCert::standard(out, "GeneratedErasedTemporal", "C × (Fin HiddenCount → V)", tables.constrained).with_extra(
        ERASED_TEMPORAL_EXTRA_DECLS,
        &[
            "hiddenWritesConsistent",
            "fairSubPreserved",
            "trace_projects",
            "reduced_trace_lifts",
            "temporal_optimization_correct",
            "reduced_lasso_lifts",
        ],
    ))
}

/// Projection path for index `idx` (0-based) in a right-associated Lean
/// conjunction `P_0 ∧ P_1 ∧ ... ∧ P_{n-1}` (`n >= 2`).
fn right_assoc_and_proj(idx: usize, total: usize) -> String {
    let mut parts = vec!["2"; idx];
    if idx + 1 < total {
        parts.push("1");
    }
    parts.join(".")
}

const ERASED_TEMPORAL_EXTRA_DECLS: &str = "\
theorem trace_projects (σ : Nat → C × (Fin HiddenCount → V))
    (hσ : (model sem).ConcreteFairTrace σ) :
    let τ := fun n => project sem (σ n)
    (model sem).ReducedFairTrace τ ∧
      ∀ φ n, (model sem).evalConcreteLtl φ σ n ↔ (model sem).evalReducedLtl φ τ n :=
  (model sem).trace_projects σ hσ
theorem reduced_trace_lifts (τ : Nat → C) (hτ : (model sem).ReducedFairTrace τ) :
    ∃ σ : Nat → C × (Fin HiddenCount → V),
      (model sem).ConcreteFairTrace σ ∧
      (∀ n, project sem (σ n) = τ n) ∧
      (∀ φ n, (model sem).evalConcreteLtl φ σ n ↔ (model sem).evalReducedLtl φ τ n) :=
  (model sem).reduced_trace_lifts τ hτ
theorem temporal_optimization_correct (φ : LtlFormula StateAtomCount ActionAtomCount) :
    (∀ σ, (model sem).ConcreteFairTrace σ → (model sem).evalConcreteLtl φ σ 0) ↔
    (∀ τ, (model sem).ReducedFairTrace τ → (model sem).evalReducedLtl φ τ 0) :=
  (model sem).temporal_optimization_correct φ
theorem reduced_lasso_lifts
    (lasso : ErasedTemporalRule.Model.ReducedLasso (model sem))
    (hfair : (model sem).ReducedFairTrace lasso.trace) :
    ∃ cl : ConcreteLasso (C × (Fin HiddenCount → V)),
      cl.prefixLen = lasso.pref.length + lasso.cyc.length ∧
      cl.cycleLen = lasso.cyc.length ∧
      (model sem).ConcreteFairTrace cl.trace ∧
      (∀ n, project sem (cl.trace n) = lasso.trace n) ∧
      (∀ φ, (model sem).evalConcreteLtl φ cl.trace 0 ↔ (model sem).evalReducedLtl φ lasso.trace 0) :=
  (model sem).reduced_lasso_lifts lasso hfair
";
