//! Standalone Lean 4 `GeneratedMessageCount` certificate emitter (and shared
//! `write_plan_tables` renderer reused by Stage 9 symmetry composition).

use std::fmt::Write;

use crate::{optimize::lean::literal, Program};

use super::super::{
    cert::{CONSTRAINED_AXIOMS, REACHABLE_MODEL_BASE_DECLS, REACHABLE_MODEL_CONSTRAINED_DECLS},
    CheckSpec, OpenCert,
};
use super::{BufShape, MsgCountPlan, PoolSpec, PreparedTemporal};

const TEMPORAL_AXIOMS: [&str; 4] = ["trace_projects", "reduced_trace_lifts", "temporal_optimization_correct", "reduced_lasso_lifts"];

const STANDALONE_TEMPORAL_DECLS: &str = "\
theorem trace_projects (σ : Nat → (model sem).CState) (hσ : (model sem).ConcreteFairTrace σ) :
  let τ : Nat → (model sem).RState := fun n => rawProject sem (σ n)
  (model sem).ReducedFairTrace τ ∧
    ∀ φ n, (model sem).evalConcreteLtl φ σ n ↔ (model sem).evalReducedLtl φ τ n :=
  (model sem).trace_projects σ hσ
theorem reduced_trace_lifts (τ : Nat → (model sem).RState) (hτ : (model sem).ReducedFairTrace τ) :
  ∃ σ : Nat → (model sem).CState,
    (model sem).ConcreteFairTrace σ ∧
    (∀ n, rawProject sem (σ n) = τ n) ∧
    (∀ φ n, (model sem).evalConcreteLtl φ σ n ↔ (model sem).evalReducedLtl φ τ n) :=
  (model sem).reduced_trace_lifts τ hτ
theorem temporal_optimization_correct (φ : LtlFormula StateAtomCount ActionAtomCount) :
  (∀ σ, (model sem).ConcreteFairTrace σ → (model sem).evalConcreteLtl φ σ 0) ↔
  (∀ τ, (model sem).ReducedFairTrace τ → (model sem).evalReducedLtl φ τ 0) :=
  (model sem).temporal_optimization_correct φ
theorem reduced_lasso_lifts
  (lasso : MessageCountRule.Model.ReducedLasso (model sem))
  (hfair : (model sem).ReducedFairTrace lasso.trace) :
  ∃ cl : ConcreteLasso (model sem).CState,
    cl.prefixLen = lasso.pref.length + lasso.cyc.length ∧
    cl.cycleLen = lasso.cyc.length ∧
    (model sem).ConcreteFairTrace cl.trace ∧
    (∀ n, rawProject sem (cl.trace n) = lasso.trace n) ∧
    (∀ φ, (model sem).evalConcreteLtl φ cl.trace 0 ↔ (model sem).evalReducedLtl φ lasso.trace 0) :=
  (model sem).reduced_lasso_lifts lasso hfair
";

/// Render finite `MessageCountRule` dimensions and branch tables (`InitCount`,
/// `StepCount`, `IdxSize`, `TagSize`, `UnobsSize`, `initBuf`, `stepBuf`,
/// `poolMono`) into `out` with an optional identifier `prefix` (empty for
/// standalone `GeneratedMessageCount`, reused by Stage 9 symmetry composition).
pub(in crate::optimize::phase) fn write_plan_tables(out: &mut String, program: &Program, plan: &MsgCountPlan, prefix: &str) {
    let init_count = plan.init_branches.len();
    let step_count = plan.step_branches.len();
    let idx_size = plan.buf_shape.idx_count();
    let tag_size = plan.tag_domain_size;
    let unobs_size = plan.unobs_domain_size;

    writeln!(out, "abbrev {prefix}InitCount : Nat := {init_count}").unwrap();
    writeln!(out, "abbrev {prefix}StepCount : Nat := {step_count}").unwrap();
    writeln!(out, "abbrev {prefix}IdxSize : Nat := {idx_size}").unwrap();
    writeln!(out, "abbrev {prefix}TagSize : Nat := {tag_size}").unwrap();
    writeln!(out, "abbrev {prefix}UnobsSize : Nat := {unobs_size}").unwrap();

    let buf_name = &program.vars[plan.buf_var.idx()].name;
    let shape_desc = match &plan.buf_shape {
        BufShape::Scalar => "scalar".to_string(),
        BufShape::Indexed { idx_atoms, .. } => format!("indexed({})", idx_atoms.len()),
    };
    let pool_desc = match &plan.pool {
        PoolSpec::Var(pv) => format!("var:{}", program.vars[pv.idx()].name),
        PoolSpec::ConstExpr(e) => format!("const:{e:?}"),
    };
    let tags: Vec<String> = plan.tag_indices.iter().map(|&i| plan.elem_shape.fields[i].access.label()).collect();
    let unobs: Vec<String> = plan.unobs_indices.iter().map(|&i| plan.elem_shape.fields[i].access.label()).collect();
    let summary = format!("buf={buf_name} shape={shape_desc} pool={pool_desc} tags=[{}] unobs=[{}]", tags.join(","), unobs.join(","));
    writeln!(out, "def {prefix}msgCountSummary : String := {}", literal(&summary)).unwrap();

    writeln!(out, "def {prefix}initBuf (ib : Fin {prefix}InitCount) : MessageCountRule.InitBufKind :=\n  match ib.val with").unwrap();
    for (i, ib) in plan.init_branches.iter().enumerate() {
        writeln!(out, "  | {i} => {}", ib.kind.lean_ctor()).unwrap();
    }
    out.push_str("  | _ => .empty\n");

    writeln!(out, "def {prefix}stepBuf (sb : Fin {prefix}StepCount) : MessageCountRule.StepBufKind :=\n  match sb.val with").unwrap();
    for (i, sb) in plan.step_branches.iter().enumerate() {
        writeln!(out, "  | {i} => {}", sb.kind.lean_ctor()).unwrap();
    }
    out.push_str("  | _ => .invalid\n");

    writeln!(out, "def {prefix}poolMono (sb : Fin {prefix}StepCount) : Bool :=\n  match sb.val with").unwrap();
    for (i, sb) in plan.step_branches.iter().enumerate() {
        writeln!(out, "  | {i} => {}", sb.pool_mono).unwrap();
    }
    out.push_str("  | _ => false\n");
}

fn write_temporal_tables(out: &mut String, temp: &PreparedTemporal) {
    writeln!(out, "abbrev StateAtomCount : Nat := {}", temp.state_atoms.len()).unwrap();
    writeln!(out, "abbrev ActionAtomCount : Nat := {}", temp.action_atoms.len()).unwrap();
    writeln!(out, "abbrev FairCount : Nat := {}", temp.fairness.len()).unwrap();

    writeln!(out, "def actionAtomSubBuf (j : Fin ActionAtomCount) : MessageCountRule.BufSubKind (Fin IdxSize) :=\n  match j.val with")
        .unwrap();
    for (i, aa) in temp.action_atoms.iter().enumerate() {
        writeln!(out, "  | {i} => {}", aa.sub_buf.lean_expr()).unwrap();
    }
    out.push_str("  | _ => .none\n");

    writeln!(out, "def fairStrong (k : Fin FairCount) : Bool :=\n  match k.val with").unwrap();
    for (i, f) in temp.fairness.iter().enumerate() {
        writeln!(out, "  | {i} => {}", f.strong).unwrap();
    }
    out.push_str("  | _ => false\n");

    writeln!(out, "def fairEnabledIsGraph (k : Fin FairCount) : Bool :=\n  match k.val with").unwrap();
    for (i, f) in temp.fairness.iter().enumerate() {
        writeln!(out, "  | {i} => {}", f.enabled_is_graph).unwrap();
    }
    out.push_str("  | _ => true\n");

    writeln!(out, "def fairSubBuf (k : Fin FairCount) : MessageCountRule.BufSubKind (Fin IdxSize) :=\n  match k.val with").unwrap();
    for (i, f) in temp.fairness.iter().enumerate() {
        writeln!(out, "  | {i} => {}", f.sub_buf.lean_expr()).unwrap();
    }
    out.push_str("  | _ => .none\n");
}

fn write_hir_metadata(out: &mut String, plan: &MsgCountPlan, spec: CheckSpec<'_>, temporal: Option<&PreparedTemporal>) {
    for (i, ib) in plan.init_branches.iter().enumerate() {
        let lit = literal(&format!("bounds: {:#?}\nterms: {:#?}", ib.branch.bounds, ib.branch.terms));
        writeln!(out, "def initBranch{i}HIR : String := {lit}").unwrap();
    }
    for (i, sb) in plan.step_branches.iter().enumerate() {
        let lit = literal(&format!("bounds: {:#?}\nterms: {:#?}", sb.branch.bounds, sb.branch.terms));
        writeln!(out, "def stepBranch{i}HIR : String := {lit}").unwrap();
    }
    for (i, inv) in spec.invariants.iter().enumerate() {
        writeln!(out, "def inv{i}HIR : String := {}", literal(&format!("{inv:#?}"))).unwrap();
    }
    if let Some(temp) = temporal {
        for (i, sa) in temp.state_atoms.iter().enumerate() {
            writeln!(out, "def stateAtom{i}HIR : String := {}", literal(&format!("{sa:#?}"))).unwrap();
        }
        for (i, aa) in temp.action_atoms.iter().enumerate() {
            writeln!(out, "def actionAtom{i}HIR : String := {}", literal(&format!("{:#?}", aa.expr))).unwrap();
        }
        for (i, f) in temp.fairness.iter().enumerate() {
            let desc = format!("strong={} step={:#?} enabled={:#?}", f.strong, f.step_expr, f.enabled_expr);
            writeln!(out, "def fair{i}HIR : String := {}", literal(&desc)).unwrap();
        }
    }
}

/// Emit a standalone `GeneratedMessageCount` certificate instantiating
/// `MessageCountCertificate.lean` over `PipelineCertificate.lean`,
/// `FiniteBagPrelude.lean`, `TemporalLogic.lean`, `TemporalProjection.lean`,
/// and `Rules.lean`.
pub(in crate::optimize::phase) fn emit_standalone(
    program: &Program,
    plan: &MsgCountPlan,
    spec: CheckSpec<'_>,
    temporal: Option<&PreparedTemporal>,
) -> Option<OpenCert> {
    if plan.init_branches.is_empty() || plan.step_branches.is_empty() {
        return None;
    }
    let constrained = spec.is_constrained();
    let mut out = String::from(include_str!("../../PipelineCertificate.lean"));
    out.push_str(include_str!("../../FiniteBagPrelude.lean"));
    out.push_str(include_str!("../../TemporalLogic.lean"));
    out.push_str(include_str!("../../TemporalProjection.lean"));
    out.push_str(include_str!("../../MessageCountCertificate.lean"));
    out.push_str(
        "\nnamespace TlxOptimization.GeneratedMessageCount\n\
         open TlxOptimization PipelineRule FiniteBag TemporalProjectionRule MessageCountRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );

    write_plan_tables(&mut out, program, plan, "");
    if let Some(temp) = temporal {
        write_temporal_tables(&mut out, temp);
    }
    write_hir_metadata(&mut out, plan, spec, temporal);

    out.push_str(
        "\nabbrev IdxTy := Fin IdxSize\n\
         abbrev TagTy := Fin TagSize\n\
         abbrev ElemTy := Fin TagSize × Fin UnobsSize\n\
         abbrev CountTy := IdxTy → TagTy → Nat\n\n\
         structure Semantics (Core W : Type) where\n\
         \x20 pool : Core → ElemTy → Bool\n\
         \x20 initGuard : Fin InitCount → Core → W → Prop\n\
         \x20 stepGuard : Fin StepCount → Core → Core → CountTy → CountTy → W → Prop\n\
         \x20 stepIdx : Fin StepCount → Core → W → IdxTy\n\
         \x20 stepTag : Fin StepCount → Core → W → TagTy\n\
         \x20 stepSubsetMask : Fin StepCount → Core → W → TagTy → Bool\n\
         \x20 observe : Core → CountTy → Prop\n",
    );
    if constrained {
        out.push_str(
            "  initObserve : Core → CountTy → Prop\n\
             \x20 constraint : Core → CountTy → Prop\n\
             \x20 actionConstraint : Core → Core → CountTy → CountTy → Prop\n\
             \x20 actionObserve : Core → Core → CountTy → CountTy → Prop\n",
        );
    }
    if temporal.is_some() {
        out.push_str(
            "  stateAtom : Fin StateAtomCount → Core → CountTy → Prop\n\
             \x20 actionAtomAction : Fin ActionAtomCount → Core → Core → CountTy → CountTy → Prop\n\
             \x20 actionAtomCoreSub : Fin ActionAtomCount → Core → Core → CountTy → CountTy → Prop\n\
             \x20 fairAction : Fin FairCount → Core → Core → CountTy → CountTy → Prop\n\
             \x20 fairCoreSub : Fin FairCount → Core → Core → CountTy → CountTy → Prop\n\
             \x20 fairRawEnabled : Fin FairCount → Core → CountTy → Prop\n",
        );
    }

    out.push_str(
        "\nvariable {Core W : Type} (sem : Semantics Core W)\n\
         def model : MessageCountRule.Model Core IdxTy TagTy ElemTy W InitCount StepCount where\n\
         \x20 univ := prodList (List.finRange TagSize) (List.finRange UnobsSize)\n\
         \x20 univ_nodup := prodList_nodup (List.nodup_finRange TagSize) (List.nodup_finRange UnobsSize)\n\
         \x20 univ_complete := fun e => mem_prodList.mpr ⟨List.mem_finRange e.1, List.mem_finRange e.2⟩\n\
         \x20 tagOf := Prod.fst\n\
         \x20 pool := sem.pool\n\
         \x20 initBuf := initBuf\n\
         \x20 initGuard := sem.initGuard\n\
         \x20 stepBuf := stepBuf\n\
         \x20 poolMono := poolMono\n\
         \x20 stepValid := by decide\n\
         \x20 stepGuard := sem.stepGuard\n\
         \x20 stepIdx := sem.stepIdx\n\
         \x20 stepTag := sem.stepTag\n\
         \x20 stepSubsetMask := sem.stepSubsetMask\n\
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
    if temporal.is_some() {
        out.push_str(
            "  stateAtomCount := StateAtomCount\n\
             \x20 actionAtomCount := ActionAtomCount\n\
             \x20 fairCount := FairCount\n\
             \x20 stateAtom := sem.stateAtom\n\
             \x20 actionAtomAction := sem.actionAtomAction\n\
             \x20 actionAtomCoreSub := sem.actionAtomCoreSub\n\
             \x20 actionAtomSubBuf := actionAtomSubBuf\n\
             \x20 actionAtomBufEqOk := by decide\n\
             \x20 fairStrong := fairStrong\n\
             \x20 fairEnabledIsGraph := fairEnabledIsGraph\n\
             \x20 fairAction := sem.fairAction\n\
             \x20 fairCoreSub := sem.fairCoreSub\n\
             \x20 fairSubBuf := fairSubBuf\n\
             \x20 fairRawEnabled := sem.fairRawEnabled\n\
             \x20 fairBufEqOk := by decide\n",
        );
    }

    let mut extra_decls = REACHABLE_MODEL_BASE_DECLS.to_owned();
    let mut extra_axioms: Vec<&'static str> = Vec::new();
    if constrained {
        extra_decls.push_str(REACHABLE_MODEL_CONSTRAINED_DECLS);
        extra_axioms.extend(CONSTRAINED_AXIOMS);
    }
    if temporal.is_some() {
        extra_decls.push_str(STANDALONE_TEMPORAL_DECLS);
        extra_axioms.extend(TEMPORAL_AXIOMS);
    }
    Some(OpenCert::derived(out, &extra_decls, &extra_axioms, "GeneratedMessageCount", constrained))
}
