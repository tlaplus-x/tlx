//! Standalone `GeneratedMessageCountSymmetry` and
//! `GeneratedMessageCountTemporalSymmetry` Lean 4 renderer reusing
//! `msg_count::emit::write_plan_tables` and `equiv_sym::output` (`CODE-08`).

use std::fmt::Write;

use crate::{hir::Expr, Program};

use super::super::super::{
    cert::CONSTRAINED_AXIOMS,
    equiv_sym::{
        lower::LowerCtx,
        output::{write_common_header, write_sort_defs},
        sort_check::SortTy,
        GroupInfo,
    },
    OpenCert,
};
use super::super::{emit::write_plan_tables, BufShape, MsgCountPlan};
use super::lower::{LoweredFairEnabled, LoweredModel, LoweredSymAction, LoweredSymBufSub, LoweredTemporal};
use super::{ElemFieldMeta, SymDom};

const BASE_COMPOSED_AXIOMS: [&str; 3] = ["msg_count_certificate", "symmetry_certificate", "orbit_key_equivalent"];
const CONSTRAINED_STAGE_AXIOMS: [&str; 2] = ["msg_count_constrained_certificate", "symmetry_constrained_certificate"];
const TEMPORAL_COMPOSED_AXIOMS: [&str; 5] =
    ["trace_projects", "quotient_trace_lifts", "temporal_optimization_correct", "orbit_finite", "quotient_lasso_lifts"];

const BASE_COMPOSED_DECLS: &str = "\
def rawBefore := (model sem).concrete
def rawIntermediate := (model sem).intermediate
def rawAfter := (model sem).reduced
def msgCountProject := (model sem).msgCountProject
def symProject := (model sem).symProject
def rawProject := (model sem).project
def before := reachableSystem (rawBefore sem)
def intermediate := reachableSystem (rawIntermediate sem)
def after := reachableSystem (rawAfter sem)
def project := (model sem).reachProject
theorem msg_count_certificate :
  Certificate (before sem) (intermediate sem) (model sem).msgCountReachProject :=
  (model sem).msg_count_certificate
theorem symmetry_certificate :
  Certificate (rawIntermediate sem) (rawAfter sem) (symProject sem) :=
  (model sem).symmetry_certificate
theorem certificate : Certificate (before sem) (after sem) (project sem) :=
  (model sem).certificate
theorem optimization_correct :
  (∀ s, Reachable (rawBefore sem) s → (rawBefore sem).safe s) ↔
  (∀ q, Reachable (rawAfter sem) q → (rawAfter sem).safe q) :=
  (model sem).optimization_correct
theorem specification_correct :
  (∀ s, Reachable (withStuttering (rawBefore sem)) s → (rawBefore sem).safe s) ↔
  (∀ q, Reachable (withStuttering (rawAfter sem)) q → (rawAfter sem).safe q) :=
  (model sem).specification_correct
theorem counterexample_lifts {q} (hq : Reachable (rawAfter sem) q) (bad : ¬ (rawAfter sem).safe q) :
  ∃ s, Reachable (rawBefore sem) s ∧ rawProject sem s = q ∧ ¬ (rawBefore sem).safe s :=
  (model sem).counterexample_lifts hq bad
theorem deadlock_preserved (s : {x // Reachable (rawBefore sem) x}) :
  (¬ ∃ t, (rawBefore sem).next s.val t) ↔ (¬ ∃ q, (rawAfter sem).next (rawProject sem s.val) q) :=
  (model sem).deadlock_preserved s
theorem orbit_key_equivalent (s t : (model sem).CState) :
  rawProject sem s = rawProject sem t ↔ (model sem).Orbit (msgCountProject sem s) (msgCountProject sem t) :=
  (model sem).orbit_key_equivalent s t
";

const CONSTRAINED_COMPOSED_DECLS: &str = "\
def rawConstrainedBefore := (model sem).constrainedConcrete
def rawConstrainedIntermediate := (model sem).constrainedIntermediate
def rawConstrainedAfter := (model sem).constrainedReduced
def constrainedBefore := reachableConstrainedSystem (rawConstrainedBefore sem)
def constrainedIntermediate := reachableConstrainedSystem (rawConstrainedIntermediate sem)
def constrainedAfter := reachableConstrainedSystem (rawConstrainedAfter sem)
theorem msg_count_constrained_certificate :
  ConstrainedCertificate (constrainedBefore sem) (constrainedIntermediate sem) (model sem).msgCountReachProject :=
  (model sem).msg_count_constrained_certificate
theorem symmetry_constrained_certificate :
  ConstrainedCertificate (rawConstrainedIntermediate sem) (rawConstrainedAfter sem) (symProject sem) :=
  (model sem).symmetry_constrained_certificate
theorem constrained_certificate :
  ConstrainedCertificate (constrainedBefore sem) (constrainedAfter sem) (project sem) :=
  (model sem).constrained_certificate
theorem constrained_optimization_correct :
  ConstrainedSafe (rawConstrainedBefore sem) ↔ ConstrainedSafe (rawConstrainedAfter sem) :=
  (model sem).constrained_optimization_correct
theorem constrained_init_counterexample_lifts {q}
  (hq : (rawConstrainedAfter sem).initial q)
  (bad : ¬ ((rawConstrainedAfter sem).safe q ∧ (rawConstrainedAfter sem).initSafe q)) :
  ∃ s, (rawConstrainedBefore sem).initial s ∧ rawProject sem s = q ∧
    ¬ ((rawConstrainedBefore sem).safe s ∧ (rawConstrainedBefore sem).initSafe s) :=
  (model sem).constrained_init_counterexample_lifts hq bad
theorem constrained_step_counterexample_lifts {q r}
  (hq : AdmittedReachable (rawConstrainedAfter sem) q)
  (hqr : (rawConstrainedAfter sem).next q r)
  (bad : ¬ ((rawConstrainedAfter sem).safe r ∧ (rawConstrainedAfter sem).actionSafe q r)) :
  ∃ s t, AdmittedReachable (rawConstrainedBefore sem) s ∧ (rawConstrainedBefore sem).next s t ∧
    rawProject sem s = q ∧ rawProject sem t = r ∧
    ¬ ((rawConstrainedBefore sem).safe t ∧ (rawConstrainedBefore sem).actionSafe s t) :=
  (model sem).constrained_step_counterexample_lifts hq hqr bad
theorem admitted_deadlock_preserved :
  (∃ s, AdmittedReachable (rawConstrainedBefore sem) s ∧ ¬ ∃ t, (rawConstrainedBefore sem).next s t) ↔
  (∃ q, AdmittedReachable (rawConstrainedAfter sem) q ∧ ¬ ∃ r, (rawConstrainedAfter sem).next q r) :=
  (model sem).admitted_deadlock_preserved
";

const TEMPORAL_COMPOSED_DECLS: &str = "\
theorem trace_projects (σ : Nat → (model sem).CState) (hσ : (model sem).ConcreteFairTrace σ) :
  let τ : Nat → (model sem).QState := fun n => rawProject sem (σ n)
  let lbl : Nat → StepLabel ActionAtomCount FairCount :=
    fun n => (model sem).temporalSystem.concreteLabel (msgCountProject sem (σ n)) (msgCountProject sem (σ (n + 1)))
  (model sem).QuotientFairTrace τ lbl ∧
    ∀ φ n, (model sem).evalConcreteLtl φ σ n ↔ (model sem).evalQuotientLtl φ τ lbl n :=
  (model sem).trace_projects σ hσ
theorem quotient_trace_lifts (τ : Nat → (model sem).QState)
  (lbl : Nat → StepLabel ActionAtomCount FairCount)
  (hτ : (model sem).QuotientFairTrace τ lbl) :
  ∃ σ : Nat → (model sem).CState,
    (model sem).ConcreteFairTrace σ ∧
    (∀ n, rawProject sem (σ n) = τ n) ∧
    (∀ n, (model sem).temporalSystem.stepMatchesLabel (msgCountProject sem (σ n)) (msgCountProject sem (σ (n + 1))) (lbl n)) ∧
    (∀ φ n, (model sem).evalConcreteLtl φ σ n ↔ (model sem).evalQuotientLtl φ τ lbl n) :=
  (model sem).quotient_trace_lifts τ lbl hτ
theorem temporal_optimization_correct (φ : LtlFormula StateAtomCount ActionAtomCount) :
  (∀ σ, (model sem).ConcreteFairTrace σ → (model sem).evalConcreteLtl φ σ 0) ↔
  (∀ τ lbl, (model sem).QuotientFairTrace τ lbl → (model sem).evalQuotientLtl φ τ lbl 0) :=
  (model sem).temporal_optimization_correct φ
theorem orbit_finite (q : (model sem).QState) :
  ∃ orbit_cover : List (model sem).RState, ∀ a', symProject sem a' = q → a' ∈ orbit_cover :=
  (model sem).orbit_finite q
theorem quotient_lasso_lifts
  (lasso : QuotientLasso (model sem).temporalSystem)
  (hfair : (model sem).QuotientFairTrace lasso.trace lasso.labels) :
  ∃ cl : ConcreteLasso (model sem).CState,
    (model sem).ConcreteFairTrace cl.trace ∧
    (∀ n, rawProject sem (cl.trace n) = lasso.trace n) ∧
    (∀ φ, (model sem).evalConcreteLtl φ cl.trace 0 ↔ (model sem).evalQuotientLtl φ lasso.trace lasso.labels 0) :=
  (model sem).quotient_lasso_lifts lasso hfair
";

pub(super) struct RenderSpec<'a, 'ctx> {
    pub(super) program: &'a Program,
    pub(super) plan: &'a MsgCountPlan,
    pub(super) groups: &'a [GroupInfo],
    pub(super) ctx: &'a mut LowerCtx<'ctx>,
    pub(super) orig_init: &'a Expr,
    pub(super) idx_dom: &'a SymDom,
    pub(super) tag_doms: &'a [SymDom],
    pub(super) unobs_doms: &'a [SymDom],
    pub(super) elem_fields: &'a [ElemFieldMeta],
    pub(super) lowered: &'a LoweredModel,
    pub(super) constrained: bool,
    pub(super) is_temporal: bool,
    pub(super) var_sorts: Option<&'a [SortTy]>,
}

struct RenderedIrStrings {
    pool: String,
    init_bounds: Vec<Vec<String>>,
    init_guards: Vec<String>,
    step_bounds: Vec<Vec<String>>,
    step_guards: Vec<String>,
    step_idx: Vec<String>,
    step_tag: Vec<String>,
    step_sub: Vec<String>,
    obs: String,
    init_obs: String,
    constraint: String,
    act_constraint: String,
    act_obs: String,
    temporal: Option<RenderedTemporal>,
}

fn render_ir_strings(spec: &mut RenderSpec<'_, '_>) -> Option<RenderedIrStrings> {
    let pool = spec.ctx.render_expr_committed(spec.lowered.pool_expr)?;
    let mut init_bounds = Vec::with_capacity(spec.lowered.init_branches.len());
    let mut init_guards = Vec::with_capacity(spec.lowered.init_branches.len());
    for ib in &spec.lowered.init_branches {
        let bs = ib.bounds.iter().map(|&id| spec.ctx.render_set_pred_committed(id)).collect::<Option<Vec<_>>>()?;
        init_bounds.push(bs);
        init_guards.push(spec.ctx.render_form_committed(ib.guard)?);
    }
    let mut step_bounds = Vec::with_capacity(spec.lowered.step_branches.len());
    let mut step_guards = Vec::with_capacity(spec.lowered.step_branches.len());
    let mut step_idx = Vec::with_capacity(spec.lowered.step_branches.len());
    let mut step_tag = Vec::with_capacity(spec.lowered.step_branches.len());
    let mut step_sub = Vec::with_capacity(spec.lowered.step_branches.len());
    for sb in &spec.lowered.step_branches {
        let bs = sb.bounds.iter().map(|&id| spec.ctx.render_set_pred_committed(id)).collect::<Option<Vec<_>>>()?;
        step_bounds.push(bs);
        step_guards.push(spec.ctx.render_form_committed(sb.guard)?);
        step_idx.push(spec.ctx.render_expr_committed(sb.idx_expr)?);
        step_tag.push(spec.ctx.render_form_committed(sb.tag_filter)?);
        step_sub.push(spec.ctx.render_form_committed(sb.subset_filter)?);
    }
    let obs = spec.ctx.render_form_committed(spec.lowered.obs_form)?;
    let init_obs = spec.ctx.render_form_committed(spec.lowered.init_obs_form)?;
    let constraint = spec.ctx.render_form_committed(spec.lowered.constraint_form)?;
    let act_constraint = spec.ctx.render_form_committed(spec.lowered.action_constraint_form)?;
    let act_obs = spec.ctx.render_form_committed(spec.lowered.action_obs_form)?;
    let temporal = match &spec.lowered.temporal {
        Some(t) => Some(render_temporal_strings(t, spec.ctx)?),
        None => None,
    };
    Some(RenderedIrStrings {
        pool,
        init_bounds,
        init_guards,
        step_bounds,
        step_guards,
        step_idx,
        step_tag,
        step_sub,
        obs,
        init_obs,
        constraint,
        act_constraint,
        act_obs,
        temporal,
    })
}

fn write_model_section(out: &mut String, has_sorts: bool, constrained: bool, has_temporal: bool) {
    if has_sorts {
        let extra = if constrained {
            "initObsForm constraintForm actionConstraintForm actionObsForm"
        } else {
            "(Form.truth true) (Form.truth true) (Form.truth true) (Form.truth true)"
        };
        writeln!(
            out,
            "theorem sorts_valid :\n\
             \x20 checkMessageCountSymModelSorts groupIsInt atomPos varSort\n\
             \x20   bufVar idxSpec bufEncoding tagSpecs unobsSpecs poolExpr\n\
             \x20   initBounds initGuard stepBounds stepGuard stepUsesIdx stepIdxExpr\n\
             \x20   stepTagFilter stepSubsetFilter obsForm {extra}\n\
             \x20   stateAtomForm actionAtomSpec fairSpec fairEnabledIr = true := by decide\n\
             #print axioms sorts_valid"
        )
        .unwrap();
    }

    out.push_str(
        "abbrev Semantics (A : Type) := EquivRule.AtomOps A\n\
         variable {A : Type} [HasNatAtom A] (sem : Semantics A)\n\
         def model : MessageCountSymRule.Model GroupCount groupSizes VarId InitCount StepCount A where\n\
         \x20 ops := sem\n\
         \x20 bufVar := bufVar\n\
         \x20 idxSpec := idxSpec\n\
         \x20 bufEncoding := bufEncoding\n\
         \x20 tagSpecs := tagSpecs\n\
         \x20 unobsSpecs := unobsSpecs\n\
         \x20 elemIsRecord := elemIsRecord\n\
         \x20 elemFields := elemFields\n\
         \x20 poolExpr := poolExpr\n\
         \x20 initBuf := initBuf\n\
         \x20 initBounds := initBounds\n\
         \x20 initGuard := initGuard\n\
         \x20 stepBuf := stepBuf\n\
         \x20 poolMono := poolMono\n\
         \x20 stepValid := by decide\n\
         \x20 stepBounds := stepBounds\n\
         \x20 stepGuard := stepGuard\n\
         \x20 stepUsesIdx := stepUsesIdx\n\
         \x20 stepIdxExpr := stepIdxExpr\n\
         \x20 stepTagFilter := stepTagFilter\n\
         \x20 stepSubsetFilter := stepSubsetFilter\n\
         \x20 obsForm := obsForm\n",
    );
    if constrained {
        out.push_str(
            "  initObsForm := initObsForm\n\
             \x20 constraintForm := constraintForm\n\
             \x20 actionConstraintForm := actionConstraintForm\n\
             \x20 actionObsForm := actionObsForm\n",
        );
    }
    if has_temporal {
        out.push_str(
            "  stateAtomCount := StateAtomCount\n\
             \x20 actionAtomCount := ActionAtomCount\n\
             \x20 fairCount := FairCount\n\
             \x20 stateAtomForm := stateAtomForm\n\
             \x20 actionAtomSpec := actionAtomSpec\n\
             \x20 actionAtomBufEqOk := by decide\n\
             \x20 fairStrong := fairStrong\n\
             \x20 fairSpec := fairSpec\n\
             \x20 fairEnabledIr := fairEnabledIr\n\
             \x20 fairBufEqOk := by decide\n",
        );
    }
}

pub(super) fn render(spec: &mut RenderSpec<'_, '_>) -> Option<OpenCert> {
    let mut out = String::from(include_str!("../../../PipelineCertificate.lean"));
    out.push_str(include_str!("../../../FiniteBagPrelude.lean"));
    out.push_str(include_str!("../../../EquivSymCertificate.lean"));
    out.push_str(include_str!("../../../OrbitQuotient.lean"));
    out.push_str(include_str!("../../../TemporalLogic.lean"));
    out.push_str(include_str!("../../../TemporalProjection.lean"));
    out.push_str(include_str!("../../../MessageCountCertificate.lean"));
    out.push_str(include_str!("../../../TemporalSymCertificate.lean"));
    out.push_str(include_str!("../../../TemporalSymBridge.lean"));
    out.push_str(include_str!("../../../MessageCountSymCertificate.lean"));

    let namespace = if spec.is_temporal { "GeneratedMessageCountTemporalSymmetry" } else { "GeneratedMessageCountSymmetry" };
    writeln!(
        out,
        "\nnamespace TlxOptimization.{namespace}\n\
         open TlxOptimization PipelineRule FiniteBag EquivRule TemporalProjectionRule\n\
         \x20 MessageCountRule TemporalSymRule MessageCountSymRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n\
         set_option maxHeartbeats 0"
    )
    .unwrap();

    // Render all `RuleIr` nodes first so `ctx.atoms` / `atom_ops` / etc. are complete
    // before emitting `write_common_header`.
    let ir = render_ir_strings(spec)?;

    write_common_header(&mut out, spec.groups, spec.program.vars.len(), spec.ctx, spec.orig_init);
    if let Some(vs) = spec.var_sorts {
        write_sort_defs(&mut out, spec.groups, vs, &spec.ctx.atoms);
    }
    write_plan_tables(&mut out, spec.program, spec.plan, "");

    writeln!(out, "def bufVar : VarId := ⟨{}, by decide⟩", spec.plan.buf_var.idx()).unwrap();
    write_sym_dom_def(&mut out, "idxSpec", spec.idx_dom);
    match spec.plan.buf_shape {
        BufShape::Scalar => out.push_str("def bufEncoding : BufEncoding GroupCount idxSpec := .scalar ⟨0, by decide⟩\n"),
        BufShape::Indexed { .. } => out.push_str("def bufEncoding : BufEncoding GroupCount idxSpec := .indexed\n"),
    }
    write_sym_dom_list(&mut out, "tagSpecs", spec.tag_doms);
    write_sym_dom_list(&mut out, "unobsSpecs", spec.unobs_doms);
    writeln!(out, "def elemIsRecord : Bool := {}", spec.plan.elem_shape.is_record).unwrap();
    write_elem_fields(&mut out, spec.elem_fields);
    writeln!(out, "def poolExpr : Expr GroupCount VarId := {}", ir.pool).unwrap();

    write_fn_list_table(&mut out, "initBounds", "InitCount", "List (SetPred GroupCount VarId)", &ir.init_bounds);
    write_fn_table(&mut out, "initGuard", "InitCount", "Form GroupCount VarId", &ir.init_guards, "Form.truth false");
    write_fn_list_table(&mut out, "stepBounds", "StepCount", "List (SetPred GroupCount VarId)", &ir.step_bounds);
    write_fn_table(&mut out, "stepGuard", "StepCount", "Form GroupCount VarId", &ir.step_guards, "Form.truth false");
    let uses_idx_strs: Vec<String> = spec.lowered.step_branches.iter().map(|sb| sb.uses_idx.to_string()).collect();
    write_fn_table(&mut out, "stepUsesIdx", "StepCount", "Bool", &uses_idx_strs, "false");
    write_fn_table(&mut out, "stepIdxExpr", "StepCount", "Expr GroupCount VarId", &ir.step_idx, "Expr.atom 0");
    write_fn_table(&mut out, "stepTagFilter", "StepCount", "Form GroupCount VarId", &ir.step_tag, "Form.truth true");
    write_fn_table(&mut out, "stepSubsetFilter", "StepCount", "Form GroupCount VarId", &ir.step_sub, "Form.truth true");

    writeln!(out, "def obsForm : Form GroupCount VarId := {}", ir.obs).unwrap();
    if spec.constrained {
        writeln!(out, "def initObsForm : Form GroupCount VarId := {}", ir.init_obs).unwrap();
        writeln!(out, "def constraintForm : Form GroupCount VarId := {}", ir.constraint).unwrap();
        writeln!(out, "def actionConstraintForm : Form GroupCount VarId := {}", ir.act_constraint).unwrap();
        writeln!(out, "def actionObsForm : Form GroupCount VarId := {}", ir.act_obs).unwrap();
    }
    if let Some(ref rt) = ir.temporal {
        write_temporal_tables(&mut out, rt);
    } else {
        out.push_str(
            "abbrev StateAtomCount : Nat := 0\n\
             abbrev ActionAtomCount : Nat := 0\n\
             abbrev FairCount : Nat := 0\n\
             def stateAtomForm (_ : Fin StateAtomCount) : StateAtomForm GroupCount VarId := .pred (Form.truth true)\n\
             def actionAtomSpec (_ : Fin ActionAtomCount) : SymActionSpec GroupCount VarId idxSpec := .form (Form.truth true)\n\
             def fairStrong (_ : Fin FairCount) : Bool := false\n\
             def fairSpec (_ : Fin FairCount) : SymActionSpec GroupCount VarId idxSpec := .form (Form.truth true)\n\
             def fairEnabledIr (_ : Fin FairCount) : FairEnabledIr GroupCount VarId := .graphStep\n",
        );
    }

    write_model_section(&mut out, spec.var_sorts.is_some(), spec.constrained, ir.temporal.is_some());

    let mut decls = BASE_COMPOSED_DECLS.to_owned();
    let mut axioms: Vec<&'static str> = BASE_COMPOSED_AXIOMS.to_vec();
    if spec.constrained {
        decls.push_str(CONSTRAINED_COMPOSED_DECLS);
        axioms.extend(CONSTRAINED_STAGE_AXIOMS);
        axioms.extend(CONSTRAINED_AXIOMS);
    }
    if spec.is_temporal {
        decls.push_str(TEMPORAL_COMPOSED_DECLS);
        axioms.extend(TEMPORAL_COMPOSED_AXIOMS);
    }
    Some(OpenCert::derived(out, &decls, &axioms, namespace, spec.constrained))
}

struct RenderedTemporal {
    state_atoms: Vec<String>,
    action_atoms: Vec<String>,
    fair_strong: Vec<String>,
    fair_specs: Vec<String>,
    fair_enabled: Vec<String>,
}

fn render_sym_buf_sub(sub: &LoweredSymBufSub) -> String {
    match sub {
        LoweredSymBufSub::None => "SymBufSub.none".to_string(),
        LoweredSymBufSub::Whole => "SymBufSub.whole".to_string(),
        LoweredSymBufSub::FixedIndices(ixs) => {
            let parts: Vec<String> = ixs.iter().map(|i| format!("⟨{i}, by decide⟩")).collect();
            format!("(SymBufSub.fixedIndices [{}])", parts.join(", "))
        }
    }
}

fn render_sym_action(spec: &LoweredSymAction, ctx: &mut LowerCtx<'_>) -> Option<String> {
    match spec {
        LoweredSymAction::Form(a) => Some(format!("(SymActionSpec.form {})", ctx.render_form_committed(*a)?)),
        LoweredSymAction::Angle { act, core_sub, buf_sub } => Some(format!(
            "(SymActionSpec.angle {} {} {})",
            ctx.render_form_committed(*act)?,
            ctx.render_form_committed(*core_sub)?,
            render_sym_buf_sub(buf_sub),
        )),
    }
}

fn render_temporal_strings(t: &LoweredTemporal, ctx: &mut LowerCtx<'_>) -> Option<RenderedTemporal> {
    let state_atoms = t.state_atoms.iter().map(|sa| sa.render_lean(ctx)).collect::<Option<Vec<_>>>()?;
    let action_atoms = t.action_atoms.iter().map(|aa| render_sym_action(aa, ctx)).collect::<Option<Vec<_>>>()?;
    let fair_strong = t.fairness.iter().map(|f| f.strong.to_string()).collect();
    let fair_specs = t.fairness.iter().map(|f| render_sym_action(&f.spec, ctx)).collect::<Option<Vec<_>>>()?;
    let fair_enabled = t
        .fairness
        .iter()
        .map(|f| match f.enabled {
            LoweredFairEnabled::GraphStep => Some("FairEnabledIr.graphStep".to_string()),
            LoweredFairEnabled::StateForm(id) => Some(format!("(FairEnabledIr.stateForm {})", ctx.render_form_committed(id)?)),
            LoweredFairEnabled::RawActionForm(id) => Some(format!("(FairEnabledIr.rawActionForm {})", ctx.render_form_committed(id)?)),
        })
        .collect::<Option<Vec<_>>>()?;
    Some(RenderedTemporal { state_atoms, action_atoms, fair_strong, fair_specs, fair_enabled })
}

fn format_sym_dom_expr(dom: &SymDom) -> String {
    let mask_fn = if dom.sym_groups.is_empty() {
        "fun _ => false".to_string()
    } else {
        let arms: Vec<String> = dom.sym_groups.iter().map(|gi| format!("| {gi} => true")).collect();
        format!("fun g => match g.val with {} | _ => false", arms.join(" "))
    };
    let fixed_fn = if dom.fixed_atom_ids.is_empty() {
        "fun _ => 0".to_string()
    } else {
        let arms: Vec<String> = dom.fixed_atom_ids.iter().enumerate().map(|(i, aid)| format!("| {i} => {aid}")).collect();
        format!("fun i => match i.val with {} | _ => 0", arms.join(" "))
    };
    format!("{{ mask := {mask_fn}, fixedCount := {}, fixedAtom := {fixed_fn} }}", dom.fixed_atom_ids.len())
}

fn write_sym_dom_def(out: &mut String, name: &str, dom: &SymDom) {
    writeln!(out, "def {name} : SymDomSpec GroupCount := {}", format_sym_dom_expr(dom)).unwrap();
}

fn write_sym_dom_list(out: &mut String, name: &str, doms: &[SymDom]) {
    let items: Vec<String> = doms.iter().map(format_sym_dom_expr).collect();
    writeln!(out, "def {name} : List (SymDomSpec GroupCount) := [{}]", items.join(", ")).unwrap();
}

fn write_elem_fields(out: &mut String, fields: &[ElemFieldMeta]) {
    let items: Vec<String> =
        fields.iter().map(|f| format!("{{ isTag := {}, fieldIdx := {}, nameAtom := {} }}", f.is_tag, f.field_idx, f.name_atom)).collect();
    writeln!(out, "def elemFields : List ElemFieldSpec := [{}]", items.join(", ")).unwrap();
}

fn write_fn_table(out: &mut String, name: &str, count_ty: &str, ret_ty: &str, items: &[String], fallback: &str) {
    writeln!(out, "def {name} (i : Fin {count_ty}) : {ret_ty} :=\n  match i.val with").unwrap();
    for (i, item) in items.iter().enumerate() {
        writeln!(out, "  | {i} => {item}").unwrap();
    }
    writeln!(out, "  | _ => {fallback}").unwrap();
}

fn write_fn_list_table(out: &mut String, name: &str, count_ty: &str, ret_ty: &str, items: &[Vec<String>]) {
    writeln!(out, "def {name} (i : Fin {count_ty}) : {ret_ty} :=\n  match i.val with").unwrap();
    for (i, list) in items.iter().enumerate() {
        writeln!(out, "  | {i} => [{}]", list.join(", ")).unwrap();
    }
    out.push_str("  | _ => []\n");
}

fn write_temporal_tables(out: &mut String, rt: &RenderedTemporal) {
    writeln!(out, "abbrev StateAtomCount : Nat := {}", rt.state_atoms.len()).unwrap();
    writeln!(out, "abbrev ActionAtomCount : Nat := {}", rt.action_atoms.len()).unwrap();
    writeln!(out, "abbrev FairCount : Nat := {}", rt.fair_specs.len()).unwrap();
    write_fn_table(out, "stateAtomForm", "StateAtomCount", "StateAtomForm GroupCount VarId", &rt.state_atoms, ".pred (Form.truth true)");
    write_fn_table(
        out,
        "actionAtomSpec",
        "ActionAtomCount",
        "SymActionSpec GroupCount VarId idxSpec",
        &rt.action_atoms,
        ".form (Form.truth true)",
    );
    write_fn_table(out, "fairStrong", "FairCount", "Bool", &rt.fair_strong, "false");
    write_fn_table(out, "fairSpec", "FairCount", "SymActionSpec GroupCount VarId idxSpec", &rt.fair_specs, ".form (Form.truth true)");
    write_fn_table(out, "fairEnabledIr", "FairCount", "FairEnabledIr GroupCount VarId", &rt.fair_enabled, ".graphStep");
}
