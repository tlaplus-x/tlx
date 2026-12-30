//! Lean 4 certificate emitter for composed well-founded tau-confluence action
//! prioritization × full-product or constant-stabilizing subgroup symmetry
//! (`ConfluenceSymCertificate.lean` / `GeneratedConfluenceSymmetry`).

use std::fmt::Write;

use crate::hir::Expr;
use crate::optimize::lean::literal;
use crate::Program;

use super::super::analyze::{ConfluenceAnalysis, TauNatOp};
use super::super::mono::SetOp;
use super::super::output::{emit_slot_spec, emit_slot_tables};
use crate::optimize::phase::action_dep::SlotRef;
use crate::optimize::phase::equiv_sym::lower::LowerCtx;
use crate::optimize::phase::equiv_sym::sort_check::SortTy;
use crate::optimize::phase::equiv_sym::{output as sym_out, GroupInfo};
use crate::optimize::phase::OpenCert;

use super::lower::{ComposedModel, KeyTag, MapKeyDesc, SymMonoGuardDesc, VarLayoutDesc};

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_composed_lean(
    program: &Program,
    groups: &[GroupInfo],
    generators: &[Vec<Vec<usize>>],
    ctx: &mut LowerCtx<'_>,
    initial: &Expr,
    analysis: &ConfluenceAnalysis,
    model: &ComposedModel,
    rendered_consts: &[String],
    var_sorts: Option<&[SortTy]>,
) -> OpenCert {
    let mut out = String::from(include_str!("../../../ConfluenceCertificate.lean"));
    out.push_str(include_str!("../../../EquivSymCertificate.lean"));
    out.push_str(include_str!("../../../OrbitQuotient.lean"));
    out.push_str(include_str!("../../../SubgroupSymCertificate.lean"));
    out.push_str(include_str!("../../../ConfluenceSymCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedConfluenceSymmetry\n");
    out.push_str(
        "open TlxOptimization ConfluenceRule EquivRule SubgroupSymRule ConfluenceSymRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );

    sym_out::write_common_header(&mut out, groups, program.vars.len(), ctx, initial);
    writeln!(
        out,
        "def composedLayout : String := {}",
        literal(&format!(
            "Composed well-founded tau-confluence prioritization ({} tau / {} total actions) x symmetry ({} sort(s), {} generator(s), {} invariant constant(s))",
            analysis.tau_original_indices.len(),
            analysis.actions.len(),
            groups.len(),
            generators.len(),
            rendered_consts.len(),
        ))
    )
    .unwrap();
    out.push_str("abbrev Semantics (A : Type) := EquivRule.AtomOps A\n");
    sym_out::write_subgroup_consts_and_generators(&mut out, rendered_consts, generators);

    emit_slot_tables(&mut out, analysis);
    emit_slot_spec(&mut out);
    emit_key_info_tables(&mut out, model);
    emit_layout_and_form_tables(&mut out, analysis, model);
    if let Some(vs) = var_sorts {
        emit_sort_safety_section(&mut out, groups, vs, ctx, model);
    }
    emit_model_and_obligations(&mut out, program.vars.len());

    let mut extra_axioms: Vec<&'static str> = vec![
        "generators_valid",
        "generated_subgroup_sound",
        "symmetry_certificate",
        "quotient_confluence_certificate",
        "orbit_key_equivalent",
    ];
    let decls = if analysis.constrained {
        extra_axioms.extend_from_slice(&COMPOSED_CONSTRAINED_AXIOMS);
        format!("{COMPOSED_CONFLUENCE_THEOREM_TAIL}{COMPOSED_CONSTRAINED_THEOREM_TAIL}")
    } else {
        COMPOSED_CONFLUENCE_THEOREM_TAIL.to_owned()
    };
    OpenCert::confluence(out, &decls, &extra_axioms, "GeneratedConfluenceSymmetry", analysis.constrained)
}

fn emit_info_fn(out: &mut String, name: &str, count_ty: &str, info: &[Option<KeyTag>]) {
    writeln!(out, "def {name} (i : Fin {count_ty}) : Option (KeyTag groupSizes) :=\n  match i.val with").unwrap();
    for (idx, item) in info.iter().enumerate() {
        if let Some((fam, ks)) = item {
            let ks_str: Vec<String> = ks.iter().map(|&(g, k)| format!("⟨⟨{g}, by decide⟩, ⟨{k}, by decide⟩⟩")).collect();
            writeln!(out, "  | {idx} => some ({fam}, [{}])", ks_str.join(", ")).unwrap();
        }
    }
    out.push_str("  | _ => none\n");
}

fn emit_key_info_tables(out: &mut String, model: &ComposedModel) {
    emit_info_fn(out, "phaseInfo", "PCount", &model.phase_info);
    emit_info_fn(out, "dataInfo", "DCount", &model.data_info);
    emit_info_fn(out, "natInfo", "NCount", &model.nat_info);
    emit_info_fn(out, "setInfo", "SCount", &model.set_info);
    emit_info_fn(out, "actInfo", "ActCount", &model.act_info);
}

fn fmt_slot_ref(sr: SlotRef) -> String {
    match sr {
        SlotRef::Phase(i) => format!("(.phase ⟨{i}, by decide⟩)"),
        SlotRef::Data(j) => format!("(.data ⟨{j}, by decide⟩)"),
        SlotRef::Nat(k) => format!("(.nat ⟨{k}, by decide⟩)"),
        SlotRef::Set(l) => format!("(.set ⟨{l}, by decide⟩)"),
    }
}

fn fmt_var_layout(vl: &VarLayoutDesc) -> String {
    match vl {
        VarLayoutDesc::Scalar(sr) => format!("(.scalar {})", fmt_slot_ref(*sr)),
        VarLayoutDesc::Map(entries) => {
            let items: Vec<String> = entries
                .iter()
                .map(|(mk, child)| {
                    let mks = match *mk {
                        MapKeyDesc::Key((g, i)) => format!("(.key ⟨⟨{g}, by decide⟩, ⟨{i}, by decide⟩⟩)"),
                        MapKeyDesc::Atom(a) => format!("(.atom (ConstAtom.id {a}))"),
                    };
                    format!("({mks}, {})", fmt_var_layout(child))
                })
                .collect();
            format!("(.map [{}])", items.join(", "))
        }
    }
}

fn fmt_sym_mono_guard(g: &SymMonoGuardDesc) -> String {
    match g {
        SymMonoGuardDesc::Truth => ".truth".to_owned(),
        SymMonoGuardDesc::Mem { slot, expr_id } => format!("(.mem ⟨{slot}, by decide⟩ {expr_id})"),
        SymMonoGuardDesc::Some { slot, form_id } => format!("(.some ⟨{slot}, by decide⟩ {form_id})"),
        SymMonoGuardDesc::Subset { set_pred_id, slot } => format!("(.subset {set_pred_id} ⟨{slot}, by decide⟩)"),
        SymMonoGuardDesc::CardGe { slot, form_id, min_card } => format!("(.cardGe ⟨{slot}, by decide⟩ {form_id} {min_card})"),
        SymMonoGuardDesc::Conj(a, b) => format!("(.conj {} {})", fmt_sym_mono_guard(a), fmt_sym_mono_guard(b)),
        SymMonoGuardDesc::Disj(a, b) => format!("(.disj {} {})", fmt_sym_mono_guard(a), fmt_sym_mono_guard(b)),
    }
}

fn emit_layout_and_form_tables(out: &mut String, analysis: &ConfluenceAnalysis, model: &ComposedModel) {
    out.push_str("def varLayout (v : VarId) : VarLayout groupSizes PCount DCount NCount SCount :=\n  match v.val with\n");
    for (v_idx, vl) in model.var_layout.iter().enumerate() {
        writeln!(out, "  | {v_idx} => {}", fmt_var_layout(vl)).unwrap();
    }
    out.push_str("  | _ => .map []\n");

    out.push_str("def phaseAtomId (i : Fin PCount) (ph : Fin PhaseCount) : Option Nat :=\n  match i.val, ph.val with\n");
    for (p_idx, row) in model.phase_atom_id.iter().enumerate() {
        for (ph, aid) in row.iter().enumerate() {
            if let Some(id) = aid {
                writeln!(out, "  | {p_idx}, {ph} => some {id}").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => none\n");

    writeln!(out, "def initForm : Form GroupCount ExtVar := {}", model.init_form.1).unwrap();
    writeln!(out, "def obsForm : Form GroupCount ExtVar := {}", model.obs_form.1).unwrap();
    writeln!(out, "def initObsForm : Form GroupCount ExtVar := {}", model.init_obs_form.1).unwrap();
    writeln!(out, "def constraintForm : Form GroupCount ExtVar := {}", model.constraint_form.1).unwrap();
    writeln!(out, "def actionConstraintForm : Form GroupCount ExtVar := {}", model.action_constraint_form.1).unwrap();
    writeln!(out, "def actionObsForm : Form GroupCount ExtVar := {}", model.action_obs_form.1).unwrap();

    emit_nat_vec(out, "actWitnessArity", "ActCount", &model.act_witness_arity);
    emit_nat_vec(out, "actFormId", "ActCount", &model.act_form_id);
    emit_form_table(out, "actForms", &model.act_forms.rendered);
    emit_mono_guard_vec(out, "actMonoGuard", "ActCount", &model.act_mono_guard);

    emit_nat_vec(out, "tauGuardId", "TauCount", &model.tau_guard_id);
    emit_form_table(out, "tauGuardForms", &model.tau_guard_forms.rendered);
    emit_mono_guard_vec(out, "tauMonoGuard", "TauCount", &model.tau_mono_guard);

    out.push_str("def tauCondId (t : Fin TauCount) (cid : Nat) : Nat :=\n  match t.val, cid with\n");
    for (t_idx, map) in model.tau_cond_id.iter().enumerate() {
        for (&cid, &fid) in map {
            if fid != 0 {
                writeln!(out, "  | {t_idx}, {cid} => {fid}").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => 0\n");
    emit_form_table(out, "tauCondForms", &model.tau_cond_forms.rendered);

    emit_tau_slot_expr_table(out, "tauDataId", "tauDataExprs", "DCount", &model.tau_data_id, &model.tau_data_exprs.rendered, |t, j| {
        analysis.actions[t].writes_data(j)
    });
    emit_tau_slot_expr_table(out, "tauNatId", "tauNatExprs", "NCount", &model.tau_nat_id, &model.tau_nat_exprs.rendered, |t, k| {
        analysis.actions[t].writes_nat(k) && analysis.tau_nat_ops[t][k] == TauNatOp::Other
    });
    emit_tau_slot_expr_table(
        out,
        "tauSetAddId",
        "tauSetAddExprs",
        "SCount",
        &model.tau_set_add_id,
        &model.tau_set_add_exprs.rendered,
        |t, l| analysis.set_infos[t].set_ops[l] == SetOp::Union,
    );
    emit_tau_slot_expr_table(
        out,
        "tauSetOtherId",
        "tauSetOtherExprs",
        "SCount",
        &model.tau_set_other_id,
        &model.tau_set_other_exprs.rendered,
        |t, l| analysis.set_infos[t].set_ops[l] == SetOp::Other,
    );

    emit_expr_table(out, "monoExprs", &model.mono_exprs.rendered);
    emit_form_table(out, "monoForms", &model.mono_forms.rendered);
    emit_set_pred_table(out, "monoSetPreds", &model.mono_set_preds.rendered);

    emit_nat_vec(out, "obsSetElemId", "SCount", &model.obs_set_elem_id);
    emit_form_table(out, "obsSetElemForms", &model.obs_set_elem_forms.rendered);
}

fn emit_tau_slot_expr_table(
    out: &mut String,
    id_name: &str,
    expr_name: &str,
    col_ty: &str,
    ids: &[Vec<usize>],
    exprs: &[String],
    include: impl Fn(usize, usize) -> bool,
) {
    writeln!(out, "def {id_name} (t : Fin TauCount) (j : Fin {col_ty}) : Nat :=\n  match t.val, j.val with").unwrap();
    for (t_idx, row) in ids.iter().enumerate() {
        for (j, &eid) in row.iter().enumerate() {
            if include(t_idx, j) && eid != 0 {
                writeln!(out, "  | {t_idx}, {j} => {eid}").unwrap();
            }
        }
    }
    out.push_str("  | _, _ => 0\n");
    emit_expr_table(out, expr_name, exprs);
}

fn emit_mono_guard_vec(out: &mut String, name: &str, count_ty: &str, guards: &[SymMonoGuardDesc]) {
    writeln!(out, "def {name} (i : Fin {count_ty}) : SymMonoGuard SCount :=\n  match i.val with").unwrap();
    for (idx, g) in guards.iter().enumerate() {
        if *g != SymMonoGuardDesc::Truth {
            writeln!(out, "  | {idx} => {}", fmt_sym_mono_guard(g)).unwrap();
        }
    }
    out.push_str("  | _ => .truth\n");
}

fn emit_nat_vec(out: &mut String, name: &str, count_ty: &str, vals: &[usize]) {
    writeln!(out, "def {name} (i : Fin {count_ty}) : Nat :=\n  match i.val with").unwrap();
    for (idx, &v) in vals.iter().enumerate() {
        if v != 0 {
            writeln!(out, "  | {idx} => {v}").unwrap();
        }
    }
    out.push_str("  | _ => 0\n");
}

fn emit_form_table(out: &mut String, name: &str, forms: &[String]) {
    writeln!(out, "def {name} (id : Nat) : EquivRule.Form GroupCount ExtVar :=\n  match id with").unwrap();
    for (idx, f) in forms.iter().enumerate() {
        writeln!(out, "  | {idx} => {f}").unwrap();
    }
    out.push_str("  | _ => Form.truth true\n");
}

fn emit_expr_table(out: &mut String, name: &str, exprs: &[String]) {
    writeln!(out, "def {name} (id : Nat) : EquivRule.Expr GroupCount ExtVar :=\n  match id with").unwrap();
    for (idx, e) in exprs.iter().enumerate() {
        writeln!(out, "  | {idx} => {e}").unwrap();
    }
    out.push_str("  | _ => Expr.err\n");
}

fn emit_set_pred_table(out: &mut String, name: &str, preds: &[String]) {
    writeln!(out, "def {name} (id : Nat) : EquivRule.SetPred GroupCount ExtVar :=\n  match id with").unwrap();
    for (idx, p) in preds.iter().enumerate() {
        writeln!(out, "  | {idx} => {p}").unwrap();
    }
    out.push_str("  | _ => SetPred.enum []\n");
}

fn emit_sort_safety_section(out: &mut String, groups: &[GroupInfo], var_sorts: &[SortTy], ctx: &LowerCtx<'_>, model: &ComposedModel) {
    sym_out::write_sort_defs(out, groups, var_sorts, &ctx.atoms);

    out.push_str("def setElemSort (l : Fin SCount) : SortTy GroupCount :=\n  match l.val with\n");
    for (idx, s) in model.set_elem_sorts.iter().enumerate() {
        if *s != SortTy::AnyKeyFree {
            writeln!(out, "  | {idx} => {}", s.to_lean()).unwrap();
        }
    }
    out.push_str("  | _ => SortTy.anyKeyFree\n");

    out.push_str("def actWitnessSorts (a : Fin ActCount) : List (SortTy GroupCount) :=\n  match a.val with\n");
    for (idx, ws) in model.act_witness_sorts.iter().enumerate() {
        if !ws.is_empty() {
            let rendered: Vec<String> = ws.iter().map(SortTy::to_lean).collect();
            writeln!(out, "  | {idx} => [{}]", rendered.join(", ")).unwrap();
        }
    }
    out.push_str("  | _ => []\n");

    out.push_str(
        "theorem sorts_valid :\n\
         \x20 checkConfluenceSymModelSorts groupIsInt atomPos varSort consts slotSpec setInfo actInfo\n\
         \x20   setElemSort actWitnessSorts initForm obsForm initObsForm constraintForm actionConstraintForm actionObsForm\n\
         \x20   actFormId actForms actMonoGuard tauGuardId tauGuardForms tauMonoGuard tauCondId tauCondForms\n\
         \x20   tauDataId tauDataExprs tauNatId tauNatExprs tauSetAddId tauSetAddExprs tauSetOtherId tauSetOtherExprs\n\
         \x20   monoExprs monoForms monoSetPreds obsSetElemId obsSetElemForms = true := by decide\n\
         #print axioms sorts_valid\n",
    );
}

fn emit_model_and_obligations(out: &mut String, var_count: usize) {
    writeln!(
        out,
        "theorem generators_valid : generatorsValid consts generators = true := by decide\n\
         theorem generated_subgroup_sound :\n\
         \x20 ∀ p, GeneratedMem generators p → fixesConsts consts p = true :=\n\
         \x20 fun _ hp => generatedMem_fixesConsts generators_valid hp\n\
         theorem infos_unique :\n\
         \x20 (infoUnique phaseInfo && infoUnique dataInfo && infoUnique natInfo && infoUnique setInfo && infoUnique actInfo) = true := by decide\n\
         theorem slots_sort_complete :\n\
         \x20 (infoAllSortKeys phaseInfo && infoAllSortKeys dataInfo && infoAllSortKeys natInfo && infoAllSortKeys setInfo) = true := by decide\n\
         theorem phase_slots_valid : phaseSlotsValidOk slotSpec phaseAtomId = true := by decide\n\
         theorem action_forms_stutter_ok :\n\
         \x20 (formStutterTrue actionConstraintForm && formStutterTrue actionObsForm) = true := by decide\n\
         theorem gens_equiv :\n\
         \x20 allGensEquiv slotSpec generators phaseInfo dataInfo natInfo setInfo actInfo varLayout phaseAtomId\n\
         \x20   actWitnessArity actFormId actMonoGuard tauGuardId tauMonoGuard tauCondId\n\
         \x20   tauDataId tauNatId tauSetAddId tauSetOtherId obsSetElemId = true := by decide\n\
         variable {{A : Type}} [HasNatAtom A] (sem : Semantics A)\n\
         def model : ConfluenceSymRule.Model GroupCount groupSizes {var_count} A consts PCount PhaseCount DCount NCount SCount ActCount TauCount where\n\
         \x20 spec := slotSpec\n\
         \x20 ops := sem\n\
         \x20 gens := generators\n\
         \x20 phaseInfo := phaseInfo\n\
         \x20 dataInfo := dataInfo\n\
         \x20 natInfo := natInfo\n\
         \x20 setInfo := setInfo\n\
         \x20 actInfo := actInfo\n\
         \x20 varLayout := varLayout\n\
         \x20 phaseAtomId := phaseAtomId\n\
         \x20 initForm := initForm\n\
         \x20 obsForm := obsForm\n\
         \x20 initObsForm := initObsForm\n\
         \x20 constraintForm := constraintForm\n\
         \x20 actionConstraintForm := actionConstraintForm\n\
         \x20 actionObsForm := actionObsForm\n\
         \x20 actWitnessArity := actWitnessArity\n\
         \x20 actFormId := actFormId\n\
         \x20 actForms := actForms\n\
         \x20 actMonoGuard := actMonoGuard\n\
         \x20 tauGuardId := tauGuardId\n\
         \x20 tauGuardForms := tauGuardForms\n\
         \x20 tauMonoGuard := tauMonoGuard\n\
         \x20 tauCondId := tauCondId\n\
         \x20 tauCondForms := tauCondForms\n\
         \x20 tauDataId := tauDataId\n\
         \x20 tauDataExprs := tauDataExprs\n\
         \x20 tauNatId := tauNatId\n\
         \x20 tauNatExprs := tauNatExprs\n\
         \x20 tauSetAddId := tauSetAddId\n\
         \x20 tauSetAddExprs := tauSetAddExprs\n\
         \x20 tauSetOtherId := tauSetOtherId\n\
         \x20 tauSetOtherExprs := tauSetOtherExprs\n\
         \x20 monoExprs := monoExprs\n\
         \x20 monoForms := monoForms\n\
         \x20 monoSetPreds := monoSetPreds\n\
         \x20 obsSetElemId := obsSetElemId\n\
         \x20 obsSetElemForms := obsSetElemForms\n\
         \x20 gensValid := generators_valid\n\
         \x20 infosUnique := infos_unique\n\
         \x20 slotsSortComplete := slots_sort_complete\n\
         \x20 phaseSlotsValid := phase_slots_valid\n\
         \x20 actionFormsStutterOk := action_forms_stutter_ok\n\
         \x20 gensEquiv := gens_equiv"
    )
    .unwrap();
}

const COMPOSED_CONFLUENCE_THEOREM_TAIL: &str = "\
def before := (model sem).concrete
def quotient := (model sem).quotient
def project := (model sem).project
def tauAll := (model sem).tauAll
def tauPrio := (model sem).tauPrio
def measure := (model sem).measure
def tauAllQ := (model sem).tauAllQ
def tauPrioQ (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount) :=
  (model sem).tauPrioQ rep
def measureQ := (model sem).measureQ
def after (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount) :=
  (model sem).reduced rep
theorem symmetry_certificate : Certificate (before sem) (quotient sem) (project sem) :=
  (model sem).symmetry_certificate
theorem certificate : ConfluenceCert (before sem) (tauAll sem) (tauPrio sem) (measure sem) :=
  (model sem).confluence_certificate
theorem quotient_confluence_certificate
  (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount)
  (hRep : ∀ q, project sem (rep q) = q) :
  ConfluenceCert (quotient sem) (tauAllQ sem) (tauPrioQ sem rep) (measureQ sem) :=
  (model sem).quotient_confluence_certificate rep hRep
theorem optimization_correct
  (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount)
  (hRep : ∀ q, project sem (rep q) = q) :
  (∀ s, Reachable (before sem) s → (before sem).safe s) ↔
  (∀ q, Reachable (after sem rep) q → (after sem rep).safe q) :=
  (model sem).optimization_correct rep hRep
theorem specification_correct
  (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount)
  (hRep : ∀ q, project sem (rep q) = q) :
  (∀ s, Reachable (withStuttering (before sem)) s → (before sem).safe s) ↔
  (∀ q, Reachable (withStuttering (after sem rep)) q → (after sem rep).safe q) :=
  (model sem).specification_correct rep hRep
theorem counterexample_lifts
  (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount)
  (hRep : ∀ q, project sem (rep q) = q)
  {q : Quotient (model sem).orbitQuotient.setoid}
  (hr : Reachable (after sem rep) q) (bad : ¬ (after sem rep).safe q) :
  ∃ s, Reachable (before sem) s ∧ project sem s = q ∧ ¬ (before sem).safe s :=
  (model sem).counterexample_lifts rep hRep hr bad
theorem deadlock_preserved
  (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount)
  (hRep : ∀ q, project sem (rep q) = q) :
  (∃ s, Reachable (before sem) s ∧ ¬ ∃ t, (before sem).next s t) ↔
  (∃ q, Reachable (after sem rep) q ∧ ¬ ∃ r, (after sem rep).next q r) :=
  (model sem).deadlock_preserved rep hRep
theorem orbit_key_equivalent (s t : SlotState groupSizes A PCount PhaseCount DCount NCount SCount) :
  project sem s = project sem t ↔ (model sem).SlotOrbit s t :=
  (model sem).orbit_key_equivalent s t
";

const COMPOSED_CONSTRAINED_THEOREM_TAIL: &str = "\
def constrainedBefore := (model sem).constrainedConcrete
def constrainedQuotient := (model sem).constrainedQuotient
def constrainedAfter (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount) :=
  (model sem).constrainedReduced rep
theorem symmetry_constrained_certificate :
  ConstrainedCertificate (constrainedBefore sem) (constrainedQuotient sem) (project sem) :=
  (model sem).symmetry_constrained_certificate
theorem constrained_certificate :
  ConstrainedConfluenceCert (constrainedBefore sem) (tauAll sem) (tauPrio sem) (measure sem) :=
  (model sem).constrained_confluence_certificate
theorem constrained_optimization_correct
  (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount)
  (hRep : ∀ q, project sem (rep q) = q) :
  ConstrainedSafe (constrainedBefore sem) ↔ ConstrainedSafe (constrainedAfter sem rep) :=
  (model sem).constrained_optimization_correct rep hRep
theorem constrained_init_counterexample_lifts
  (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount)
  {q : Quotient (model sem).orbitQuotient.setoid}
  (hq : (constrainedAfter sem rep).initial q)
  (bad : ¬ ((constrainedAfter sem rep).safe q ∧ (constrainedAfter sem rep).initSafe q)) :
  ∃ s, (constrainedBefore sem).initial s ∧ project sem s = q ∧
    ¬ ((constrainedBefore sem).safe s ∧ (constrainedBefore sem).initSafe s) :=
  (model sem).constrained_init_counterexample_lifts rep hq bad
theorem constrained_step_counterexample_lifts
  (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount)
  (hRep : ∀ q, project sem (rep q) = q)
  {q r : Quotient (model sem).orbitQuotient.setoid}
  (hq : AdmittedReachable (constrainedAfter sem rep) q)
  (hqr : (constrainedAfter sem rep).next q r)
  (bad : ¬ ((constrainedAfter sem rep).safe r ∧ (constrainedAfter sem rep).actionSafe q r)) :
  ∃ s t, AdmittedReachable (constrainedBefore sem) s ∧ (constrainedBefore sem).next s t ∧
    project sem s = q ∧ project sem t = r ∧
    ¬ ((constrainedBefore sem).safe t ∧ (constrainedBefore sem).actionSafe s t) :=
  (model sem).constrained_step_counterexample_lifts rep hRep hq hqr bad
theorem admitted_deadlock_preserved
  (rep : Quotient (model sem).orbitQuotient.setoid → SlotState groupSizes A PCount PhaseCount DCount NCount SCount)
  (hRep : ∀ q, project sem (rep q) = q) :
  (∃ s, AdmittedReachable (constrainedBefore sem) s ∧ ¬ ∃ t, (constrainedBefore sem).next s t) ↔
  (∃ q, AdmittedReachable (constrainedAfter sem rep) q ∧ ¬ ∃ r, (constrainedAfter sem rep).next q r) :=
  (model sem).admitted_deadlock_preserved rep hRep
";

const COMPOSED_CONSTRAINED_AXIOMS: [&str; 6] = [
    "symmetry_constrained_certificate",
    "constrained_certificate",
    "constrained_optimization_correct",
    "constrained_init_counterexample_lifts",
    "constrained_step_counterexample_lifts",
    "admitted_deadlock_preserved",
];
