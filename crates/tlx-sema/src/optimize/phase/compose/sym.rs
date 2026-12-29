//! Sequential symmetry composition (`GeneratedSequentialSymmetry`) composing
//! `DerivedState? -> Erasure? -> PhaseField? -> OrbitQuotient` via
//! `TlxOptimization.compose` / `TlxOptimization.composeConstrained`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::Arc;

use tlx_front::cfg::Config;

use crate::{hir::*, optimize::lean::literal, Program};

use super::super::{
    branches_positioned, branches_with_if_positioned,
    cert::CONSTRAINED_AXIOMS,
    derived::{CoreCoord, DerivedPlan},
    domain::Domains,
    equiv_sym::{
        collect_const_bindings, fold_form_conj,
        ir::{FormId, RuleExpr, RuleForm, RuleIr, RuleVar},
        lower::LowerCtx,
        output as equiv_out,
        sort_check::{self, SortTy},
        validate_typed_groups, ConstOracle, GroupInfo, GroupMask, MovedKeys,
    },
    erasure::{emit::Emitter as ErasureEmitter, record_fields::simplify_pure_const_with, ErasurePlan},
    expr_alpha_eq,
    liveness::{
        control_candidates, derive_analysis,
        sym::{
            extract_custom_sentinels_for_masked_vars,
            lower::{prepare_field_sym_stage, PreparedFieldSymStage},
        },
        Analysis, Slot,
    },
    spec::{CertifiedSymmetry, ProofCertKind, ScalarsetLayout, SymGroup, SymGroupKind},
    sym_norm::{desugar_except_at, SymNormalizer},
    sym_totality, Branch, CheckSpec, OpenCert,
};
use super::emit::{
    write_cert_footer, write_derived_model_body, write_derived_stage_namespace, DerivedModelSpec, FIELD_INIT_IFF_CURRIED,
    FIELD_INIT_IFF_PROD,
};
use super::{
    branches_to_expr, build_composed_view_parts, derived_deps_disjoint_from_field, infer_residual_domains, run_derived_stage,
    run_erasure_stage, ComposedViewParts, ResidualStageState,
};

/// Certify a sequential composition of `DerivedState`, `Erasure`, and/or
/// `PhaseField` followed by `OrbitQuotient` for the exact `installed_view`.
#[allow(clippy::too_many_arguments)]
pub(in crate::optimize::phase) fn symmetry_sequential_projection_certificate_with_typed_groups_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    installed_view: &Expr,
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    if !super::super::cfg_constants_supported(program, cfg) {
        return None;
    }
    let (groups, all_keys) = validate_typed_groups(groups)?;
    let const_bindings = collect_const_bindings(program, cfg)?;
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    norm.install_int_source_defs(&groups, &const_bindings, oracle)?;
    let const_info = sym_totality::collect_const_info(program, cfg);

    let init_norm = simplify_pure_const_with(&norm.normalize(init)?, &const_info);
    let next_norm = simplify_pure_const_with(&norm.normalize(next)?, &const_info);
    let owned_spec0 = spec.try_map(|e| norm.normalize(e).map(|x| simplify_pure_const_with(&x, &const_info)))?;
    let init_desugared = desugar_except_at(&init_norm)?;
    let next_desugared = desugar_except_at(&next_norm)?;
    let owned_spec0 = owned_spec0.as_spec().try_map(desugar_except_at)?;
    let norm_spec0 = owned_spec0.as_spec();

    let init_pos0 = branches_with_if_positioned(&init_desugared).or_else(|| branches_positioned(&init_desugared))?;
    let step_pos0 = branches_with_if_positioned(&next_desugared).or_else(|| branches_positioned(&next_desugared))?;
    let initial0: Vec<Branch> = init_pos0.iter().map(|(b, _)| b.clone()).collect();
    let steps0: Vec<Branch> = step_pos0.iter().map(|(b, _)| b.clone()).collect();
    if initial0.is_empty() || steps0.is_empty() {
        return None;
    }

    let empty_keys = MovedKeys::default();
    let avoid_keys = all_keys.all_names();
    let tot0 = sym_totality::TotalityChecker::with_const_info(
        program,
        &[],
        &empty_keys,
        const_info.clone(),
        &init_desugared,
        &next_desugared,
        None,
    );
    if spec.is_constrained() && !super::super::erasure::constrained_observations_total(&tot0, norm_spec0) {
        return None;
    }

    let state0 = ResidualStageState { init: initial0, steps: steps0, step_pos: step_pos0, spec: owned_spec0, excluded: BTreeSet::new() };

    // Stage 1: DerivedState via shared residual stage runner.
    // Try certifying with `DerivedState` active first; if `installed_view` does
    // not match (e.g. `sequential_projection_with_spec_avoiding_keys` dropped a
    // non-unlocking constant `DerivedState`), retry Stages 2 & 3 on `state0`.
    let (derived_plan, state1) = run_derived_stage(program, &state0, &const_info, norm.opaque_vars_cache(), &tot0, &avoid_keys);
    let attempts: Vec<(Option<&DerivedPlan>, &ResidualStageState)> =
        if derived_plan.is_some() { vec![(derived_plan.as_ref(), &state1), (None, &state0)] } else { vec![(None, &state0)] };
    for (dp_opt, st1) in attempts {
        let (erasure_plan, state2) = run_erasure_stage(
            program,
            st1,
            &const_info,
            norm.opaque_vars_cache(),
            &tot0,
            dp_opt.is_some(),
            &avoid_keys,
            init.span,
            next.span,
        );
        let spec2 = state2.spec.as_spec();

        // Run symmetry TotalityChecker on the innermost residual spec `state2`.
        let res_init_expr = branches_to_expr(&state2.init, init.span);
        let res_next_expr = branches_to_expr(&state2.steps, next.span);
        let sym_totality = sym_totality::TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
            program,
            &groups,
            &all_keys,
            const_info.clone(),
            &res_init_expr,
            &res_next_expr,
            None,
            norm.rec_ops.clone(),
            None,
            oracle,
        );
        let excluded_vec: Vec<VarId> = state2.excluded.iter().copied().collect();
        if !sym_totality.check_all_retained_with_spec(&res_init_expr, &res_next_expr, spec2, &excluded_vec) {
            continue;
        }
        let retained_vars: Vec<VarId> = (0..program.vars.len()).map(|i| VarId(i as u32)).filter(|v| !state2.excluded.contains(v)).collect();
        let has_int = groups.iter().any(|g| g.kind == SymGroupKind::Int);
        let var_layouts: Option<Vec<ScalarsetLayout>> = if has_int {
            let Some(layouts) = sym_totality.extract_var_layouts_for_retained(&retained_vars) else {
                continue;
            };
            Some(layouts)
        } else {
            None
        };

        // Try matching `installed_view` with `PhaseField` active first.
        let domains_opt = infer_residual_domains(program, cfg, &state2);
        if let Some(ref domains) = domains_opt {
            if let Some((analysis, sentinels)) = find_matching_composed_field(
                program,
                domains,
                &state2.init,
                &state2.step_pos,
                spec2,
                &avoid_keys,
                &all_keys.int,
                dp_opt,
                erasure_plan.as_ref(),
                installed_view,
                init.span,
            ) {
                if dp_opt.is_none() && erasure_plan.is_none() {
                    // Handled by standalone `FieldSymmetry`.
                    continue;
                }
                let Some(field_sym) = prepare_field_sym_stage(
                    program,
                    &groups,
                    &all_keys,
                    &const_bindings,
                    &sym_totality,
                    &analysis,
                    &sentinels,
                    &state2.init,
                    &state2.steps,
                    spec2,
                    init,
                    oracle,
                    var_layouts.as_deref(),
                ) else {
                    continue;
                };
                let Some(open) = emit_field_sym_composed(
                    program,
                    dp_opt,
                    erasure_plan.as_ref().map(|ep| (ep, st1.init.as_slice(), st1.steps.as_slice())),
                    norm.opaque_vars_cache(),
                    &field_sym,
                ) else {
                    continue;
                };
                let certificate = norm.attach_const_subst(open)?;
                return Some(CertifiedSymmetry { kind: ProofCertKind::SequentialSymmetry, certificate, var_layouts });
            }
        }

        // Otherwise check `DerivedState (+ Erasure?) + OrbitQuotient` without `PhaseField`.
        let Some(dp) = dp_opt else {
            continue;
        };
        let parts = build_composed_view_parts(program, Some(dp), erasure_plan.as_ref(), None, init.span);
        if !expr_alpha_eq(&parts.view, installed_view) {
            continue;
        }
        let Some(open) = emit_equiv_sym_composed(
            program,
            &groups,
            &all_keys,
            &const_bindings,
            &sym_totality,
            dp,
            erasure_plan.as_ref().map(|ep| (ep, st1.init.as_slice(), st1.steps.as_slice())),
            norm.opaque_vars_cache(),
            &state2.init,
            &state2.steps,
            spec2,
            init,
            oracle,
            var_layouts.as_deref(),
        ) else {
            continue;
        };
        let certificate = norm.attach_const_subst(open)?;
        return Some(CertifiedSymmetry { kind: ProofCertKind::SequentialSymmetry, certificate, var_layouts });
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn find_matching_composed_field<'a>(
    program: &Program,
    domains: &'a Domains,
    initial: &[Branch],
    step_pos: &[(Branch, Vec<usize>)],
    spec: CheckSpec<'_>,
    avoid_keys: &BTreeSet<Arc<str>>,
    avoid_ints: &BTreeSet<i32>,
    derived: Option<&DerivedPlan>,
    erasure: Option<&ErasurePlan>,
    installed_view: &Expr,
    span: Span,
) -> Option<(Analysis<'a>, BTreeMap<Slot, Expr>)> {
    let ExprKind::Tuple(inst_items) = &*installed_view.kind else { return None };
    let ak_opt = (!avoid_keys.is_empty()).then_some(avoid_keys);
    let ai_opt = (!avoid_ints.is_empty()).then_some(avoid_ints);
    for (control, phases, keys) in control_candidates(domains, span) {
        let Some(a) = derive_analysis(domains, control, phases, keys, (initial, step_pos), spec) else {
            continue;
        };
        if let Some(dp) = derived {
            if !derived_deps_disjoint_from_field(dp, &a) {
                continue;
            }
        }
        let Some((masked, f_labels)) = a.view_masked_vars(program, initial, ak_opt, ai_opt) else {
            continue;
        };
        let parts = build_composed_view_parts(program, derived, erasure, Some((&masked, &f_labels)), span);
        if expr_alpha_eq(&parts.view, installed_view) {
            return Some((a, BTreeMap::new()));
        }
        if let Some(sentinels) = match_composed_custom_sentinels(&a, &parts, inst_items) {
            return Some((a, sentinels));
        }
    }
    None
}

fn match_composed_custom_sentinels(a: &Analysis<'_>, parts: &ComposedViewParts, inst_items: &[Expr]) -> Option<BTreeMap<Slot, Expr>> {
    if inst_items.len() != parts.retained_order.len() {
        return None;
    }
    let mut installed_masked = BTreeMap::new();
    for (&vid, inst_e) in parts.retained_order.iter().zip(inst_items) {
        if parts.masked_by_var.contains_key(&vid) {
            installed_masked.insert(vid, inst_e.clone());
        } else if !expr_alpha_eq(parts.expected_by_var.get(&vid)?, inst_e) {
            return None;
        }
    }
    extract_custom_sentinels_for_masked_vars(a, &parts.masked_by_var, &installed_masked)
}

/// Emit `GeneratedSequentialSymmetry` wrapping `FieldSymRule` with `ErasureRule`
/// and/or `DerivedStateRule`.
#[allow(clippy::too_many_arguments)]
fn emit_field_sym_composed(
    program: &Program,
    derived: Option<&DerivedPlan>,
    erasure: Option<(&ErasurePlan, &[Branch], &[Branch])>,
    opaque_vars: &std::collections::HashMap<DefId, Option<BTreeSet<VarId>>>,
    field_sym: &PreparedFieldSymStage,
) -> Option<OpenCert> {
    if let Some(dp) = derived {
        // For `DerivedState` wrapping `FieldSymRule` (concrete `EquivRule.Val` state),
        // currently require zero core/kmap dependencies (constant derived slots such as
        // `recorder.nTimeout = 0` or constant config maps) so `Fin.elim0` discharges
        // the frame obligations with zero extra premises.
        if !dp.core_coords.is_empty() || !dp.kmap_vars.is_empty() {
            return None;
        }
    }
    let constrained = field_sym.constrained;
    let has_derived = derived.is_some();
    let has_erasure = erasure.is_some();

    let mut out = String::new();
    if has_derived {
        out.push_str(include_str!("../../PipelineCertificate.lean"));
        out.push_str(include_str!("../../DerivedStateCertificate.lean"));
    }
    if has_erasure {
        out.push_str(include_str!("../../ErasureCertificate.lean"));
    }
    out.push_str(include_str!("../../FieldCertificate.lean"));
    out.push_str(include_str!("../../EquivSymCertificate.lean"));
    out.push_str(include_str!("../../OrbitQuotient.lean"));
    out.push_str(include_str!("../../FieldSymCertificate.lean"));

    out.push_str("\nnamespace TlxOptimization.GeneratedSequentialSymmetry\nopen TlxOptimization");
    if has_derived {
        out.push_str(" PipelineRule DerivedStateRule");
    }
    if has_erasure {
        out.push_str(" ErasureRule");
    }
    out.push_str(
        " FieldRule EquivRule FieldSymRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n\
         set_option maxHeartbeats 0\n\
         namespace FieldSymStage\n",
    );
    out.push_str(&field_sym.body);
    out.push_str("end FieldSymStage\n");

    let mut branch_to_orig = field_sym.case_branches.clone();
    while branch_to_orig.len() < field_sym.branch_count {
        branch_to_orig.push(0);
    }
    let step_pfx = if let Some(dp) = derived {
        write_derived_stage_namespace(&mut out, program, dp, field_sym.branch_count, field_sym.branch_count, &branch_to_orig)
    } else {
        "DerivedStage."
    };

    let mut erasure_meta: Option<(usize, Vec<String>, Vec<String>, Vec<String>)> = None;
    if let Some((ep, e_init, e_steps)) = erasure {
        let mut em = ErasureEmitter::new(program, &ep.omitted_whole, &ep.partial, &ep.schemas, opaque_vars);
        if em.slots.is_empty() {
            return None;
        }
        let ip: Vec<(String, String)> = e_init.iter().map(|b| em.branch(b, false)).collect::<Option<_>>()?;
        let sp: Vec<(String, String)> = e_steps.iter().map(|b| em.branch(b, true)).collect::<Option<_>>()?;
        let init_upds: Vec<String> = ip.into_iter().map(|(_, u)| u).collect();
        let step_upds: Vec<String> = sp.into_iter().map(|(_, u)| u).collect();
        erasure_meta = Some((em.slots.len(), em.atoms, init_upds, step_upds));
    }

    out.push_str(
        "abbrev FState (A : Type) [HasNatAtom A] :=\n\
         \x20 FieldRule.State (FieldSymStage.CoreVar → Val FieldSymStage.groupSizes A)\n\
         \x20   (KeyElem FieldSymStage.groupSizes FieldSymStage.FixedCount FieldSymStage.keyMask)\n\
         \x20   (Fin FieldSymStage.PhaseCount) (Fin FieldSymStage.FieldCount) (Val FieldSymStage.groupSizes A)\n\
         abbrev FWitness (A : Type) [HasNatAtom A] :=\n\
         \x20 KeyElem FieldSymStage.groupSizes FieldSymStage.FixedCount FieldSymStage.keyMask × List (Val FieldSymStage.groupSizes A)\n",
    );

    if let Some((hcount, ref atoms, _, _)) = erasure_meta {
        writeln!(out, "abbrev HiddenCount : Nat := {hcount}").unwrap();
        for (i, a) in atoms.iter().enumerate() {
            writeln!(out, "def erasureAtom{i}HIR : String := {}", literal(a)).unwrap();
        }
    }

    // Semantics structure bundling `FieldSymStage.Semantics A` plus abstract
    // hidden/derived value evaluators.
    out.push_str("structure Semantics (A K V : Type) [HasNatAtom A] where\n  sym : FieldSymStage.Semantics A\n");
    if has_derived {
        out.push_str(
            "  defaultVal : V\n\
             \x20 defaultKey : K\n\
             \x20 evalScalar : Fin DerivedStage.SCount → (Fin DerivedStage.CoreCount → V) → (Fin DerivedStage.KMapCount → K → V) → V\n\
             \x20 evalMap : Fin DerivedStage.MCount → (Fin DerivedStage.CoreCount → V) → (Fin DerivedStage.KMapCount → K → V) → K → V\n",
        );
    }
    if has_erasure {
        out.push_str(
            "  value : Nat → FState A → V\n\
             \x20 initExpr : Nat → FState A → FWitness A → V\n\
             \x20 updateExpr : Nat → FState A → FState A → FWitness A → (Fin HiddenCount → V) → V\n\
             \x20 number : Int → V\n\
             \x20 string : String → V\n\
             \x20 boolean : Bool → V\n",
        );
    }
    let params = "{A K V : Type} [HasNatAtom A] (sem : Semantics A K V)";
    writeln!(out, "variable {params}").unwrap();
    out.push_str("def fm := FieldSymStage.model sem.sym\n");

    if let Some((_, _, ref init_upds, ref step_upds)) = erasure_meta {
        writeln!(
            out,
            "def erasureSeed {params} (c : FState A) (choice : Fin FieldSymStage.BranchCount × FWitness A) : Fin HiddenCount → V :=\n  match choice.1.val with"
        )
        .unwrap();
        for (i, u) in init_upds.iter().enumerate() {
            writeln!(out, "  | {i} => {u}").unwrap();
        }
        out.push_str("  | _ => fun _ => sem.boolean false\n");
        writeln!(
            out,
            "def erasureUpdate {params} (c d : FState A) (choice : Fin FieldSymStage.BranchCount × FWitness A) (h : Fin HiddenCount → V) : Fin HiddenCount → V :=\n  match choice.1.val with"
        )
        .unwrap();
        for (ci, &orig_b) in field_sym.case_branches.iter().enumerate() {
            writeln!(out, "  | {ci} => {}", step_upds[orig_b]).unwrap();
        }
        out.push_str("  | _ => fun _ => sem.boolean false\n");
        out.push_str(
            "def erasureModel : ErasureRule.Model (FState A) (Fin HiddenCount → V) (Fin FieldSymStage.BranchCount × FWitness A) where\n\
             \x20 initial := fun f w => (fm sem).fieldModel.initial f.1 w.1 w.2 ∧ f = (fm sem).fieldModel.seed f.1 w.1 w.2\n\
             \x20 seed := erasureSeed sem\n\
             \x20 step := fun f f' w => (fm sem).fieldModel.enabled f f'.1 w.1 w.2 ∧ f' = (fm sem).fieldModel.advance f f'.1 w.1 w.2\n\
             \x20 update := erasureUpdate sem\n\
             \x20 observe := fun f => (fm sem).concrete.safe f\n",
        );
        if constrained {
            out.push_str(
                "  initObserve := fun f => (fm sem).constrainedConcrete.initSafe f\n\
                 \x20 constraint := fun f => (fm sem).constrainedConcrete.constraint f\n\
                 \x20 actionConstraint := fun f f' => (fm sem).constrainedConcrete.actionConstraint f f'\n\
                 \x20 actionObserve := fun f f' => (fm sem).constrainedConcrete.actionSafe f f'\n",
            );
        }
        writeln!(
            out,
            "theorem erasure_to_fieldsym_cert :\n\
             \x20 Certificate (erasureModel sem).reduced (fm sem).concrete id :=\n\
             \x20 iffCertificate\n\
             \x20   ({FIELD_INIT_IFF_PROD}) (fun _ _ => Prod.exists) (fun _ => Iff.rfl)\n\
             abbrev erasureSymProject (s : FState A × (Fin HiddenCount → V)) := (fm sem).project (id ((erasureModel sem).project s))\n\
             theorem erasure_sym_cert :\n\
             \x20 Certificate (erasureModel sem).concrete (fm sem).reduced (erasureSymProject sem) := by\n\
             \x20 let c := compose (erasureModel sem).certificate (compose (erasure_to_fieldsym_cert sem) (fm sem).certificate)\n\
             \x20 exact c"
        )
        .unwrap();
        if constrained {
            writeln!(
                out,
                "theorem erasure_to_fieldsym_constrained_cert :\n\
                 \x20 ConstrainedCertificate (erasureModel sem).constrainedReduced (fm sem).constrainedConcrete id :=\n\
                 \x20 iffConstrainedCertificate\n\
                 \x20   ({FIELD_INIT_IFF_PROD}) (fun _ _ => Prod.exists) (fun _ => Iff.rfl)\n\
                 \x20   (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)\n\
                 theorem erasure_sym_constrained_cert :\n\
                 \x20 ConstrainedCertificate (erasureModel sem).constrainedConcrete (fm sem).constrainedReduced (erasureSymProject sem) := by\n\
                 \x20 let c := composeConstrained (erasureModel sem).constrained_certificate\n\
                 \x20   (composeConstrained (erasure_to_fieldsym_constrained_cert sem) (fm sem).constrained_certificate)\n\
                 \x20 exact c"
            )
            .unwrap();
        }
    }

    if !has_derived {
        // Erasure + FieldSym
        out.push_str(
            "def before := (erasureModel sem).concrete\n\
             def after := (fm sem).reduced\n\
             abbrev project := erasureSymProject sem\n\
             theorem certificate : Certificate (before sem) (after sem) (project sem) := erasure_sym_cert sem\n",
        );
        if constrained {
            out.push_str(
                "def constrainedBefore := (erasureModel sem).constrainedConcrete\n\
                 def constrainedAfter := (fm sem).constrainedReduced\n\
                 theorem constrained_certificate :\n\
                 \x20 ConstrainedCertificate (constrainedBefore sem) (constrainedAfter sem) (project sem) :=\n\
                 \x20 erasure_sym_constrained_cert sem\n",
            );
        }
        let mut decls = String::new();
        write_cert_footer(&mut decls, "FState A × (Fin HiddenCount → V)", constrained, false);
        let axioms: &[&str] = if constrained { &CONSTRAINED_AXIOMS } else { &[] };
        return Some(OpenCert::derived(out, &decls, axioms, "GeneratedSequentialSymmetry", constrained));
    }

    // DerivedState wrapping either `erasureModel` or `fm` directly!
    let (core_ty, core_init, core_step, ds_sys, ds_after, ds_proj, ds_cert, ds_csys, ds_cafter, ds_ccert, init_iff, step_iff) =
        if has_erasure {
            (
                "FState A × (Fin HiddenCount → V)",
                "((fm sem).fieldModel.initial c.1.1 ib w ∧ c.1 = (fm sem).fieldModel.seed c.1.1 ib w) ∧ c.2 = erasureSeed sem c.1 (ib, w)",
                "((fm sem).fieldModel.enabled c.1 d.1.1 sb w ∧ d.1 = (fm sem).fieldModel.advance c.1 d.1.1 sb w) ∧ d.2 = erasureUpdate sem c.1 d.1 (sb, w) c.2",
                "(erasureModel sem).concrete",
                "(fm sem).reduced",
                "erasureSymProject sem",
                "erasure_sym_cert sem",
                "(erasureModel sem).constrainedConcrete",
                "(fm sem).constrainedReduced",
                "erasure_sym_constrained_cert sem",
                "fun _ => ⟨fun ⟨ib, w, hi, hs⟩ => ⟨(ib, w), hi, hs⟩, fun ⟨⟨ib, w⟩, hi, hs⟩ => ⟨ib, w, hi, hs⟩⟩",
                "fun _ _ => ⟨fun ⟨sb, w, ⟨hs, hu⟩, _⟩ => ⟨(sb, w), hs, hu⟩, fun ⟨⟨sb, w⟩, hs, hu⟩ => ⟨sb, w, ⟨hs, hu⟩, ⟨fun idx _ => Fin.elim0 idx, fun idx _ _ _ => Fin.elim0 idx⟩⟩⟩",
            )
        } else {
            (
                "FState A",
                "(fm sem).fieldModel.initial c.1 ib w ∧ c = (fm sem).fieldModel.seed c.1 ib w",
                "(fm sem).fieldModel.enabled c d.1 sb w ∧ d = (fm sem).fieldModel.advance c d.1 sb w",
                "(fm sem).concrete",
                "(fm sem).reduced",
                "(fm sem).project",
                "(fm sem).certificate",
                "(fm sem).constrainedConcrete",
                "(fm sem).constrainedReduced",
                "(fm sem).constrained_certificate",
                FIELD_INIT_IFF_CURRIED,
                "fun _ _ => ⟨fun ⟨sb, w, ⟨he, ha⟩, _⟩ => ⟨sb, w, he, ha⟩, fun ⟨sb, w, he, ha⟩ => ⟨sb, w, ⟨he, ha⟩, ⟨fun idx _ => Fin.elim0 idx, fun idx _ _ _ => Fin.elim0 idx⟩⟩⟩",
            )
        };

    write_derived_model_body(
        &mut out,
        &DerivedModelSpec {
            step_pfx,
            core_state_ty: core_ty,
            key_ty: "K",
            val_ty: "V",
            witness_ty: "FWitness A",
            default_val: "sem.defaultVal",
            read_scalar: "fun _ idx => Fin.elim0 idx",
            read_kmap: "fun _ idx _ => Fin.elim0 idx",
            actor: "fun _ _ => sem.defaultKey",
            core_init_expr: core_init,
            core_step_expr: core_step,
            downstream_sys: ds_sys,
            downstream_after: ds_after,
            downstream_proj: ds_proj,
            downstream_cert: ds_cert,
            downstream_csys: ds_csys,
            downstream_cafter: ds_cafter,
            downstream_ccert: ds_ccert,
            init_iff_proof: init_iff,
            step_iff_proof: step_iff,
            constrained,
        },
    );
    let mut decls = String::new();
    write_cert_footer(&mut decls, "(derivedModel sem).DState", constrained, true);
    let axioms: &[&str] = if constrained { &CONSTRAINED_AXIOMS } else { &[] };
    Some(OpenCert::derived(out, &decls, axioms, "GeneratedSequentialSymmetry", constrained))
}

fn fold_or_lean(forms: &[String]) -> String {
    match forms.len() {
        0 => "Form.truth false".to_string(),
        1 => forms[0].clone(),
        _ => {
            let mut cur = forms.last().unwrap().clone();
            for f in forms[..forms.len() - 1].iter().rev() {
                cur = format!("(Form.disj {f} {cur})");
            }
            cur
        }
    }
}

fn write_fold_or_iff_proof(out: &mut String, name: &str, count: usize, fn_name: &str, form_name: &str, extra_args: &str) {
    writeln!(
        out,
        "theorem {name} {extra_args} :\n\
         \x20 (∃ i : Fin {count}, evalForm sem.sym s t emptyEnv ({fn_name} i)) ↔ evalForm sem.sym s t emptyEnv {form_name} := by\n\
         \x20 constructor"
    )
    .unwrap();
    out.push_str("  · rintro ⟨⟨i, hi⟩, h⟩\n    match i, hi, h with\n");
    for i in 0..count {
        let mut rhs = String::from("h");
        if i + 1 < count {
            rhs = format!("Or.inl {rhs}");
        }
        for _ in 0..i {
            rhs = format!("Or.inr ({rhs})");
        }
        writeln!(out, "    | {i}, _, h => exact {rhs}").unwrap();
    }
    writeln!(out, "    | _ + {count}, hlt, _ => exact absurd hlt (by omega)").unwrap();
    out.push_str("  · intro h\n");
    if count == 1 {
        out.push_str("    refine ⟨⟨0, by decide⟩, ?_⟩\n    exact h\n");
    } else {
        let mut indent = String::from("    ");
        for i in 0..count - 1 {
            writeln!(out, "{indent}rcases h with h | h").unwrap();
            writeln!(out, "{indent}· refine ⟨⟨{i}, by decide⟩, ?_⟩\n{indent}  exact h").unwrap();
            writeln!(out, "{indent}·").unwrap();
            indent.push_str("  ");
        }
        writeln!(out, "{indent}refine ⟨⟨{}, by decide⟩, ?_⟩\n{indent}exact h", count - 1).unwrap();
    }
}

/// Exact Rust mirror of `EquivRule.formPreservesVar` (`EquivSymCertificate.lean`):
/// returns `true` iff Lean's `by decide` will discharge `formPreservesVar v f = true`
/// on the lowered step branch formula.
fn ir_form_preserves_var(ir: &RuleIr, v: usize, fid: FormId) -> bool {
    match ir.form(fid) {
        RuleForm::Conj(a, b) => ir_form_preserves_var(ir, v, *a) || ir_form_preserves_var(ir, v, *b),
        RuleForm::Eq(a, b) => match (ir.expr(*a), ir.expr(*b)) {
            (RuleExpr::PrimeVar(RuleVar::State(u1)), RuleExpr::Var(RuleVar::State(u2)))
            | (RuleExpr::Var(RuleVar::State(u1)), RuleExpr::PrimeVar(RuleVar::State(u2))) => *u1 == v && *u2 == v,
            _ => false,
        },
        RuleForm::Some(_, body) => ir_form_preserves_var(ir, v, *body),
        _ => false,
    }
}

/// Emit `GeneratedSequentialSymmetry` for `DerivedState (+ Erasure?) -> EquivRule`
/// (no `PhaseField`), proving `coreWrites_sound` / `kmapWritesGlobal_sound` via
/// `EquivRule.evalForm_preservesVar` (or `Fin.elim0` when zero deps).
#[allow(clippy::too_many_arguments)]
fn emit_equiv_sym_composed(
    program: &Program,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    const_bindings: &BTreeMap<ConstId, &tlx_front::cfg::CfgValue>,
    totality: &sym_totality::TotalityChecker<'_>,
    derived: &DerivedPlan,
    erasure: Option<(&ErasurePlan, &[Branch], &[Branch])>,
    opaque_vars: &std::collections::HashMap<DefId, Option<BTreeSet<VarId>>>,
    init2: &[Branch],
    steps2: &[Branch],
    spec2: CheckSpec<'_>,
    orig_init: &Expr,
    oracle: Option<&dyn ConstOracle>,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> Option<OpenCert> {
    // Every `DerivedPlan` dependency must be a whole variable (for `evalForm_preservesVar`),
    // and we currently require no `PointUpdate` actor indexing in `EquivStage` unless zero-dep.
    if derived.branches.iter().any(|b| b.kmap_writes_actor.iter().any(|&w| w)) {
        return None;
    }
    let mut core_var_ids = Vec::with_capacity(derived.core_coords.len());
    for cc in &derived.core_coords {
        match cc {
            CoreCoord::WholeVar(v) => core_var_ids.push(v.idx()),
            CoreCoord::RecordField(_, _) => return None,
        }
    }
    let kmap_var_ids: Vec<usize> = derived.kmap_vars.iter().map(|v| v.idx()).collect();

    let mut ctx = LowerCtx::new_with_oracle(program, groups, all_keys, const_bindings, totality, oracle);
    let init_forms: Vec<String> = init2
        .iter()
        .map(|b| {
            let b_expr = branches_to_expr(std::slice::from_ref(b), orig_init.span);
            ctx.lower_form(&b_expr, false)
        })
        .collect::<Option<_>>()?;
    let mut step_form_ids: Vec<FormId> = Vec::with_capacity(steps2.len());
    let mut step_forms: Vec<String> = Vec::with_capacity(steps2.len());
    for b in steps2 {
        let b_expr = branches_to_expr(std::slice::from_ref(b), orig_init.span);
        let fid = ctx.lower_form_ir(&b_expr, true)?;
        let rendered = ctx.render_form_committed(fid)?;
        step_form_ids.push(fid);
        step_forms.push(rendered);
    }
    let has_deps = !core_var_ids.is_empty() || !kmap_var_ids.is_empty();
    if has_deps {
        if derived.branches.len() != step_form_ids.len() {
            return None;
        }
        for (sb, br) in derived.branches.iter().enumerate() {
            let fid = step_form_ids[sb];
            for (ci, &w) in br.core_writes.iter().enumerate() {
                if !w && !ir_form_preserves_var(&ctx.ir, core_var_ids[ci], fid) {
                    return None;
                }
            }
            for (mi, &w) in br.kmap_writes_global.iter().enumerate() {
                if !w && !ir_form_preserves_var(&ctx.ir, kmap_var_ids[mi], fid) {
                    return None;
                }
            }
        }
    }
    let lower_conj = |ctx: &mut LowerCtx<'_>, es: &[Expr], allow_prime: bool| -> Option<String> {
        let fs: Vec<String> = es.iter().map(|e| ctx.lower_form(e, allow_prime)).collect::<Option<_>>()?;
        Some(fold_form_conj(fs))
    };
    let obs_form = lower_conj(&mut ctx, spec2.invariants, false)?;
    let init_obs_form = lower_conj(&mut ctx, spec2.init_props, false)?;
    let constraint_form = lower_conj(&mut ctx, spec2.constraints, false)?;
    let action_constraint_form = lower_conj(&mut ctx, spec2.action_constraints, true)?;
    let action_obs_form = lower_conj(&mut ctx, spec2.action_props, true)?;

    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }
    let var_sorts: Option<Vec<SortTy>> = equiv_out::build_var_sorts(var_layouts, &mut ctx)?;
    if let Some(ref vs) = var_sorts {
        let init_e = branches_to_expr(init2, orig_init.span);
        let next_e = branches_to_expr(steps2, orig_init.span);
        let conj_expr = |es: &[Expr]| -> Expr {
            match es.len() {
                0 => Expr::new(ExprKind::Bool(true), orig_init.span),
                1 => es[0].clone(),
                _ => Expr::new(ExprKind::And(es.to_vec()), orig_init.span),
            }
        };
        let mut sctx = LowerCtx::new_with_oracle(program, groups, all_keys, const_bindings, totality, oracle);
        let form_ids = equiv_out::SafetyFormIds {
            init: sctx.lower_form_ir(&init_e, false)?,
            next: sctx.lower_form_ir(&next_e, true)?,
            obs: sctx.lower_form_ir(&conj_expr(spec2.invariants), false)?,
            init_obs: sctx.lower_form_ir(&conj_expr(spec2.init_props), false)?,
            constraint: sctx.lower_form_ir(&conj_expr(spec2.constraints), false)?,
            action_constraint: sctx.lower_form_ir(&conj_expr(spec2.action_constraints), true)?,
            action_obs: sctx.lower_form_ir(&conj_expr(spec2.action_props), true)?,
            constrained: spec2.is_constrained(),
        };
        if !sort_check::check_model_sorts(&sctx.ir, groups, &sctx.atoms, vs, None, &form_ids, &[]) {
            return None;
        }
    }

    let constrained = spec2.is_constrained();
    let has_erasure = erasure.is_some();

    let mut out = String::from(include_str!("../../PipelineCertificate.lean"));
    out.push_str(include_str!("../../DerivedStateCertificate.lean"));
    if has_erasure {
        out.push_str(include_str!("../../ErasureCertificate.lean"));
    }
    out.push_str(include_str!("../../EquivSymCertificate.lean"));
    out.push_str(include_str!("../../OrbitQuotient.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedSequentialSymmetry\nopen TlxOptimization PipelineRule DerivedStateRule");
    if has_erasure {
        out.push_str(" ErasureRule");
    }
    out.push_str(
        " EquivRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n\
         set_option maxHeartbeats 0\n\
         namespace EquivStage\n",
    );
    equiv_out::write_common_header(&mut out, groups, program.vars.len(), &ctx, orig_init);
    if let Some(ref vs) = var_sorts {
        equiv_out::write_sort_defs(&mut out, groups, vs, &ctx.atoms);
    }
    writeln!(out, "def initBranchForm (i : Fin {}) : Form GroupCount VarId :=\n  match i.val with", init_forms.len()).unwrap();
    for (i, f) in init_forms.iter().enumerate() {
        writeln!(out, "  | {i} => {f}").unwrap();
    }
    out.push_str("  | _ => Form.truth false\n");
    writeln!(out, "def stepBranchForm (i : Fin {}) : Form GroupCount VarId :=\n  match i.val with", step_forms.len()).unwrap();
    for (i, f) in step_forms.iter().enumerate() {
        writeln!(out, "  | {i} => {f}").unwrap();
    }
    out.push_str("  | _ => Form.truth false\n");
    writeln!(out, "def initForm : Form GroupCount VarId := {}", fold_or_lean(&init_forms)).unwrap();
    writeln!(out, "def nextForm : Form GroupCount VarId := {}", fold_or_lean(&step_forms)).unwrap();
    writeln!(out, "def obsForm : Form GroupCount VarId := {obs_form}").unwrap();
    if constrained {
        writeln!(out, "def initObsForm : Form GroupCount VarId := {init_obs_form}").unwrap();
        writeln!(out, "def constraintForm : Form GroupCount VarId := {constraint_form}").unwrap();
        writeln!(out, "def actionConstraintForm : Form GroupCount VarId := {action_constraint_form}").unwrap();
        writeln!(out, "def actionObsForm : Form GroupCount VarId := {action_obs_form}").unwrap();
    }
    if var_sorts.is_some() {
        let extra = if constrained {
            "initObsForm constraintForm actionConstraintForm actionObsForm"
        } else {
            "(Form.truth true) (Form.truth true) (Form.truth true) (Form.truth true)"
        };
        writeln!(
            out,
            "theorem sorts_valid : checkModelSorts groupIsInt atomPos varSort initForm nextForm obsForm {extra} = true := by decide\n\
             #print axioms sorts_valid"
        )
        .unwrap();
    }
    out.push_str(
        "abbrev Semantics (A : Type) := EquivRule.AtomOps A\n\
         variable {A : Type} [HasNatAtom A] (sem : Semantics A)\n\
         def model : EquivRule.Model GroupCount groupSizes VarId A where\n\
         \x20 ops := sem\n\
         \x20 initForm := initForm\n\
         \x20 nextForm := nextForm\n\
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
    out.push_str("end EquivStage\n");

    let identity_map: Vec<usize> = (0..steps2.len()).collect();
    write_derived_stage_namespace(&mut out, program, derived, init2.len(), steps2.len(), &identity_map);

    if has_deps {
        out.push_str("def coreVarOf (ci : Fin DerivedStage.CoreCount) : EquivStage.VarId :=\n  match ci.val with\n");
        for (i, &vi) in core_var_ids.iter().enumerate() {
            writeln!(out, "  | {i} => ⟨{vi}, by decide⟩").unwrap();
        }
        out.push_str("  | _ => ⟨0, by decide⟩\n");
        out.push_str("def kmapVarOf (m : Fin DerivedStage.KMapCount) : EquivStage.VarId :=\n  match m.val with\n");
        for (i, &vi) in kmap_var_ids.iter().enumerate() {
            writeln!(out, "  | {i} => ⟨{vi}, by decide⟩").unwrap();
        }
        out.push_str("  | _ => ⟨0, by decide⟩\n");
        out.push_str(
            "theorem coreWrites_forms_valid :\n\
             \x20 ∀ (sb : Fin DerivedStage.StepCount) (ci : Fin DerivedStage.CoreCount),\n\
             \x20   DerivedStage.coreWrites sb ci = false →\n\
             \x20   EquivRule.formPreservesVar (coreVarOf ci) (EquivStage.stepBranchForm sb) = true := by decide\n\
             theorem kmapGlobal_forms_valid :\n\
             \x20 ∀ (sb : Fin DerivedStage.StepCount) (m : Fin DerivedStage.KMapCount),\n\
             \x20   DerivedStage.kmapWritesGlobal sb m = false →\n\
             \x20   DerivedStage.kmapWritesActor sb m = false →\n\
             \x20   EquivRule.formPreservesVar (kmapVarOf m) (EquivStage.stepBranchForm sb) = true := by decide\n",
        );
    }

    let mut erasure_meta: Option<(usize, Vec<String>, Vec<String>, Vec<String>)> = None;
    if let Some((ep, e_init, e_steps)) = erasure {
        let mut em = ErasureEmitter::new(program, &ep.omitted_whole, &ep.partial, &ep.schemas, opaque_vars);
        if em.slots.is_empty() {
            return None;
        }
        let ip: Vec<(String, String)> = e_init.iter().map(|b| em.branch(b, false)).collect::<Option<_>>()?;
        let sp: Vec<(String, String)> = e_steps.iter().map(|b| em.branch(b, true)).collect::<Option<_>>()?;
        erasure_meta = Some((em.slots.len(), em.atoms, ip.into_iter().map(|(_, u)| u).collect(), sp.into_iter().map(|(_, u)| u).collect()));
    }
    if let Some((hcount, ref atoms, _, _)) = erasure_meta {
        writeln!(out, "abbrev HiddenCount : Nat := {hcount}").unwrap();
        for (i, a) in atoms.iter().enumerate() {
            writeln!(out, "def erasureAtom{i}HIR : String := {}", literal(a)).unwrap();
        }
    }

    out.push_str(
        "abbrev EVal (A : Type) [HasNatAtom A] := Val EquivStage.groupSizes A\n\
         abbrev EState (A : Type) [HasNatAtom A] := EquivStage.VarId → EVal A\n\
         structure Semantics (A V W : Type) [HasNatAtom A] where\n\
         \x20 sym : EquivStage.Semantics A\n\
         \x20 evalScalar : Fin DerivedStage.SCount → (Fin DerivedStage.CoreCount → EVal A) → (Fin DerivedStage.KMapCount → EVal A → EVal A) → EVal A\n\
         \x20 evalMap : Fin DerivedStage.MCount → (Fin DerivedStage.CoreCount → EVal A) → (Fin DerivedStage.KMapCount → EVal A → EVal A) → EVal A → EVal A\n",
    );
    if has_erasure {
        out.push_str(
            "  value : Nat → EState A → V\n\
             \x20 initExpr : Nat → EState A → W → V\n\
             \x20 updateExpr : Nat → EState A → EState A → W → (Fin HiddenCount → V) → V\n\
             \x20 number : Int → V\n\
             \x20 string : String → V\n\
             \x20 boolean : Bool → V\n",
        );
    }
    let sem_sig = if has_erasure {
        "{A V : Type} [HasNatAtom A] (sem : Semantics A V Unit)"
    } else {
        "{A V W : Type} [HasNatAtom A] (sem : Semantics A V W)"
    };
    writeln!(out, "variable {sem_sig}").unwrap();
    out.push_str("def em := EquivStage.model sem.sym\n");

    write_fold_or_iff_proof(
        &mut out,
        "init_fold_iff",
        init_forms.len(),
        "EquivStage.initBranchForm",
        "EquivStage.initForm",
        &format!("{sem_sig} (s t : EState A)"),
    );
    write_fold_or_iff_proof(
        &mut out,
        "step_fold_iff",
        step_forms.len(),
        "EquivStage.stepBranchForm",
        "EquivStage.nextForm",
        &format!("{sem_sig} (s t : EState A)"),
    );

    if let Some((_, _, ref init_upds, ref step_upds)) = erasure_meta {
        out.push_str("abbrev EChoice := Fin DerivedStage.InitCount ⊕ Fin DerivedStage.StepCount\n");
        writeln!(
            out,
            "def erasureSeed {sem_sig} (c : EState A) (choice : Fin DerivedStage.InitCount × Unit) : Fin HiddenCount → V :=\n  match choice.1.val with"
        )
        .unwrap();
        for (i, u) in init_upds.iter().enumerate() {
            writeln!(out, "  | {i} => {u}").unwrap();
        }
        out.push_str("  | _ => fun _ => sem.boolean false\n");
        writeln!(
            out,
            "def erasureUpdate {sem_sig} (c d : EState A) (choice : Fin DerivedStage.StepCount × Unit) (h : Fin HiddenCount → V) : Fin HiddenCount → V :=\n  match choice.1.val with"
        )
        .unwrap();
        for (i, u) in step_upds.iter().enumerate() {
            writeln!(out, "  | {i} => {u}").unwrap();
        }
        out.push_str("  | _ => fun _ => sem.boolean false\n");
        out.push_str(
            "def erasureModel : ErasureRule.Model (EState A) (Fin HiddenCount → V) EChoice where\n\
             \x20 initial := fun c ch => match ch with | .inl ib => evalForm sem.sym c c emptyEnv (EquivStage.initBranchForm ib) | .inr _ => False\n\
             \x20 seed := fun c ch => match ch with | .inl ib => erasureSeed sem c (ib, ()) | .inr _ => fun _ => sem.boolean false\n\
             \x20 step := fun c d ch => match ch with | .inl _ => False | .inr sb => evalForm sem.sym c d emptyEnv (EquivStage.stepBranchForm sb)\n\
             \x20 update := fun c d ch h => match ch with | .inl _ => h | .inr sb => erasureUpdate sem c d (sb, ()) h\n\
             \x20 observe := fun c => (em sem).concrete.safe c\n",
        );
        if constrained {
            out.push_str(
                "  initObserve := fun c => (em sem).constrainedConcrete.initSafe c\n\
                 \x20 constraint := fun c => (em sem).constrainedConcrete.constraint c\n\
                 \x20 actionConstraint := fun c d => (em sem).constrainedConcrete.actionConstraint c d\n\
                 \x20 actionObserve := fun c d => (em sem).constrainedConcrete.actionSafe c d\n",
            );
        }
        out.push_str(
            "theorem erasure_to_equiv_cert :\n\
             \x20 Certificate (erasureModel sem).reduced (em sem).concrete id :=\n\
             \x20 iffCertificate\n\
             \x20   (fun s => ⟨fun ⟨(ch : EChoice), h⟩ => match ch with | Sum.inl ib => (init_fold_iff sem s s).mp ⟨ib, h⟩ | Sum.inr _ => False.elim h,\n\
             \x20     fun h => let ⟨ib, hb⟩ := (init_fold_iff sem s s).mpr h; ⟨Sum.inl ib, hb⟩⟩)\n\
             \x20   (fun s t => ⟨fun ⟨(ch : EChoice), h⟩ => match ch with | Sum.inl _ => False.elim h | Sum.inr sb => (step_fold_iff sem s t).mp ⟨sb, h⟩,\n\
             \x20     fun h => let ⟨sb, hb⟩ := (step_fold_iff sem s t).mpr h; ⟨Sum.inr sb, hb⟩⟩)\n\
             \x20   (fun _ => Iff.rfl)\n\
             abbrev erasureEquivProject (s : EState A × (Fin HiddenCount → V)) := EquivRule.project (id ((erasureModel sem).project s))\n\
             theorem erasure_equiv_cert :\n\
             \x20 Certificate (erasureModel sem).concrete (em sem).reduced (erasureEquivProject sem) := by\n\
             \x20 let c := compose (erasureModel sem).certificate (compose (erasure_to_equiv_cert sem) (em sem).certificate)\n\
             \x20 exact c\n",
        );
        if constrained {
            out.push_str(
                "theorem erasure_to_equiv_constrained_cert :\n\
                 \x20 ConstrainedCertificate (erasureModel sem).constrainedReduced (em sem).constrainedConcrete id :=\n\
                 \x20 iffConstrainedCertificate\n\
                 \x20   (fun s => ⟨fun ⟨(ch : EChoice), h⟩ => match ch with | Sum.inl ib => (init_fold_iff sem s s).mp ⟨ib, h⟩ | Sum.inr _ => False.elim h,\n\
                 \x20     fun h => let ⟨ib, hb⟩ := (init_fold_iff sem s s).mpr h; ⟨Sum.inl ib, hb⟩⟩)\n\
                 \x20   (fun s t => ⟨fun ⟨(ch : EChoice), h⟩ => match ch with | Sum.inl _ => False.elim h | Sum.inr sb => (step_fold_iff sem s t).mp ⟨sb, h⟩,\n\
                 \x20     fun h => let ⟨sb, hb⟩ := (step_fold_iff sem s t).mpr h; ⟨Sum.inr sb, hb⟩⟩)\n\
                 \x20   (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)\n\
                 theorem erasure_equiv_constrained_cert :\n\
                 \x20 ConstrainedCertificate (erasureModel sem).constrainedConcrete (em sem).constrainedReduced (erasureEquivProject sem) := by\n\
                 \x20 let c := composeConstrained (erasureModel sem).constrained_certificate\n\
                 \x20   (composeConstrained (erasure_to_equiv_constrained_cert sem) (em sem).constrained_certificate)\n\
                 \x20 exact c\n",
            );
        }
    }

    let (core_ty, state_of, core_init, core_step, ds_sys, ds_after, ds_proj, ds_cert, ds_csys, ds_cafter, ds_ccert, init_iff) =
        if has_erasure {
            (
                "EState A × (Fin HiddenCount → V)",
                "Prod.fst",
                "evalForm sem.sym c.1 c.1 emptyEnv (EquivStage.initBranchForm ib) ∧ c.2 = erasureSeed sem c.1 (ib, ())",
                "evalForm sem.sym c.1 d.1 emptyEnv (EquivStage.stepBranchForm sb) ∧ d.2 = erasureUpdate sem c.1 d.1 (sb, ()) c.2",
                "(erasureModel sem).concrete",
                "(em sem).reduced",
                "erasureEquivProject sem",
                "erasure_equiv_cert sem",
                "(erasureModel sem).constrainedConcrete",
                "(em sem).constrainedReduced",
                "erasure_equiv_constrained_cert sem",
                "fun _ => ⟨fun ⟨ib, _, hi, hs⟩ => ⟨Sum.inl ib, hi, hs⟩, fun ⟨(ch : EChoice), hi, hs⟩ => match ch with | Sum.inl ib => ⟨ib, (), hi, hs⟩ | Sum.inr _ => False.elim hi⟩",
            )
        } else {
            (
                "EState A",
                "id",
                "evalForm sem.sym c c emptyEnv (EquivStage.initBranchForm ib)",
                "evalForm sem.sym c d emptyEnv (EquivStage.stepBranchForm sb)",
                "(em sem).concrete",
                "(em sem).reduced",
                "EquivRule.project",
                "(em sem).certificate",
                "(em sem).constrainedConcrete",
                "(em sem).constrainedReduced",
                "(em sem).constrained_certificate",
                "fun s => ⟨fun ⟨ib, _, h⟩ => (init_fold_iff sem s s).mp ⟨ib, h⟩, fun h => let ⟨ib, hb⟩ := (init_fold_iff sem s s).mpr h; ⟨ib, (), hb⟩⟩",
            )
        };

    let (cr, kr, frame_proof) = if has_deps {
        let hstep = if has_erasure { "hs" } else { "hb" };
        (
            format!("fun s ci => (({state_of}) s) (coreVarOf ci)"),
            format!("fun s m k => Val.apply ((({state_of}) s) (kmapVarOf m)) k"),
            format!(
                "⟨fun ci hcw => (EquivRule.evalForm_preservesVar sem.sym (({state_of}) s) (({state_of}) t) (coreVarOf ci) (EquivStage.stepBranchForm sb) emptyEnv (coreWrites_forms_valid sb ci hcw) {hstep}).symm, \
                 fun m k hmg _ => congrArg (fun v => Val.apply v k) (EquivRule.evalForm_preservesVar sem.sym (({state_of}) s) (({state_of}) t) (kmapVarOf m) (EquivStage.stepBranchForm sb) emptyEnv (kmapGlobal_forms_valid sb m hmg (kmapWritesActor_all_false sb m)) {hstep}).symm⟩"
            ),
        )
    } else {
        (
            "fun _ ci => Fin.elim0 ci".to_string(),
            "fun _ m _ => Fin.elim0 m".to_string(),
            "⟨fun ci _ => Fin.elim0 ci, fun m _ _ _ => Fin.elim0 m⟩".to_string(),
        )
    };
    let step_iff = if has_erasure {
        format!(
            "fun s t => ⟨fun ⟨sb, _, ⟨hs, hu⟩, _⟩ => ⟨Sum.inr sb, hs, hu⟩, \
             fun ⟨(ch : EChoice), hs, hu⟩ => match ch with \
             | Sum.inl _ => False.elim hs \
             | Sum.inr sb => ⟨sb, (), ⟨hs, hu⟩, {frame_proof}⟩⟩"
        )
    } else {
        format!(
            "fun s t => ⟨fun ⟨sb, _, hb, _⟩ => (step_fold_iff sem s t).mp ⟨sb, hb⟩, \
             fun h => let ⟨sb, hb⟩ := (step_fold_iff sem s t).mpr h; ⟨sb, (), hb, {frame_proof}⟩⟩"
        )
    };
    if has_deps {
        out.push_str(
            "theorem kmapWritesActor_all_false :\n\
             \x20 ∀ (sb : Fin DerivedStage.StepCount) (m : Fin DerivedStage.KMapCount),\n\
             \x20   DerivedStage.kmapWritesActor sb m = false := by decide\n",
        );
    }
    write_derived_model_body(
        &mut out,
        &DerivedModelSpec {
            step_pfx: "DerivedStage.",
            core_state_ty: core_ty,
            key_ty: "EVal A",
            val_ty: "EVal A",
            witness_ty: "Unit",
            default_val: "Val.err",
            read_scalar: &cr,
            read_kmap: &kr,
            actor: "fun _ _ => Val.err",
            core_init_expr: core_init,
            core_step_expr: core_step,
            downstream_sys: ds_sys,
            downstream_after: ds_after,
            downstream_proj: ds_proj,
            downstream_cert: ds_cert,
            downstream_csys: ds_csys,
            downstream_cafter: ds_cafter,
            downstream_ccert: ds_ccert,
            init_iff_proof: init_iff,
            step_iff_proof: &step_iff,
            constrained,
        },
    );
    let mut decls = String::new();
    write_cert_footer(&mut decls, "(derivedModel sem).DState", constrained, true);
    let axioms: &[&str] = if constrained { &CONSTRAINED_AXIOMS } else { &[] };
    Some(OpenCert::derived(out, &decls, axioms, "GeneratedSequentialSymmetry", constrained))
}
