//! Render a standalone `GeneratedEquivSymmetry` Lean certificate instantiating
//! `EquivSymCertificate.lean` with the model's exact lowered Init/Next/Inv ASTs.

use std::fmt::Write;

use super::{
    ir::FormId,
    lower::LowerCtx,
    sort_check::{self, SortTy},
    AtomKey, GroupInfo,
};
use crate::{
    hir::Expr,
    optimize::lean::literal,
    optimize::phase::{ScalarsetLayout, SymGroupKind},
    Program,
};

#[derive(Clone, Copy, Debug)]
pub(in crate::optimize::phase) struct SafetyFormIds {
    pub(in crate::optimize::phase) init: FormId,
    pub(in crate::optimize::phase) next: FormId,
    pub(in crate::optimize::phase) obs: FormId,
    pub(in crate::optimize::phase) init_obs: FormId,
    pub(in crate::optimize::phase) constraint: FormId,
    pub(in crate::optimize::phase) action_constraint: FormId,
    pub(in crate::optimize::phase) action_obs: FormId,
    pub(in crate::optimize::phase) constrained: bool,
}

pub(in crate::optimize::phase) struct Forms<'a> {
    pub(in crate::optimize::phase) init: &'a str,
    pub(in crate::optimize::phase) next: &'a str,
    pub(in crate::optimize::phase) obs: &'a str,
    pub(in crate::optimize::phase) init_obs: &'a str,
    pub(in crate::optimize::phase) constraint: &'a str,
    pub(in crate::optimize::phase) action_constraint: &'a str,
    pub(in crate::optimize::phase) action_obs: &'a str,
    pub(in crate::optimize::phase) constrained: bool,
}

pub(in crate::optimize::phase) struct OwnedForms {
    pub(in crate::optimize::phase) init: String,
    pub(in crate::optimize::phase) next: String,
    pub(in crate::optimize::phase) obs: String,
    pub(in crate::optimize::phase) init_obs: String,
    pub(in crate::optimize::phase) constraint: String,
    pub(in crate::optimize::phase) action_constraint: String,
    pub(in crate::optimize::phase) action_obs: String,
    pub(in crate::optimize::phase) constrained: bool,
}

impl OwnedForms {
    pub(in crate::optimize::phase) fn as_forms(&self) -> Forms<'_> {
        Forms {
            init: &self.init,
            next: &self.next,
            obs: &self.obs,
            init_obs: &self.init_obs,
            constraint: &self.constraint,
            action_constraint: &self.action_constraint,
            action_obs: &self.action_obs,
            constrained: self.constrained,
        }
    }
}

pub(super) struct ErasedBranch {
    pub(super) bounds: Vec<String>,
    pub(super) body: String,
    pub(super) hidden: Vec<String>,
}

pub(super) struct ErasedSpec<'a> {
    pub(super) retained_count: usize,
    pub(super) hidden_count: usize,
    pub(super) erased_desc: &'a str,
    pub(super) init_branches: &'a [ErasedBranch],
    pub(super) step_branches: &'a [ErasedBranch],
    pub(super) hidden_atoms: &'a [String],
    pub(super) obs: &'a str,
    pub(super) init_obs: &'a str,
    pub(super) constraint: &'a str,
    pub(super) action_constraint: &'a str,
    pub(super) action_obs: &'a str,
    pub(super) constrained: bool,
}

pub(in crate::optimize::phase) fn write_common_header(
    out: &mut String,
    groups: &[GroupInfo],
    var_count: usize,
    ctx: &LowerCtx<'_>,
    initial: &Expr,
) {
    writeln!(out, "abbrev GroupCount : Nat := {}", groups.len()).unwrap();
    out.push_str("def groupSizes (g : Fin GroupCount) : Nat :=\n  match g.val with\n");
    for (i, g) in groups.iter().enumerate() {
        writeln!(out, "  | {i} => {}", g.keys.len()).unwrap();
    }
    out.push_str("  | _ => 0\n");
    writeln!(out, "abbrev VarId := Fin {var_count}").unwrap();
    writeln!(
        out,
        "def layout : String := {}",
        literal(&format!(
            "Disjoint product of {} full permutation group(s) {:?}; {var_count} retained variables in recursive equivariant Val",
            groups.len(),
            groups.iter().map(|g| (g.kind, &g.keys)).collect::<Vec<_>>(),
        ))
    )
    .unwrap();
    writeln!(out, "def initialHIR : String := {}", literal(&format!("{initial:#?}"))).unwrap();
    for (i, atom) in ctx.atoms.iter().enumerate() {
        writeln!(out, "def atom{i} : String := {}", literal(&atom.describe())).unwrap();
    }
    for (i, op) in ctx.atom_ops.iter().enumerate() {
        writeln!(out, "def atomOp{i} : String := {}", literal(op)).unwrap();
    }
    for (i, op) in ctx.atom_set_ops.iter().enumerate() {
        writeln!(out, "def atomSetOp{i} : String := {}", literal(op)).unwrap();
    }
    for (i, op) in ctx.atom_set_aggs.iter().enumerate() {
        writeln!(out, "def atomSetAgg{i} : String := {}", literal(op)).unwrap();
    }
    for (i, rel) in ctx.atom_rels.iter().enumerate() {
        writeln!(out, "def atomRel{i} : String := {}", literal(rel)).unwrap();
    }
    for (i, pred) in ctx.atom_preds.iter().enumerate() {
        writeln!(out, "def atomPred{i} : String := {}", literal(pred)).unwrap();
    }
}

pub(in crate::optimize::phase) fn build_var_sorts(
    var_layouts: Option<&[ScalarsetLayout]>,
    ctx: &mut LowerCtx<'_>,
) -> Option<Option<Vec<SortTy>>> {
    match var_layouts {
        Some(ls) => Some(Some(ls.iter().map(|l| SortTy::from_layout(l, ctx)).collect::<Option<Vec<_>>>()?)),
        None => Some(None),
    }
}

pub(in crate::optimize::phase) fn write_sort_defs(out: &mut String, groups: &[GroupInfo], var_sorts: &[SortTy], atoms: &[AtomKey]) {
    out.push_str("def groupIsInt (g : Fin GroupCount) : Bool :=\n  match g.val with\n");
    for (i, g) in groups.iter().enumerate() {
        let is_int = g.kind == SymGroupKind::Int;
        writeln!(out, "  | {i} => {is_int}").unwrap();
    }
    out.push_str("  | _ => false\n");
    out.push_str("def varSort (v : VarId) : SortTy GroupCount :=\n  match v.val with\n");
    for (i, s) in var_sorts.iter().enumerate() {
        writeln!(out, "  | {i} => {}", s.to_lean()).unwrap();
    }
    out.push_str("  | _ => SortTy.anyKeyFree\n");
    out.push_str("def atomPos (id : Nat) : Option Nat :=\n  match id with\n");
    for (i, atom) in atoms.iter().enumerate() {
        if let AtomKey::Int(n) = atom {
            if let Ok(pos) = usize::try_from(*n) {
                if pos >= 1 {
                    writeln!(out, "  | {i} => some {pos}").unwrap();
                }
            }
        }
    }
    out.push_str("  | _ => none\n");
}

pub(in crate::optimize::phase) fn write_subgroup_consts_and_generators(
    out: &mut String,
    rendered_consts: &[String],
    generators: &[Vec<Vec<usize>>],
) {
    if rendered_consts.is_empty() {
        out.push_str("def consts : List (ConstVal groupSizes) := []\n");
    } else {
        out.push_str("def consts : List (ConstVal groupSizes) := [\n");
        for (i, c) in rendered_consts.iter().enumerate() {
            let comma = if i + 1 < rendered_consts.len() { "," } else { "" };
            writeln!(out, "  {c}{comma}").unwrap();
        }
        out.push_str("]\n");
    }
    out.push_str("abbrev ExtVar := VarId ⊕ Fin consts.length\n");
    out.push_str("def generators : List (FinPerm groupSizes) := [\n");
    let fmt_tables = |tables: &[Vec<usize>]| -> String {
        let rows: Vec<String> =
            tables.iter().map(|t| format!("[{}]", t.iter().map(usize::to_string).collect::<Vec<_>>().join(", "))).collect();
        format!("[{}]", rows.join(", "))
    };
    for (i, gen) in generators.iter().enumerate() {
        let inv: Vec<Vec<usize>> = gen
            .iter()
            .map(|table| {
                let mut inv_t = vec![0usize; table.len()];
                for (src, &dst) in table.iter().enumerate() {
                    inv_t[dst] = src;
                }
                inv_t
            })
            .collect();
        let comma = if i + 1 < generators.len() { "," } else { "" };
        writeln!(out, "  FinPerm.ofTables {} {}{comma}", fmt_tables(gen), fmt_tables(&inv)).unwrap();
    }
    out.push_str("]\n");
}

pub(in crate::optimize::phase) fn write_safety_forms(out: &mut String, var_ty: &str, forms: &Forms<'_>) {
    writeln!(out, "def initForm : Form GroupCount {var_ty} := {}", forms.init).unwrap();
    writeln!(out, "def nextForm : Form GroupCount {var_ty} := {}", forms.next).unwrap();
    writeln!(out, "def obsForm : Form GroupCount {var_ty} := {}", forms.obs).unwrap();
    if forms.constrained {
        writeln!(out, "def initObsForm : Form GroupCount {var_ty} := {}", forms.init_obs).unwrap();
        writeln!(out, "def constraintForm : Form GroupCount {var_ty} := {}", forms.constraint).unwrap();
        writeln!(out, "def actionConstraintForm : Form GroupCount {var_ty} := {}", forms.action_constraint).unwrap();
        writeln!(out, "def actionObsForm : Form GroupCount {var_ty} := {}", forms.action_obs).unwrap();
    }
}

fn write_sorts_valid_theorem(out: &mut String, is_subgroup: bool, constrained: bool) {
    let extra = if constrained {
        "initObsForm constraintForm actionConstraintForm actionObsForm"
    } else {
        "(Form.truth true) (Form.truth true) (Form.truth true) (Form.truth true)"
    };
    if is_subgroup {
        writeln!(
            out,
            "theorem sorts_valid : checkSubgroupModelSorts groupIsInt atomPos varSort consts initForm nextForm obsForm {extra} = true := by decide"
        )
        .unwrap();
    } else {
        writeln!(
            out,
            "theorem sorts_valid : checkModelSorts groupIsInt atomPos varSort initForm nextForm obsForm {extra} = true := by decide"
        )
        .unwrap();
    }
    out.push_str("#print axioms sorts_valid\n");
}

pub(super) fn render(
    program: &Program,
    groups: &[GroupInfo],
    ctx: &mut LowerCtx<'_>,
    initial: &Expr,
    form_ids: &SafetyFormIds,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> Option<super::super::OpenCert> {
    render_with_mode(program, groups, ctx, initial, form_ids, var_layouts, false)
}

pub(super) fn render_partial(
    program: &Program,
    groups: &[GroupInfo],
    ctx: &mut LowerCtx<'_>,
    initial: &Expr,
    form_ids: &SafetyFormIds,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> Option<super::super::OpenCert> {
    render_with_mode(program, groups, ctx, initial, form_ids, var_layouts, true)
}

fn render_with_mode(
    program: &Program,
    groups: &[GroupInfo],
    ctx: &mut LowerCtx<'_>,
    initial: &Expr,
    form_ids: &SafetyFormIds,
    var_layouts: Option<&[ScalarsetLayout]>,
    partial: bool,
) -> Option<super::super::OpenCert> {
    let var_sorts = build_var_sorts(var_layouts, ctx)?;
    if let Some(ref vs) = var_sorts {
        if !sort_check::check_model_sorts(&ctx.ir, groups, &ctx.atoms, vs, None, form_ids, &[]) {
            return None;
        }
    }
    let owned_forms = ctx.render_safety_forms(form_ids)?;
    let forms = owned_forms.as_forms();
    let mut out = String::from(include_str!("../../EquivSymCertificate.lean"));
    if partial {
        out.push_str(include_str!("../../OrbitQuotient.lean"));
        out.push_str(include_str!("../../PartialEval.lean"));
        out.push_str(include_str!("../../PartialEquivSymCertificate.lean"));
    }
    out.push_str("\nnamespace TlxOptimization.GeneratedEquivSymmetry\n");
    out.push_str(
        "open TlxOptimization EquivRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );
    write_common_header(&mut out, groups, program.vars.len(), ctx, initial);
    if let Some(ref vs) = var_sorts {
        write_sort_defs(&mut out, groups, vs, &ctx.atoms);
    }
    if partial {
        out.push_str(
            "-- A contains key-free atoms only (integers, strings, booleans, unmoved model values).\n\
             -- Lowering, leaf atom interpretation, error-equivariance gating, group closure,\n\
             -- and runtime canonicalization remain trusted.\n\
             abbrev Semantics (A : Type) := EquivRule.PartialAtomOps A\n",
        );
    } else {
        out.push_str(
            "-- A contains key-free atoms only (integers, strings, booleans, unmoved model values).\n\
             -- Lowering, leaf atom interpretation, totality, group closure and runtime\n\
             -- canonicalization remain trusted.\n\
             abbrev Semantics (A : Type) := EquivRule.AtomOps A\n",
        );
    }
    write_safety_forms(&mut out, "VarId", &forms);
    let model_ty = if partial { "EquivRule.PartialModel" } else { "EquivRule.Model" };
    if forms.constrained {
        if var_sorts.is_some() {
            write_sorts_valid_theorem(&mut out, false, true);
        }
        writeln!(
            out,
            "variable {{A : Type}} [HasNatAtom A] (sem : Semantics A)\n\
             def model : {model_ty} GroupCount groupSizes VarId A where\n\
             \x20 ops := sem\n\
             \x20 initForm := initForm\n\
             \x20 nextForm := nextForm\n\
             \x20 obsForm := obsForm\n\
             \x20 initObsForm := initObsForm\n\
             \x20 constraintForm := constraintForm\n\
             \x20 actionConstraintForm := actionConstraintForm\n\
             \x20 actionObsForm := actionObsForm"
        )
        .unwrap();
    } else {
        if var_sorts.is_some() {
            write_sorts_valid_theorem(&mut out, false, false);
        }
        writeln!(
            out,
            "variable {{A : Type}} [HasNatAtom A] (sem : Semantics A)\n\
             def model : {model_ty} GroupCount groupSizes VarId A where\n\
             \x20 ops := sem\n\
             \x20 initForm := initForm\n\
             \x20 nextForm := nextForm\n\
             \x20 obsForm := obsForm"
        )
        .unwrap();
    }
    let mut cert = super::super::OpenCert::standard(out, "GeneratedEquivSymmetry", "State VarId groupSizes A", forms.constrained);
    if partial {
        cert = cert.with_project("def project := (model sem).orbitQuotient.symProject").with_extra(
            "theorem orbit_key_equivalent (s t : State VarId groupSizes A) :\n\
             \x20 project sem s = project sem t ↔ Orbit s t := by\n\
             \x20 dsimp only [project]\n\
             \x20 rw [(model sem).orbitQuotient.orbit_key_equivalent]\n\
             \x20 exact ⟨fun ⟨p, _, hp⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨p, trivial, hp⟩⟩\n\
             theorem init_error_preserved :\n\
             \x20 (∃ s, (model sem).initErr s) ↔ (∃ a, (model sem).reducedInitErr a) :=\n\
             \x20 (model sem).init_error_preserved\n\
             theorem error_preserved (s : State VarId groupSizes A) :\n\
             \x20 (model sem).stateErr s ↔ (model sem).reducedErr (project sem s) :=\n\
             \x20 (model sem).error_preserved s\n\
             theorem error_reachable_preserved :\n\
             \x20 (∃ s, Reachable (before sem) s ∧ (model sem).stateErr s) ↔\n\
             \x20 (∃ a, Reachable (after sem) a ∧ (model sem).reducedErr a) :=\n\
             \x20 (model sem).error_reachable_preserved\n",
            &["orbit_key_equivalent", "init_error_preserved", "error_preserved", "error_reachable_preserved"],
        );
        if forms.constrained {
            cert = cert.with_extra(
                "theorem constrained_error_reachable_preserved :\n\
                 \x20 ((∃ s, (model sem).initErr s) ∨\n\
                 \x20  (∃ s, (before sem).initial s ∧ (model sem).initCheckErr s) ∨\n\
                 \x20  (∃ s, AdmittedReachable (model sem).constrainedConcrete s ∧ (model sem).constrainedStepErr s)) ↔\n\
                 \x20 ((∃ a, (model sem).reducedInitErr a) ∨\n\
                 \x20  (∃ a, (after sem).initial a ∧ (model sem).reducedInitCheckErr a) ∨\n\
                 \x20  (∃ a, AdmittedReachable (model sem).constrainedReduced a ∧ (model sem).reducedConstrainedStepErr a)) :=\n\
                 \x20 (model sem).constrained_error_reachable_preserved\n",
                &["constrained_error_reachable_preserved"],
            );
        }
    } else {
        cert = cert
            .with_project("def project (_sem : Semantics A) := EquivRule.project (V := VarId) (sizes := groupSizes) (A := A)")
            .with_extra(
                "theorem orbit_key_equivalent (s t : State VarId groupSizes A) :\n\
                 \x20 project sem s = project sem t ↔ Orbit s t := by\n\
                 \x20 constructor\n\
                 \x20 · exact Quotient.exact\n\
                 \x20 · intro h\n\
                 \x20   exact Quotient.sound (show (orbits VarId groupSizes A).r s t from h)\n",
                &["orbit_key_equivalent"],
            );
    }
    Some(cert)
}

pub(super) fn render_subgroup(
    program: &Program,
    groups: &[GroupInfo],
    generators: &[Vec<Vec<usize>>],
    ctx: &mut LowerCtx<'_>,
    initial: &Expr,
    form_ids: &SafetyFormIds,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> Option<super::super::OpenCert> {
    // Render constant values and variable sort annotations first so any key-free
    // atoms inside them are interned into `ctx.atoms` before `write_common_header`.
    let lowered_consts = ctx.lowered_consts.clone();
    let rendered_consts: Vec<String> = lowered_consts.iter().map(|c| c.to_lean(&mut |k| ctx.atom_id_of(k))).collect();
    let var_sorts = build_var_sorts(var_layouts, ctx)?;
    if let Some(ref vs) = var_sorts {
        if !sort_check::check_model_sorts(&ctx.ir, groups, &ctx.atoms, vs, Some(&lowered_consts), form_ids, &[]) {
            return None;
        }
    }
    let owned_forms = ctx.render_safety_forms(form_ids)?;
    let forms = owned_forms.as_forms();

    let mut out = String::from(include_str!("../../EquivSymCertificate.lean"));
    out.push_str(include_str!("../../OrbitQuotient.lean"));
    out.push_str(include_str!("../../SubgroupSymCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedSubgroupSymmetry\n");
    out.push_str(
        "open TlxOptimization EquivRule SubgroupSymRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );
    write_common_header(&mut out, groups, program.vars.len(), ctx, initial);
    if let Some(ref vs) = var_sorts {
        write_sort_defs(&mut out, groups, vs, &ctx.atoms);
    }
    writeln!(
        out,
        "def subgroupLayout : String := {}",
        literal(&format!(
            "Constant-stabilizing subgroup over {} sort(s) {:?} with {} generator(s) and {} invariant constant(s)",
            groups.len(),
            groups.iter().map(|g| (g.kind, &g.keys)).collect::<Vec<_>>(),
            generators.len(),
            rendered_consts.len(),
        ))
    )
    .unwrap();
    out.push_str(
        "-- A contains key-free atoms only (integers, strings, booleans, unmoved model values).\n\
         -- Lowering, leaf atom interpretation, totality, group closure and runtime\n\
         -- canonicalization remain trusted.\n\
         abbrev Semantics (A : Type) := EquivRule.AtomOps A\n",
    );
    write_subgroup_consts_and_generators(&mut out, &rendered_consts, generators);
    write_safety_forms(&mut out, "ExtVar", &forms);
    if forms.constrained {
        if var_sorts.is_some() {
            write_sorts_valid_theorem(&mut out, true, true);
        }
        out.push_str(
            "variable {A : Type} [HasNatAtom A] (sem : Semantics A)\n\
             def model : SubgroupSymRule.Model GroupCount groupSizes VarId A consts where\n\
             \x20 ops := sem\n\
             \x20 initForm := initForm\n\
             \x20 nextForm := nextForm\n\
             \x20 obsForm := obsForm\n\
             \x20 initObsForm := initObsForm\n\
             \x20 constraintForm := constraintForm\n\
             \x20 actionConstraintForm := actionConstraintForm\n\
             \x20 actionObsForm := actionObsForm\n",
        );
    } else {
        if var_sorts.is_some() {
            write_sorts_valid_theorem(&mut out, true, false);
        }
        out.push_str(
            "variable {A : Type} [HasNatAtom A] (sem : Semantics A)\n\
             def model : SubgroupSymRule.Model GroupCount groupSizes VarId A consts where\n\
             \x20 ops := sem\n\
             \x20 initForm := initForm\n\
             \x20 nextForm := nextForm\n\
             \x20 obsForm := obsForm\n",
        );
    }
    Some(
        super::super::OpenCert::standard(out, "GeneratedSubgroupSymmetry", "State VarId groupSizes A", forms.constrained)
            .with_project("def project (_sem : Semantics A) := SubgroupSymRule.project (V := VarId) (sizes := groupSizes) (A := A) consts")
            .with_extra(
                "theorem generators_valid : generatorsValid consts generators = true := by decide\n\
                 theorem generated_subgroup_sound (word : List (FinPerm groupSizes)) (hw : ∀ fp ∈ word, fp ∈ generators)\n\
                 \x20   (s : State VarId groupSizes A) :\n\
                 \x20   ∃ p : GroupPerm groupSizes, SubgroupSymRule.fixesConsts consts p = true ∧\n\
                 \x20     (∀ k, p.toFun k = word.foldl (fun acc fp => fp.apply acc) k) ∧\n\
                 \x20     project sem (renameState p s) = project sem s := by\n\
                 \x20 obtain ⟨p, hfix, hfun⟩ := generated_word_in_subgroup generators_valid word hw\n\
                 \x20 exact ⟨p, hfix, hfun, SubgroupSymRule.project_rename hfix s⟩\n\
                 theorem orbit_key_equivalent (s t : State VarId groupSizes A) :\n\
                 \x20 project sem s = project sem t ↔ SubgroupOrbit consts s t := by\n\
                 \x20 constructor\n\
                 \x20 · exact Quotient.exact\n\
                 \x20 · intro h\n\
                 \x20   exact Quotient.sound (show (subgroupOrbits VarId groupSizes A consts).r s t from h)\n",
                &["generators_valid", "generated_subgroup_sound", "orbit_key_equivalent"],
            ),
    )
}

pub(super) fn render_erased(
    groups: &[GroupInfo],
    ctx: &mut LowerCtx<'_>,
    initial: &Expr,
    spec: &ErasedSpec<'_>,
    retained_var_layouts: Option<&[ScalarsetLayout]>,
    form_ids: &SafetyFormIds,
) -> Option<super::super::OpenCert> {
    let var_sorts = build_var_sorts(retained_var_layouts, ctx)?;
    if let Some(ref vs) = var_sorts {
        if !sort_check::check_model_sorts(&ctx.ir, groups, &ctx.atoms, vs, None, form_ids, &[]) {
            return None;
        }
    }
    let mut out = String::from(include_str!("../../EquivSymCertificate.lean"));
    out.push_str(include_str!("../../ErasedEquivCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedErasedEquivSymmetry\n");
    out.push_str(
        "open TlxOptimization EquivRule ErasedEquivRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );
    write_common_header(&mut out, groups, spec.retained_count, ctx, initial);
    if let Some(ref vs) = var_sorts {
        write_sort_defs(&mut out, groups, vs, &ctx.atoms);
    }
    writeln!(out, "def erasedVariables : String := {}", literal(spec.erased_desc)).unwrap();
    for (i, atom) in spec.hidden_atoms.iter().enumerate() {
        writeln!(out, "def hiddenAtom{i}HIR : String := {}", literal(atom)).unwrap();
    }
    writeln!(out, "abbrev Hidden (H : Type) := Fin {} → H", spec.hidden_count).unwrap();
    out.push_str(
        "-- A contains key-free atoms only; H is the erased hidden-variable value type.\n\
         -- Lowering, leaf atom interpretation, totality, group closure and runtime\n\
         -- canonicalization remain trusted.\n\
         structure Semantics (A H : Type) [HasNatAtom A] where\n\
         \x20 ops : EquivRule.AtomOps A\n\
         \x20 hiddenSeed : Nat → State VarId groupSizes A → List (Val groupSizes A) → H\n\
         \x20 hiddenUpdate : Nat → State VarId groupSizes A → State VarId groupSizes A → List (Val groupSizes A) → Hidden H → H\n\
         \x20 number : Int → H\n\
         \x20 string : String → H\n\
         \x20 boolean : Bool → H\n",
    );
    let write_branches = |out: &mut String, name: &str, bs: &[ErasedBranch]| {
        writeln!(out, "def {name} : List (ErasedEquivRule.Branch GroupCount VarId) := [").unwrap();
        for (i, b) in bs.iter().enumerate() {
            let comma = if i + 1 < bs.len() { "," } else { "" };
            writeln!(out, "  ⟨[{}], {}⟩{comma}", b.bounds.join(", "), b.body).unwrap();
        }
        out.push_str("]\n");
    };
    write_branches(&mut out, "initBranches", spec.init_branches);
    write_branches(&mut out, "stepBranches", spec.step_branches);
    writeln!(out, "def obsForm : Form GroupCount VarId := {}", spec.obs).unwrap();
    if spec.constrained {
        writeln!(out, "def initObsForm : Form GroupCount VarId := {}", spec.init_obs).unwrap();
        writeln!(out, "def constraintForm : Form GroupCount VarId := {}", spec.constraint).unwrap();
        writeln!(out, "def actionConstraintForm : Form GroupCount VarId := {}", spec.action_constraint).unwrap();
        writeln!(out, "def actionObsForm : Form GroupCount VarId := {}", spec.action_obs).unwrap();
    }
    if var_sorts.is_some() {
        let extra = if spec.constrained {
            "initObsForm constraintForm actionConstraintForm actionObsForm"
        } else {
            "(Form.truth true) (Form.truth true) (Form.truth true) (Form.truth true)"
        };
        writeln!(
            out,
            "theorem sorts_valid : checkModelSorts groupIsInt atomPos varSort (branchesToForm initBranches) (branchesToForm stepBranches) obsForm {extra} = true := by decide\n\
             #print axioms sorts_valid"
        )
        .unwrap();
    }
    out.push_str(
        "variable {A H : Type} [HasNatAtom A] (sem : Semantics A H)\n\
         def hiddenSeed {A H : Type} [HasNatAtom A] (sem : Semantics A H) (b : Fin initBranches.length) (s : State VarId groupSizes A) (ws : List (Val groupSizes A)) : Hidden H :=\n\
         \x20 match b.val with\n",
    );
    for (bi, b) in spec.init_branches.iter().enumerate() {
        writeln!(out, "  | {bi} => fun i => match i.val with").unwrap();
        for (hi, hval) in b.hidden.iter().enumerate() {
            writeln!(out, "      | {hi} => {hval}").unwrap();
        }
        out.push_str("      | _ => sem.boolean false\n");
    }
    out.push_str(
        "  | _ => fun _ => sem.boolean false\n\
         def hiddenUpdate {A H : Type} [HasNatAtom A] (sem : Semantics A H) (b : Fin stepBranches.length) (s t : State VarId groupSizes A) (ws : List (Val groupSizes A)) (h : Hidden H) : Hidden H :=\n\
         \x20 match b.val with\n",
    );
    for (bi, b) in spec.step_branches.iter().enumerate() {
        writeln!(out, "  | {bi} => fun i => match i.val with").unwrap();
        for (hi, hval) in b.hidden.iter().enumerate() {
            writeln!(out, "      | {hi} => {hval}").unwrap();
        }
        out.push_str("      | _ => sem.boolean false\n");
    }
    out.push_str(
        "  | _ => fun _ => sem.boolean false\n\
         def model : ErasedEquivRule.Model GroupCount groupSizes VarId A (Hidden H) where\n\
         \x20 ops := sem.ops\n\
         \x20 initBranches := initBranches\n\
         \x20 hiddenSeed := hiddenSeed sem\n\
         \x20 stepBranches := stepBranches\n\
         \x20 hiddenUpdate := hiddenUpdate sem\n\
         \x20 obsForm := obsForm\n",
    );
    if spec.constrained {
        out.push_str(
            "  initObsForm := initObsForm\n\
             \x20 constraintForm := constraintForm\n\
             \x20 actionConstraintForm := actionConstraintForm\n\
             \x20 actionObsForm := actionObsForm\n",
        );
    }
    Some(
        super::super::OpenCert::standard(out, "GeneratedErasedEquivSymmetry", "(model sem).Source", spec.constrained)
            .with_erasure_constrained()
            .with_extra(
                "def intermediate := (model sem).erased.concrete\n\
                 def erase := (model sem).erase\n\
                 theorem erasure_certificate : Certificate (before sem) (intermediate sem) (erase sem) :=\n\
                 \x20 (model sem).erasure_certificate\n\
                 theorem orbit_key_equivalent (s t : (model sem).Source) :\n\
                 \x20 project sem s = project sem t ↔ Orbit s.1 t.1 :=\n\
                 \x20 (model sem).orbit_key_equivalent s t\n",
                &["erasure_certificate", "orbit_key_equivalent"],
            ),
    )
}
