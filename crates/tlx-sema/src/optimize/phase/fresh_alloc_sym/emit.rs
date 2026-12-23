//! Emit a standalone `GeneratedFreshAllocSymmetry` Lean certificate instantiating
//! `ChooseSymPrelude.lean` + `EquivSymCertificate.lean` + `OrbitQuotient.lean`
//! + `SubgroupSymCertificate.lean` + `FreshAllocSymCertificate.lean`.

use std::fmt::Write;

use super::lower::{LoweredFreshAllocModel, LoweredStepBound};
use super::schema::{FreshAllocSchema, WitnessSourceInfo};
use crate::hir::Expr;
use crate::optimize::phase::equiv_sym::lower::LowerCtx;
use crate::optimize::phase::equiv_sym::output::{write_common_header, write_subgroup_consts_and_generators};
use crate::optimize::phase::equiv_sym::GroupInfo;
use crate::optimize::phase::OpenCert;
use crate::Program;

fn fin_lit(idx: usize) -> String {
    format!("(Fin.mk {idx} (by decide))")
}

fn opt_fin_lit(idx: Option<usize>) -> String {
    match idx {
        None => "none".to_string(),
        Some(i) => format!("(some (Fin.mk {i} (by decide)))"),
    }
}

fn render_var_dispatch(exprs: &[String]) -> String {
    let mut s = String::from("(fun v : VarId => match v.val with");
    for (i, e) in exprs.iter().enumerate() {
        write!(s, " | {i} => {e}").unwrap();
    }
    s.push_str(" | _ => Expr.err)");
    s
}

struct RenderedSpecMeta {
    rendered_consts: Vec<String>,
    empty_atom_id: usize,
    last_var_lean: String,
    map_defaults_lean: Vec<String>,
    elem_fixed_lean: Vec<String>,
    witness_sources_lean: Vec<String>,
}

fn render_spec_meta(ctx: &mut LowerCtx<'_>, schema: &FreshAllocSchema, model: &LoweredFreshAllocModel) -> RenderedSpecMeta {
    // Render constant values first so any key-free atoms inside them are interned
    // before `write_common_header`.
    let lowered_consts = ctx.lowered_consts.clone();
    let rendered_consts: Vec<String> = lowered_consts.iter().map(|c| c.to_lean(&mut |k| ctx.atom_id_of(k))).collect();
    let empty_atom_id = ctx.atom_id_of(schema.empty_atom.clone());
    let last_var_lean = match &schema.last_var {
        None => "none".to_string(),
        Some((lv, ek)) => {
            let ek_id = ctx.atom_id_of(ek.clone());
            format!("(some ({}, {ek_id}))", fin_lit(lv.idx()))
        }
    };
    let map_defaults_lean: Vec<String> = schema
        .map_defaults
        .iter()
        .map(|md| {
            let def_id = ctx.atom_id_of(md.default_atom.clone());
            format!("{{ var := {}, outerSort := {}, defaultAtom := {def_id} }}", fin_lit(md.var.idx()), opt_fin_lit(md.outer_sort))
        })
        .collect();
    let elem_fixed_lean: Vec<String> = schema
        .elem_fixed_vars
        .iter()
        .map(|ef| format!("{{ var := {}, outerSort := {} }}", fin_lit(ef.var.idx()), opt_fin_lit(ef.outer_sort)))
        .collect();
    let witness_sources_lean: Vec<String> = model
        .witness_sources
        .iter()
        .map(|ws| match ws {
            WitnessSourceInfo::MapSource { var, outer_sort, val_path, empty_atom } => {
                let path_ids: Vec<String> = val_path.iter().map(|a| ctx.atom_id_of(a.clone()).to_string()).collect();
                let sent_id = ctx.atom_id_of(empty_atom.clone());
                format!("(WitnessSource.mapSource {} {} [{}] {sent_id})", fin_lit(var.idx()), opt_fin_lit(*outer_sort), path_ids.join(", "))
            }
            WitnessSourceInfo::SetSource { var, outer_sort, key_path, val_path } => {
                let k_ids: Vec<String> = key_path.iter().map(|a| ctx.atom_id_of(a.clone()).to_string()).collect();
                let v_ids: Vec<String> = val_path.iter().map(|a| ctx.atom_id_of(a.clone()).to_string()).collect();
                format!(
                    "(WitnessSource.setSource {} {} [{}] [{}])",
                    fin_lit(var.idx()),
                    opt_fin_lit(*outer_sort),
                    k_ids.join(", "),
                    v_ids.join(", ")
                )
            }
        })
        .collect();
    RenderedSpecMeta { rendered_consts, empty_atom_id, last_var_lean, map_defaults_lean, elem_fixed_lean, witness_sources_lean }
}

fn write_branches_and_spec(
    out: &mut String,
    nvars: usize,
    schema: &FreshAllocSchema,
    model: &LoweredFreshAllocModel,
    meta: &RenderedSpecMeta,
) {
    out.push_str("def retainedVar (v : VarId) : Bool :=\n  match v.val with\n");
    for (i, &r) in schema.retained.iter().enumerate() {
        writeln!(out, "  | {i} => {r}").unwrap();
    }
    out.push_str("  | _ => false\n");

    out.push_str("def initBranches : List (InitBranch GroupCount consts.length VarId) := [\n");
    for (i, ib) in model.init_branches.iter().enumerate() {
        let comma = if i + 1 < model.init_branches.len() { "," } else { "" };
        writeln!(
            out,
            "  {{ bounds := [{}], guard := {}, inits := {} }}{comma}",
            ib.bounds.join(", "),
            ib.guard,
            render_var_dispatch(&ib.inits)
        )
        .unwrap();
    }
    out.push_str("]\n");

    out.push_str("def stepBranches : List (StepBranch GroupCount consts.length VarId) := [\n");
    for (i, sb) in model.step_branches.iter().enumerate() {
        let comma = if i + 1 < model.step_branches.len() { "," } else { "" };
        let b_strs: Vec<String> = sb
            .bounds
            .iter()
            .map(|b| match b {
                LoweredStepBound::FreeDom { lean, .. } => format!("(StepBound.freeDom {lean})"),
                LoweredStepBound::AllocSortKey => "StepBound.allocSortKey".to_string(),
                LoweredStepBound::MemSetVar(v) => format!("(StepBound.memSetVar {})", fin_lit(v.idx())),
                LoweredStepBound::MemMapSetVar { var, idx_lean, .. } => {
                    format!("(StepBound.memMapSetVar {} {idx_lean})", fin_lit(var.idx()))
                }
            })
            .collect();
        let alloc_str = match &sb.alloc_val_lean {
            None => "none".to_string(),
            Some(e) => format!("(some {e})"),
        };
        writeln!(
            out,
            "  {{ bounds := [{}], preGuard := {}, allocVal := {alloc_str}, postGuard := {}, updates := {} }}{comma}",
            b_strs.join(", "),
            sb.pre_guard_lean,
            sb.post_guard_lean,
            render_var_dispatch(&sb.updates_lean)
        )
        .unwrap();
    }
    out.push_str("]\n");

    writeln!(out, "def spec : FreshAllocSymRule.Spec GroupCount groupSizes VarId consts where").unwrap();
    writeln!(out, "  gAlloc := {}", fin_lit(schema.g_alloc)).unwrap();
    writeln!(out, "  tblVar := {}", fin_lit(schema.tbl_var.idx())).unwrap();
    writeln!(out, "  emptyAtom := {}", meta.empty_atom_id).unwrap();
    writeln!(out, "  lastVar := {}", meta.last_var_lean).unwrap();
    writeln!(out, "  retained := retainedVar").unwrap();
    writeln!(out, "  mapDefaults := [{}]", meta.map_defaults_lean.join(", ")).unwrap();
    writeln!(out, "  elemFixedVars := [{}]", meta.elem_fixed_lean.join(", ")).unwrap();
    writeln!(out, "  witnessSources := [{}]", meta.witness_sources_lean.join(", ")).unwrap();
    writeln!(out, "  initBranches := initBranches").unwrap();
    writeln!(out, "  stepBranches := stepBranches").unwrap();
    writeln!(out, "  obsForm := {}", model.obs_lean).unwrap();
    if model.constrained {
        writeln!(out, "  initObsForm := {}", model.init_obs_lean).unwrap();
        writeln!(out, "  constraintForm := {}", model.constraint_lean).unwrap();
        writeln!(out, "  actionConstraintForm := {}", model.action_constraint_lean).unwrap();
        writeln!(out, "  actionObsForm := {}", model.action_obs_lean).unwrap();
    }

    writeln!(out, "abbrev allVars : List VarId := List.finRange {nvars}").unwrap();
    out.push_str("theorem spec_valid : FreshAllocSymRule.checkModel allVars spec = true := by decide +kernel\n");
    out.push_str(
        "variable {A : Type} [HasNatAtom A] (sem : Semantics A)\n\
         def model : FreshAllocSymRule.Model GroupCount groupSizes VarId A consts where\n\
         \x20 sem := sem\n\
         \x20 sp := spec\n\
         \x20 allVars := allVars\n\
         \x20 completeVars := List.mem_finRange\n\
         \x20 hcheck := spec_valid\n",
    );
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_cert(
    program: &Program,
    groups: &[GroupInfo],
    generators: &[Vec<Vec<usize>>],
    ctx: &mut LowerCtx<'_>,
    initial: &Expr,
    schema: &FreshAllocSchema,
    model: &LoweredFreshAllocModel,
) -> OpenCert {
    let meta = render_spec_meta(ctx, schema, model);

    let mut out = String::from(include_str!("../../ChooseSymPrelude.lean"));
    out.push('\n');
    out.push_str(include_str!("../../EquivSymCertificate.lean"));
    out.push('\n');
    out.push_str(include_str!("../../OrbitQuotient.lean"));
    out.push('\n');
    out.push_str(include_str!("../../SubgroupSymCertificate.lean"));
    out.push('\n');
    out.push_str(include_str!("../../FreshAllocSymCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedFreshAllocSymmetry\n");
    out.push_str(
        "open TlxOptimization EquivRule SubgroupSymRule FreshAllocSymRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );
    write_common_header(&mut out, groups, program.vars.len(), ctx, initial);
    write_subgroup_consts_and_generators(&mut out, &meta.rendered_consts, generators);

    out.push_str(
        "-- A contains key-free atoms only; valRank is an arbitrary universally\n\
         -- quantified ranking over RawVal (order-dependent CHOOSE).\n\
         -- Lowering, leaf atom interpretation, totality, group closure and runtime\n\
         -- canonicalization remain trusted.\n\
         abbrev Semantics (A : Type) [HasNatAtom A] := FreshAllocSymRule.Semantics GroupCount groupSizes A\n",
    );

    write_branches_and_spec(&mut out, program.vars.len(), schema, model, &meta);

    let extra = "theorem generators_valid : generatorsValid consts generators = true := by decide\n\
         theorem generated_subgroup_sound (word : List (FinPerm groupSizes)) (hw : ∀ fp ∈ word, fp ∈ generators)\n\
         \x20   (s : (model sem).RState) :\n\
         \x20   ∃ p : GroupPerm groupSizes, SubgroupSymRule.fixesConsts consts p = true ∧\n\
         \x20     (∀ k, p.toFun k = word.foldl (fun acc fp => fp.apply acc) k) ∧\n\
         \x20     SubgroupOrbit consts ((model sem).viewState s) ((model sem).viewState (renameState p s)) := by\n\
         \x20 obtain ⟨p, hfix, hfun⟩ := generated_word_in_subgroup generators_valid word hw\n\
         \x20 exact ⟨p, hfix, hfun, (model sem).viewOrbit_rename hfix s⟩\n";
    OpenCert::valid_state(out, "GeneratedFreshAllocSymmetry", model.constrained)
        .with_extra(extra, &["generators_valid", "generated_subgroup_sound"])
}
