//! Emit a standalone `GeneratedKeyedChooseSymmetry` Lean certificate instantiating
//! `ChooseSymPrelude.lean` + `EquivSymCertificate.lean` + `OrbitQuotient.lean`
//! + `KeyedChooseEquivCertificate.lean`.

use std::fmt::Write;

use super::lower::{
    ChooseJust, DerivedAddJust, InitBranchLowered, LoweredModel, MapInitLowered, MapStepLowered, ObsSpecLowered, ProvUpdateJust,
    RawChooseSite, RecAddLowered, SourceAddJust, StepBranchLowered, StepItemLowered,
};
use super::schema::{ModelSchema, VarRole};
use super::synth::{FDInvSpec, KeySlotSpec, MapKeyBinding};
use crate::hir::Expr;
use crate::optimize::phase::equiv_sym::lower::LowerCtx;
use crate::optimize::phase::equiv_sym::output::write_common_header;
use crate::optimize::phase::equiv_sym::GroupInfo;
use crate::optimize::phase::OpenCert;
use crate::Program;

pub(super) fn emit_cert(
    program: &Program,
    groups: &[GroupInfo],
    ctx: &LowerCtx<'_>,
    initial: &Expr,
    schema: &ModelSchema,
    model: &LoweredModel,
    inv: &FDInvSpec,
) -> OpenCert {
    let mut out = String::from(include_str!("../../../ChooseSymPrelude.lean"));
    out.push('\n');
    out.push_str(include_str!("../../../EquivSymCertificate.lean"));
    out.push('\n');
    out.push_str(include_str!("../../../OrbitQuotient.lean"));
    out.push('\n');
    out.push_str(include_str!("../../../KeyedChooseEquivCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedKeyedChooseSymmetry\n");
    out.push_str(
        "open TlxOptimization EquivRule KeyedChooseEquivRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 20000\n",
    );
    write_common_header(&mut out, groups, program.vars.len(), ctx, initial);

    writeln!(out, "abbrev CoreVar := Fin {}", schema.core_vars.len()).unwrap();
    writeln!(out, "abbrev MapId := Fin {}", schema.maps.len()).unwrap();
    writeln!(out, "abbrev MsgSetId := Fin {}", schema.msg_sets.len()).unwrap();
    writeln!(out, "abbrev InitB := Fin {}", model.init_branches.len()).unwrap();
    writeln!(out, "abbrev StepB := Fin {}", model.step_branches.len()).unwrap();

    write_var_roles(&mut out, schema);
    write_map_defs(&mut out, schema, ctx);
    write_inv_spec(&mut out, inv);
    write_init_branches(&mut out, schema, &model.init_branches);
    write_step_branches(&mut out, schema, &model.step_branches);
    write_observations(&mut out, model);

    out.push_str(
        "-- A contains key-free atoms only (integers, strings, booleans, unmoved model values);\n\
         -- valRank is an arbitrary un-permuted total-order ranking with zero tie-breaker symmetry premises.\n\
         -- Lowering, totality, group closure and runtime canonicalization remain trusted.\n\
         def ops : KeyedChooseEquivRule.Operations GroupCount VarId CoreVar MapId MsgSetId InitB StepB where\n\
         \x20 varRole := varRole\n\
         \x20 mapVar := mapVar\n\
         \x20 mapSchema := mapSchema\n\
         \x20 inv := invSpec\n\
         \x20 initBranch := initBranch\n\
         \x20 stepBranch := stepBranch\n\
         \x20 observation := observation\n",
    );
    if model.constrained {
        out.push_str(
            "  initObservation := initObservation\n\
             \x20 constraintTest := constraintTest\n\
             \x20 actionConstraintForm := actionConstraintForm\n\
             \x20 actionObsForm := actionObsForm\n",
        );
    }
    out.push_str("variable {A : Type} [HasNatAtom A] (sem : KeyedChooseEquivRule.Semantics GroupCount groupSizes A)\n");
    writeln!(
        out,
        "def model : KeyedChooseEquivRule.Model GroupCount groupSizes VarId CoreVar MapId MsgSetId InitB StepB A where\n\
         \x20 ops := ops\n\
         \x20 sem := sem\n\
         \x20 allMaps := List.finRange {}\n\
         \x20 completeMaps := fun i => List.mem_finRange i\n\
         \x20 allMsgs := List.finRange {}\n\
         \x20 completeMsgs := fun i => List.mem_finRange i\n\
         \x20 allIB := List.finRange {}\n\
         \x20 completeIB := fun i => List.mem_finRange i\n\
         \x20 allB := List.finRange {}\n\
         \x20 completeB := fun i => List.mem_finRange i\n\
         \x20 opsValid := by decide",
        schema.maps.len(),
        schema.msg_sets.len(),
        model.init_branches.len(),
        model.step_branches.len(),
    )
    .unwrap();

    OpenCert::new(out, include_str!("../certificate.lean"), "GeneratedKeyedChooseSymmetry", model.constrained, false, true)
}

fn write_var_roles(out: &mut String, schema: &ModelSchema) {
    if schema.roles.is_empty() {
        out.push_str("def varRole (v : VarId) : VarRole CoreVar MapId MsgSetId := nomatch v\n");
        return;
    }
    out.push_str("def varRole (v : VarId) : VarRole CoreVar MapId MsgSetId :=\n  match v.val with\n");
    let mut fallback = String::new();
    for (vi, role) in schema.roles.iter().enumerate() {
        let rhs = match *role {
            VarRole::Core(i) => format!("VarRole.core ⟨{i}, by decide⟩"),
            VarRole::Map(i) => format!("VarRole.map ⟨{i}, by decide⟩"),
            VarRole::MsgSet(i) => format!("VarRole.msgSet ⟨{i}, by decide⟩"),
        };
        if fallback.is_empty() {
            fallback = rhs.clone();
        }
        writeln!(out, "  | {vi} => {rhs}").unwrap();
    }
    writeln!(out, "  | _ => {fallback}").unwrap();
}

fn write_map_defs(out: &mut String, schema: &ModelSchema, ctx: &LowerCtx<'_>) {
    if schema.maps.is_empty() {
        out.push_str("def mapVar (m : MapId) : VarId := nomatch m\n");
        out.push_str("def mapSchema (m : MapId) : MapSchema GroupCount := nomatch m\n");
        return;
    }
    out.push_str("def mapVar (m : MapId) : VarId :=\n  match m.val with\n");
    for (mi, ms) in schema.maps.iter().enumerate() {
        writeln!(out, "  | {mi} => ⟨{}, by decide⟩", ms.var.idx()).unwrap();
    }
    writeln!(out, "  | _ => ⟨{}, by decide⟩", schema.maps[0].var.idx()).unwrap();

    out.push_str("def mapSchema (m : MapId) : MapSchema GroupCount :=\n  match m.val with\n");
    for (mi, ms) in schema.maps.iter().enumerate() {
        let kgs: Vec<String> = ms.key_groups.iter().map(|&mask| ctx.mask_lean_str(mask)).collect();
        writeln!(out, "  | {mi} => {{ keyGroups := [{}] }}", kgs.join(", ")).unwrap();
    }
    out.push_str("  | _ => { keyGroups := [] }\n");
}

fn write_inv_spec(out: &mut String, inv: &FDInvSpec) {
    let sources: Vec<String> = inv
        .sources
        .iter()
        .map(|s| {
            format!(
                "{{ msid := ⟨{}, by decide⟩, tagField := {}, tagAtom := {}, keyFields := [{}], valField := {} }}",
                s.msid,
                s.tag_field,
                s.tag_atom,
                fmt_nats(&s.key_fields),
                s.val_field
            )
        })
        .collect();
    let one_shots: Vec<String> = inv
        .one_shots
        .iter()
        .map(|os| {
            let gf = match os.guard_field {
                None => "none".to_string(),
                Some(f) => format!("some {f}"),
            };
            let km: Vec<String> = os
                .key_match
                .iter()
                .map(|k| match k {
                    KeySlotSpec::MapKey(i) => format!("KeySlotSpec.mapKey {i}"),
                    KeySlotSpec::ConstAtom(a) => format!("KeySlotSpec.constAtom {a}"),
                })
                .collect();
            format!(
                "{{ sourceIdx := {}, mapId := ⟨{}, by decide⟩, guardField := {gf}, freshAtom := {}, keyMatch := [{}] }}",
                os.source_idx,
                os.map_id,
                os.fresh_atom,
                km.join(", ")
            )
        })
        .collect();
    let prov_maps: Vec<String> = inv
        .prov_maps
        .iter()
        .map(|pm| {
            let kbs: Vec<String> = pm
                .key_bindings
                .iter()
                .map(|kb| match kb {
                    MapKeyBinding::MapKey(i) => format!("MapKeyBinding.mapKey {i}"),
                    MapKeyBinding::EntryField(f) => format!("MapKeyBinding.entryField {f}"),
                })
                .collect();
            format!(
                "{{ sourceIdx := {}, mapId := ⟨{}, by decide⟩, recordFields := [{}], activeField := {}, sentinelAtom := {}, keyBindings := [{}], valField := {} }}",
                pm.source_idx,
                pm.map_id,
                fmt_nats(&pm.record_fields),
                pm.active_field,
                pm.sentinel_atom,
                kbs.join(", "),
                pm.val_field
            )
        })
        .collect();
    let derived: Vec<String> = inv
        .derived
        .iter()
        .map(|dr| {
            let af = dr.active_field.map_or_else(|| "none".to_string(), |f| format!("some {f}"));
            let sa = dr.sentinel_atom.map_or_else(|| "none".to_string(), |a| format!("some {a}"));
            format!(
                "{{ sourceIdx := {}, msid := ⟨{}, by decide⟩, tagField := {}, tagAtom := {}, activeField := {af}, sentinelAtom := {sa}, keyFields := [{}], valField := {} }}",
                dr.source_idx,
                dr.msid,
                dr.tag_field,
                dr.tag_atom,
                fmt_nats(&dr.key_fields),
                dr.val_field
            )
        })
        .collect();

    writeln!(
        out,
        "def invSpec : FDInvSpec MapId MsgSetId where\n\
         \x20 sources := [{}]\n\
         \x20 oneShots := [{}]\n\
         \x20 provMaps := [{}]\n\
         \x20 derived := [{}]",
        sources.join(", "),
        one_shots.join(", "),
        prov_maps.join(", "),
        derived.join(", ")
    )
    .unwrap();
}

fn write_init_branches(out: &mut String, schema: &ModelSchema, branches: &[InitBranchLowered]) {
    out.push_str("def initBranch (ib : InitB) : InitBranch GroupCount VarId MapId :=\n  match ib.val with\n");
    for (i, b) in branches.iter().enumerate() {
        let map_fn = if schema.maps.is_empty() {
            "fun m => nomatch m".to_string()
        } else {
            let mut arms = String::new();
            for (mi, mi_val) in b.map_inits.iter().enumerate() {
                let rhs = match mi_val {
                    MapInitLowered::Expr(e) => format!("MapInit.expr {e}"),
                    MapInitLowered::ConstRec(fs) => {
                        let pairs: Vec<String> = fs.iter().map(|(f, e, _)| format!("({f}, {e})")).collect();
                        format!("MapInit.constRec [{}]", pairs.join(", "))
                    }
                };
                write!(arms, " | {mi} => {rhs}").unwrap();
            }
            format!("fun m => match m.val with{arms} | _ => MapInit.expr (Expr.atom 0)")
        };
        writeln!(out, "  | {i} => {{ bounds := [{}], guard := {}, mapInits := {map_fn} }}", b.bounds.join(", "), b.guard).unwrap();
    }
    let fallback_map = if schema.maps.is_empty() { "fun m => nomatch m" } else { "fun _ => MapInit.expr (Expr.atom 0)" };
    writeln!(out, "  | _ => {{ bounds := [], guard := Form.truth false, mapInits := {fallback_map} }}").unwrap();
}

fn write_step_branches(out: &mut String, schema: &ModelSchema, branches: &[StepBranchLowered]) {
    out.push_str("def stepBranch (b : StepB) : StepBranch GroupCount VarId MapId MsgSetId :=\n  match b.val with\n");
    for (i, b) in branches.iter().enumerate() {
        let items: Vec<String> = b.items.iter().map(fmt_step_item).collect();
        let map_fn = if schema.maps.is_empty() {
            "fun m => nomatch m".to_string()
        } else {
            let mut arms = String::new();
            for (mi, ms) in b.map_steps.iter().enumerate() {
                write!(arms, " | {mi} => {}", fmt_map_step(ms)).unwrap();
            }
            format!("fun m => match m.val with{arms} | _ => MapStep.keep")
        };
        let msg_fn = if schema.msg_sets.is_empty() {
            "fun m => nomatch m".to_string()
        } else {
            let mut arms = String::new();
            for (mi, ma) in b.msg_adds.iter().enumerate() {
                let rhs = match ma {
                    None => "none".to_string(),
                    Some(rec) => format!("some {}", fmt_rec_add(rec)),
                };
                write!(arms, " | {mi} => {rhs}").unwrap();
            }
            format!("fun m => match m.val with{arms} | _ => none")
        };
        writeln!(
            out,
            "  | {i} => {{\n\
             \x20   items := [{}],\n\
             \x20   coreForm := {},\n\
             \x20   mapSteps := {map_fn},\n\
             \x20   msgAdds := {msg_fn}\n\
             \x20 }}",
            items.join(", "),
            b.core_form
        )
        .unwrap();
    }
    let fb_map = if schema.maps.is_empty() { "fun m => nomatch m" } else { "fun _ => MapStep.keep" };
    let fb_msg = if schema.msg_sets.is_empty() { "fun m => nomatch m" } else { "fun _ => none" };
    writeln!(out, "  | _ => {{ items := [], coreForm := Form.truth false, mapSteps := {fb_map}, msgAdds := {fb_msg} }}").unwrap();
}

fn fmt_step_item(item: &StepItemLowered) -> String {
    match item {
        StepItemLowered::BindSet(sp) => format!("StepItem.bindSet {sp}"),
        StepItemLowered::BindMsg(msid) => format!("StepItem.bindMsg ⟨{msid}, by decide⟩"),
        StepItemLowered::LetExpr(e) => format!("StepItem.letExpr {e}"),
        StepItemLowered::Guard { promoted_one_shot: Some((os_idx, kes)), .. } => {
            format!("StepItem.guardOneShot {os_idx} [{}]", kes.join(", "))
        }
        StepItemLowered::Guard { form, .. } => format!("StepItem.guard {form}"),
        StepItemLowered::GuardKeyAbsent { msid, tag_field, tag_atom, key_fields, key_exprs_lean } => format!(
            "StepItem.guardKeyAbsent ⟨{msid}, by decide⟩ {tag_field} {tag_atom} [{}] [{}]",
            fmt_nats(key_fields),
            key_exprs_lean.join(", ")
        ),
        StepItemLowered::GuardMsgTag { lidx, tag_field, tag_atom } => {
            format!("StepItem.guardMsgTag {lidx} {tag_field} {tag_atom}")
        }
        StepItemLowered::GuardNeqAtom { expr_lean, atom_id } => {
            format!("StepItem.guardNeqAtom {expr_lean} {atom_id}")
        }
        StepItemLowered::GuardInMapDom { map_id, key_exprs_lean } => {
            format!("StepItem.guardInMapDom ⟨{map_id}, by decide⟩ [{}]", key_exprs_lean.join(", "))
        }
        StepItemLowered::Choose(site) => format!("StepItem.choose {}", fmt_choose_site(site)),
    }
}

fn fmt_choose_site(site: &RawChooseSite) -> String {
    let cond = match &site.cond_expr {
        None => "none".to_string(),
        Some((e, _, sa)) => format!("some ({e}, {sa})"),
    };
    let af_neq = match site.final_active_neq {
        None => "none".to_string(),
        Some((af, sa)) => format!("some ({af}, {sa})"),
    };
    let just = match site.just.as_ref().expect("synthesized ChooseJust") {
        ChooseJust::Source(i) => format!("ChooseJust.source {i}"),
        ChooseJust::Derived(i) => format!("ChooseJust.derived {i}"),
    };
    format!(
        "{{ msid := ⟨{}, by decide⟩, tagField := {}, tagAtom := {}, keyFields := [{}], keyExprs := [{}], activeFieldNeq := {af_neq}, extraPred := {}, projField := {}, condExpr := {cond}, fallbackExpr := {}, just := {just} }}",
        site.msid,
        site.tag_field,
        site.tag_atom,
        fmt_nats(&site.final_key_fields),
        site.final_key_exprs.join(", "),
        site.final_extra_pred,
        site.proj_field,
        site.fallback_expr
    )
}

fn fmt_map_step(ms: &MapStepLowered) -> String {
    match ms {
        MapStepLowered::Keep => "MapStep.keep".to_string(),
        MapStepLowered::SetEntry { key_exprs_lean, val_expr_lean, .. } => {
            format!("MapStep.setEntry [{}] {val_expr_lean}", key_exprs_lean.join(", "))
        }
        MapStepLowered::UpdateFields { key_exprs_lean, updates, prov_just, .. } => {
            let us: Vec<String> = updates.iter().map(|(f, e, _)| format!("({f}, {e})")).collect();
            let pj = match prov_just {
                ProvUpdateJust::Untouched => "ProvUpdateJust.untouched".to_string(),
                ProvUpdateJust::ResetSentinel => "ProvUpdateJust.resetSentinel".to_string(),
                ProvUpdateJust::FromSourceMsg(bd) => format!("ProvUpdateJust.fromSourceMsg {bd}"),
            };
            format!("MapStep.updateFields [{}] [{}] ({pj})", key_exprs_lean.join(", "), us.join(", "))
        }
    }
}

fn fmt_rec_add(rec: &RecAddLowered) -> String {
    let fields: Vec<String> = rec.fields.iter().map(|(f, e, _)| format!("({f}, {e})")).collect();
    let sjs: Vec<String> = rec
        .src_justs
        .iter()
        .map(|j| match j {
            SourceAddJust::DiffTag => "SourceAddJust.diffTag".to_string(),
            SourceAddJust::ByKeyAbsent => "SourceAddJust.byKeyAbsent".to_string(),
            SourceAddJust::ByOneShot(i) => format!("SourceAddJust.byOneShot {i}"),
        })
        .collect();
    let djs: Vec<String> = rec
        .dr_justs
        .iter()
        .map(|j| match j {
            DerivedAddJust::DiffTag => "DerivedAddJust.diffTag".to_string(),
            DerivedAddJust::InactiveSentinel => "DerivedAddJust.inactiveSentinel".to_string(),
            DerivedAddJust::FromProvMap { pm_idx, key_exprs_lean } => {
                format!("DerivedAddJust.fromProvMap {pm_idx} [{}]", key_exprs_lean.join(", "))
            }
            DerivedAddJust::FromSourceMsg(bd) => format!("DerivedAddJust.fromSourceMsg {bd}"),
        })
        .collect();
    format!("{{ fields := [{}], srcJusts := [{}], drJusts := [{}] }}", fields.join(", "), sjs.join(", "), djs.join(", "))
}

fn write_observations(out: &mut String, model: &LoweredModel) {
    writeln!(out, "def observation : ObsSpec GroupCount VarId MsgSetId := {}", fmt_obs_spec(&model.observation)).unwrap();
    if model.constrained {
        writeln!(out, "def initObservation : ObsSpec GroupCount VarId MsgSetId := {}", fmt_obs_spec(&model.init_observation)).unwrap();
        writeln!(out, "def constraintTest : ObsSpec GroupCount VarId MsgSetId := {}", fmt_obs_spec(&model.constraint_test)).unwrap();
        writeln!(out, "def actionConstraintForm : Form GroupCount VarId := {}", model.action_constraint_form).unwrap();
        writeln!(out, "def actionObsForm : Form GroupCount VarId := {}", model.action_obs_form).unwrap();
    }
}

fn fmt_obs_spec(obs: &ObsSpecLowered) -> String {
    let cs: Vec<String> = obs.choices.iter().map(fmt_choose_site).collect();
    format!("{{ choices := [{}], form := {} }}", cs.join(", "), obs.form)
}

fn fmt_nats(ns: &[usize]) -> String {
    ns.iter().map(usize::to_string).collect::<Vec<_>>().join(", ")
}
