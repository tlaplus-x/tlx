//! Lean 4 certificate emitter instantiating `KeyedFdChooseCertificate.lean`
//! under `TlxOptimization.GeneratedKeyedChooseSymmetry`.

use std::fmt::Write;

use crate::{hir::Expr, optimize::lean::literal};

use super::super::super::{
    sym_groups::{GroupInfo, GroupMask},
    OpenCert,
};
use super::ir::*;
use super::schema::{ConstPool, FdSchema};

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_certificate(
    groups: &[GroupInfo],
    schema: &FdSchema,
    consts: &ConstPool,
    atoms: &[String],
    initial: &Expr,
    init_cases: &[FdInitBranch],
    step_cases: &[FdStepBranch],
    inv: &FdInvSpec,
    observation: &FdChoiceTest,
    init_observation: &FdChoiceTest,
    constraint_test: &FdChoiceTest,
    action_constraint_test: &FdPureTest,
    action_observation: &FdPureTest,
    constrained: bool,
) -> OpenCert {
    let mut out = String::from(include_str!("../../../ChooseSymPrelude.lean"));
    out.push_str(include_str!("../KeyedFdChooseCertificate.lean"));
    write_header(&mut out, groups, schema, consts, atoms, initial, init_cases.len(), step_cases, inv);
    write_operations(
        &mut out,
        groups.len(),
        init_cases,
        step_cases,
        observation,
        init_observation,
        constraint_test,
        action_constraint_test,
        action_observation,
    );
    OpenCert::new(out, include_str!("../certificate.lean"), "GeneratedKeyedChooseSymmetry", constrained, false, true)
}

#[allow(clippy::too_many_arguments)]
fn write_header(
    out: &mut String,
    groups: &[GroupInfo],
    schema: &FdSchema,
    consts: &ConstPool,
    atoms: &[String],
    initial: &Expr,
    init_len: usize,
    step_cases: &[FdStepBranch],
    inv: &FdInvSpec,
) {
    out.push_str("\nnamespace TlxOptimization.GeneratedKeyedChooseSymmetry\n");
    out.push_str(
        "open TlxOptimization ChooseSymPrelude KeyedFdChooseRule\n\
         noncomputable section\n\
         set_option linter.unusedVariables false\n\
         set_option maxRecDepth 10000\n",
    );
    writeln!(out, "abbrev GroupCount : Nat := {}", groups.len()).unwrap();
    out.push_str("def groupSizes (g : Fin GroupCount) : Nat :=\n  match g.val with\n");
    for (i, g) in groups.iter().enumerate() {
        writeln!(out, "  | {i} => {}", g.size).unwrap();
    }
    out.push_str("  | _ => 0\n");
    writeln!(
        out,
        "abbrev MapId := Fin {}\n\
         abbrev MsgSetId := Fin {}\n\
         abbrev InitBranchId := Fin {}\n\
         abbrev BranchId := Fin {}",
        schema.maps.len(),
        schema.msg_sets.len(),
        init_len,
        step_cases.len()
    )
    .unwrap();
    writeln!(
        out,
        "def layout : String := {}",
        literal(&format!(
            "Keyed-FD disjoint product of {} full permutation group(s) {:?}; maps {}; msgSets {}",
            groups.len(),
            groups.iter().map(|g| &g.keys).collect::<Vec<_>>(),
            schema.maps.len(),
            schema.msg_sets.len()
        ))
    )
    .unwrap();
    writeln!(out, "def initialHIR : String := {}", literal(&format!("{initial:#?}"))).unwrap();
    for (i, c) in consts.datas.iter().enumerate() {
        writeln!(out, "def constData{i} : String := {}", literal(&c.label())).unwrap();
    }
    for (i, c) in consts.vals.iter().enumerate() {
        writeln!(out, "def constVal{i} : String := {}", literal(&c.label())).unwrap();
    }
    for (i, a) in atoms.iter().enumerate() {
        writeln!(out, "def atom{i}HIR : String := {}", literal(a)).unwrap();
    }
    for (i, b) in step_cases.iter().enumerate() {
        writeln!(out, "def branch{i}Keys : String := {}", literal(&b.key_debug)).unwrap();
    }

    let os_str = inv
        .one_shots
        .iter()
        .map(|os| {
            format!(
                "{{ mapId := ⟨{}, by decide⟩, freshValId := {}, ms := ⟨{}, by decide⟩, srcTag := {}, fixedDataIds := [{}] }}",
                os.map_id,
                os.fresh_val_id,
                os.ms,
                os.src_tag,
                join_usize(&os.fixed_data_ids)
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    let sf_str = inv
        .sources
        .iter()
        .map(|sf| {
            format!(
                "{{ ms := ⟨{}, by decide⟩, srcTag := {}, symArity := {}, active := {} }}",
                sf.ms,
                sf.src_tag,
                sf.sym_arity,
                active_lean(sf.active)
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    let pm_str = inv
        .prov_maps
        .iter()
        .map(|pm| {
            format!(
                "{{ mapId := ⟨{}, by decide⟩, symKeyCoords := [{}], ms := ⟨{}, by decide⟩, srcTag := {}, active := {} }}",
                pm.map_id,
                join_usize(&pm.sym_key_coords),
                pm.ms,
                pm.src_tag,
                active_lean(pm.active)
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    let dt_str = inv
        .derived
        .iter()
        .map(|dt| {
            format!(
                "{{ ms := ⟨{}, by decide⟩, dstTag := {}, srcTag := {}, active := {} }}",
                dt.ms,
                dt.dst_tag,
                dt.src_tag,
                active_lean(dt.active)
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        out,
        "def invSpec : FDInvSpec MapId MsgSetId :=\n\
         \x20 {{ oneShots := [{os_str}],\n\
         \x20   sources := [{sf_str}],\n\
         \x20   provMaps := [{pm_str}],\n\
         \x20   derived := [{dt_str}] }}"
    )
    .unwrap();
}

#[allow(clippy::too_many_arguments)]
fn write_operations(
    out: &mut String,
    num_groups: usize,
    init_cases: &[FdInitBranch],
    step_cases: &[FdStepBranch],
    observation: &FdChoiceTest,
    init_observation: &FdChoiceTest,
    constraint_test: &FdChoiceTest,
    action_constraint_test: &FdPureTest,
    action_observation: &FdPureTest,
) {
    out.push_str("def initBranch (ib : InitBranchId) : FDInitBranch MapId MsgSetId :=\n  match ib.val with\n");
    for (i, ic) in init_cases.iter().enumerate() {
        let mut mp_arms = String::new();
        for (mid, spec) in ic.map_inits.iter().enumerate() {
            let _ = write!(
                mp_arms,
                " | {mid} => {{ initDataIds := [{}], initValId := {}, initMetaId := {} }}",
                join_usize(&spec.init_data_ids),
                spec.init_val_id,
                spec.init_meta_id
            );
        }
        let mut ms_arms = String::new();
        for (ms_id, &emp) in ic.msg_empty.iter().enumerate() {
            let _ = write!(ms_arms, " | {ms_id} => {}", if emp { "true" } else { "false" });
        }
        writeln!(
            out,
            "  | {i} => {{ mapInit := fun mp => match mp.val with{mp_arms} | _ => {{ initDataIds := [], initValId := 0, initMetaId := 0 }},\n\
             \x20          msgEmpty := fun ms => match ms.val with{ms_arms} | _ => false }}"
        )
        .unwrap();
    }
    out.push_str("  | _ => { mapInit := fun _ => { initDataIds := [], initValId := 0, initMetaId := 0 }, msgEmpty := fun _ => false }\n");

    out.push_str("def stepBranch (b : BranchId) : FDStepBranch GroupCount MapId MsgSetId :=\n  match b.val with\n");
    for (i, sb) in step_cases.iter().enumerate() {
        let ksub_str =
            sb.k_subsets.iter().map(|&(mask, card)| format!("({}, {card})", mask_lean(num_groups, mask))).collect::<Vec<_>>().join(", ");
        let mb_str = sb.msg_binders.iter().map(|&ms| format!("⟨{ms}, by decide⟩")).collect::<Vec<_>>().join(", ");
        let ext_str = sb
            .extremums
            .iter()
            .map(|eb| {
                format!(
                    "{{ isMax := {}, ms := ⟨{}, by decide⟩, baseDataId := {}, filter := {}, projCoord := {} }}",
                    if eb.is_max { "true" } else { "false" },
                    eb.ms,
                    eb.base_data_id,
                    pure_test_lean(num_groups, &eb.filter),
                    eb.proj_coord
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        let mw_str = sb.map_writes.iter().map(|w| map_write_lean(num_groups, w)).collect::<Vec<_>>().join(", ");
        let mut ms_arms = String::new();
        for (ms_id, stp) in sb.msg_steps.iter().enumerate() {
            let _ = write!(ms_arms, " | {ms_id} => {}", msg_step_lean(num_groups, stp));
        }
        writeln!(
            out,
            "  | {i} => {{\n\
             \x20   kSubsets := [{ksub_str}],\n\
             \x20   msgBinders := [{mb_str}],\n\
             \x20   preGuard := {},\n\
             \x20   extremums := [{ext_str}],\n\
             \x20   midGuard := {},\n\
             \x20   postGuard := {},\n\
             \x20   mapWrites := [{mw_str}],\n\
             \x20   msgSteps := fun ms => match ms.val with{ms_arms} | _ => FDMsgStep.keep\n\
             \x20 }}",
            pure_test_lean(num_groups, &sb.pre_guard),
            pure_test_lean(num_groups, &sb.mid_guard),
            choice_test_lean(num_groups, &sb.post_guard)
        )
        .unwrap();
    }
    out.push_str(
        "  | _ => { kSubsets := [], msgBinders := [], preGuard := FDPureTest.truth false, extremums := [],\n\
         \x20          midGuard := FDPureTest.truth false, postGuard := FDChoiceTest.pure (FDPureTest.truth false),\n\
         \x20          mapWrites := [], msgSteps := fun _ => FDMsgStep.keep }\n",
    );

    writeln!(
        out,
        "def operations : FDOperations GroupCount MapId MsgSetId InitBranchId BranchId :=\n\
         \x20 {{ inv := invSpec,\n\
         \x20   initBranch := initBranch,\n\
         \x20   stepBranch := stepBranch,\n\
         \x20   observation := {},\n\
         \x20   initObservation := {},\n\
         \x20   constraintTest := {},\n\
         \x20   actionConstraintTest := {},\n\
         \x20   actionObservation := {} }}",
        choice_test_lean(num_groups, observation),
        choice_test_lean(num_groups, init_observation),
        choice_test_lean(num_groups, constraint_test),
        pure_test_lean(num_groups, action_constraint_test),
        pure_test_lean(num_groups, action_observation),
    )
    .unwrap();

    out.push_str(
        "variable {C Meta D V W : Type}\n\
         variable (sem : FDSemantics GroupCount groupSizes C MapId MsgSetId Meta D V InitBranchId BranchId W)\n\
         def model : FDModel GroupCount groupSizes C MapId MsgSetId Meta D V InitBranchId BranchId W where\n\
         \x20 ops := operations\n\
         \x20 sem := sem\n\
         \x20 allMS := List.finRange _\n\
         \x20 completeMS := List.mem_finRange\n\
         \x20 allIB := List.finRange _\n\
         \x20 completeIB := List.mem_finRange\n\
         \x20 allB := List.finRange _\n\
         \x20 completeB := List.mem_finRange\n\
         \x20 opsValid := by decide\n",
    );
}

fn active_lean(a: ActiveGuard) -> String {
    match a {
        None => "none".to_string(),
        Some((coord, sent)) => format!("some ({coord}, {sent})"),
    }
}

fn join_usize(xs: &[usize]) -> String {
    xs.iter().map(usize::to_string).collect::<Vec<_>>().join(", ")
}

fn mask_lean(num_groups: usize, mask: GroupMask) -> String {
    let mut arms = String::new();
    for g in 0..num_groups {
        if (mask & (1u16 << g)) != 0 {
            let _ = write!(arms, " | {g} => true");
        }
    }
    format!("(fun g : Fin GroupCount => match g.val with{arms} | _ => false)")
}

fn key_ref_lean(kr: &FdKeyRef) -> String {
    match kr {
        FdKeyRef::Bound(i) => format!("FDKeyRef.bound {i}"),
        FdKeyRef::MsgFdKey(mi, ci) => format!("FDKeyRef.msgFDKey {mi} {ci}"),
        FdKeyRef::MsgExtraKey(mi, ci) => format!("FDKeyRef.msgExtraKey {mi} {ci}"),
    }
}

fn key_list_lean(krs: &[FdKeyRef]) -> String {
    format!("[{}]", krs.iter().map(key_ref_lean).collect::<Vec<_>>().join(", "))
}

fn leaf_spec_lean(spec: &FdLeafSpec) -> String {
    let reads =
        spec.map_reads.iter().map(|(mid, krs)| format!("(⟨{mid}, by decide⟩, {})", key_list_lean(krs))).collect::<Vec<_>>().join(", ");
    format!("{{ id := {}, mapReads := [{reads}] }}", spec.id)
}

fn data_ref_lean(dr: &FdDataRef) -> String {
    match dr {
        FdDataRef::ConstData(cid) => format!("FDDataRef.constData {cid}"),
        FdDataRef::LocalData(idx) => format!("FDDataRef.localData {idx}"),
        FdDataRef::MsgFdData(mi, ci) => format!("FDDataRef.msgFDData {mi} {ci}"),
        FdDataRef::MapTrackedData(mid, krs, ci) => {
            format!("FDDataRef.mapTrackedData ⟨{mid}, by decide⟩ {} {ci}", key_list_lean(krs))
        }
        FdDataRef::Leaf(spec) => format!("FDDataRef.leaf {}", leaf_spec_lean(spec)),
    }
}

fn key_spec_lean(ks: &FdKeySpec) -> String {
    let dks = ks.data_keys.iter().map(data_ref_lean).collect::<Vec<_>>().join(", ");
    format!("{{ symKeys := {}, dataKeys := [{dks}] }}", key_list_lean(&ks.sym_keys))
}

fn pure_test_lean(ng: usize, t: &FdPureTest) -> String {
    match t {
        FdPureTest::Truth(b) => format!("FDPureTest.truth {}", if *b { "true" } else { "false" }),
        FdPureTest::Leaf(spec) => format!("FDPureTest.leaf {}", leaf_spec_lean(spec)),
        FdPureTest::KeyEq(a, b) => format!("FDPureTest.keyEq ({}) ({})", key_ref_lean(a), key_ref_lean(b)),
        FdPureTest::InGroup(k, m) => format!("FDPureTest.inGroup ({}) {}", key_ref_lean(k), mask_lean(ng, *m)),
        FdPureTest::InSubset(k, si) => format!("FDPureTest.inSubset ({}) {si}", key_ref_lean(k)),
        FdPureTest::MsgTagEq(mi, tag) => format!("FDPureTest.msgTagEq {mi} {tag}"),
        FdPureTest::DataEqConst(dr, cid) => format!("FDPureTest.dataEqConst ({}) {cid}", data_ref_lean(dr)),
        FdPureTest::DataNeqConst(dr, cid) => format!("FDPureTest.dataNeqConst ({}) {cid}", data_ref_lean(dr)),
        FdPureTest::MapEqConst(mid, krs, cid) => {
            format!("FDPureTest.mapEqConst ⟨{mid}, by decide⟩ {} {cid}", key_list_lean(krs))
        }
        FdPureTest::MsgKeyAbsent(ms, tag, ks) => {
            format!("FDPureTest.msgKeyAbsent ⟨{ms}, by decide⟩ {tag} {}", key_spec_lean(ks))
        }
        FdPureTest::MsgKeyAgree(ms, tag, ks, vs) => {
            format!("FDPureTest.msgKeyAgree ⟨{ms}, by decide⟩ {tag} {} {}", key_spec_lean(ks), leaf_spec_lean(vs))
        }
        FdPureTest::Conj(a, b) => format!("FDPureTest.conj ({}) ({})", pure_test_lean(ng, a), pure_test_lean(ng, b)),
        FdPureTest::Disj(a, b) => format!("FDPureTest.disj ({}) ({})", pure_test_lean(ng, a), pure_test_lean(ng, b)),
        FdPureTest::Neg(a) => format!("FDPureTest.neg ({})", pure_test_lean(ng, a)),
        FdPureTest::All(m, b) => format!("FDPureTest.all {} ({})", mask_lean(ng, *m), pure_test_lean(ng, b)),
        FdPureTest::ExistsKey(m, b) => format!("FDPureTest.existsKey {} ({})", mask_lean(ng, *m), pure_test_lean(ng, b)),
        FdPureTest::AllSubset(si, m, b) => format!("FDPureTest.allSubset {si} {} ({})", mask_lean(ng, *m), pure_test_lean(ng, b)),
        FdPureTest::SomeSubset(si, m, b) => format!("FDPureTest.someSubset {si} {} ({})", mask_lean(ng, *m), pure_test_lean(ng, b)),
        FdPureTest::SomeKSubset(m, card, b) => {
            format!("FDPureTest.someKSubset {} {card} ({})", mask_lean(ng, *m), pure_test_lean(ng, b))
        }
        FdPureTest::MsgAll(ms, b) => format!("FDPureTest.msgAll ⟨{ms}, by decide⟩ ({})", pure_test_lean(ng, b)),
        FdPureTest::MsgSome(ms, b) => format!("FDPureTest.msgSome ⟨{ms}, by decide⟩ ({})", pure_test_lean(ng, b)),
        FdPureTest::BindData(dr, b) => format!("FDPureTest.bindData ({}) ({})", data_ref_lean(dr), pure_test_lean(ng, b)),
    }
}

fn choice_expr_lean(ng: usize, e: &FdChoiceExpr) -> String {
    match e {
        FdChoiceExpr::Pure(spec) => format!("FDChoiceExpr.pure {}", leaf_spec_lean(spec)),
        FdChoiceExpr::ConstVal(cid) => format!("FDChoiceExpr.constVal {cid}"),
        FdChoiceExpr::Ite(c, y, n) => {
            format!("FDChoiceExpr.ite ({}) ({}) ({})", pure_test_lean(ng, c), choice_expr_lean(ng, y), choice_expr_lean(ng, n))
        }
        FdChoiceExpr::KeyedProj { ms, tag, target_key, extra_filter } => {
            format!("FDChoiceExpr.keyedProj ⟨{ms}, by decide⟩ {tag} {} ({})", key_spec_lean(target_key), pure_test_lean(ng, extra_filter))
        }
        FdChoiceExpr::BindKeyedProj { ms, tag, target_key, extra_filter, body } => format!(
            "FDChoiceExpr.bindKeyedProj ⟨{ms}, by decide⟩ {tag} {} ({}) ({})",
            key_spec_lean(target_key),
            pure_test_lean(ng, extra_filter),
            choice_expr_lean(ng, body)
        ),
    }
}

fn choice_test_lean(ng: usize, t: &FdChoiceTest) -> String {
    match t {
        FdChoiceTest::Pure(pt) => format!("FDChoiceTest.pure ({})", pure_test_lean(ng, pt)),
        FdChoiceTest::Conj(a, b) => format!("FDChoiceTest.conj ({}) ({})", choice_test_lean(ng, a), choice_test_lean(ng, b)),
        FdChoiceTest::Disj(a, b) => format!("FDChoiceTest.disj ({}) ({})", choice_test_lean(ng, a), choice_test_lean(ng, b)),
        FdChoiceTest::Neg(a) => format!("FDChoiceTest.neg ({})", choice_test_lean(ng, a)),
        FdChoiceTest::Ite(c, y, n) => {
            format!("FDChoiceTest.ite ({}) ({}) ({})", pure_test_lean(ng, c), choice_test_lean(ng, y), choice_test_lean(ng, n))
        }
        FdChoiceTest::BindKeyedProj { ms, tag, target_key, extra_filter, body } => format!(
            "FDChoiceTest.bindKeyedProj ⟨{ms}, by decide⟩ {tag} {} ({}) ({})",
            key_spec_lean(target_key),
            pure_test_lean(ng, extra_filter),
            choice_test_lean(ng, body)
        ),
    }
}

fn map_write_lean(ng: usize, w: &FdMapWrite) -> String {
    let kind_s = match &w.kind {
        FdMapWriteKind::ConstVal(cid, ms) => format!("FDMapWriteKind.constVal {cid} {}", leaf_spec_lean(ms)),
        FdMapWriteKind::KeepTracked(ms) => format!("FDMapWriteKind.keepTracked {}", leaf_spec_lean(ms)),
        FdMapWriteKind::CopyFromMsg(mi, ms) => format!("FDMapWriteKind.copyFromMsg {mi} {}", leaf_spec_lean(ms)),
        FdMapWriteKind::General(drs, ve, ms) => {
            let drs_s = drs.iter().map(data_ref_lean).collect::<Vec<_>>().join(", ");
            format!("FDMapWriteKind.general [{drs_s}] ({}) {}", choice_expr_lean(ng, ve), leaf_spec_lean(ms))
        }
    };
    format!("{{ mapId := ⟨{}, by decide⟩, keyRefs := {}, kind := {kind_s} }}", w.map_id, key_list_lean(&w.key_refs))
}

fn msg_step_lean(ng: usize, step: &FdMsgStep) -> String {
    match step {
        FdMsgStep::Keep => "FDMsgStep.keep".to_string(),
        FdMsgStep::Insert { tag, fd_key, extra_keys, meta_spec, val_src } => {
            let vs_s = match val_src.as_ref() {
                FdMsgValSource::Expr(ve) => format!("FDMsgValSource.expr ({})", choice_expr_lean(ng, ve)),
                FdMsgValSource::FromMapSlot(mid, krs) => {
                    format!("FDMsgValSource.fromMapSlot ⟨{mid}, by decide⟩ {}", key_list_lean(krs))
                }
                FdMsgValSource::FromMsg(mi) => format!("FDMsgValSource.fromMsg {mi}"),
            };
            format!("FDMsgStep.insert {tag} {} {} {} ({vs_s})", key_spec_lean(fd_key), key_list_lean(extra_keys), leaf_spec_lean(meta_spec))
        }
    }
}
