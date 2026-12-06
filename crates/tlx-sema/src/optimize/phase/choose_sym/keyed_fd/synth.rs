//! Structural invariant synthesis and exact Rust mirror of `KeyedFdChooseRule.checkOpsValid`.

use std::collections::BTreeSet;

use super::ir::*;

/// Synthesize a minimal `FdInvSpec` and verify it against the exact Rust mirror
/// of `KeyedFdChooseRule.checkOpsValid`. Returns `None` if any choice or invariant
/// obligation cannot be discharged soundly.
pub(super) fn synthesize_and_check_inv(
    num_maps: usize,
    num_msgs: usize,
    init_cases: &[FdInitBranch],
    step_cases: &[FdStepBranch],
    observation: &FdChoiceTest,
    init_observation: &FdChoiceTest,
    constraint_test: &FdChoiceTest,
) -> Option<FdInvSpec> {
    let mut inv = FdInvSpec { one_shots: discover_one_shots(num_maps, init_cases, step_cases), ..FdInvSpec::default() };

    let base_sources = discover_base_sources(&inv, init_cases, step_cases);
    let mut source_set: BTreeSet<SourceFdSpec> =
        base_sources.iter().map(|&(ms, src_tag, sym_arity)| SourceFdSpec { ms, src_tag, sym_arity, active: None }).collect();
    inv.sources = source_set.iter().cloned().collect();

    inv.prov_maps = discover_prov_maps(&inv, &base_sources, init_cases, step_cases);
    inv.derived = discover_derived_tags(&mut inv, &base_sources, init_cases, step_cases);

    for dt in &inv.derived {
        if let Some(&(_, _, sym_arity)) = base_sources.iter().find(|&&(ms, st, _)| ms == dt.ms && st == dt.src_tag) {
            source_set.insert(SourceFdSpec { ms: dt.ms, src_tag: dt.src_tag, sym_arity, active: dt.active });
        }
    }
    inv.sources = source_set.into_iter().collect();

    check_ops_valid(num_msgs, init_cases, step_cases, &inv, observation, init_observation, constraint_test).then_some(inv)
}

fn discover_one_shots(num_maps: usize, init_cases: &[FdInitBranch], step_cases: &[FdStepBranch]) -> Vec<OneShotSpec> {
    let mut one_shot_set = BTreeSet::new();
    for map_id in 0..num_maps {
        let fresh_val_id = init_cases[0].map_inits[map_id].init_val_id;
        if !init_cases.iter().all(|ic| ic.map_inits[map_id].init_val_id == fresh_val_id) {
            continue;
        }
        for sb in step_cases {
            for (ms, step) in sb.msg_steps.iter().enumerate() {
                let FdMsgStep::Insert { tag, fd_key, val_src, .. } = step else {
                    continue;
                };
                if !matches!(val_src.as_ref(), FdMsgValSource::Expr(_)) {
                    continue;
                }
                let fixed_data_ids: Option<Vec<usize>> = fd_key
                    .data_keys
                    .iter()
                    .map(|dr| match dr {
                        FdDataRef::ConstData(cid) => Some(*cid),
                        _ => None,
                    })
                    .collect();
                let Some(fixed_data_ids) = fixed_data_ids else { continue };
                if guard_implies_map_const(map_id, &fd_key.sym_keys, fresh_val_id, &sb.pre_guard)
                    || guard_implies_map_const(map_id, &fd_key.sym_keys, fresh_val_id, &sb.mid_guard)
                {
                    let cand = OneShotSpec { map_id, fresh_val_id, ms, src_tag: *tag, fixed_data_ids };
                    if init_cases.iter().all(|ic| check_init_one_shot(&cand, ic))
                        && step_cases.iter().all(|b| check_step_one_shot(&cand, b))
                    {
                        one_shot_set.insert(cand);
                    }
                }
            }
        }
    }
    one_shot_set.into_iter().collect()
}

fn discover_base_sources(inv: &FdInvSpec, init_cases: &[FdInitBranch], step_cases: &[FdStepBranch]) -> BTreeSet<(usize, usize, usize)> {
    let mut base_sources = BTreeSet::new();
    for sb in step_cases {
        for (ms, step) in sb.msg_steps.iter().enumerate() {
            if let FdMsgStep::Insert { tag, fd_key, val_src, .. } = step {
                if !matches!(val_src.as_ref(), FdMsgValSource::Expr(_)) {
                    continue;
                }
                let cand = SourceFdSpec { ms, src_tag: *tag, sym_arity: fd_key.sym_keys.len(), active: None };
                if init_cases.iter().all(|ic| check_init_source(&cand, ic)) && step_cases.iter().all(|b| check_step_source(inv, &cand, b)) {
                    base_sources.insert((ms, *tag, fd_key.sym_keys.len()));
                }
            }
        }
    }
    base_sources
}

fn discover_prov_maps(
    inv: &FdInvSpec,
    base_sources: &BTreeSet<(usize, usize, usize)>,
    init_cases: &[FdInitBranch],
    step_cases: &[FdStepBranch],
) -> Vec<ProvMapSpec> {
    let mut prov_map_set = BTreeSet::new();
    for sb in step_cases {
        for wr in &sb.map_writes {
            let FdMapWriteKind::CopyFromMsg(mi, _) = wr.kind else { continue };
            let Some(&ms) = sb.msg_binders.get(mi) else { continue };
            for &(s_ms, src_tag, sym_arity) in base_sources {
                if s_ms != ms || !guard_implies_msg_tag(mi, src_tag, &sb.pre_guard) {
                    continue;
                }
                let mut coords = Vec::with_capacity(sym_arity);
                for idx in 0..sym_arity {
                    let Some(c) = wr.key_refs.iter().position(|kr| *kr == FdKeyRef::MsgFdKey(mi, idx)) else {
                        coords.clear();
                        break;
                    };
                    coords.push(c);
                }
                if coords.len() != sym_arity {
                    continue;
                }
                let init_data = &init_cases[0].map_inits[wr.map_id].init_data_ids;
                for (coord, &sent_cid) in init_data.iter().enumerate() {
                    let cand =
                        ProvMapSpec { map_id: wr.map_id, sym_key_coords: coords.clone(), ms, src_tag, active: Some((coord, sent_cid)) };
                    if init_cases.iter().all(|ic| check_init_prov_map(&cand, ic))
                        && step_cases.iter().all(|b| check_step_prov_map(inv, &cand, b))
                    {
                        prov_map_set.insert(cand);
                    }
                }
            }
        }
    }
    prov_map_set.into_iter().collect()
}

fn discover_derived_tags(
    inv: &mut FdInvSpec,
    base_sources: &BTreeSet<(usize, usize, usize)>,
    init_cases: &[FdInitBranch],
    step_cases: &[FdStepBranch],
) -> Vec<DerivedTagSpec> {
    let mut derived_set: BTreeSet<DerivedTagSpec> = BTreeSet::new();
    for _ in 0..4 {
        let prev_len = derived_set.len();
        inv.derived = derived_set.iter().cloned().collect();
        for sb in step_cases {
            for (ms, step) in sb.msg_steps.iter().enumerate() {
                let FdMsgStep::Insert { tag, fd_key, val_src, .. } = step else { continue };
                match val_src.as_ref() {
                    FdMsgValSource::FromMapSlot(mid, krs) => {
                        for pm in &inv.prov_maps {
                            if pm.map_id == *mid
                                && pm.ms == ms
                                && pick_key_refs(&pm.sym_key_coords, krs).as_deref() == Some(fd_key.sym_keys.as_slice())
                            {
                                let cand = DerivedTagSpec { ms, dst_tag: *tag, src_tag: pm.src_tag, active: pm.active };
                                if init_cases.iter().all(|ic| check_init_derived(&cand, ic))
                                    && step_cases.iter().all(|b| check_step_derived(inv, &cand, b))
                                {
                                    derived_set.insert(cand);
                                }
                            }
                        }
                    }
                    FdMsgValSource::FromMsg(mi) if sb.msg_binders.get(*mi) == Some(&ms) => {
                        for &(s_ms, src_tag, _) in base_sources {
                            if s_ms == ms && guard_implies_msg_tag(*mi, src_tag, &sb.pre_guard) {
                                let cand = DerivedTagSpec { ms, dst_tag: *tag, src_tag, active: None };
                                if init_cases.iter().all(|ic| check_init_derived(&cand, ic))
                                    && step_cases.iter().all(|b| check_step_derived(inv, &cand, b))
                                {
                                    derived_set.insert(cand);
                                }
                            }
                        }
                        let cur_derived: Vec<DerivedTagSpec> = derived_set.iter().cloned().collect();
                        for dt2 in cur_derived {
                            if dt2.ms == ms && guard_implies_msg_tag(*mi, dt2.dst_tag, &sb.pre_guard) {
                                let cand = DerivedTagSpec { ms, dst_tag: *tag, src_tag: dt2.src_tag, active: dt2.active };
                                if init_cases.iter().all(|ic| check_init_derived(&cand, ic))
                                    && step_cases.iter().all(|b| check_step_derived(inv, &cand, b))
                                {
                                    derived_set.insert(cand);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if derived_set.len() == prev_len {
            break;
        }
    }
    derived_set.into_iter().collect()
}

pub(super) fn check_ops_valid(
    num_msgs: usize,
    init_cases: &[FdInitBranch],
    step_cases: &[FdStepBranch],
    inv: &FdInvSpec,
    observation: &FdChoiceTest,
    init_observation: &FdChoiceTest,
    constraint_test: &FdChoiceTest,
) -> bool {
    let init_ok = init_cases.iter().all(|br| {
        inv.one_shots.iter().all(|os| check_init_one_shot(os, br))
            && inv.sources.iter().all(|sf| check_init_source(sf, br))
            && inv.prov_maps.iter().all(|pm| check_init_prov_map(pm, br))
            && inv.derived.iter().all(|dt| check_init_derived(dt, br))
    });
    let step_ok = step_cases.iter().all(|br| {
        inv.one_shots.iter().all(|os| check_step_one_shot(os, br))
            && inv.sources.iter().all(|sf| check_step_source(inv, sf, br))
            && inv.prov_maps.iter().all(|pm| check_step_prov_map(inv, pm, br))
            && inv.derived.iter().all(|dt| check_step_derived(inv, dt, br))
            && check_step_branch_choices(inv, num_msgs, br)
    });
    init_ok
        && step_ok
        && check_choice_test_justified(inv, &[], observation)
        && check_choice_test_justified(inv, &[], init_observation)
        && check_choice_test_justified(inv, &[], constraint_test)
}

fn check_init_one_shot(os: &OneShotSpec, br: &FdInitBranch) -> bool {
    br.msg_empty[os.ms]
}

fn check_init_source(sf: &SourceFdSpec, br: &FdInitBranch) -> bool {
    br.msg_empty[sf.ms]
}

fn check_init_prov_map(pm: &ProvMapSpec, br: &FdInitBranch) -> bool {
    match pm.active {
        None => false,
        Some((coord, sent_cid)) => match br.map_inits[pm.map_id].init_data_ids.get(coord) {
            Some(&c) => c == sent_cid,
            None => true,
        },
    }
}

fn check_init_derived(dt: &DerivedTagSpec, br: &FdInitBranch) -> bool {
    br.msg_empty[dt.ms]
}

fn check_step_one_shot(os: &OneShotSpec, b: &FdStepBranch) -> bool {
    let writes_ok = b.map_writes.iter().all(|w| {
        if w.map_id == os.map_id {
            match &w.kind {
                FdMapWriteKind::ConstVal(cid, _) => *cid != os.fresh_val_id,
                FdMapWriteKind::KeepTracked(_) => true,
                _ => false,
            }
        } else {
            true
        }
    });
    let msg_ok = match &b.msg_steps[os.ms] {
        FdMsgStep::Keep => true,
        FdMsgStep::Insert { tag, fd_key, val_src, .. } => {
            if *tag == os.src_tag {
                match val_src.as_ref() {
                    FdMsgValSource::Expr(_) => {
                        data_list_neq_consts(&fd_key.data_keys, &os.fixed_data_ids, &b.mid_guard)
                            || (b.extremums.is_empty() && data_list_neq_consts(&fd_key.data_keys, &os.fixed_data_ids, &b.pre_guard))
                            || b.map_writes.iter().any(|w| {
                                w.map_id == os.map_id
                                    && w.key_refs == fd_key.sym_keys
                                    && matches!(&w.kind, FdMapWriteKind::ConstVal(cid, _) if *cid != os.fresh_val_id)
                            })
                    }
                    _ => false,
                }
            } else {
                true
            }
        }
    };
    writes_ok && msg_ok
}

fn check_step_source(inv: &FdInvSpec, sf: &SourceFdSpec, b: &FdStepBranch) -> bool {
    match &b.msg_steps[sf.ms] {
        FdMsgStep::Keep => true,
        FdMsgStep::Insert { tag, fd_key, val_src, .. } => {
            if *tag == sf.src_tag {
                if fd_key.sym_keys.len() != sf.sym_arity {
                    return false;
                }
                match val_src.as_ref() {
                    FdMsgValSource::Expr(vexpr) => {
                        guard_implies_key_absent(sf.ms, sf.src_tag, fd_key, &b.mid_guard)
                            || (b.extremums.is_empty() && guard_implies_key_absent(sf.ms, sf.src_tag, fd_key, &b.pre_guard))
                            || matches!(vexpr, FdChoiceExpr::Pure(vs) if
                                guard_implies_key_agree(sf.ms, sf.src_tag, fd_key, vs, &b.mid_guard)
                                || (b.extremums.is_empty() && guard_implies_key_agree(sf.ms, sf.src_tag, fd_key, vs, &b.pre_guard))
                            )
                            || inv.one_shots.iter().any(|os| {
                                os.ms == sf.ms
                                    && os.src_tag == sf.src_tag
                                    && fd_key.data_keys == os.fixed_data_ids.iter().copied().map(FdDataRef::ConstData).collect::<Vec<_>>()
                                    && (guard_implies_map_const(os.map_id, &fd_key.sym_keys, os.fresh_val_id, &b.pre_guard)
                                        || guard_implies_map_const(os.map_id, &fd_key.sym_keys, os.fresh_val_id, &b.mid_guard))
                            })
                    }
                    _ => false,
                }
            } else {
                true
            }
        }
    }
}

fn pick_key_refs(coords: &[usize], krs: &[FdKeyRef]) -> Option<Vec<FdKeyRef>> {
    coords.iter().map(|&i| krs.get(i).cloned()).collect()
}

fn check_step_prov_map(inv: &FdInvSpec, pm: &ProvMapSpec, b: &FdStepBranch) -> bool {
    b.map_writes.iter().all(|w| {
        if w.map_id == pm.map_id {
            match &w.kind {
                FdMapWriteKind::KeepTracked(_) => true,
                FdMapWriteKind::CopyFromMsg(mi, _) => {
                    inv.sources.iter().any(|sf| sf.ms == pm.ms && sf.src_tag == pm.src_tag && sf.sym_arity == pm.sym_key_coords.len())
                        && b.msg_binders.get(*mi) == Some(&pm.ms)
                        && guard_implies_msg_tag(*mi, pm.src_tag, &b.pre_guard)
                        && pick_key_refs(&pm.sym_key_coords, &w.key_refs)
                            .is_some_and(|skrs| skrs.iter().enumerate().all(|(idx, kr)| *kr == FdKeyRef::MsgFdKey(*mi, idx)))
                }
                _ => false,
            }
        } else {
            true
        }
    })
}

fn check_step_derived(inv: &FdInvSpec, dt: &DerivedTagSpec, b: &FdStepBranch) -> bool {
    match &b.msg_steps[dt.ms] {
        FdMsgStep::Keep => true,
        FdMsgStep::Insert { tag, fd_key, val_src, .. } => {
            if *tag == dt.dst_tag {
                match val_src.as_ref() {
                    FdMsgValSource::FromMapSlot(mid, krs) => inv.prov_maps.iter().any(|pm| {
                        pm.map_id == *mid
                            && pm.ms == dt.ms
                            && pm.src_tag == dt.src_tag
                            && pm.active == dt.active
                            && pick_key_refs(&pm.sym_key_coords, krs).as_deref() == Some(fd_key.sym_keys.as_slice())
                    }),
                    FdMsgValSource::FromMsg(mi) => {
                        b.msg_binders.get(*mi) == Some(&dt.ms)
                            && (guard_implies_msg_tag(*mi, dt.src_tag, &b.pre_guard)
                                || inv.derived.iter().any(|dt2| {
                                    dt2.ms == dt.ms
                                        && dt2.src_tag == dt.src_tag
                                        && dt2.active == dt.active
                                        && guard_implies_msg_tag(*mi, dt2.dst_tag, &b.pre_guard)
                                }))
                    }
                    FdMsgValSource::Expr(_) => false,
                }
            } else {
                true
            }
        }
    }
}

fn check_step_branch_choices(inv: &FdInvSpec, num_msgs: usize, b: &FdStepBranch) -> bool {
    let mut neqs = guard_val_free_neqs(&b.mid_guard);
    if b.extremums.is_empty() {
        neqs.extend(guard_val_free_neqs(&b.pre_guard));
    }
    check_choice_test_justified(inv, &neqs, &b.post_guard)
        && b.map_writes.iter().all(|w| match &w.kind {
            FdMapWriteKind::General(_, ve, _) => check_choice_expr_justified(inv, &neqs, ve),
            _ => true,
        })
        && (0..num_msgs).all(|ms| match &b.msg_steps[ms] {
            FdMsgStep::Keep => true,
            FdMsgStep::Insert { val_src, .. } => match val_src.as_ref() {
                FdMsgValSource::Expr(ve) => check_choice_expr_justified(inv, &neqs, ve),
                _ => true,
            },
        })
}

fn guard_implies_key_absent(ms: usize, tag: usize, ks: &FdKeySpec, g: &FdPureTest) -> bool {
    match g {
        FdPureTest::MsgKeyAbsent(ms2, tag2, ks2) => *ms2 == ms && *tag2 == tag && ks2 == ks,
        FdPureTest::Conj(a, b) => guard_implies_key_absent(ms, tag, ks, a) || guard_implies_key_absent(ms, tag, ks, b),
        _ => false,
    }
}

fn guard_implies_key_agree(ms: usize, tag: usize, ks: &FdKeySpec, vs: &FdLeafSpec, g: &FdPureTest) -> bool {
    match g {
        FdPureTest::MsgKeyAgree(ms2, tag2, ks2, vs2) => *ms2 == ms && *tag2 == tag && ks2 == ks && vs2 == vs,
        FdPureTest::Conj(a, b) => guard_implies_key_agree(ms, tag, ks, vs, a) || guard_implies_key_agree(ms, tag, ks, vs, b),
        _ => false,
    }
}

fn guard_implies_map_const(map_id: usize, krs: &[FdKeyRef], cid: usize, g: &FdPureTest) -> bool {
    match g {
        FdPureTest::MapEqConst(mid, krs2, cid2) => *mid == map_id && krs2.as_slice() == krs && *cid2 == cid,
        FdPureTest::Conj(a, b) => guard_implies_map_const(map_id, krs, cid, a) || guard_implies_map_const(map_id, krs, cid, b),
        _ => false,
    }
}

fn guard_implies_msg_tag(mi: usize, tag: usize, g: &FdPureTest) -> bool {
    match g {
        FdPureTest::MsgTagEq(mi2, tag2) => *mi2 == mi && *tag2 == tag,
        FdPureTest::Conj(a, b) => guard_implies_msg_tag(mi, tag, a) || guard_implies_msg_tag(mi, tag, b),
        _ => false,
    }
}

fn guard_implies_data_neq(dr: &FdDataRef, cid: usize, g: &FdPureTest) -> bool {
    match g {
        FdPureTest::DataNeqConst(dr2, cid2) => dr2 == dr && *cid2 == cid,
        FdPureTest::Neg(inner) => matches!(&**inner, FdPureTest::DataEqConst(dr2, cid2) if dr2 == dr && *cid2 == cid),
        FdPureTest::Conj(a, b) => guard_implies_data_neq(dr, cid, a) || guard_implies_data_neq(dr, cid, b),
        _ => false,
    }
}

fn data_ref_neq_const(dr: &FdDataRef, cid: usize, extra_neq: &[(FdDataRef, usize)], g: &FdPureTest) -> bool {
    matches!(dr, FdDataRef::ConstData(c) if *c != cid)
        || extra_neq.iter().any(|(d, c)| d == dr && *c == cid)
        || guard_implies_data_neq(dr, cid, g)
}

fn data_list_neq_consts(drs: &[FdDataRef], cids: &[usize], g: &FdPureTest) -> bool {
    drs.len() != cids.len() || drs.iter().zip(cids).any(|(dr, &cid)| data_ref_neq_const(dr, cid, &[], g))
}

fn guard_implies_active(active: ActiveGuard, drs: &[FdDataRef], extra_neq: &[(FdDataRef, usize)], g: &FdPureTest) -> bool {
    match active {
        None => true,
        Some((coord, sent_cid)) => drs.get(coord).is_some_and(|dr| data_ref_neq_const(dr, sent_cid, extra_neq, g)),
    }
}

fn guard_val_free_neqs(g: &FdPureTest) -> Vec<(FdDataRef, usize)> {
    match g {
        FdPureTest::DataNeqConst(dr, cid) if dr.is_val_free() => vec![(dr.clone(), *cid)],
        FdPureTest::Neg(inner) => match &**inner {
            FdPureTest::DataEqConst(dr, cid) if dr.is_val_free() => vec![(dr.clone(), *cid)],
            _ => Vec::new(),
        },
        FdPureTest::Conj(a, b) => {
            let mut v = guard_val_free_neqs(a);
            v.extend(guard_val_free_neqs(b));
            v
        }
        _ => Vec::new(),
    }
}

fn ite_yes_val_free_neqs(cond: &FdPureTest) -> Vec<(FdDataRef, usize)> {
    guard_val_free_neqs(cond)
}

fn ite_no_val_free_neqs(cond: &FdPureTest) -> Vec<(FdDataRef, usize)> {
    match cond {
        FdPureTest::DataEqConst(dr, cid) if dr.is_val_free() => vec![(dr.clone(), *cid)],
        FdPureTest::Disj(a, b) => {
            let mut v = ite_no_val_free_neqs(a);
            v.extend(ite_no_val_free_neqs(b));
            v
        }
        _ => Vec::new(),
    }
}

fn check_keyed_proj_justified(inv: &FdInvSpec, neqs: &[(FdDataRef, usize)], ms: usize, tag: usize, tk: &FdKeySpec) -> bool {
    let truth = FdPureTest::Truth(true);
    inv.sources.iter().any(|sf| sf.ms == ms && sf.src_tag == tag && guard_implies_active(sf.active, &tk.data_keys, neqs, &truth))
        || inv.derived.iter().any(|dt| {
            dt.ms == ms
                && dt.dst_tag == tag
                && inv.sources.iter().any(|sf| sf.ms == ms && sf.src_tag == dt.src_tag && sf.active == dt.active)
                && guard_implies_active(dt.active, &tk.data_keys, neqs, &truth)
        })
}

fn check_choice_expr_justified(inv: &FdInvSpec, neqs: &[(FdDataRef, usize)], e: &FdChoiceExpr) -> bool {
    match e {
        FdChoiceExpr::Pure(_) | FdChoiceExpr::ConstVal(_) => true,
        FdChoiceExpr::Ite(cond, yes, no) => {
            let mut yes_neqs = ite_yes_val_free_neqs(cond);
            yes_neqs.extend_from_slice(neqs);
            let mut no_neqs = ite_no_val_free_neqs(cond);
            no_neqs.extend_from_slice(neqs);
            check_choice_expr_justified(inv, &yes_neqs, yes) && check_choice_expr_justified(inv, &no_neqs, no)
        }
        FdChoiceExpr::KeyedProj { ms, tag, target_key, .. } => check_keyed_proj_justified(inv, neqs, *ms, *tag, target_key),
        FdChoiceExpr::BindKeyedProj { ms, tag, target_key, body, .. } => {
            check_keyed_proj_justified(inv, neqs, *ms, *tag, target_key) && check_choice_expr_justified(inv, neqs, body)
        }
    }
}

fn check_choice_test_justified(inv: &FdInvSpec, neqs: &[(FdDataRef, usize)], t: &FdChoiceTest) -> bool {
    match t {
        FdChoiceTest::Pure(_) => true,
        FdChoiceTest::Conj(a, b) | FdChoiceTest::Disj(a, b) => {
            check_choice_test_justified(inv, neqs, a) && check_choice_test_justified(inv, neqs, b)
        }
        FdChoiceTest::Neg(a) => check_choice_test_justified(inv, neqs, a),
        FdChoiceTest::Ite(cond, yes, no) => {
            let mut yes_neqs = ite_yes_val_free_neqs(cond);
            yes_neqs.extend_from_slice(neqs);
            let mut no_neqs = ite_no_val_free_neqs(cond);
            no_neqs.extend_from_slice(neqs);
            check_choice_test_justified(inv, &yes_neqs, yes) && check_choice_test_justified(inv, &no_neqs, no)
        }
        FdChoiceTest::BindKeyedProj { ms, tag, target_key, body, .. } => {
            check_keyed_proj_justified(inv, neqs, *ms, *tag, target_key) && check_choice_test_justified(inv, neqs, body)
        }
    }
}
