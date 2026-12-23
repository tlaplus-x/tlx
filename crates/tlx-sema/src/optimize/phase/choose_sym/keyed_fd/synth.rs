//! Structural inductive-invariant synthesis (`SourceSpec`, `OneShotSpec`, `ProvMapSpec`,
//! `DerivedSpec`) and single-pass proof-justification assignment matching
//! `KeyedChooseEquivRule.checkOpsValid`.

use std::collections::BTreeSet;

use super::lower::{
    ChooseJust, DerivedAddJust, LoweredModel, MapInitLowered, MapStepLowered, ProvUpdateJust, RawChooseSite, RecAddLowered, SimpleExpr,
    SourceAddJust, StepBranchLowered, StepItemLowered,
};
use super::schema::ModelSchema;
use crate::optimize::phase::equiv_sym::fold_form_conj;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct SourceSpec {
    pub msid: usize,
    pub tag_field: usize,
    pub tag_atom: usize,
    pub key_fields: Vec<usize>,
    pub val_field: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum KeySlotSpec {
    MapKey(usize),
    ConstAtom(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct OneShotSpec {
    pub source_idx: usize,
    pub map_id: usize,
    pub guard_field: Option<usize>,
    pub fresh_atom: usize,
    pub key_match: Vec<KeySlotSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum MapKeyBinding {
    MapKey(usize),
    EntryField(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ProvMapSpec {
    pub source_idx: usize,
    pub map_id: usize,
    pub record_fields: Vec<usize>,
    pub active_field: usize,
    pub sentinel_atom: usize,
    pub key_bindings: Vec<MapKeyBinding>,
    pub val_field: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct DerivedSpec {
    pub source_idx: usize,
    pub msid: usize,
    pub tag_field: usize,
    pub tag_atom: usize,
    pub active_field: Option<usize>,
    pub sentinel_atom: Option<usize>,
    pub key_fields: Vec<usize>,
    pub val_field: usize,
}

#[derive(Clone, Debug, Default)]
pub(super) struct FDInvSpec {
    pub sources: Vec<SourceSpec>,
    pub one_shots: Vec<OneShotSpec>,
    pub prov_maps: Vec<ProvMapSpec>,
    pub derived: Vec<DerivedSpec>,
}

/// Synthesized invariant together with per-`ProvMapSpec` step justifications computed
/// once during synthesis so finalization does not re-search `MapStep` branches.
#[derive(Clone, Debug, Default)]
struct SynthPlan {
    inv: FDInvSpec,
    prov_map_steps: Vec<Vec<ProvUpdateJust>>,
}

/// Synthesize `FDInvSpec` and populate every branch/site justification in `model`.
/// Returns `None` if any `CHOOSE` site cannot be justified inductively.
pub(super) fn synthesize_inv(schema: &ModelSchema, model: &mut LoweredModel) -> Option<FDInvSpec> {
    if model.total_choose_sites == 0 {
        return None;
    }

    let mut plan = SynthPlan::default();
    let demands = collect_choose_demands(model);
    if demands.is_empty() {
        return None;
    }

    for demand in demands {
        let pinned_set: BTreeSet<usize> = demand.pinned_field_ids.iter().copied().collect();
        // First try direct `SourceSpec`, otherwise try `DerivedSpec` (via `ProvMapSpec` or direct `SourceSpec` forwarding).
        if try_synthesize_source(
            schema,
            model,
            &mut plan.inv,
            demand.msid,
            demand.tag_field,
            demand.tag_atom,
            demand.proj_field,
            Some(&pinned_set),
        )
        .is_none()
        {
            ensure_derived_for_demand(schema, model, &mut plan, &demand)?;
        }
    }

    // Promote matching one-shot guards in step branches, reorder matching `guardKeyAbsent`
    // key lists to match `SourceSpec.key_fields`, and attach planned `MapStep`, `RecAdd`,
    // and `ChooseSite` justifications.
    promote_one_shot_guards(model, &plan.inv);
    align_key_absent_guards(model, &plan.inv);
    apply_prov_map_justifications(model, &plan)?;
    assign_rec_add_justifications(schema, model, &plan.inv)?;
    finalize_choose_sites(model, &plan.inv)?;

    Some(plan.inv)
}

#[derive(Clone, Debug)]
struct ChooseDemand {
    msid: usize,
    tag_field: usize,
    tag_atom: usize,
    proj_field: usize,
    pinned_field_ids: Vec<usize>,
    active_candidates: Vec<(usize, usize)>,
}

fn for_each_choose_site(model: &LoweredModel, mut f: impl FnMut(&RawChooseSite, &[(usize, SimpleExpr, usize)])) {
    for sb in &model.step_branches {
        for it in &sb.items {
            if let StepItemLowered::Choose(site) = it {
                f(site, &sb.neq_atoms);
            }
        }
    }
    for site in model.observation.choices.iter().chain(&model.init_observation.choices).chain(&model.constraint_test.choices) {
        f(site, &[]);
    }
}

fn for_each_choose_site_mut(
    model: &mut LoweredModel,
    mut f: impl FnMut(&mut RawChooseSite, &[(usize, SimpleExpr, usize)]) -> Option<()>,
) -> Option<()> {
    for sb in &mut model.step_branches {
        let neq_atoms = &sb.neq_atoms;
        for it in &mut sb.items {
            if let StepItemLowered::Choose(site) = it {
                f(site, neq_atoms)?;
            }
        }
    }
    for site in model.observation.choices.iter_mut().chain(&mut model.init_observation.choices).chain(&mut model.constraint_test.choices) {
        f(site, &[])?;
    }
    Some(())
}

fn collect_site_pin_neqs(site: &RawChooseSite, neq_atoms: &[(usize, SimpleExpr, usize)]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    if let Some((_, Some(cond_simp), sa)) = &site.cond_expr {
        for p in &site.pinned_fields {
            if p.expr_simple.as_ref() == Some(cond_simp) {
                out.push((p.field_id, *sa));
            }
        }
    }
    for (at_d, fe, sa) in neq_atoms {
        if *at_d <= site.at_depth {
            let shifted = fe.shift(site.at_depth - *at_d);
            for p in &site.pinned_fields {
                if p.expr_simple.as_ref() == Some(&shifted) {
                    out.push((p.field_id, *sa));
                }
            }
        }
    }
    out
}

fn resolve_site_active_guard(
    site: &RawChooseSite,
    dr_active: Option<(usize, usize)>,
    dr_key_fields: &[usize],
    neq_atoms: &[(usize, SimpleExpr, usize)],
) -> Option<Option<(usize, usize)>> {
    let Some((af, sa)) = dr_active else { return Some(None) };
    if site.active_neqs.contains(&(af, sa)) {
        return Some(Some((af, sa)));
    }
    let by_pin = dr_key_fields.contains(&af) && collect_site_pin_neqs(site, neq_atoms).contains(&(af, sa));
    by_pin.then_some(None)
}

fn collect_choose_demands(model: &LoweredModel) -> Vec<ChooseDemand> {
    let mut out = Vec::new();
    for_each_choose_site(model, |site, neq_atoms| {
        let pinned_field_ids: Vec<usize> = site.pinned_fields.iter().map(|p| p.field_id).collect();
        let mut active_candidates = site.active_neqs.clone();
        active_candidates.extend(collect_site_pin_neqs(site, neq_atoms));
        out.push(ChooseDemand {
            msid: site.msid,
            tag_field: site.tag_field,
            tag_atom: site.tag_atom,
            proj_field: site.proj_field,
            pinned_field_ids,
            active_candidates,
        });
    });
    out
}

fn find_or_insert<T: PartialEq>(list: &mut Vec<T>, item: T) -> usize {
    if let Some(i) = list.iter().position(|x| x == &item) {
        return i;
    }
    let idx = list.len();
    list.push(item);
    idx
}

fn collect_senders(
    model: &LoweredModel,
    msid: usize,
    tag_field: usize,
    tag_atom: usize,
) -> Vec<(usize, &StepBranchLowered, &RecAddLowered)> {
    model
        .step_branches
        .iter()
        .enumerate()
        .filter_map(|(bi, sb)| {
            let rec = sb.msg_adds.get(msid)?.as_ref()?;
            (lookup_rec_atom(rec, tag_field) == Some(tag_atom)).then_some((bi, sb, rec))
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn try_synthesize_source(
    schema: &ModelSchema,
    model: &LoweredModel,
    inv: &mut FDInvSpec,
    msid: usize,
    tag_field: usize,
    tag_atom: usize,
    val_field: usize,
    allowed_keys: Option<&BTreeSet<usize>>,
) -> Option<usize> {
    if let Some(idx) = inv.sources.iter().position(|s| {
        s.msid == msid
            && s.tag_field == tag_field
            && s.tag_atom == tag_atom
            && s.val_field == val_field
            && allowed_keys.is_none_or(|ak| s.key_fields.iter().all(|kf| ak.contains(kf)))
    }) {
        return Some(idx);
    }

    let senders = collect_senders(model, msid, tag_field, tag_atom);
    if senders.is_empty() {
        // No branch ever sends this tag: vacuous source FD with any allowed key subset.
        let key_fields = allowed_keys.map(|s| s.iter().copied().collect()).unwrap_or_default();
        return Some(find_or_insert(&mut inv.sources, SourceSpec { msid, tag_field, tag_atom, key_fields, val_field }));
    }

    // Candidate key field tuples from `guardKeyAbsent` facts on senders.
    let mut candidate_key_lists: Vec<Vec<usize>> = Vec::new();
    for (_, sb, rec) in &senders {
        for ka in &sb.key_absents {
            if ka.msid == msid && ka.tag_field == tag_field && ka.tag_atom == tag_atom {
                if allowed_keys.is_some_and(|ak| !ka.key_fields.iter().all(|kf| ak.contains(kf))) {
                    continue;
                }
                if rec_matches_key_absent(sb.final_depth, rec, ka) && !candidate_key_lists.contains(&ka.key_fields) {
                    candidate_key_lists.push(ka.key_fields.clone());
                }
            }
        }
    }
    // Also consider one-shot-only sources (no `guardKeyAbsent` sender at all): key fields from
    // `allowed_keys` or all non-tag, non-val fields of the first sender.
    if candidate_key_lists.is_empty() {
        let fallback: Vec<usize> = senders[0]
            .2
            .fields
            .iter()
            .filter_map(|(fid, _, _)| {
                (*fid != tag_field && *fid != val_field && allowed_keys.is_none_or(|ak| ak.contains(fid))).then_some(*fid)
            })
            .collect();
        if !fallback.is_empty() {
            candidate_key_lists.push(fallback);
        }
    }

    for kfs in candidate_key_lists {
        if let Some(src_idx) = try_verify_source_with_keys(schema, model, inv, msid, tag_field, tag_atom, &kfs, val_field, &senders) {
            return Some(src_idx);
        }
    }
    None
}

fn eval_key_slots(key_match: &[KeySlotSpec], map_keys: &[SimpleExpr]) -> Option<Vec<SimpleExpr>> {
    key_match
        .iter()
        .map(|ks| match ks {
            KeySlotSpec::MapKey(i) => map_keys.get(*i).cloned(),
            KeySlotSpec::ConstAtom(a) => Some(SimpleExpr::Atom(*a)),
        })
        .collect()
}

fn msg_field_expr(lidx: usize, fid: usize) -> SimpleExpr {
    SimpleExpr::FnApp(Box::new(SimpleExpr::LocalVar(lidx)), Box::new(SimpleExpr::Atom(fid)))
}

#[allow(clippy::too_many_arguments)]
fn select_source_add_just(
    sb: &StepBranchLowered,
    msid: usize,
    rec: &RecAddLowered,
    src_idx: usize,
    src: &SourceSpec,
    one_shots: &[OneShotSpec],
    os_facts: &[(usize, usize, &[SimpleExpr])],
    exact_key_order: bool,
) -> Option<SourceAddJust> {
    if msid != src.msid {
        return Some(SourceAddJust::DiffTag);
    }
    if lookup_rec_atom(rec, src.tag_field)? != src.tag_atom {
        return Some(SourceAddJust::DiffTag);
    }
    let rkes = collect_rec_simples(rec, &src.key_fields)?;
    let ka_ok = sb.key_absents.iter().any(|ka| {
        ka.msid == src.msid
            && ka.tag_field == src.tag_field
            && ka.tag_atom == src.tag_atom
            && if exact_key_order {
                ka.key_fields == src.key_fields
                    && ka.key_exprs.iter().map(|e| e.shift(sb.final_depth - ka.at_depth)).collect::<Vec<_>>() == rkes
            } else {
                perm_matches_key_absent(sb.final_depth, &src.key_fields, &rkes, ka)
            }
    });
    if ka_ok {
        return Some(SourceAddJust::ByKeyAbsent);
    }
    let os_idx = one_shots.iter().enumerate().find_map(|(os_idx, os)| {
        if os.source_idx != src_idx {
            return None;
        }
        os_facts.iter().find_map(|&(at_d, oi, kes)| {
            if oi != os_idx {
                return None;
            }
            let shifted: Vec<SimpleExpr> = kes.iter().map(|e| e.shift(sb.final_depth - at_d)).collect();
            (eval_key_slots(&os.key_match, &shifted).as_deref() == Some(rkes.as_slice())).then_some(os_idx)
        })
    })?;
    Some(SourceAddJust::ByOneShot(os_idx))
}

#[allow(clippy::too_many_arguments)]
fn try_verify_source_with_keys(
    schema: &ModelSchema,
    model: &LoweredModel,
    inv: &mut FDInvSpec,
    msid: usize,
    tag_field: usize,
    tag_atom: usize,
    key_fields: &[usize],
    val_field: usize,
    senders: &[(usize, &StepBranchLowered, &RecAddLowered)],
) -> Option<usize> {
    let tentative_src_idx = inv.sources.len();
    let src = SourceSpec { msid, tag_field, tag_atom, key_fields: key_fields.to_vec(), val_field };
    let mut needed_one_shots: Vec<OneShotSpec> = Vec::new();

    for &(_, sb, rec) in senders {
        if matches!(select_source_add_just(sb, msid, rec, tentative_src_idx, &src, &[], &[], false), Some(SourceAddJust::ByKeyAbsent)) {
            continue;
        }
        let rkes = collect_rec_simples(rec, key_fields)?;
        let os = infer_one_shot_for_sender(schema, model, tentative_src_idx, &src, sb, &rkes)?;
        if !needed_one_shots.contains(&os) {
            needed_one_shots.push(os);
        }
    }

    let src_idx = find_or_insert(&mut inv.sources, src);
    for mut os in needed_one_shots {
        os.source_idx = src_idx;
        find_or_insert(&mut inv.one_shots, os);
    }
    Some(src_idx)
}

fn infer_one_shot_for_sender(
    schema: &ModelSchema,
    model: &LoweredModel,
    src_idx: usize,
    src: &SourceSpec,
    sb: &StepBranchLowered,
    rkes: &[SimpleExpr],
) -> Option<OneShotSpec> {
    let mut cur_depth = 0usize;
    for it in &sb.items {
        match it {
            StepItemLowered::BindSet(_) | StepItemLowered::BindMsg(_) | StepItemLowered::LetExpr(_) | StepItemLowered::Choose(_) => {
                cur_depth += 1;
            }
            StepItemLowered::Guard { one_shot_cand: Some(cand), .. } => {
                let shifted_guard_keys: Vec<SimpleExpr> =
                    cand.key_exprs_simple.iter().map(|e| e.shift(sb.final_depth - cur_depth)).collect();
                let Some(key_match) = rkes
                    .iter()
                    .map(|rke| {
                        if let Some(pos) = shifted_guard_keys.iter().position(|gk| gk == rke) {
                            Some(KeySlotSpec::MapKey(pos))
                        } else if let SimpleExpr::Atom(a) = rke {
                            Some(KeySlotSpec::ConstAtom(*a))
                        } else {
                            None
                        }
                    })
                    .collect::<Option<Vec<_>>>()
                else {
                    continue;
                };
                // `checkInvWellFormed` requires every map key dimension `i` to appear in `key_match`.
                let dim = schema.maps[cand.map_id].key_groups.len();
                if !(0..dim).all(|i| key_match.contains(&KeySlotSpec::MapKey(i))) {
                    continue;
                }
                let os = OneShotSpec {
                    source_idx: src_idx,
                    map_id: cand.map_id,
                    guard_field: cand.guard_field,
                    fresh_atom: cand.fresh_atom,
                    key_match,
                };
                if one_shot_preserved_globally(model, &os, src) {
                    return Some(os);
                }
            }
            _ => {}
        }
    }
    None
}

fn one_shot_preserved_globally(model: &LoweredModel, os: &OneShotSpec, src: &SourceSpec) -> bool {
    model.step_branches.iter().all(|sb| {
        one_shot_map_step_preserved(os, &sb.map_steps[os.map_id])
            && sb.msg_adds[src.msid].as_ref().is_none_or(|rec| one_shot_rec_add_ok(os, src, sb, rec))
    })
}

fn one_shot_map_step_preserved(os: &OneShotSpec, ms: &MapStepLowered) -> bool {
    match (ms, os.guard_field) {
        (MapStepLowered::Keep, _) => true,
        (MapStepLowered::SetEntry { val_expr_simple: Some(SimpleExpr::Atom(a)), .. }, None) => *a != os.fresh_atom,
        (MapStepLowered::UpdateFields { updates, .. }, Some(gf)) => match updates.iter().find(|(f, _, _)| *f == gf) {
            None => true,
            Some((_, _, Some(SimpleExpr::Atom(a)))) => *a != os.fresh_atom,
            Some(_) => false,
        },
        _ => false,
    }
}

fn check_non_fresh_write<'a>(os: &OneShotSpec, ms: &'a MapStepLowered) -> Option<&'a [SimpleExpr]> {
    match (ms, os.guard_field) {
        (MapStepLowered::SetEntry { key_exprs_simple: Some(kes), val_expr_simple: Some(SimpleExpr::Atom(a)), .. }, None)
            if *a != os.fresh_atom =>
        {
            Some(kes.as_slice())
        }
        (MapStepLowered::UpdateFields { key_exprs_simple: Some(kes), updates, .. }, Some(gf)) => {
            match updates.iter().find(|(f, _, _)| *f == gf) {
                Some((_, _, Some(SimpleExpr::Atom(a)))) if *a != os.fresh_atom => Some(kes.as_slice()),
                _ => None,
            }
        }
        _ => None,
    }
}

fn one_shot_rec_add_ok(os: &OneShotSpec, src: &SourceSpec, sb: &StepBranchLowered, rec: &RecAddLowered) -> bool {
    let Some(t) = lookup_rec_atom(rec, src.tag_field) else { return false };
    if t != src.tag_atom {
        return true;
    }
    let Some(rkes) = collect_rec_simples(rec, &src.key_fields) else { return false };
    // Option 1: disjoint constant key slot (`rke = atom b != a` or `facts.neq_atoms` proves `rke != a`).
    let disjoint = os.key_match.iter().zip(&rkes).any(|(ks, rke)| match ks {
        KeySlotSpec::MapKey(_) => false,
        KeySlotSpec::ConstAtom(a) => {
            matches!(rke, SimpleExpr::Atom(b) if b != a)
                || sb.neq_atoms.iter().any(|(at_d, fe, fa)| fa == a && fe.shift(sb.final_depth - *at_d) == *rke)
        }
    });
    if disjoint {
        return true;
    }
    // Option 2: branch clears the one-shot map at the exact matching key.
    let Some(wkes) = check_non_fresh_write(os, &sb.map_steps[os.map_id]) else { return false };
    eval_key_slots(&os.key_match, wkes).as_deref() == Some(rkes.as_slice())
}

fn ensure_derived_for_demand(schema: &ModelSchema, model: &LoweredModel, plan: &mut SynthPlan, demand: &ChooseDemand) -> Option<usize> {
    if let Some(idx) = plan.inv.derived.iter().position(|d| {
        d.msid == demand.msid
            && d.tag_field == demand.tag_field
            && d.tag_atom == demand.tag_atom
            && d.val_field == demand.proj_field
            && d.key_fields.iter().all(|kf| demand.pinned_field_ids.contains(kf))
    }) {
        return Some(idx);
    }

    let senders = collect_senders(model, demand.msid, demand.tag_field, demand.tag_atom);
    if senders.is_empty() {
        return None;
    }

    // Try Provenance-Map derivation first (e.g. `Phase1b` reading `aState[ins][acc].mbal/.mval`).
    if let Some(dr_idx) = try_synthesize_derived_via_prov_map(schema, model, plan, demand, &senders) {
        return Some(dr_idx);
    }
    // Otherwise try direct forwarding from a bound source message (`DerivedAddJust::FromSourceMsg`).
    try_synthesize_derived_direct(schema, model, &mut plan.inv, demand, &senders)
}

fn try_synthesize_derived_via_prov_map(
    schema: &ModelSchema,
    model: &LoweredModel,
    plan: &mut SynthPlan,
    demand: &ChooseDemand,
    senders: &[(usize, &StepBranchLowered, &RecAddLowered)],
) -> Option<usize> {
    let mut candidate_maps: Vec<(usize, usize)> = Vec::new();
    for &(_, _, rec) in senders {
        if let Some(val_se) = lookup_rec_simple(rec, demand.proj_field) {
            if let Some((mid, _kes, pm_vf)) = match_simple_map_field_read(schema, val_se) {
                if !candidate_maps.contains(&(mid, pm_vf)) {
                    candidate_maps.push((mid, pm_vf));
                }
            }
        }
    }

    for (mid, pm_val_field) in candidate_maps {
        let mut trial_plan = plan.clone();
        if let Some(dr_idx) = try_build_prov_map_chain(schema, model, &mut trial_plan, demand, senders, mid, pm_val_field) {
            *plan = trial_plan;
            return Some(dr_idx);
        }
    }
    None
}

fn check_prov_map_init(model: &LoweredModel, mid: usize, record_fields: &[usize], active_field: usize, sentinel_atom: usize) -> bool {
    !model.init_branches.is_empty()
        && model.init_branches.iter().all(|ib| match ib.map_inits.get(mid) {
            Some(MapInitLowered::ConstRec(fs)) => {
                fs.len() == record_fields.len()
                    && fs.iter().zip(record_fields).all(|((f, _, _), rf)| f == rf)
                    && fs.iter().any(|(f, _, se)| *f == active_field && matches!(se, Some(SimpleExpr::Atom(a)) if *a == sentinel_atom))
            }
            _ => false,
        })
}

fn plan_prov_map_steps(model: &LoweredModel, pm: &ProvMapSpec, src: &SourceSpec) -> Option<Vec<ProvUpdateJust>> {
    model.step_branches.iter().map(|sb| select_prov_update_just(sb, pm, src)).collect()
}

fn try_build_prov_map_chain(
    schema: &ModelSchema,
    model: &LoweredModel,
    plan: &mut SynthPlan,
    demand: &ChooseDemand,
    senders: &[(usize, &StepBranchLowered, &RecAddLowered)],
    mid: usize,
    pm_val_field: usize,
) -> Option<usize> {
    // 1. Extract the constant-record field list of `mid` from the first `InitBranch`.
    let record_fields: Vec<usize> = match model.init_branches.first()?.map_inits.get(mid)? {
        MapInitLowered::ConstRec(fs) => fs.iter().map(|(f, _, _)| *f).collect(),
        MapInitLowered::Expr(_) => return None,
    };

    // 2. Find every StepBranch that writes `pm_val_field` on `mid` and extract the upstream source message.
    let mut src_candidates: Vec<(usize, usize, usize, usize)> = Vec::new();
    for sb in &model.step_branches {
        let MapStepLowered::UpdateFields { updates, .. } = &sb.map_steps[mid] else { continue };
        let Some((_, _, Some(val_se))) = updates.iter().find(|(f, _, _)| *f == pm_val_field) else { continue };
        let (_, src_msid, src_tf, src_ta, src_vf) = match_bound_msg_field(sb, val_se)?;
        let key = (src_msid, src_tf, src_ta, src_vf);
        if !src_candidates.contains(&key) {
            src_candidates.push(key);
        }
    }
    let [(src_msid, src_tf, src_ta, src_vf)] = src_candidates.as_slice() else { return None };

    // 3. Synthesize the upstream `SourceSpec` and candidate `pm.key_bindings`.
    let src_idx = try_synthesize_source(schema, model, &mut plan.inv, *src_msid, *src_tf, *src_ta, *src_vf, None)?;
    let src = plan.inv.sources[src_idx].clone();
    let key_binding_candidates = infer_prov_map_key_binding_candidates(model, mid, pm_val_field, &src)?;

    // 4. Infer `(pm_active_field, sentinel_atom, dr_active_field, dr_key_fields)` from `demand.active_candidates`.
    for &(dr_af, sa) in &demand.active_candidates {
        let pm_af = senders.iter().find_map(|&(_, _, rec)| {
            let se = lookup_rec_simple(rec, dr_af)?;
            let (rmid, _, rf) = match_simple_map_field_read(schema, se)?;
            (rmid == mid).then_some(rf)
        });
        let Some(pm_af) = pm_af else { continue };
        if !check_prov_map_init(model, mid, &record_fields, pm_af, sa) {
            continue;
        }
        for key_bindings in &key_binding_candidates {
            let pm = ProvMapSpec {
                source_idx: src_idx,
                map_id: mid,
                record_fields: record_fields.clone(),
                active_field: pm_af,
                sentinel_atom: sa,
                key_bindings: key_bindings.clone(),
                val_field: pm_val_field,
            };
            let Some(step_justs) = plan_prov_map_steps(model, &pm, &src) else { continue };
            let Some(dr_key_fields) = infer_derived_key_fields_from_prov_map(schema, senders, &pm, &demand.pinned_field_ids) else {
                continue;
            };
            let dr = DerivedSpec {
                source_idx: src_idx,
                msid: demand.msid,
                tag_field: demand.tag_field,
                tag_atom: demand.tag_atom,
                active_field: Some(dr_af),
                sentinel_atom: Some(sa),
                key_fields: dr_key_fields,
                val_field: demand.proj_field,
            };
            let mut trial_pms = plan.inv.prov_maps.clone();
            if !trial_pms.contains(&pm) {
                trial_pms.push(pm.clone());
            }
            let all_ok =
                senders.iter().all(|&(_, sb, rec)| select_derived_add_just(schema, sb, &plan.inv.sources, &trial_pms, &dr, rec).is_some());
            if all_ok {
                let prev_len = plan.inv.prov_maps.len();
                let pm_idx = find_or_insert(&mut plan.inv.prov_maps, pm);
                if pm_idx == prev_len {
                    plan.prov_map_steps.push(step_justs);
                }
                return Some(find_or_insert(&mut plan.inv.derived, dr));
            }
        }
    }
    None
}

fn infer_prov_map_key_binding_candidates(
    model: &LoweredModel,
    mid: usize,
    pm_val_field: usize,
    src: &SourceSpec,
) -> Option<Vec<Vec<MapKeyBinding>>> {
    let mut slot_options: Option<Vec<Vec<MapKeyBinding>>> = None;
    for sb in &model.step_branches {
        let MapStepLowered::UpdateFields { key_exprs_simple: Some(kes), updates, .. } = &sb.map_steps[mid] else {
            continue;
        };
        let Some((_, _, Some(val_se))) = updates.iter().find(|(f, _, _)| *f == pm_val_field) else {
            continue;
        };
        let (bd, smsid, stf, sta, svf) = match_bound_msg_field(sb, val_se)?;
        if smsid != src.msid || stf != src.tag_field || sta != src.tag_atom || svf != src.val_field {
            return None;
        }
        let lidx = sb.final_depth.checked_sub(1 + bd)?;
        let mut branch_slots: Vec<Vec<MapKeyBinding>> = Vec::with_capacity(src.key_fields.len());
        for &skf in &src.key_fields {
            let expected = msg_field_expr(lidx, skf);
            let mut opts = Vec::new();
            for (pos, k) in kes.iter().enumerate() {
                if k == &expected {
                    opts.push(MapKeyBinding::MapKey(pos));
                }
            }
            for (ef, _, ue) in updates {
                if ue.as_ref() == Some(&expected) {
                    let b = MapKeyBinding::EntryField(*ef);
                    if !opts.contains(&b) {
                        opts.push(b);
                    }
                }
            }
            if opts.is_empty() {
                return None;
            }
            branch_slots.push(opts);
        }
        if let Some(ref mut prev) = slot_options {
            for (p, b) in prev.iter_mut().zip(&branch_slots) {
                p.retain(|x| b.contains(x));
                if p.is_empty() {
                    return None;
                }
            }
        } else {
            slot_options = Some(branch_slots);
        }
    }
    let slots = slot_options?;
    let mut combos: Vec<Vec<MapKeyBinding>> = vec![Vec::with_capacity(slots.len())];
    for opts in slots {
        let mut next = Vec::new();
        'outer: for prefix in &combos {
            for opt in &opts {
                let mut c = prefix.clone();
                c.push(opt.clone());
                next.push(c);
                if next.len() >= 64 {
                    break 'outer;
                }
            }
        }
        combos = next;
    }
    (!combos.is_empty()).then_some(combos)
}

fn select_prov_update_just(sb: &StepBranchLowered, pm: &ProvMapSpec, src: &SourceSpec) -> Option<ProvUpdateJust> {
    match &sb.map_steps[pm.map_id] {
        MapStepLowered::Keep => Some(ProvUpdateJust::Untouched),
        MapStepLowered::SetEntry { .. } => None,
        MapStepLowered::UpdateFields { key_exprs_simple, updates, .. } => {
            // 1. Untouched?
            let mut sensitive: BTreeSet<usize> = [pm.active_field, pm.val_field].into_iter().collect();
            for kb in &pm.key_bindings {
                if let MapKeyBinding::EntryField(ef) = kb {
                    sensitive.insert(*ef);
                }
            }
            if updates.iter().all(|(f, _, _)| !sensitive.contains(f)) {
                return Some(ProvUpdateJust::Untouched);
            }
            // 2. Reset to sentinel?
            if pm.record_fields.contains(&pm.active_field)
                && updates
                    .iter()
                    .any(|(f, _, se)| *f == pm.active_field && matches!(se, Some(SimpleExpr::Atom(a)) if *a == pm.sentinel_atom))
            {
                return Some(ProvUpdateJust::ResetSentinel);
            }
            // 3. From bound source message `bd`?
            let kes = key_exprs_simple.as_ref()?;
            if !pm.record_fields.contains(&pm.val_field) {
                return None;
            }
            for &(bd, msid) in &sb.msg_locals {
                if msid != src.msid || bd >= sb.final_depth || !sb.msg_tags.contains(&(bd, src.tag_field, src.tag_atom)) {
                    continue;
                }
                let lidx = sb.final_depth - 1 - bd;
                let val_ok =
                    updates.iter().any(|(f, _, ue)| *f == pm.val_field && ue.as_ref() == Some(&msg_field_expr(lidx, src.val_field)));
                if !val_ok {
                    continue;
                }
                let keys_ok = pm.key_bindings.iter().zip(&src.key_fields).all(|(kb, &skf)| {
                    let want = msg_field_expr(lidx, skf);
                    match kb {
                        MapKeyBinding::MapKey(i) => kes.get(*i) == Some(&want),
                        MapKeyBinding::EntryField(ef) => {
                            pm.record_fields.contains(ef) && updates.iter().any(|(f, _, ue)| f == ef && ue.as_ref() == Some(&want))
                        }
                    }
                });
                if keys_ok {
                    return Some(ProvUpdateJust::FromSourceMsg(bd));
                }
            }
            None
        }
    }
}

fn eval_map_key_bindings(map_var_idx: usize, key_bindings: &[MapKeyBinding], kes: &[SimpleExpr]) -> Option<Vec<SimpleExpr>> {
    let entry = apply_chain_simple(SimpleExpr::Var(map_var_idx), kes);
    key_bindings
        .iter()
        .map(|kb| match kb {
            MapKeyBinding::MapKey(i) => kes.get(*i).cloned(),
            MapKeyBinding::EntryField(ef) => Some(SimpleExpr::FnApp(Box::new(entry.clone()), Box::new(SimpleExpr::Atom(*ef)))),
        })
        .collect()
}

fn infer_derived_key_fields_from_prov_map(
    schema: &ModelSchema,
    senders: &[(usize, &StepBranchLowered, &RecAddLowered)],
    pm: &ProvMapSpec,
    pinned_field_ids: &[usize],
) -> Option<Vec<usize>> {
    let map_var_idx = schema.maps[pm.map_id].var.idx();
    for &(_, _, rec) in senders {
        let Some(val_se) = lookup_rec_simple(rec, pm.val_field).or_else(|| {
            rec.fields.iter().find_map(|(_, _, se)| {
                let s = se.as_ref()?;
                let (m, _, vf) = match_simple_map_field_read(schema, s)?;
                (m == pm.map_id && vf == pm.val_field).then_some(s)
            })
        }) else {
            continue;
        };
        let Some((rmid, kes, vf)) = match_simple_map_field_read(schema, val_se) else { continue };
        if rmid != pm.map_id || vf != pm.val_field {
            continue;
        }
        let expected_keys = eval_map_key_bindings(map_var_idx, &pm.key_bindings, &kes)?;
        let dr_kfs: Option<Vec<usize>> = expected_keys
            .iter()
            .map(|expected| {
                rec.fields.iter().find_map(|(fid, _, se)| (pinned_field_ids.contains(fid) && se.as_ref() == Some(expected)).then_some(*fid))
            })
            .collect();
        return dr_kfs;
    }
    None
}

fn try_synthesize_derived_direct(
    schema: &ModelSchema,
    model: &LoweredModel,
    inv: &mut FDInvSpec,
    demand: &ChooseDemand,
    senders: &[(usize, &StepBranchLowered, &RecAddLowered)],
) -> Option<usize> {
    let (_, sb0, rec0) = senders[0];
    let val_se = lookup_rec_simple(rec0, demand.proj_field)?;
    let (bd0, src_msid, src_tf, src_ta, src_vf) = match_bound_msg_field(sb0, val_se)?;
    let src_idx = try_synthesize_source(schema, model, inv, src_msid, src_tf, src_ta, src_vf, None)?;
    let src = inv.sources[src_idx].clone();
    let lidx0 = sb0.final_depth.checked_sub(1 + bd0)?;
    let mut dr_kfs = Vec::with_capacity(src.key_fields.len());
    for &skf in &src.key_fields {
        let want = msg_field_expr(lidx0, skf);
        let fid =
            rec0.fields.iter().find_map(|(f, _, se)| (demand.pinned_field_ids.contains(f) && se.as_ref() == Some(&want)).then_some(*f))?;
        dr_kfs.push(fid);
    }
    let dr = DerivedSpec {
        source_idx: src_idx,
        msid: demand.msid,
        tag_field: demand.tag_field,
        tag_atom: demand.tag_atom,
        active_field: None,
        sentinel_atom: None,
        key_fields: dr_kfs,
        val_field: demand.proj_field,
    };
    let all_ok = senders.iter().all(|&(_, sb, rec)| select_derived_add_just(schema, sb, &inv.sources, &inv.prov_maps, &dr, rec).is_some());
    all_ok.then(|| find_or_insert(&mut inv.derived, dr))
}

fn promote_one_shot_guards(model: &mut LoweredModel, inv: &FDInvSpec) {
    for sb in &mut model.step_branches {
        for it in &mut sb.items {
            if let StepItemLowered::Guard { one_shot_cand: Some(cand), promoted_one_shot, .. } = it {
                if let Some(os_idx) = inv
                    .one_shots
                    .iter()
                    .position(|os| os.map_id == cand.map_id && os.guard_field == cand.guard_field && os.fresh_atom == cand.fresh_atom)
                {
                    *promoted_one_shot = Some((os_idx, cand.key_exprs_lean.clone()));
                }
            }
        }
    }
}

fn reorder_key_fields<T: Clone>(target: &[usize], cur_fields: &mut Vec<usize>, cur_vals: &mut Vec<T>) {
    let reordered: Option<Vec<T>> =
        target.iter().map(|&kf| cur_fields.iter().position(|f| *f == kf).map(|pos| cur_vals[pos].clone())).collect();
    if let Some(new_vals) = reordered {
        *cur_fields = target.to_vec();
        *cur_vals = new_vals;
    }
}

fn align_key_absent_guards(model: &mut LoweredModel, inv: &FDInvSpec) {
    let find_src = |msid: usize, tf: usize, ta: usize, kfs: &[usize]| {
        inv.sources.iter().find(|s| s.msid == msid && s.tag_field == tf && s.tag_atom == ta && same_field_set(&s.key_fields, kfs))
    };
    for sb in &mut model.step_branches {
        for it in &mut sb.items {
            if let StepItemLowered::GuardKeyAbsent { msid, tag_field, tag_atom, key_fields, key_exprs_lean } = it {
                if let Some(src) = find_src(*msid, *tag_field, *tag_atom, key_fields) {
                    reorder_key_fields(&src.key_fields, key_fields, key_exprs_lean);
                }
            }
        }
        for ka in &mut sb.key_absents {
            if let Some(src) = find_src(ka.msid, ka.tag_field, ka.tag_atom, &ka.key_fields) {
                reorder_key_fields(&src.key_fields, &mut ka.key_fields, &mut ka.key_exprs);
            }
        }
    }
}

fn apply_prov_map_justifications(model: &mut LoweredModel, plan: &SynthPlan) -> Option<()> {
    for (bi, sb) in model.step_branches.iter_mut().enumerate() {
        let mut assigned: Vec<Option<ProvUpdateJust>> = vec![None; sb.map_steps.len()];
        for (pm_idx, pm) in plan.inv.prov_maps.iter().enumerate() {
            let just = &plan.prov_map_steps[pm_idx][bi];
            if let MapStepLowered::UpdateFields { prov_just, .. } = &mut sb.map_steps[pm.map_id] {
                if let Some(prev) = &assigned[pm.map_id] {
                    if prev != just {
                        return None;
                    }
                } else {
                    assigned[pm.map_id] = Some(just.clone());
                    *prov_just = just.clone();
                }
            }
        }
    }
    Some(())
}

fn collect_promoted_one_shot_facts(sb: &StepBranchLowered) -> Vec<(usize, usize, &[SimpleExpr])> {
    let mut os_facts = Vec::new();
    let mut d = 0usize;
    for it in &sb.items {
        match it {
            StepItemLowered::BindSet(_) | StepItemLowered::BindMsg(_) | StepItemLowered::LetExpr(_) | StepItemLowered::Choose(_) => {
                d += 1;
            }
            StepItemLowered::Guard { one_shot_cand: Some(cand), promoted_one_shot: Some((os_idx, _)), .. } => {
                os_facts.push((d, *os_idx, cand.key_exprs_simple.as_slice()));
            }
            _ => {}
        }
    }
    os_facts
}

fn assign_rec_add_justifications(schema: &ModelSchema, model: &mut LoweredModel, inv: &FDInvSpec) -> Option<()> {
    for sb in &mut model.step_branches {
        let planned: Vec<Option<(Vec<SourceAddJust>, Vec<DerivedAddJust>)>> = {
            let os_facts = collect_promoted_one_shot_facts(sb);
            sb.msg_adds
                .iter()
                .enumerate()
                .map(|(msid, rec_opt)| {
                    let Some(rec) = rec_opt.as_ref() else { return Some(None) };
                    let src_justs: Vec<SourceAddJust> = inv
                        .sources
                        .iter()
                        .enumerate()
                        .map(|(src_idx, src)| select_source_add_just(sb, msid, rec, src_idx, src, &inv.one_shots, &os_facts, true))
                        .collect::<Option<_>>()?;
                    let dr_justs: Vec<DerivedAddJust> = inv
                        .derived
                        .iter()
                        .map(|dr| {
                            if msid != dr.msid {
                                Some(DerivedAddJust::DiffTag)
                            } else {
                                select_derived_add_just(schema, sb, &inv.sources, &inv.prov_maps, dr, rec)
                            }
                        })
                        .collect::<Option<_>>()?;
                    Some(Some((src_justs, dr_justs)))
                })
                .collect::<Option<_>>()?
        };
        for (rec_opt, justs_opt) in sb.msg_adds.iter_mut().zip(planned) {
            if let (Some(rec), Some((src_justs, dr_justs))) = (rec_opt.as_mut(), justs_opt) {
                rec.src_justs = src_justs;
                rec.dr_justs = dr_justs;
            }
        }
    }
    Some(())
}

fn select_derived_add_just(
    schema: &ModelSchema,
    sb: &StepBranchLowered,
    sources: &[SourceSpec],
    prov_maps: &[ProvMapSpec],
    dr: &DerivedSpec,
    rec: &RecAddLowered,
) -> Option<DerivedAddJust> {
    let t = lookup_rec_atom(rec, dr.tag_field)?;
    if t != dr.tag_atom {
        return Some(DerivedAddJust::DiffTag);
    }
    if let (Some(af), Some(sa)) = (dr.active_field, dr.sentinel_atom) {
        if lookup_rec_atom(rec, af) == Some(sa) {
            return Some(DerivedAddJust::InactiveSentinel);
        }
    }
    let rkes = collect_rec_simples(rec, &dr.key_fields)?;
    let rve = lookup_rec_simple(rec, dr.val_field)?;

    // Option 1: From a provenance map.
    for (pm_idx, pm) in prov_maps.iter().enumerate() {
        if pm.source_idx != dr.source_idx {
            continue;
        }
        let (Some(daf), Some(dsa)) = (dr.active_field, dr.sentinel_atom) else { continue };
        if dsa != pm.sentinel_atom {
            continue;
        }
        let Some(rae) = lookup_rec_simple(rec, daf) else { continue };
        let map_var_idx = schema.maps[pm.map_id].var.idx();
        for (at_d, mid, dkes) in &sb.in_map_doms {
            if *mid != pm.map_id {
                continue;
            }
            let shifted_kes: Vec<SimpleExpr> = dkes.iter().map(|e| e.shift(sb.final_depth - *at_d)).collect();
            let entry = apply_chain_simple(SimpleExpr::Var(map_var_idx), &shifted_kes);
            let want_act = SimpleExpr::FnApp(Box::new(entry.clone()), Box::new(SimpleExpr::Atom(pm.active_field)));
            let want_val = SimpleExpr::FnApp(Box::new(entry.clone()), Box::new(SimpleExpr::Atom(pm.val_field)));
            if rae != &want_act || rve != &want_val {
                continue;
            }
            if eval_map_key_bindings(map_var_idx, &pm.key_bindings, &shifted_kes).as_deref() == Some(rkes.as_slice()) {
                return Some(DerivedAddJust::FromProvMap { pm_idx, key_exprs_lean: shifted_kes.iter().map(SimpleExpr::to_lean).collect() });
            }
        }
    }

    // Option 2: Direct forwarding from a bound source message.
    let src = &sources[dr.source_idx];
    for &(bd, smsid) in &sb.msg_locals {
        if smsid != src.msid || bd >= sb.final_depth || !sb.msg_tags.contains(&(bd, src.tag_field, src.tag_atom)) {
            continue;
        }
        let lidx = sb.final_depth - 1 - bd;
        let want_keys: Vec<SimpleExpr> = src.key_fields.iter().map(|&f| msg_field_expr(lidx, f)).collect();
        if rkes == want_keys && rve == &msg_field_expr(lidx, src.val_field) {
            return Some(DerivedAddJust::FromSourceMsg(bd));
        }
    }
    None
}

fn finalize_choose_sites(model: &mut LoweredModel, inv: &FDInvSpec) -> Option<()> {
    for_each_choose_site_mut(model, |site, neq_atoms| finalize_one_site(site, inv, neq_atoms))
}

fn finalize_one_site(site: &mut RawChooseSite, inv: &FDInvSpec, neq_atoms: &[(usize, SimpleExpr, usize)]) -> Option<()> {
    // Try `SourceSpec` first.
    for (src_idx, src) in inv.sources.iter().enumerate() {
        if src.msid == site.msid
            && src.tag_field == site.tag_field
            && src.tag_atom == site.tag_atom
            && src.val_field == site.proj_field
            && src.key_fields.iter().all(|kf| site.pinned_fields.iter().any(|p| p.field_id == *kf))
        {
            partition_site_pins(site, &src.key_fields, None);
            site.just = Some(ChooseJust::Source(src_idx));
            return Some(());
        }
    }

    // Try `DerivedSpec`.
    for (dr_idx, dr) in inv.derived.iter().enumerate() {
        if dr.msid != site.msid
            || dr.tag_field != site.tag_field
            || dr.tag_atom != site.tag_atom
            || dr.val_field != site.proj_field
            || !dr.key_fields.iter().all(|kf| site.pinned_fields.iter().any(|p| p.field_id == *kf))
        {
            continue;
        }
        if let Some(chosen_active_neq) = resolve_site_active_guard(site, dr.active_field.zip(dr.sentinel_atom), &dr.key_fields, neq_atoms) {
            partition_site_pins(site, &dr.key_fields, chosen_active_neq);
            site.just = Some(ChooseJust::Derived(dr_idx));
            return Some(());
        }
    }
    None
}

fn partition_site_pins(site: &mut RawChooseSite, key_fields: &[usize], chosen_active_neq: Option<(usize, usize)>) {
    let mut final_key_exprs = Vec::with_capacity(key_fields.len());
    for &kf in key_fields {
        if let Some(p) = site.pinned_fields.iter().find(|p| p.field_id == kf) {
            final_key_exprs.push(p.expr_lean.clone());
        }
    }
    let mut extra_forms = Vec::new();
    for p in &site.pinned_fields {
        if !key_fields.contains(&p.field_id) {
            extra_forms.push(format!("(Form.eq (Expr.fnApp (Expr.localVar 0) (Expr.atom {})) {})", p.field_id, p.expr_under_msg_lean));
        }
    }
    for &(af, sa) in &site.active_neqs {
        if chosen_active_neq != Some((af, sa)) {
            extra_forms.push(format!("(Form.neg (Form.eq (Expr.fnApp (Expr.localVar 0) (Expr.atom {af})) (Expr.atom {sa})))"));
        }
    }
    if site.extra_pred_base != "(Form.truth true)" {
        extra_forms.push(site.extra_pred_base.clone());
    }
    site.final_key_fields = key_fields.to_vec();
    site.final_key_exprs = final_key_exprs;
    site.final_active_neq = chosen_active_neq;
    site.final_extra_pred = fold_form_conj(extra_forms);
}

fn lookup_rec_simple(rec: &RecAddLowered, fid: usize) -> Option<&SimpleExpr> {
    rec.fields.iter().find(|(f, _, _)| *f == fid).and_then(|(_, _, se)| se.as_ref())
}

fn lookup_rec_atom(rec: &RecAddLowered, fid: usize) -> Option<usize> {
    match lookup_rec_simple(rec, fid)? {
        SimpleExpr::Atom(a) => Some(*a),
        _ => None,
    }
}

fn collect_rec_simples(rec: &RecAddLowered, fids: &[usize]) -> Option<Vec<SimpleExpr>> {
    fids.iter().map(|&f| lookup_rec_simple(rec, f).cloned()).collect()
}

fn rec_matches_key_absent(final_depth: usize, rec: &RecAddLowered, ka: &super::lower::KeyAbsentFact) -> bool {
    let Some(rkes) = collect_rec_simples(rec, &ka.key_fields) else { return false };
    ka.key_exprs.iter().map(|e| e.shift(final_depth - ka.at_depth)).collect::<Vec<_>>() == rkes
}

fn perm_matches_key_absent(final_depth: usize, target_kfs: &[usize], rkes: &[SimpleExpr], ka: &super::lower::KeyAbsentFact) -> bool {
    if !same_field_set(target_kfs, &ka.key_fields) {
        return false;
    }
    target_kfs.iter().zip(rkes).all(|(kf, rke)| {
        ka.key_fields.iter().position(|f| f == kf).is_some_and(|pos| &ka.key_exprs[pos].shift(final_depth - ka.at_depth) == rke)
    })
}

fn same_field_set(a: &[usize], b: &[usize]) -> bool {
    a.len() == b.len() && a.iter().all(|x| b.contains(x)) && b.iter().all(|x| a.contains(x))
}

fn match_simple_map_field_read(schema: &ModelSchema, se: &SimpleExpr) -> Option<(usize, Vec<SimpleExpr>, usize)> {
    let SimpleExpr::FnApp(inner, field_arg) = se else { return None };
    let SimpleExpr::Atom(fid) = &**field_arg else { return None };
    let mut cur = &**inner;
    let mut rev_keys = Vec::new();
    while let SimpleExpr::FnApp(f, a) = cur {
        rev_keys.push((**a).clone());
        cur = f;
    }
    let SimpleExpr::Var(vidx) = cur else { return None };
    let mid = schema.maps.iter().position(|m| m.var.idx() == *vidx)?;
    if rev_keys.len() != schema.maps[mid].key_groups.len() {
        return None;
    }
    rev_keys.reverse();
    Some((mid, rev_keys, *fid))
}

fn apply_chain_simple(mut base: SimpleExpr, keys: &[SimpleExpr]) -> SimpleExpr {
    for k in keys {
        base = SimpleExpr::FnApp(Box::new(base), Box::new(k.clone()));
    }
    base
}

fn match_bound_msg_field(sb: &StepBranchLowered, se: &SimpleExpr) -> Option<(usize, usize, usize, usize, usize)> {
    let SimpleExpr::FnApp(rec_se, field_se) = se else { return None };
    let SimpleExpr::LocalVar(lidx) = &**rec_se else { return None };
    let SimpleExpr::Atom(fid) = &**field_se else { return None };
    let bd = sb.final_depth.checked_sub(1 + *lidx)?;
    let &(_, msid) = sb.msg_locals.iter().find(|&&(b, _)| b == bd)?;
    let &(_, tf, ta) = sb.msg_tags.iter().find(|&&(b, _, _)| b == bd)?;
    Some((bd, msid, tf, ta, *fid))
}
