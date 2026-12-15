//! Constant-stabilizing subgroup + full-symmetric direct-product assembly and
//! certification (`SubgroupSymCertificate`).

use std::collections::{HashMap, HashSet};

use tlx_sema::optimize::{SymGroup, SymSubgroup, AUTOSYM_MAX_GROUPS, SUBGROUP_MAX_ORDER, SUBGROUP_MAX_UNIVERSE};
use tlx_value::{ScalarsetLayout, SymAtom, Value};

use super::product::{candidate_keys, cmp_natural, MAX_KEYS};
use super::{sym_group_from_candidate, SetResult, SubgroupResult};
use crate::interp::Interp;
use crate::model::{InterpModel, SymmetryCertificate};

/// A certified constant-stabilizing subgroup (possibly combined with disjoint
/// full-symmetric factors).
pub(super) struct CertifiedSubgroup {
    pub(super) gens: Vec<HashMap<SymAtom, Value>>,
    pub(super) text: String,
    pub(super) certificate: SymmetryCertificate,
    pub(super) var_layouts: Option<Vec<ScalarsetLayout>>,
    pub(super) order: u128,
    pub(super) full_names: Vec<String>,
}

#[derive(Clone)]
struct SubgroupComp {
    groups: Vec<SymGroup>,
    index_gens: Vec<Vec<Vec<usize>>>,
    runtime_gens: Vec<HashMap<SymAtom, Value>>,
    atoms: HashSet<SymAtom>,
    text: String,
    order: u128,
    is_subgroup: bool,
    cand_name: Option<String>,
}

fn full_sym_index_gens(n: usize) -> Vec<Vec<Vec<usize>>> {
    let mut swap: Vec<usize> = (0..n).collect();
    swap.swap(0, 1);
    if n == 2 {
        return vec![vec![swap]];
    }
    let mut cycle: Vec<usize> = (1..n).collect();
    cycle.push(0);
    vec![vec![swap], vec![cycle]]
}

fn assemble_subgroup(comps: &[&SubgroupComp]) -> Option<(SymSubgroup, Vec<HashMap<SymAtom, Value>>, String, u128)> {
    let mut groups: Vec<SymGroup> = Vec::new();
    let mut offsets: Vec<(usize, usize)> = Vec::new();
    let mut universe = 0usize;
    let mut order = 1u128;
    for c in comps {
        let start = groups.len();
        for g in &c.groups {
            universe = universe.checked_add(g.keys.len())?;
            groups.push(g.clone());
        }
        offsets.push((start, c.groups.len()));
        order = order.checked_mul(c.order)?;
    }
    if groups.is_empty() || groups.len() > AUTOSYM_MAX_GROUPS || universe > SUBGROUP_MAX_UNIVERSE || order > SUBGROUP_MAX_ORDER {
        return None;
    }
    let id_tables: Vec<Vec<usize>> = groups.iter().map(|g| (0..g.keys.len()).collect()).collect();
    let mut generators: Vec<Vec<Vec<usize>>> = Vec::new();
    let mut runtime_gens = Vec::new();
    let mut labels = Vec::new();
    for (c, &(start, len)) in comps.iter().zip(&offsets) {
        for gen in &c.index_gens {
            let mut full_gen = id_tables.clone();
            for (local_i, table) in gen.iter().enumerate() {
                debug_assert!(local_i < len);
                full_gen[start + local_i] = table.clone();
            }
            generators.push(full_gen);
        }
        runtime_gens.extend(c.runtime_gens.iter().cloned());
        labels.push(c.text.clone());
    }
    Some((SymSubgroup { groups, generators }, runtime_gens, labels.join(" x "), order))
}

fn collect_subgroup_comps(ip: &Interp, subgroups: &[SubgroupResult]) -> Vec<SubgroupComp> {
    let mut comps: Vec<SubgroupComp> = subgroups
        .iter()
        .filter_map(|sg| {
            if sg.order < 2 || sg.order > SUBGROUP_MAX_ORDER {
                return None;
            }
            let groups = sg.sym_groups_with_interp(ip)?;
            let index_gens = sg.index_generators()?;
            let atoms: HashSet<SymAtom> = sg.sorts.iter().flatten().copied().collect();
            Some(SubgroupComp {
                groups,
                index_gens,
                runtime_gens: sg.gens.clone(),
                atoms,
                text: sg.group_text(),
                order: sg.order,
                is_subgroup: true,
                cand_name: None,
            })
        })
        .collect();
    comps.sort_by(|a, b| b.order.cmp(&a.order).then_with(|| cmp_natural(&a.text, &b.text)));
    comps
}

fn collect_full_comps(ip: &Interp, eligible_full: &[&SetResult]) -> Vec<SubgroupComp> {
    let mut comps: Vec<SubgroupComp> = eligible_full
        .iter()
        .filter_map(|s| {
            if !s.full() {
                return None;
            }
            let ord = s.group_order();
            if !(2..=SUBGROUP_MAX_ORDER).contains(&ord) {
                return None;
            }
            let keys = candidate_keys(s);
            if keys.len() > MAX_KEYS {
                return None;
            }
            let group = sym_group_from_candidate(ip, &s.candidate, &keys)?;
            let text = s.group_text()?;
            Some(SubgroupComp {
                groups: vec![group],
                index_gens: full_sym_index_gens(keys.len()),
                runtime_gens: s.generators(),
                atoms: keys.into_iter().collect(),
                text,
                order: ord,
                is_subgroup: false,
                cand_name: Some(s.candidate.name.clone()),
            })
        })
        .collect();
    comps.sort_by(|a, b| b.order.cmp(&a.order).then_with(|| cmp_natural(&a.text, &b.text)));
    comps
}

fn greedy_disjoint_selection<'a>(all_comps: &[&'a SubgroupComp]) -> Vec<&'a SubgroupComp> {
    let mut greedy: Vec<&'a SubgroupComp> = Vec::new();
    let mut used_atoms: HashSet<SymAtom> = HashSet::new();
    let mut cur_order = 1u128;
    let mut cur_sorts = 0usize;
    let mut cur_univ = 0usize;
    for &c in all_comps {
        let next_order = cur_order.saturating_mul(c.order);
        let next_sorts = cur_sorts + c.groups.len();
        let next_univ = cur_univ + c.atoms.len();
        if next_order <= SUBGROUP_MAX_ORDER
            && next_sorts <= AUTOSYM_MAX_GROUPS
            && next_univ <= SUBGROUP_MAX_UNIVERSE
            && c.atoms.is_disjoint(&used_atoms)
        {
            cur_order = next_order;
            cur_sorts = next_sorts;
            cur_univ = next_univ;
            used_atoms.extend(c.atoms.iter().copied());
            greedy.push(c);
        }
    }
    greedy
}

/// Certify a constant-stabilizing subgroup (optionally combined with disjoint
/// full-symmetric factors up to `SUBGROUP_MAX_ORDER`) when its certified order
/// strictly exceeds `min_order`.
pub(super) fn certify_subgroups(
    model: &InterpModel,
    subgroups: &[SubgroupResult],
    eligible_full: &[&SetResult],
    min_order: u128,
    allow_orbit: bool,
) -> Option<CertifiedSubgroup> {
    if min_order >= SUBGROUP_MAX_ORDER {
        return None;
    }
    let sub_comps = collect_subgroup_comps(&model.ip, subgroups);
    if sub_comps.is_empty() {
        return None;
    }
    let full_comps = collect_full_comps(&model.ip, eligible_full);
    let all_comps: Vec<&SubgroupComp> = sub_comps.iter().chain(full_comps.iter()).collect();

    let try_certify = |chosen: &[&SubgroupComp]| -> Option<CertifiedSubgroup> {
        if !chosen.iter().any(|c| c.is_subgroup) {
            return None;
        }
        let (sg, gens, text, order) = assemble_subgroup(chosen)?;
        if order <= min_order {
            return None;
        }
        let (certificate, var_layouts) = model.subgroup_symmetry_certificate_with_layout_opts(&sg, allow_orbit)?;
        let full_names = chosen.iter().filter_map(|c| c.cand_name.clone()).collect();
        Some(CertifiedSubgroup { gens, text, certificate, var_layouts, order, full_names })
    };

    // Fast path: greedily combine all disjoint subgroup + full components in
    // descending order up to the subgroup budget.
    let greedy = greedy_disjoint_selection(&all_comps);
    if let Some(res) = try_certify(&greedy) {
        return Some(res);
    }

    // Fallback: certify the best individual subgroup component and greedily
    // extend it with disjoint remaining components.
    let mut best: Option<(Vec<&SubgroupComp>, CertifiedSubgroup)> = None;
    for c in &sub_comps {
        if let Some((sg, gens, text, order)) = assemble_subgroup(&[c]) {
            if let Some((certificate, var_layouts)) = model.subgroup_symmetry_certificate_with_layout_opts(&sg, allow_orbit) {
                if best.as_ref().is_none_or(|(_, prev)| order > prev.order) {
                    best = Some((vec![c], CertifiedSubgroup { gens, text, certificate, var_layouts, order, full_names: Vec::new() }));
                }
            }
        }
    }
    let (mut chosen, mut best_res) = best?;
    let mut used: HashSet<SymAtom> = chosen.iter().flat_map(|c| c.atoms.iter().copied()).collect();
    for &c in &all_comps {
        if chosen.iter().any(|x| std::ptr::eq(*x, c)) || !c.atoms.is_disjoint(&used) {
            continue;
        }
        let mut trial = chosen.clone();
        trial.push(c);
        if let Some((sg, gens, text, order)) = assemble_subgroup(&trial) {
            if let Some((certificate, var_layouts)) = model.subgroup_symmetry_certificate_with_layout_opts(&sg, allow_orbit) {
                used.extend(c.atoms.iter().copied());
                let full_names = trial.iter().filter_map(|x| x.cand_name.clone()).collect();
                chosen = trial;
                best_res = CertifiedSubgroup { gens, text, certificate, var_layouts, order, full_names };
            }
        }
    }
    (best_res.order > min_order).then_some(best_res)
}
