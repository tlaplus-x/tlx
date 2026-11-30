//! Default-mode enlargement of a declared `.cfg` `SYMMETRY` with disjoint
//! automatically proven full symmetric groups.

use std::collections::HashSet;
use std::time::{Duration, Instant};

use tlx_sema::optimize::{SymGroup, AUTOSYM_MAX_GROUPS};
use tlx_value::SymAtom;

use super::driver::{Applied, CrossCheckWitness, CROSS_CHECK_TIME};
use super::product::{candidate_keys, cmp_natural, MAX_KEYS, MAX_ORDER};
use super::{factorial, sym_group_from_atoms, Analysis, SetResult};
use crate::model::symcheck::{self, Bounds};
use crate::model::InterpModel;

/// TLA+ text of a factor of the declared group: the cfg constant that names
/// the same symmetry atoms when there is one, the explicit set otherwise.
fn declared_factor_text(an: &Analysis, keys: &[SymAtom]) -> String {
    let named = an.sets.iter().find(|s| {
        s.candidate.elems.len() == keys.len() && s.candidate.elems.iter().all(|e| SymAtom::from_value(e).is_some_and(|a| keys.contains(&a)))
    });
    match named {
        Some(s) => format!("Permutations({})", s.candidate.name),
        None => format!("Permutations({{{}}})", keys.iter().map(|m| m.to_value().to_string()).collect::<Vec<_>>().join(", ")),
    }
}

/// In the default mode, enlarge a declared `.cfg` `SYMMETRY` with additional
/// automatically proven groups. The declared group must factor as a disjoint
/// product of full symmetric groups; every added candidate must be a proven
/// full group disjoint from it, and the combined product must stay within the
/// certificate emitters' bounds. One connected Lean certificate covers the
/// whole combined product; without it the declared group stays untouched
/// (fail closed).
pub(super) fn apply_augmented(
    model: &mut InterpModel,
    an: &Analysis,
    notes: &mut Vec<String>,
    phases: &mut Vec<(&'static str, Duration)>,
) -> Result<Option<Applied>, CrossCheckWitness> {
    let declared_factors: Vec<Vec<SymAtom>> = match model.symmetry_factors() {
        Some(factors) => factors.into_iter().map(<[SymAtom]>::to_vec).collect(),
        None => {
            notes.push("not applied: the declared SYMMETRY is not a disjoint product of full symmetric groups".into());
            return Ok(None);
        }
    };
    let declared_order = declared_factors.iter().fold(1u128, |o, f| o.saturating_mul(factorial(f.len())));
    if declared_order > MAX_ORDER {
        notes.push(format!(
            "not applied: the declared SYMMETRY product has order {declared_order}, above the certificate bound {MAX_ORDER}"
        ));
        return Ok(None);
    }
    let declared_atoms: HashSet<SymAtom> = declared_factors.iter().flatten().copied().collect();
    let Some(declared_groups): Option<Vec<(SymGroup, String)>> =
        declared_factors.iter().map(|keys| Some((sym_group_from_atoms(keys)?, declared_factor_text(an, keys)))).collect()
    else {
        notes.push("not applied: the declared SYMMETRY has a factor with mixed atom kinds".into());
        return Ok(None);
    };
    // Proven full candidates whose elements the declared group does not move.
    let mut extra: Vec<&SetResult> = an
        .proven()
        .filter(|s| {
            s.full()
                && s.candidate.elems.len() <= MAX_KEYS
                && (2..=MAX_ORDER).contains(&s.group_order())
                && s.candidate.elems.iter().all(|e| SymAtom::from_value(e).is_some_and(|a| !declared_atoms.contains(&a)))
        })
        .collect();
    if extra.is_empty() {
        notes.push("not applied: no proven symmetry group is disjoint from the declared SYMMETRY".into());
        return Ok(None);
    }
    // Prefer the largest groups, breaking ties by canonical natural name so
    // competing equal-order additions do not depend on `.cfg` declaration order.
    extra.sort_by(|a, b| b.group_order().cmp(&a.group_order()).then_with(|| cmp_natural(&a.candidate.name, &b.candidate.name)));
    let mut used = declared_atoms;
    let mut chosen: Vec<&SetResult> = Vec::new();
    let mut order = declared_order;
    for s in extra {
        let keys = candidate_keys(s);
        let next_order = order.saturating_mul(s.group_order());
        if declared_factors.len() + chosen.len() + 1 > AUTOSYM_MAX_GROUPS || next_order > MAX_ORDER || keys.iter().any(|m| used.contains(m))
        {
            continue;
        }
        order = next_order;
        used.extend(keys);
        chosen.push(s);
    }
    if chosen.is_empty() {
        notes.push("not applied: no proven symmetry group fits the combined group bounds".into());
        return Ok(None);
    }
    let mut combined_groups: Vec<SymGroup> = declared_groups.iter().map(|(g, _)| g.clone()).collect();
    let mut text: Vec<String> = declared_groups.into_iter().map(|(_, t)| t).collect();
    let mut factors = declared_factors;
    for s in &chosen {
        let keys = candidate_keys(s);
        let Some(group) = sym_group_from_atoms(&keys) else {
            notes.push("not applied: candidate group has mixed atom kinds".into());
            return Ok(None);
        };
        combined_groups.push(group);
        text.extend(s.group_text());
        factors.push(keys);
    }
    let Some(certificate) = model.augmented_symmetry_certificate(&combined_groups) else {
        notes.push("not applied: no connected Lean certificate for the declared SYMMETRY superset".into());
        return Ok(None);
    };
    let added_text = chosen.iter().filter_map(|s| s.group_text()).collect::<Vec<_>>().join(" x ");
    let extra_gens: Vec<_> = chosen.iter().flat_map(|s| s.generators()).collect();
    let bounds = Bounds { time: Some(CROSS_CHECK_TIME), ..Bounds::default() };
    let t0 = Instant::now();
    let check = symcheck::check_perms(model, extra_gens.clone(), &bounds);
    phases.push(("auto symmetry cross-check", t0.elapsed()));
    match check {
        Ok(r) => {
            if let Some(w) = r.witness {
                return Err(CrossCheckWitness { group: added_text, added_to_declared: true, part: w.part, permutation: w.permutation });
            }
        }
        Err(e) => {
            notes.push(format!("not applied: cross-check failed ({})", e.message));
            return Ok(None);
        }
    }
    if let Err(e) = model.install_augmented_symmetry(factors, extra_gens, certificate) {
        notes.push(format!("not applied: {}", e.message));
        return Ok(None);
    }
    Ok(Some(Applied { group: text.join(" x ") }))
}
