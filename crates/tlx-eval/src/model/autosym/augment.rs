//! Default-mode certification and enlargement of a declared `.cfg` `SYMMETRY`
//! with disjoint automatically proven full symmetric groups.

use std::collections::HashSet;
use std::time::{Duration, Instant};

use tlx_sema::optimize::{SymGroup, AUTOSYM_MAX_GROUPS};
use tlx_value::{SymAtom, Value};

use super::driver::{Applied, CrossCheckWitness, CROSS_CHECK_TIME};
use super::product::{candidate_keys, cmp_natural, MAX_KEYS, MAX_ORDER};
use super::{factorial, sym_group_from_atoms, sym_group_from_candidate, transpositions, Analysis, SetResult};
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

/// In the default mode, certify a declared `.cfg` `SYMMETRY` — enlarging it
/// with additional disjoint automatically proven full symmetric groups when
/// any fit, or certifying the declared group alone when no extra factor fits
/// (or when only the declared group has a connected Lean certificate).
///
/// The declared group must factor as a disjoint product of full symmetric
/// groups within the certificate emitters' bounds (`AUTOSYM_MAX_GROUPS`,
/// `MAX_ORDER`). One connected Lean certificate covers the whole installed
/// product; without it the declared group stays untouched (fail closed).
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
    if declared_factors.len() > AUTOSYM_MAX_GROUPS {
        notes.push(format!(
            "not applied: the declared SYMMETRY product has {} factors, above the certificate bound {AUTOSYM_MAX_GROUPS}",
            declared_factors.len()
        ));
        return Ok(None);
    }
    let declared_order = declared_factors.iter().fold(1u128, |o, f| o.saturating_mul(factorial(f.len())));
    if declared_order > MAX_ORDER {
        notes.push(format!(
            "not applied: the declared SYMMETRY product has order {declared_order}, above the certificate bound {MAX_ORDER}"
        ));
        return Ok(None);
    }
    if let Some(why) = &an.declared_broken {
        notes.push(format!("not applied: {why}"));
        return Ok(None);
    }
    let declared_atoms: HashSet<SymAtom> = declared_factors.iter().flatten().copied().collect();
    let Some(declared_groups): Option<Vec<(SymGroup, String)>> = declared_factors
        .iter()
        .map(|keys| {
            let named = an.sets.iter().find(|s| {
                s.candidate.elems.len() == keys.len()
                    && s.candidate.elems.iter().all(|e| SymAtom::from_value(e).is_some_and(|a| keys.contains(&a)))
            });
            let group = match named {
                Some(s) => sym_group_from_candidate(&model.ip, &s.candidate, keys)?,
                None => sym_group_from_atoms(keys)?,
            };
            Some((group, declared_factor_text(an, keys)))
        })
        .collect()
    else {
        notes.push("not applied: the declared SYMMETRY has a factor with mixed atom kinds".into());
        return Ok(None);
    };
    // Proven full candidates whose elements the declared group does not move
    // (including disjoint `SymGroupKind::Int` scalarsets alongside declared
    // model-value `SYMMETRY` factors, without widening declared `.cfg` syntax).
    let mut extra: Vec<&SetResult> = an
        .proven()
        .filter(|s| {
            s.full()
                && s.candidate.elems.len() <= MAX_KEYS
                && (2..=MAX_ORDER).contains(&s.group_order())
                && s.candidate.elems.iter().all(|e| SymAtom::from_any_value(e).is_some_and(|a| !declared_atoms.contains(&a)))
        })
        .collect();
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
    let declared_only_groups: Vec<SymGroup> = declared_groups.iter().map(|(g, _)| g.clone()).collect();
    let declared_text: Vec<String> = declared_groups.into_iter().map(|(_, t)| t).collect();
    let (factors, text, certificate, layouts) = if !chosen.is_empty() {
        let mut combined_groups = declared_only_groups.clone();
        let mut combined_text = declared_text.clone();
        let mut combined_factors = declared_factors.clone();
        let mut valid_extra = true;
        for s in &chosen {
            let keys = candidate_keys(s);
            let Some(group) = sym_group_from_candidate(&model.ip, &s.candidate, &keys) else {
                valid_extra = false;
                break;
            };
            combined_groups.push(group);
            combined_text.extend(s.group_text());
            combined_factors.push(keys);
        }
        if valid_extra {
            if let Some((certificate, layouts)) = model.augmented_symmetry_certificate_with_spec(&combined_groups) {
                (combined_factors, combined_text, certificate, layouts)
            } else if let Some((certificate, layouts)) = model.augmented_symmetry_certificate_with_spec(&declared_only_groups) {
                notes.push("declared SYMMETRY certified alone (no connected Lean certificate for the larger superset)".into());
                (declared_factors, declared_text, certificate, layouts)
            } else {
                notes.push("not applied: no connected Lean certificate for the declared SYMMETRY superset".into());
                return Ok(None);
            }
        } else if let Some((certificate, layouts)) = model.augmented_symmetry_certificate_with_spec(&declared_only_groups) {
            notes.push("declared SYMMETRY certified alone (candidate group has mixed atom kinds)".into());
            (declared_factors, declared_text, certificate, layouts)
        } else {
            notes.push("not applied: candidate group has mixed atom kinds".into());
            return Ok(None);
        }
    } else if let Some((certificate, layouts)) = model.augmented_symmetry_certificate_with_spec(&declared_only_groups) {
        (declared_factors, declared_text, certificate, layouts)
    } else {
        notes.push("not applied: no connected Lean certificate for the declared SYMMETRY".into());
        return Ok(None);
    };
    let group_text = text.join(" x ");
    let gens: Vec<_> = factors
        .iter()
        .flat_map(|keys| {
            let elems: Vec<Value> = keys.iter().map(|a| a.to_value()).collect();
            transpositions(&elems)
        })
        .collect();
    let bounds = Bounds { time: Some(CROSS_CHECK_TIME), ..Bounds::default() };
    let t0 = Instant::now();
    let check = symcheck::check_perms_with_spec(model, gens.clone(), layouts.as_ref(), &bounds);
    phases.push(("auto symmetry cross-check", t0.elapsed()));
    match check {
        Ok(r) => {
            if let Some(w) = r.witness {
                return Err(CrossCheckWitness { group: group_text, added_to_declared: false, part: w.part, permutation: w.permutation });
            }
        }
        Err(e) => {
            notes.push(format!("not applied: cross-check failed ({})", e.message));
            return Ok(None);
        }
    }
    if let Err(e) = model.install_augmented_symmetry_with_spec(factors, gens, layouts, certificate) {
        notes.push(format!("not applied: {}", e.message));
        return Ok(None);
    }
    model.set_standalone_symmetry_details(vec![group_text.clone()]);
    Ok(Some(Applied { group: group_text }))
}
