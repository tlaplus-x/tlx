//! Explicit permutation-group execution (`FastPerm`, candidate filtering,
//! bag-cache narrowing, and tie-breaking) for `tlx-eval`.
//!
//! Pure group closure and metadata (`ExplicitGroupSpec`, `compose`, `closure`)
//! live in [`tlx_value::symmetry_group`].

use std::cmp::Ordering;
use std::collections::HashMap;
use std::ops::ControlFlow;

use tlx_value::symmetry_group::{ExplicitGroupSpec, Perm};
use tlx_value::{ops, ScalarsetLayout, SymAtom, Value};

use crate::error::{EResult, EvalError};

use super::bag_cache::{narrow_explicit_candidates, BagCache};
use super::cmp::{cmp_images_mode, cmp_images_with_mode, is_record_key_bag, CmpMode, ImageOrder, PermMap};
use super::refine::is_orbit_cmp_safe_by;
use super::{Group, LeastBuf, StateVals, LEAST_BUF};

/// A permutation in a form fast to apply: the moved symmetry atoms (by
/// compact key) and their images.
#[derive(Clone)]
pub(in crate::model) struct FastPerm(pub(super) Vec<(u64, Value)>);

impl FastPerm {
    pub(in crate::model) fn new(p: &Perm) -> FastPerm {
        FastPerm(p.iter().map(|(k, v)| (k.compact_key(), v.clone())).collect())
    }

    #[inline]
    pub(super) fn get(&self, m: SymAtom) -> Option<&Value> {
        let id = m.compact_key();
        self.0.iter().find(|(k, _)| *k == id).map(|(_, v)| v)
    }

    /// The images of the model values `support` (compact keys) into `out`,
    /// for telling apart the permutations that act differently on them;
    /// false if one is not a symmetry atom.
    pub(super) fn images(&self, support: &[u64], out: &mut Vec<u64>) -> bool {
        out.clear();
        for &id in support {
            out.push(match self.0.iter().find(|(k, _)| *k == id) {
                Some((_, image)) => match SymAtom::from_any_value(image) {
                    Some(atom) => atom.compact_key(),
                    None => return false,
                },
                None => id,
            });
        }
        true
    }

    /// The image of `v` under the permutation, or `None` when `v` contains
    /// no moved symmetry atom (so unchanged subvalues are shared, not rebuilt).
    pub(in crate::model) fn apply(&self, v: &Value) -> tlx_value::Result<Option<Value>> {
        ops::permute_shared(v, &|m| self.get(m).cloned())
    }

    /// Position-directed image of `v` under `self`, permuting `Value::Int`
    /// only at `ScalarsetLayout::IntKey` positions.
    pub(in crate::model) fn apply_with_layout(&self, v: &Value, layout: &ScalarsetLayout) -> tlx_value::Result<Option<Value>> {
        if !layout.has_int_key() {
            return self.apply(v);
        }
        ops::permute_shared_with_layout(v, layout, &|m| self.get(m).cloned())
    }
}

/// The permutation a TLA+ function over model values denotes.
pub(super) fn perm_of(f: &Value) -> EResult<Perm> {
    let mut m = HashMap::new();
    for k in ops::enumerate_normalized(&ops::domain(f)?)? {
        let Value::ModelValue(sym) = k else {
            return Err(EvalError::new(format!("SYMMETRY permutations must map model values, found {k}")));
        };
        let img = ops::apply(f, &k)?;
        if img != k {
            m.insert(SymAtom::Model(sym), img);
        }
    }
    Ok(m)
}

/// Select the TLC-least permutation index from an explicit group, using
/// `BagCache` narrowing when `cache_bags` is enabled and all variables are
/// orbit-comparison-safe.
pub(super) fn choose_explicit(
    group: &Group,
    spec: &ExplicitGroupSpec,
    perms: &[FastPerm],
    vals: &mut StateVals,
    order: &[usize],
    cache_bags: bool,
) -> EResult<Option<usize>> {
    LEAST_BUF.with(|b| {
        let mut b = b.borrow_mut();
        let LeastBuf { support, key, seen, orders, bags, .. } = &mut *b;
        support.clear();
        let dedup = !collect_support(&spec.moved_keys, vals, order, group.var_layouts(), support);
        if cache_bags && !dedup && spec.kind_preserving && perms.len() >= 5 {
            if let Some(res) = try_choose_explicit_via_bag_cache(group, spec, perms, vals, order, bags, orders)? {
                return Ok(res);
            }
        }
        seen.clear();
        orders.clear();
        orders.resize_with(vals.len(), || None);
        let mut best: Option<usize> = None;
        'perm: for (pi, p) in perms.iter().enumerate() {
            if dedup && p.images(support, key) {
                if *key == *support || seen.contains(key) {
                    continue;
                }
                seen.push(key.clone());
            }
            let q = best.map_or(PermMap::Id, |q| PermMap::Fast(&perms[q]));
            for &i in order {
                let v = vals.get(i);
                match cmp_images_with_mode(CmpMode::Tlc, PermMap::Fast(p), v, q, v, group.var_layout(i), &mut orders[i])? {
                    Ordering::Greater => continue 'perm,
                    Ordering::Equal => {}
                    Ordering::Less => {
                        best = Some(pi);
                        orders.iter_mut().for_each(|o| *o = None);
                        continue 'perm;
                    }
                }
            }
        }
        Ok(best)
    })
}

/// Select the least permutation index under `CmpMode::Total` for an explicit
/// group (used by compiled escape mode).
pub(super) fn choose_explicit_total_state(
    group: &Group,
    spec: &ExplicitGroupSpec,
    perms: &[FastPerm],
    vals: &[Value],
    order: &[usize],
) -> EResult<Option<usize>> {
    // Explicit groups are small (`<= 720`): compare under `try_total_cmp`.
    let mut best: Option<usize> = None;
    let mut support = Vec::new();
    let mut sv = StateVals::Given(vals);
    let dedup = !collect_support(&spec.moved_keys, &mut sv, order, group.var_layouts(), &mut support);
    let mut key = Vec::new();
    let mut seen: Vec<Vec<u64>> = Vec::new();
    'perm: for (pi, p) in perms.iter().enumerate() {
        if dedup && p.images(&support, &mut key) {
            if key == support || seen.contains(&key) {
                continue;
            }
            seen.push(key.clone());
        }
        let q = best.map_or(PermMap::Id, |q| PermMap::Fast(&perms[q]));
        for &i in order {
            match cmp_images_mode(CmpMode::Total, PermMap::Fast(p), &vals[i], q, &vals[i], group.var_layout(i))? {
                Ordering::Greater => continue 'perm,
                Ordering::Equal => {}
                Ordering::Less => {
                    best = Some(pi);
                    continue 'perm;
                }
            }
        }
    }
    Ok(best)
}

fn try_choose_explicit_via_bag_cache(
    group: &Group,
    spec: &ExplicitGroupSpec,
    perms: &[FastPerm],
    vals: &mut StateVals,
    order: &[usize],
    bags: &mut BagCache,
    orders: &mut Vec<Option<ImageOrder>>,
) -> EResult<Option<Option<usize>>> {
    let is_moved = |a: SymAtom| spec.is_moved(a);
    let Some((pos, bag_var)) = order.iter().enumerate().find_map(|(pos, &var)| {
        let layout = group.var_layout(var);
        if layout.has_int_key() {
            return None;
        }
        let v = vals.get(var);
        (is_record_key_bag(v) && has_moved_atom_by(v, layout, &is_moved)).then_some((pos, var))
    }) else {
        return Ok(None);
    };
    // Candidate reordering across variables is only sound when every variable
    // in `order` is orbit-comparison-safe; otherwise an early tying permutation
    // could trigger a suffix comparison error in the ordered walk that a later
    // strictly-smaller bag winner would hide.
    if !order.iter().all(|&var| is_orbit_cmp_safe_by(vals.get(var), group.var_layout(var), &is_moved)) {
        return Ok(None);
    }
    let prefix = &order[..pos];
    let suffix = &order[pos + 1..];
    let mut cands: Option<Vec<Option<usize>>> = None;
    for &var in prefix {
        let layout = group.var_layout(var);
        let v = vals.get(var);
        if !has_moved_atom_by(v, layout, &is_moved) {
            continue;
        }
        let next = match &cands {
            Some(cur) => narrow_explicit_candidates(perms, cur, v, layout)?,
            None => {
                let all: Vec<Option<usize>> = std::iter::once(None).chain((0..perms.len()).map(Some)).collect();
                narrow_explicit_candidates(perms, &all, v, layout)?
            }
        };
        if next.len() == 1 {
            return Ok(Some(next[0]));
        }
        cands = Some(next);
    }
    let v = vals.get(bag_var);
    let candidates = bags.explicit_candidates(group.id(), bag_var, cands.as_deref(), perms, v)?;
    Ok(Some(break_explicit_ties(group, perms, &candidates, vals, suffix, orders)?))
}

fn collect_support(moved: &[u64], vals: &mut StateVals, order: &[usize], layouts: Option<&[ScalarsetLayout]>, out: &mut Vec<u64>) -> bool {
    order.iter().any(|&i| {
        let l = layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
        l.visit_sym_atoms(vals.get(i), &mut |atom| match atom {
            Some(a) => {
                let id = a.compact_key();
                if moved.binary_search(&id).is_ok() && !out.contains(&id) {
                    out.push(id);
                }
                if out.len() == moved.len() {
                    ControlFlow::Break(())
                } else {
                    ControlFlow::Continue(())
                }
            }
            None => ControlFlow::Break(()),
        })
        .is_break()
    })
}

/// Whether `v` contains any symmetry atom moved by `is_moved` (or is lazy).
fn has_moved_atom_by(v: &Value, layout: &ScalarsetLayout, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    tlx_value::orbit_cmp::has_any_moved_atom_with_layout(v, layout, is_moved)
}

fn break_explicit_ties(
    group: &Group,
    perms: &[FastPerm],
    candidates: &[Option<usize>],
    vals: &mut StateVals,
    suffix: &[usize],
    orders: &mut Vec<Option<ImageOrder>>,
) -> EResult<Option<usize>> {
    let mut best = candidates[0];
    if candidates.len() <= 1 || suffix.is_empty() {
        return Ok(best);
    }
    orders.clear();
    orders.resize_with(vals.len(), || None);
    'candidate: for &pi in &candidates[1..] {
        let p = pi.map_or(PermMap::Id, |i| PermMap::Fast(&perms[i]));
        let q = best.map_or(PermMap::Id, |i| PermMap::Fast(&perms[i]));
        for &i in suffix {
            let v = vals.get(i);
            match cmp_images_with_mode(CmpMode::Tlc, p, v, q, v, group.var_layout(i), &mut orders[i])? {
                Ordering::Greater => continue 'candidate,
                Ordering::Equal => {}
                Ordering::Less => {
                    best = pi;
                    orders.iter_mut().for_each(|o| *o = None);
                    continue 'candidate;
                }
            }
        }
    }
    Ok(best)
}
