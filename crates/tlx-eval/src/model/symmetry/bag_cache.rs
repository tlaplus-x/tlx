//! Bounded per-thread cache of minimal symmetry candidates for record-key bags
//! (`Value::Fcn` with `Value::Record` keys) at any position in `tlc_var_order`.

use std::cmp::Ordering;
use std::sync::Arc;

use tlx_base::partition::Partition;
use tlx_value::{ScalarsetLayout, Value};

use crate::error::EResult;

use super::factor::FactorizedGroup;
use super::refine::branch_general_value;
use super::{cmp_images_with_mode, CmpMode, FastPerm, PermMap};

fn hash_partition(p: &Partition) -> u64 {
    let mut h = p.unpinned() as u64;
    for slice in [p.dom(), p.tgt(), p.block_lo(), p.block_hi()] {
        h = tlx_base::hash::fmix64(h ^ (slice.len() as u64));
        for &x in slice {
            h = tlx_base::hash::fmix64(h.rotate_left(13) ^ u64::from(x));
        }
    }
    h
}

fn same_partition(a: &Partition, b: &Partition) -> bool {
    a.unpinned() == b.unpinned() && a.dom() == b.dom() && a.tgt() == b.tgt() && a.block_lo() == b.block_lo() && a.block_hi() == b.block_hi()
}

fn hash_subset(subset: Option<&[Option<usize>]>) -> u64 {
    let Some(s) = subset else {
        return 0;
    };
    let mut h = tlx_base::hash::fmix64(s.len() as u64 + 1);
    for &opt in s {
        let v = opt.map_or(u64::MAX, |i| i as u64);
        h = tlx_base::hash::fmix64(h.rotate_left(11) ^ v);
    }
    h
}

/// Narrow a non-empty sequence of candidate permutation indices to those
/// achieving the TLC-minimal image of `v` under `layout`.
fn narrow_explicit_iter(
    perms: &[FastPerm],
    mut candidates: impl Iterator<Item = Option<usize>>,
    v: &Value,
    layout: &ScalarsetLayout,
) -> EResult<Vec<Option<usize>>> {
    let mut best = candidates.next().expect("non-empty candidate set");
    let mut out = vec![best];
    let mut order = None;
    for pi in candidates {
        let p = pi.map_or(PermMap::Id, |i| PermMap::Fast(&perms[i]));
        let q = best.map_or(PermMap::Id, |i| PermMap::Fast(&perms[i]));
        match cmp_images_with_mode(CmpMode::Tlc, p, v, q, v, layout, &mut order)? {
            Ordering::Greater => {}
            Ordering::Equal => out.push(pi),
            Ordering::Less => {
                best = pi;
                out.clear();
                out.push(pi);
                order = None;
            }
        }
    }
    Ok(out)
}

/// Narrow `candidates` to those achieving the TLC-minimal image of `v` under `layout`.
pub(super) fn narrow_explicit_candidates(
    perms: &[FastPerm],
    candidates: &[Option<usize>],
    v: &Value,
    layout: &ScalarsetLayout,
) -> EResult<Vec<Option<usize>>> {
    narrow_explicit_iter(perms, candidates.iter().copied(), v, layout)
}

/// Cached minimal candidates for a record-key bag at any variable slot under VIEW.
enum BagCandidates {
    Explicit {
        /// `None` for the full group; `Some(subset)` when earlier variables
        /// narrowed the candidate permutations before reaching this bag.
        input: Option<Box<[Option<usize>]>>,
        output: Arc<[Option<usize>]>,
    },
    Factorized {
        /// Input partition state before refining this bag variable.
        input: Partition,
        output: Arc<[Partition]>,
    },
}

struct BagEntry {
    group: u64,
    var: usize,
    bag: Arc<[(Value, Value)]>,
    candidates: BagCandidates,
}

#[derive(Default)]
pub(super) struct BagCache {
    slots: Vec<Option<Box<BagEntry>>>,
    epoch: u64,
}

impl BagCache {
    const SLOTS: usize = 1024;
    /// O(1) top-level bag pair cap for admission (no recursive `Value` walk).
    const MAX_BAG_PAIRS: usize = 4096;
    /// Cap on candidate count per cached entry.
    const MAX_CANDS: usize = 512;

    fn slot_index(group_id: u64, var: usize, bag: &Arc<[(Value, Value)]>, ctx_hash: u64) -> usize {
        let hash = tlx_base::hash::fmix64(
            Arc::as_ptr(bag) as *const () as usize as u64 ^ group_id.rotate_left(17) ^ (var as u64).rotate_left(31) ^ ctx_hash,
        );
        hash as usize & (Self::SLOTS - 1)
    }

    #[inline]
    fn sync_epoch(&mut self) {
        let cur = tlx_runtime::cache_mem::epoch();
        if self.epoch != cur {
            self.slots = Vec::new();
            self.epoch = cur;
        }
    }

    fn insert(&mut self, slot: usize, group_id: u64, var: usize, bag: &Arc<[(Value, Value)]>, candidates: BagCandidates) {
        self.sync_epoch();
        if bag.len() > Self::MAX_BAG_PAIRS {
            return;
        }
        let admissible = match &candidates {
            BagCandidates::Explicit { input, output } => {
                output.len() <= Self::MAX_CANDS && input.as_deref().is_none_or(|s| s.len() <= Self::MAX_CANDS)
            }
            BagCandidates::Factorized { output, .. } => output.len() <= Self::MAX_CANDS,
        };
        if !admissible {
            return;
        }
        if self.slots.is_empty() {
            self.slots.resize_with(Self::SLOTS, || None);
            tlx_runtime::cache_mem::mark_populated();
        }
        self.slots[slot] = Some(Box::new(BagEntry { group: group_id, var, bag: bag.clone(), candidates }));
    }

    pub(super) fn explicit_candidates(
        &mut self,
        group_id: u64,
        var: usize,
        subset: Option<&[Option<usize>]>,
        perms: &[FastPerm],
        value: &Value,
    ) -> EResult<Arc<[Option<usize>]>> {
        let Value::Fcn(bag, _) = value else { unreachable!("record-key bag") };
        self.sync_epoch();
        let slot = Self::slot_index(group_id, var, bag, hash_subset(subset));
        if let Some(Some(e)) = self.slots.get(slot) {
            if e.group == group_id && e.var == var && Arc::ptr_eq(&e.bag, bag) {
                if let BagCandidates::Explicit { input, output } = &e.candidates {
                    if input.as_deref() == subset {
                        return Ok(output.clone());
                    }
                }
            }
        }
        let candidates = match subset {
            Some(cands) => narrow_explicit_candidates(perms, cands, value, &ScalarsetLayout::Plain)?,
            None => narrow_explicit_iter(perms, std::iter::once(None).chain((0..perms.len()).map(Some)), value, &ScalarsetLayout::Plain)?,
        };
        let output: Arc<[Option<usize>]> = candidates.into();
        let entry = BagCandidates::Explicit { input: subset.map(Box::from), output: output.clone() };
        self.insert(slot, group_id, var, bag, entry);
        Ok(output)
    }

    pub(super) fn factor_candidates(
        &mut self,
        group_id: u64,
        var: usize,
        part: &Partition,
        fg: &FactorizedGroup,
        value: &Value,
    ) -> EResult<Arc<[Partition]>> {
        let Value::Fcn(bag, _) = value else { unreachable!("record-key bag") };
        self.sync_epoch();
        let slot = Self::slot_index(group_id, var, bag, hash_partition(part));
        if let Some(Some(e)) = self.slots.get(slot) {
            if e.group == group_id && e.var == var && Arc::ptr_eq(&e.bag, bag) {
                if let BagCandidates::Factorized { input, output } = &e.candidates {
                    if same_partition(input, part) {
                        return Ok(output.clone());
                    }
                }
            }
        }
        let parts = branch_general_value(fg, part.clone(), value, &ScalarsetLayout::Plain, CmpMode::Tlc)?;
        let output: Arc<[Partition]> = parts.into();
        let entry = BagCandidates::Factorized { input: part.clone(), output: output.clone() };
        self.insert(slot, group_id, var, bag, entry);
        Ok(output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::symmetry::factor::FallbackOrder;
    use tlx_value::{Sym, SymAtom};

    struct ResetPressure;

    impl Drop for ResetPressure {
        fn drop(&mut self) {
            tlx_runtime::cache_mem::reset_pressure();
        }
    }

    #[test]
    fn pressure_shrink_drops_backing_slots_on_next_lookup() {
        let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _reset = ResetPressure;
        tlx_runtime::cache_mem::reset_pressure();
        let mut atoms = [Sym::new("ev_a0"), Sym::new("ev_a1"), Sym::new("ev_a2")];
        atoms.sort_unstable();
        let fg = FactorizedGroup::new(vec![atoms.into_iter().map(SymAtom::Model).collect()], FallbackOrder::DisjointFull).unwrap();
        let mut part = Partition::default();
        part.reset(&fg);

        let bag = Value::fcn_from_pairs(vec![
            (Value::record(vec![(Sym::new("src"), Value::ModelValue(atoms[0]))]), Value::Int(1)),
            (Value::record(vec![(Sym::new("src"), Value::ModelValue(atoms[1]))]), Value::Int(1)),
        ])
        .unwrap();

        let mut cache = BagCache::default();
        cache.factor_candidates(1, 0, &part, &fg, &bag).unwrap();
        assert_eq!(cache.slots.capacity(), BagCache::SLOTS);
        assert!(tlx_runtime::cache_mem::has_populated());

        // Stage 1 pressure advances cache_mem::epoch().
        assert!(tlx_runtime::cache_mem::shrink());

        // Next lookup with an oversized bag (> MAX_BAG_PAIRS) enforces the new
        // epoch and drops the 1024-slot backing Vec without re-allocating.
        let oversized = Value::fcn_from_pairs(
            (0..=BagCache::MAX_BAG_PAIRS).map(|i| (Value::record(vec![(Sym::new("id"), Value::Int(i as i64))]), Value::Int(1))).collect(),
        )
        .unwrap();
        cache.factor_candidates(1, 0, &part, &fg, &oversized).unwrap();
        assert_eq!(cache.slots.capacity(), 0, "pressure epoch must drop the 1024-slot backing Vec");

        // Re-warming with an admissible bag allocates SLOTS and marks populated again.
        cache.factor_candidates(1, 0, &part, &fg, &bag).unwrap();
        assert_eq!(cache.slots.capacity(), BagCache::SLOTS);
        assert!(tlx_runtime::cache_mem::has_populated());
        assert!(tlx_runtime::cache_mem::shrink());

        // Even on an admissible lookup, explicit_candidates drops all stale slots first.
        let perm = FastPerm(Vec::new());
        cache.explicit_candidates(2, 0, None, &[perm], &bag).unwrap();
        let Value::Fcn(bag_arc, _) = &bag else { unreachable!() };
        let old_slot = BagCache::slot_index(1, 0, bag_arc, hash_partition(&part));
        let new_slot = BagCache::slot_index(2, 0, bag_arc, hash_subset(None));
        if old_slot != new_slot {
            assert!(cache.slots[old_slot].is_none(), "stale factor entry was cleared on pressure");
        }
        assert!(cache.slots[new_slot].is_some());
    }

    #[test]
    fn max_cands_caps_explicit_and_factorized_entries() {
        let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _reset = ResetPressure;
        tlx_runtime::cache_mem::reset_pressure();
        let bag: Arc<[(Value, Value)]> = vec![(Value::record(vec![(Sym::new("id"), Value::Int(1))]), Value::Int(1))].into();
        let mut cache = BagCache::default();

        // Explicit: output > MAX_CANDS rejected; input > MAX_CANDS rejected; at MAX_CANDS admitted.
        let too_many_explicit: Arc<[Option<usize>]> = vec![None; BagCache::MAX_CANDS + 1].into();
        let exact_explicit: Arc<[Option<usize>]> = vec![None; BagCache::MAX_CANDS].into();
        cache.insert(0, 1, 0, &bag, BagCandidates::Explicit { input: None, output: too_many_explicit });
        assert!(cache.slots.is_empty(), "explicit output > MAX_CANDS must be rejected");
        cache.insert(
            0,
            1,
            0,
            &bag,
            BagCandidates::Explicit { input: Some(vec![None; BagCache::MAX_CANDS + 1].into()), output: exact_explicit.clone() },
        );
        assert!(cache.slots.is_empty(), "explicit input > MAX_CANDS must be rejected");
        cache.insert(
            0,
            1,
            0,
            &bag,
            BagCandidates::Explicit { input: Some(vec![None; BagCache::MAX_CANDS].into()), output: exact_explicit },
        );
        assert!(cache.slots[0].is_some(), "explicit input/output == MAX_CANDS must be admitted");

        // Factorized: output > MAX_CANDS rejected; at MAX_CANDS admitted.
        let mut cache = BagCache::default();
        let too_many_parts: Arc<[Partition]> = vec![Partition::default(); BagCache::MAX_CANDS + 1].into();
        let exact_parts: Arc<[Partition]> = vec![Partition::default(); BagCache::MAX_CANDS].into();
        cache.insert(1, 2, 0, &bag, BagCandidates::Factorized { input: Partition::default(), output: too_many_parts });
        assert!(cache.slots.is_empty(), "factorized output > MAX_CANDS must be rejected");
        cache.insert(1, 2, 0, &bag, BagCandidates::Factorized { input: Partition::default(), output: exact_parts });
        assert!(cache.slots[1].is_some(), "factorized output == MAX_CANDS must be admitted");
    }
}
