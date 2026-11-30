//! Bounded per-thread cache of minimal symmetry candidates for record-key bags
//! (`Value::Fcn` with `Value::Record` keys) at any position in `tlc_var_order`.

use std::cmp::Ordering;
use std::sync::Arc;

use tlx_base::partition::Partition;
use tlx_value::{ScalarsetLayout, Sym, Value};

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
    bytes: usize,
}

#[derive(Default)]
pub(super) struct BagCache {
    slots: Vec<Option<Box<BagEntry>>>,
    bytes: usize,
    published: tlx_runtime::cache_mem::Published,
}

impl BagCache {
    const SLOTS: usize = 1024;

    fn slot_index(group_id: u64, var: usize, bag: &Arc<[(Value, Value)]>, ctx_hash: u64) -> usize {
        let hash = tlx_base::hash::fmix64(
            Arc::as_ptr(bag) as *const () as usize as u64 ^ group_id.rotate_left(17) ^ (var as u64).rotate_left(31) ^ ctx_hash,
        );
        hash as usize & (Self::SLOTS - 1)
    }

    fn enforce_budget(&mut self, budget: usize) {
        if self.bytes > budget {
            self.slots = Vec::new();
            self.bytes = 0;
            self.published.update(0);
        }
    }

    fn budget_and_slot(&mut self, group_id: u64, var: usize, bag: &Arc<[(Value, Value)]>, ctx_hash: u64) -> (usize, usize) {
        let budget = (tlx_runtime::cache_mem::share() / 8).min(4 << 20);
        self.enforce_budget(budget);
        (budget, Self::slot_index(group_id, var, bag, ctx_hash))
    }

    #[allow(clippy::too_many_arguments)]
    fn insert(
        &mut self,
        slot: usize,
        budget: usize,
        group_id: u64,
        var: usize,
        bag: &Arc<[(Value, Value)]>,
        value: &Value,
        candidates: BagCandidates,
    ) {
        let cand_bytes = match &candidates {
            BagCandidates::Explicit { input, output } => {
                input.as_deref().map_or(0, std::mem::size_of_val).saturating_add(std::mem::size_of_val(&**output))
            }
            BagCandidates::Factorized { input, output } => input
                .heap_bytes()
                .saturating_add(std::mem::size_of_val(&**output))
                .saturating_add(output.iter().map(Partition::heap_bytes).fold(0usize, usize::saturating_add)),
        };
        let bytes = std::mem::size_of::<BagEntry>().saturating_add(retained_bytes(value, budget)).saturating_add(cand_bytes);
        let table_bytes = Self::SLOTS * std::mem::size_of::<Option<Box<BagEntry>>>();
        if bytes.saturating_add(table_bytes) <= budget {
            if self.slots.is_empty() {
                self.slots.resize_with(Self::SLOTS, || None);
                self.bytes = table_bytes;
            }
            let old = self.slots[slot].take().map_or(0, |e| e.bytes);
            self.bytes -= old;
            if self.bytes.saturating_add(bytes) > budget {
                self.slots.iter_mut().for_each(|e| *e = None);
                self.bytes = table_bytes;
            }
            self.slots[slot] = Some(Box::new(BagEntry { group: group_id, var, bag: bag.clone(), candidates, bytes }));
            self.bytes += bytes;
            self.published.update(self.bytes);
        }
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
        let ctx_hash = hash_subset(subset);
        let (budget, slot) = self.budget_and_slot(group_id, var, bag, ctx_hash);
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
        self.insert(slot, budget, group_id, var, bag, value, entry);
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
        let ctx_hash = hash_partition(part);
        let (budget, slot) = self.budget_and_slot(group_id, var, bag, ctx_hash);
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
        self.insert(slot, budget, group_id, var, bag, value, entry);
        Ok(output)
    }
}

fn retained_bytes(v: &Value, cap: usize) -> usize {
    let mut bytes = std::mem::size_of::<Value>();
    match v {
        Value::Tuple(es) | Value::Set(es) => {
            for e in es.iter() {
                bytes = bytes.saturating_add(retained_bytes(e, cap));
                if bytes > cap {
                    break;
                }
            }
        }
        Value::Record(fs) => {
            for (_, e) in fs.iter() {
                bytes = bytes.saturating_add(std::mem::size_of::<Sym>() + retained_bytes(e, cap));
                if bytes > cap {
                    break;
                }
            }
        }
        Value::Fcn(ps, _) => {
            for (k, v) in ps.iter() {
                bytes = bytes.saturating_add(retained_bytes(k, cap)).saturating_add(retained_bytes(v, cap));
                if bytes > cap {
                    break;
                }
            }
        }
        Value::LazySet(_) | Value::LazyFcn(_) => return cap.saturating_add(1),
        _ => {}
    }
    bytes
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::symmetry::factor::FallbackOrder;
    use tlx_value::SymAtom;

    #[test]
    fn budget_eviction_releases_slot_capacity_and_table_fits_min_share() {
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

        let min_bag_budget = tlx_runtime::cache_mem::MIN_SHARE / 8;
        let table_bytes = BagCache::SLOTS * std::mem::size_of::<Option<Box<BagEntry>>>();
        assert!(table_bytes < min_bag_budget, "table ({table_bytes} B) must fit comfortably in min budget ({min_bag_budget} B)");

        let mut cache = BagCache::default();
        cache.factor_candidates(1, 0, &part, &fg, &bag).unwrap();
        assert_eq!(cache.slots.capacity(), BagCache::SLOTS);
        assert!(cache.bytes > table_bytes);
        assert!(cache.bytes <= min_bag_budget, "warm single-entry cache ({} B) must fit in min budget ({min_bag_budget} B)", cache.bytes);

        // Shrinking below current usage must drop the backing Vec allocation completely.
        let shrunk_budget = cache.bytes - 1;
        cache.enforce_budget(shrunk_budget);
        assert_eq!(cache.slots.capacity(), 0, "eviction must drop backing slot allocation");
        assert_eq!(cache.bytes, 0);

        // Under the minimum worker share (128 KiB), re-warming still admits entries cleanly.
        let Value::Fcn(bag_arc, _) = &bag else { unreachable!() };
        let slot = BagCache::slot_index(1, 0, bag_arc, hash_partition(&part));
        let entry = BagCandidates::Factorized { input: part.clone(), output: Arc::from([part]) };
        cache.insert(slot, min_bag_budget, 1, 0, bag_arc, &bag, entry);
        assert_eq!(cache.slots.capacity(), BagCache::SLOTS);
        assert!(cache.slots[slot].is_some());
        assert!(cache.bytes <= min_bag_budget);
    }
}
