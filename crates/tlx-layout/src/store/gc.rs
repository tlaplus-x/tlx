//! Safepoint mark-and-sweep garbage collection for `Store`.
//!
//! Inherits `#![forbid(unsafe_code)]` from the parent `store` module.
//!
//! At a safepoint (no active `StorePin`s), `Store::try_collect_with` takes the
//! exclusive table lock and executes three phases:
//! 1. `mark_reachable` — visit caller-supplied roots and transitively mark all
//!    live child nodes. If root visiting fails, abort before sweeping so live
//!    nodes are never dropped on an incomplete scan.
//! 2. `Store::retain_live_shards` — prune unreachable indices from every intern
//!    shard and update `index_bytes`.
//! 3. `sweep_pages` — sweep unreachable nodes, clear per-node derived caches
//!    (`domain`, `elems`), compact sealed sparse pages/directories, advance
//!    `gc_gen`, and evict stale thread-local thaw entries on the GC thread.

use std::collections::HashMap;
use std::hash::BuildHasherDefault;
use std::sync::atomic::Ordering;
use std::sync::Arc;

use tlx_base::hash::IdHasher;

use super::pages::{Dir, Page, Pages, DIR_BITS, MAX_NODES, PAGE, PAGE_BITS, SPARSE_DIR_MAX, SPARSE_PAGE_MAX};
use super::{
    bucket_index_bytes, compute_soft_limit, evict_thaw_caches_for_store, tag, Body, Ids, Store, INDEX_SHIFT, STORE_BITS, TAG_BITS, TAG_NODE,
};

type MarkMap = HashMap<u64, [u64; PAGE / 64], BuildHasherDefault<IdHasher>>;

/// Result of one safepoint mark-and-sweep cycle on a `Store`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GcStats {
    pub live_nodes: u64,
    pub live_bytes: u64,
    pub reclaimed_nodes: u64,
    pub reclaimed_bytes: u64,
    pub freed_pages: u64,
}

/// RAII scope marking that a GC-capable search driver is actively servicing
/// safepoint reclamation for this store. While active, hitting `budget`
/// requests GC and returns `StoreError::Full` without permanently latching
/// `Store::is_full()`.
pub struct StoreGcGuard {
    store: Arc<Store>,
}

impl Drop for StoreGcGuard {
    fn drop(&mut self) {
        self.store.gc_active.fetch_sub(1, Ordering::Release);
    }
}

impl Store {
    /// Mark that a GC-capable search is actively driving reclamation for
    /// this store until the returned guard drops.
    pub fn enter_gc_scope(self: &Arc<Store>) -> StoreGcGuard {
        self.gc_active.fetch_add(1, Ordering::AcqRel);
        StoreGcGuard { store: Arc::clone(self) }
    }

    /// Safepoint mark-and-sweep collection of all nodes not transitively
    /// reachable from roots fed to `visit_roots`.
    ///
    /// Must only be called when no thread is actively using the store (or
    /// holds a `StorePin`), such as at an explorer safepoint or between
    /// search phases.
    #[cfg(test)]
    pub(crate) fn collect_with<F>(&self, visit_roots: F) -> GcStats
    where
        F: FnOnce(&mut dyn FnMut(u64)),
    {
        self.try_collect_with::<std::convert::Infallible, _>(|mark| {
            visit_roots(mark);
            Ok(())
        })
        .unwrap()
    }

    /// Fallible safepoint mark-and-sweep collection: if `visit_roots` returns
    /// `Err(e)` (e.g. an I/O error reading a spilled frontier segment), the
    /// collection aborts *before* sweeping so live nodes are never dropped on
    /// an incomplete root scan.
    pub fn try_collect_with<E, F>(&self, visit_roots: F) -> Result<GcStats, E>
    where
        F: FnOnce(&mut dyn FnMut(u64)) -> Result<(), E>,
    {
        let mut pages = self.table.write();
        let marks = mark_reachable(&pages, self.id, visit_roots)?;
        let live_index_bytes = self.retain_live_shards(&marks);

        let next = self.next.load(Ordering::Acquire);
        let tail_page = next >> PAGE_BITS;
        let next_in_page = (next as usize) & (PAGE - 1);
        let acc = sweep_pages(&mut pages, &marks, next);

        if acc.dropped_tail_page && next_in_page != 0 {
            // Advancing `next` past the dropped empty tail page keeps the next
            // allocation aligned at slot 0 of the following page with zero
            // uncharged leading holes.
            let aligned = (tail_page + 1) << PAGE_BITS;
            if aligned <= MAX_NODES {
                self.next.store(aligned, Ordering::Release);
            }
        }
        let held = acc.live_bytes + live_index_bytes;
        self.live_nodes.store(acc.live_nodes, Ordering::Relaxed);
        self.bytes.store(acc.live_bytes, Ordering::Relaxed);
        self.index_bytes.store(live_index_bytes, Ordering::Relaxed);
        self.total_bytes.store(held, Ordering::Relaxed);
        self.last_gc_live_bytes.store(held, Ordering::Relaxed);
        self.soft_limit.store(compute_soft_limit(held, self.budget), Ordering::Relaxed);
        self.gc_requested.store(false, Ordering::Release);
        self.gc_cycles.fetch_add(1, Ordering::Relaxed);
        self.reclaimed_nodes.fetch_add(acc.reclaimed_nodes, Ordering::Relaxed);
        self.reclaimed_bytes.fetch_add(acc.reclaimed_bytes, Ordering::Relaxed);
        self.gc_gen.fetch_add(1, Ordering::Release);
        evict_thaw_caches_for_store(self.uid);

        Ok(GcStats {
            live_nodes: acc.live_nodes,
            live_bytes: acc.live_bytes as u64,
            reclaimed_nodes: acc.reclaimed_nodes,
            reclaimed_bytes: acc.reclaimed_bytes,
            freed_pages: acc.freed_pages,
        })
    }

    fn retain_live_shards(&self, marks: &MarkMap) -> usize {
        let mut live_index_bytes: usize = 0;
        for shard in self.shards.iter() {
            let mut index = shard.0.lock().unwrap_or_else(|e| e.into_inner());
            index.retain(|_, ids| match ids {
                Ids::One(i) => is_marked(marks, *i),
                Ids::Many(is) => {
                    is.retain(|i| is_marked(marks, *i));
                    match is.len() {
                        0 => false,
                        1 => {
                            *ids = Ids::One(is[0]);
                            true
                        }
                        _ => {
                            let target = is.len().saturating_mul(2);
                            if is.capacity() > is.len().saturating_mul(4) {
                                is.shrink_to(target);
                            }
                            true
                        }
                    }
                }
            });
            let len = index.len();
            let cap = index.capacity();
            if len == 0 {
                if cap > 0 {
                    index.shrink_to_fit();
                }
            } else if cap > len.saturating_mul(4) && (cap - len) >= 1024 {
                index.shrink_to(len.saturating_mul(2));
            }
            for ids in index.values() {
                live_index_bytes += bucket_index_bytes(ids);
            }
        }
        live_index_bytes
    }
}

fn mark_reachable<E, F>(pages: &Pages, store_id: u64, visit_roots: F) -> Result<MarkMap, E>
where
    F: FnOnce(&mut dyn FnMut(u64)) -> Result<(), E>,
{
    let mut marks = MarkMap::default();
    let mut stack: Vec<u64> = Vec::new();
    {
        let mut root_cb = |h: u64| mark_handle(pages, &mut marks, &mut stack, store_id, h);
        visit_roots(&mut root_cb)?;
    }

    while let Some(idx) = stack.pop() {
        let Some(node) = pages.get_index(idx) else { continue };
        match &node.body {
            Body::Int(_) | Body::Interval(..) => {}
            Body::Set(es) | Body::Tuple(es) | Body::Fcn(es, _) => {
                for &c in es.iter() {
                    mark_handle(pages, &mut marks, &mut stack, store_id, c);
                }
            }
            Body::Record(fs) => {
                for &(_, c) in fs.iter() {
                    mark_handle(pages, &mut marks, &mut stack, store_id, c);
                }
            }
        }
    }
    Ok(marks)
}

#[inline]
fn is_marked(marks: &MarkMap, idx: u64) -> bool {
    let page_idx = idx >> PAGE_BITS;
    let slot = (idx as usize) & (PAGE - 1);
    marks.get(&page_idx).is_some_and(|bits| (bits[slot >> 6] >> (slot & 63)) & 1 != 0)
}

#[inline]
fn mark_handle(pages: &Pages, marks: &mut MarkMap, stack: &mut Vec<u64>, store_id: u64, h: u64) {
    if tag(h) != TAG_NODE || ((h >> TAG_BITS) & ((1 << STORE_BITS) - 1)) != store_id {
        return;
    }
    let Some(idx) = (h >> INDEX_SHIFT).checked_sub(1) else { return };
    if pages.get_index(idx).is_none() {
        return;
    }
    let page_idx = idx >> PAGE_BITS;
    let slot = (idx as usize) & (PAGE - 1);
    let word = slot >> 6;
    let bit = 1u64 << (slot & 63);
    let bits = marks.entry(page_idx).or_insert([0u64; PAGE / 64]);
    if bits[word] & bit == 0 {
        bits[word] |= bit;
        stack.push(idx);
    }
}

struct SweepAcc {
    tail_page: u64,
    live_nodes: u64,
    live_bytes: usize,
    reclaimed_nodes: u64,
    reclaimed_bytes: u64,
    freed_pages: u64,
    dropped_tail_page: bool,
}

impl SweepAcc {
    /// Sweep one page in place; returns `false` if the page has zero survivors
    /// and should be dropped. Uses the same backing-storage rule as admission
    /// and restore: dense pages charge the full `PAGE`-slot backing array,
    /// empty pages are dropped, and sealed sparse pages compact to
    /// `Page::Sparse`.
    fn sweep_page(&mut self, page: &mut Page, page_idx: u64, marks: &MarkMap) -> bool {
        let page_marks = marks.get(&page_idx);
        let is_marked_slot = |s: usize| page_marks.is_some_and(|bits| (bits[s >> 6] >> (s & 63)) & 1 != 0);
        let sealed = page_idx < self.tail_page;
        match page {
            Page::Dense(slots) => {
                let mut live_in_page = 0usize;
                let mut payload_bytes = 0usize;
                let mut dead_payload_bytes = 0u64;
                for (s, slot) in slots.iter_mut().enumerate() {
                    let Some(node) = slot.get_mut() else { continue };
                    let pbytes = node.body.bytes();
                    let aux_bytes = node.elems.take().map_or(0, |es| es.len() * std::mem::size_of::<u64>());
                    if is_marked_slot(s) {
                        live_in_page += 1;
                        payload_bytes += pbytes;
                        node.domain.take();
                        dead_payload_bytes += aux_bytes as u64;
                    } else {
                        self.reclaimed_nodes += 1;
                        dead_payload_bytes += (pbytes + aux_bytes) as u64;
                        slot.take();
                    }
                }
                let backing_before = Page::dense_backing_bytes();
                if live_in_page == 0 {
                    self.reclaimed_bytes += backing_before as u64 + dead_payload_bytes;
                    if !sealed {
                        self.dropped_tail_page = true;
                    }
                    return false;
                }
                self.live_nodes += live_in_page as u64;
                if sealed && live_in_page <= SPARSE_PAGE_MAX {
                    let mut entries = Vec::with_capacity(live_in_page);
                    for (s, slot) in slots.iter_mut().enumerate() {
                        if let Some(node) = slot.take() {
                            entries.push((s as u16, node));
                        }
                    }
                    *page = Page::Sparse(entries.into_boxed_slice());
                }
                let backing_after = page.backing_bytes();
                self.reclaimed_bytes += backing_before.saturating_sub(backing_after) as u64 + dead_payload_bytes;
                self.live_bytes += backing_after + payload_bytes;
                true
            }
            Page::Sparse(entries) => {
                let backing_before = Page::sparse_backing_bytes(entries.len());
                let mut kept = Vec::new();
                let mut payload_bytes = 0usize;
                let mut dead_payload_bytes = 0u64;
                let old = std::mem::take(entries);
                for (s, mut node) in old.into_vec() {
                    let pbytes = node.body.bytes();
                    let aux_bytes = node.elems.take().map_or(0, |es| es.len() * std::mem::size_of::<u64>());
                    if is_marked_slot(s as usize) {
                        payload_bytes += pbytes;
                        node.domain.take();
                        dead_payload_bytes += aux_bytes as u64;
                        kept.push((s, node));
                    } else {
                        self.reclaimed_nodes += 1;
                        dead_payload_bytes += (pbytes + aux_bytes) as u64;
                    }
                }
                if kept.is_empty() {
                    self.reclaimed_bytes += backing_before as u64 + dead_payload_bytes;
                    return false;
                }
                self.live_nodes += kept.len() as u64;
                *entries = kept.into_boxed_slice();
                let backing_after = Page::sparse_backing_bytes(entries.len());
                self.reclaimed_bytes += backing_before.saturating_sub(backing_after) as u64 + dead_payload_bytes;
                self.live_bytes += backing_after + payload_bytes;
                true
            }
        }
    }

    fn sweep_overflow_dir(&mut self, dir: &mut Dir, d: usize, tail_dir: usize, marks: &MarkMap) -> bool {
        let dir_backing_before = dir.backing_bytes();
        let d_base = (d as u64) << DIR_BITS;
        let sealed_dir = d < tail_dir;
        let kept = match dir {
            Dir::Dense(slots) => {
                let mut live_pages = 0usize;
                for (p, page_slot) in slots.iter_mut().enumerate() {
                    let Some(page) = page_slot.get_mut() else { continue };
                    if self.sweep_page(page, d_base | (p as u64), marks) {
                        live_pages += 1;
                    } else {
                        page_slot.take();
                        self.freed_pages += 1;
                    }
                }
                if live_pages == 0 {
                    false
                } else {
                    if sealed_dir && live_pages <= SPARSE_DIR_MAX {
                        let mut entries = Vec::with_capacity(live_pages);
                        for (p, page_slot) in slots.iter_mut().enumerate() {
                            if let Some(page) = page_slot.take() {
                                entries.push((p as u16, page));
                            }
                        }
                        *dir = Dir::Sparse(entries.into_boxed_slice());
                    }
                    true
                }
            }
            Dir::Sparse(entries) => {
                let mut kept = Vec::new();
                let old = std::mem::take(entries);
                for (p, mut page) in old.into_vec() {
                    if self.sweep_page(&mut page, d_base | (p as u64), marks) {
                        kept.push((p, page));
                    } else {
                        self.freed_pages += 1;
                    }
                }
                if kept.is_empty() {
                    false
                } else {
                    *entries = kept.into_boxed_slice();
                    true
                }
            }
        };
        if kept {
            let dir_backing_after = dir.backing_bytes();
            self.reclaimed_bytes += dir_backing_before.saturating_sub(dir_backing_after) as u64;
            self.live_bytes += dir_backing_after;
        } else {
            self.reclaimed_bytes += dir_backing_before as u64;
        }
        kept
    }
}

fn sweep_pages(pages: &mut Pages, marks: &MarkMap, next: u64) -> SweepAcc {
    let tail_page = next >> PAGE_BITS;
    let tail_dir = (tail_page >> DIR_BITS) as usize;
    let mut acc = SweepAcc {
        tail_page,
        live_nodes: 0,
        live_bytes: 0,
        reclaimed_nodes: 0,
        reclaimed_bytes: 0,
        freed_pages: 0,
        dropped_tail_page: false,
    };

    // Sweep inline directory 0.
    for (p, page_slot) in pages.dir0.iter_mut().enumerate() {
        let Some(page) = page_slot.get_mut() else { continue };
        if !acc.sweep_page(page, p as u64, marks) {
            page_slot.take();
            acc.freed_pages += 1;
        }
    }

    // Sweep overflow directories (`d >= 1`), compacting sealed sparse dirs
    // and accounting retained/reclaimed overflow directory backing storage.
    if let Some(dirs) = pages.dirs.get_mut() {
        for (i, dir_slot) in dirs.iter_mut().enumerate() {
            let d = i + 1;
            let Some(dir) = dir_slot.get_mut() else { continue };
            if !acc.sweep_overflow_dir(dir, d, tail_dir, marks) {
                dir_slot.take();
            }
        }
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::super::{StoreError, INDEX_BUCKET_BYTES};
    use super::*;
    use tlx_value::Value;

    fn shard_capacities(store: &Store) -> Vec<(usize, usize)> {
        store
            .shards
            .iter()
            .map(|s| {
                let g = s.0.lock().unwrap();
                (g.len(), g.capacity())
            })
            .collect()
    }

    #[test]
    fn dense_page_and_index_bytes_accounted_with_zero_drift_and_shard_shrinking() {
        let store = Store::new(usize::MAX);
        assert_eq!(store.held_bytes(), 0);
        assert_eq!(store.uncollected_growth_bytes(), 0);

        // 1st node allocates page 0 (`Page::dense_backing_bytes()`) + payload + index bucket.
        let t0 = Value::tuple(vec![Value::Int(1), Value::Int(2)]);
        let h0 = store.freeze(&t0).unwrap();
        let expected_after_first = Page::dense_backing_bytes() + 16 + INDEX_BUCKET_BYTES;
        assert_eq!(store.stats().node_bytes as usize, Page::dense_backing_bytes() + 16);
        assert_eq!(store.stats().index_bytes as usize, INDEX_BUCKET_BYTES);
        assert_eq!(store.held_bytes(), expected_after_first);
        assert_eq!(store.uncollected_growth_bytes(), expected_after_first);

        // Remaining 255 slots on page 0 charge only payload + index entry (no extra page charge).
        let mut prev_growth = store.uncollected_growth_bytes();
        for i in 1..PAGE as i64 {
            let h = store.freeze(&Value::Int(i64::MAX - i)).unwrap();
            assert!(store.has_node(h));
            let g = store.uncollected_growth_bytes();
            assert!(g > prev_growth, "uncollected_growth_bytes must grow monotonically");
            prev_growth = g;
        }
        assert_eq!(store.stats().node_bytes as usize, Page::dense_backing_bytes() + 16);
        assert_eq!(store.stats().index_bytes as usize, PAGE * INDEX_BUCKET_BYTES);
        assert_eq!(store.held_bytes() as u64, store.stats().node_bytes + store.stats().index_bytes);

        // Slot 256 allocates page 1 (`+ Page::dense_backing_bytes()`).
        let before_p1 = store.stats().node_bytes as usize;
        let _h_p1 = store.freeze(&Value::Int(i64::MAX - PAGE as i64)).unwrap();
        assert_eq!(store.stats().node_bytes as usize, before_p1 + Page::dense_backing_bytes());

        // Sweeping with `h0` rooted compacts page 0 to `Page::Sparse`, drops page 1,
        // and resets `uncollected_growth_bytes()` to 0.
        let gc1 = store.collect_with(|mark| mark(h0));
        assert_eq!(gc1.live_nodes, 1);
        assert_eq!(store.stats().node_bytes as usize, Page::sparse_backing_bytes(1) + 16);
        assert_eq!(store.stats().index_bytes as usize, INDEX_BUCKET_BYTES);
        assert_eq!(store.held_bytes() as u64, store.stats().node_bytes + store.stats().index_bytes);
        assert_eq!(store.uncollected_growth_bytes(), 0);

        // Fill across many pages (> 150,000 nodes -> > 2,000 entries per shard across 64 shards)
        // so every shard HashMap exceeds 1,024 capacity, then sweep down to 1 live node per shard
        // (and later 0) to verify shard shrinking and zero accounting drift across cycles.
        let mut keep = vec![h0];
        let mut seen_shards = [false; super::super::SHARDS];
        for i in 0..150_000i64 {
            let h = store.freeze(&Value::Int(i64::MAX - 10_000 - i)).unwrap();
            if seen_shards.iter().any(|&b| !b) {
                let exact = super::super::digest::exact_hash(&Body::Int(i64::MAX - 10_000 - i));
                let sh = (exact >> (64 - super::super::SHARD_BITS)) as usize;
                if !seen_shards[sh] {
                    seen_shards[sh] = true;
                    keep.push(h);
                }
            }
        }
        let max_cap_before = shard_capacities(&store).into_iter().map(|(_, c)| c).max().unwrap();
        assert!(max_cap_before >= 2048, "expected large shard HashMap capacity, got {max_cap_before}");

        store.collect_with(|mark| keep.iter().copied().for_each(mark));
        assert_eq!(store.uncollected_growth_bytes(), 0);
        let max_cap_after = shard_capacities(&store).into_iter().map(|(_, c)| c).max().unwrap();
        assert!(
            max_cap_after < max_cap_before / 4,
            "oversized shard HashMaps must shrink after sweep: before={max_cap_before}, after={max_cap_after}"
        );

        // Repeat fill -> drop-all -> sweep cycles and verify exact 0 baseline with 0 drift.
        for cycle in 0..3 {
            for i in 0..1024i64 {
                let v = Value::tuple(vec![Value::Int(cycle * 10_000 + i), Value::Int(i + 1)]);
                store.freeze(&v).unwrap();
            }
            assert!(store.uncollected_growth_bytes() > 0);
            store.collect_with(|_| {});
            let st = store.stats();
            assert_eq!(st.nodes, 0, "cycle {cycle}");
            assert_eq!(st.node_bytes, 0, "cycle {cycle}");
            assert_eq!(st.index_bytes, 0, "cycle {cycle}");
            assert_eq!(store.held_bytes(), 0, "cycle {cycle}");
            assert_eq!(store.uncollected_growth_bytes(), 0, "cycle {cycle}");
            assert!(shard_capacities(&store).into_iter().all(|(l, c)| l == 0 && c == 0), "empty shards must release all bucket capacity");
        }
    }

    #[test]
    fn index_bytes_enforced_against_budget_and_rolled_back_on_full() {
        // Budget fits page 0 + 3 `Body::Int` index entries, but NOT the 4th entry's index bytes.
        let budget = Page::dense_backing_bytes() + 3 * INDEX_BUCKET_BYTES + (INDEX_BUCKET_BYTES - 1);
        let store = Store::new(budget);
        let _scope = store.enter_gc_scope();
        let mut live = Vec::new();
        for i in 0..3i64 {
            live.push(store.freeze(&Value::Int(i64::MAX - i)).unwrap());
        }
        let held_before_fail = store.held_bytes();
        let st_before_fail = store.stats();
        assert_eq!(held_before_fail, Page::dense_backing_bytes() + 3 * INDEX_BUCKET_BYTES);
        assert!(st_before_fail.node_bytes < budget as u64, "node_bytes alone must still be below budget");

        // 4th node fails because `node_bytes + index_bytes > budget`, rolling back with 0 drift.
        for attempt in 0..5i64 {
            assert_eq!(store.freeze(&Value::Int(i64::MAX - 100 - attempt)), Err(StoreError::Full));
            assert_eq!(store.held_bytes(), held_before_fail, "attempt {attempt} drifted held_bytes");
            assert_eq!(store.stats().node_bytes, st_before_fail.node_bytes);
            assert_eq!(store.stats().index_bytes, st_before_fail.index_bytes);
        }
        assert!(store.needs_gc(), "Full hit under active GC scope must request GC");

        // Sweeping all roots returns cleanly to 0 across repeated Full + GC cycles.
        store.collect_with(|_| {});
        assert_eq!(store.held_bytes(), 0);
        assert_eq!(store.stats().node_bytes, 0);
        assert_eq!(store.stats().index_bytes, 0);
        assert_eq!(store.uncollected_growth_bytes(), 0);
        // Re-inserting 3 nodes succeeds again with identical accounting.
        for i in 0..3i64 {
            store.freeze(&Value::Int(i64::MAX - 1000 - i)).unwrap();
        }
        assert_eq!(store.held_bytes(), held_before_fail);
        assert_eq!(store.freeze(&Value::Int(i64::MAX - 2000)), Err(StoreError::Full));
        assert_eq!(store.held_bytes(), held_before_fail);
    }
}
