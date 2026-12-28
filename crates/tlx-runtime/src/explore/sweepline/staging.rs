//! Future-stratum staging buffers, generational spill stores, and bounded
//! spillable cross-stratum outdegree accounting for sweep-line exploration.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;

use parking_lot::Mutex;
use tlx_base::hash::FxMap;

use super::super::frontier::Task;
use super::super::tracelog::LogRef;
use super::super::OutdegreeHist;
use crate::io::{BlockStore, IoError, Spill};
use crate::model::StateFormat;
use crate::queue::codec::XorPrev;
use crate::queue::{Block, BlockKinds, Config, Queue, SegCache, StateRef, Writer};

/// Maximum open `Writer`s retained simultaneously across waiting buckets in
/// `StratumStaging` before freezing the furthest open writer (`CODE-15`).
pub(super) const MAX_OPEN_BUCKET_WRITERS: usize = 16;

/// Maximum spilled segments written to one generational `BlockStore` file
/// before rotating to a fresh file, bounding sparse file length, extent-tree
/// metadata, and unlink latency on filesystems without hole punching.
const MAX_STORE_GEN_SEGS: usize = 8;

/// Maximum resident parent + add entries kept in `PendingOutdegree` before
/// spilling a sorted run to disk (~768 KiB peak map memory when spill is enabled).
pub(super) const OUTDEGREE_MEM_CAP: usize = 32_768;

/// Streaming chunk size for sorted outdegree run files (~4 KiB per reader).
const OUTDEGREE_RUN_CHUNK_BYTES: usize = 4096;

/// Level compaction fan-in for sorted outdegree runs: compacting `K = 16` runs
/// per level keeps total live run descriptors `O(log_16 N)` (<= 64 runs even
/// at 100M+ parents) with zero per-block `BlockRef` indexes.
const OUTDEGREE_MERGE_FANIN: usize = 16;

/// Encoded byte length of one sorted outdegree record (`parent: u64`, `count: u8`).
const OUTDEGREE_REC_LEN: usize = 9;

/// One bounded spill-store generation: rotated once `segs >= MAX_STORE_GEN_SEGS`
/// or when the active stratum advances so drained segments unlink their file.
struct StoreGen {
    store: Arc<BlockStore>,
    segs: usize,
}

/// Two-tier generational store pool separating immediate next-stratum spills
/// (`p <= cur + 1`, unlinked on the very next stratum) from farther jumps
/// (`p > cur + 1`), both rotated on every stratum boundary and every
/// `MAX_STORE_GEN_SEGS` segments. Open kernel file descriptors are bounded
/// independently of generation count by `crate::io::Spill`'s LRU FD cache.
#[derive(Default)]
struct StorePool {
    near: Option<StoreGen>,
    far: Option<StoreGen>,
}

impl StorePool {
    fn rotate(&mut self) {
        self.near = None;
        self.far = None;
    }

    fn spill_blocks<S>(&mut self, spill: &Spill, spilled_segs: &AtomicU64, cur_p: u32, target_p: u32, blocks: &[Block<S>]) {
        if blocks.is_empty() {
            return;
        }
        let is_near = target_p <= cur_p.saturating_add(1);
        let slot = if is_near { &mut self.near } else { &mut self.far };
        let n = Queue::spill_blocks_to(spill, blocks, || {
            if slot.as_ref().is_none_or(|g| g.segs >= MAX_STORE_GEN_SEGS) {
                let store = spill.store("sweepline").ok()?;
                *slot = Some(StoreGen { store, segs: 0 });
            }
            let g = slot.as_mut().unwrap();
            let store = g.store.clone();
            g.segs += 1;
            if g.segs >= MAX_STORE_GEN_SEGS {
                *slot = None;
            }
            Some(store)
        });
        if n > 0 {
            spilled_segs.fetch_add(n, Ordering::Relaxed);
        }
    }
}

/// Staged blocks and open writers waiting for future stratum `p`.
pub(super) struct StratumBucket<S> {
    /// Initial states belonging to stratum `p` (drained before successors so
    /// depth-1 `Init` paths always win dedup).
    pub(super) init_blocks: Vec<Block<S>>,
    init_open: Option<Writer<S>>,
    pub(super) init_count: u64,
    /// Cross-stratum successor states targeting stratum `p`.
    pub(super) succ_blocks: Vec<Block<S>>,
    succ_open: Option<Writer<S>>,
    pub(super) succ_count: u64,
}

impl<S> Default for StratumBucket<S> {
    fn default() -> Self {
        Self { init_blocks: Vec::new(), init_open: None, init_count: 0, succ_blocks: Vec::new(), succ_open: None, succ_count: 0 }
    }
}

impl<S> StratumBucket<S> {
    fn open_writer_count(&self) -> usize {
        usize::from(self.init_open.is_some()) + usize::from(self.succ_open.is_some())
    }

    fn freeze_open(&mut self, queue: &Queue<'_, S>) {
        if let Some(mut w) = self.init_open.take() {
            for b in queue.take(&mut w) {
                Block::push_compacted(&mut self.init_blocks, b);
            }
        }
        if let Some(mut w) = self.succ_open.take() {
            for b in queue.take(&mut w) {
                Block::push_compacted(&mut self.succ_blocks, b);
            }
        }
    }

    fn shrink_trailing_objects(&mut self) {
        if let Some(b) = self.init_blocks.last_mut() {
            b.shrink_objects();
        }
        if let Some(b) = self.succ_blocks.last_mut() {
            b.shrink_objects();
        }
    }
}

/// Inner state guarded by `StratumStaging::state`.
struct StagingState<S> {
    buckets: BTreeMap<u32, StratumBucket<S>>,
    open_writers: usize,
    stores: StorePool,
}

/// Shared staging buffer for future sweep-line strata, reusing
/// `crate::queue::Queue` for `StateFormat::Words` / `Bytes` / object encoding,
/// segment pooling, generational disk spilling, and `StoreGc` root scanning.
pub(in crate::explore) struct StratumStaging<'m, S> {
    /// Encoding & segment-pooling queue WITHOUT an attached internal `BlockStore`,
    /// guaranteeing every staging spill routes exclusively through `StorePool`.
    pub(super) queue: Queue<'m, S>,
    spill: Option<Spill>,
    spilling: AtomicBool,
    spilled_segs: AtomicU64,
    state: Mutex<StagingState<S>>,
    /// Total tasks currently held across all buckets (committed + open writers).
    pub(super) staged_count: AtomicU64,
}

impl<'m, S> StratumStaging<'m, S> {
    pub(super) fn new(format: Option<StateFormat<'m, S>>, mut cfg: Config, spill: &Spill, has_store_gc: bool) -> Self {
        // Encode Words/Bytes staging blocks from the outset under default
        // `BlockKinds::Auto` so blocks staged before memory pressure arrives
        // are already compact and immediately spillable via `spill_existing`.
        // (`StateFormat::Bytes` + `StoreGc` keeps `Auto` because `visit_states`
        // requires object or word blocks.)
        if cfg.kinds == BlockKinds::Auto
            && match format {
                Some(StateFormat::Words(_)) => true,
                Some(StateFormat::Bytes(_)) => !has_store_gc,
                None => false,
            }
        {
            cfg.kinds = BlockKinds::Xor;
        }
        Self {
            queue: Queue::new(format, cfg, 1).with_mixed_depth_objects(),
            spill: spill.enabled().then(|| spill.clone()),
            spilling: AtomicBool::new(false),
            spilled_segs: AtomicU64::new(0),
            state: Mutex::new(StagingState { buckets: BTreeMap::new(), open_writers: 0, stores: StorePool::default() }),
            staged_count: AtomicU64::new(0),
        }
    }

    fn active_spill(&self) -> Option<&Spill> {
        if self.spilling.load(Ordering::Relaxed) {
            self.spill.as_ref()
        } else {
            None
        }
    }

    fn evict_excess_open_writer(&self, st: &mut StagingState<S>, cur_p: u32, keep_stratum: u32) {
        if st.open_writers < MAX_OPEN_BUCKET_WRITERS {
            return;
        }
        let victim = st.buckets.iter().rev().find(|(&p, b)| p != keep_stratum && b.open_writer_count() > 0).map(|(&p, _)| p);
        if let Some(p) = victim {
            if let Some(b) = st.buckets.get_mut(&p) {
                let before = b.open_writer_count();
                b.freeze_open(&self.queue);
                b.shrink_trailing_objects();
                st.open_writers = st.open_writers.saturating_sub(before);
                if let Some(spill) = self.active_spill() {
                    st.stores.spill_blocks(spill, &self.spilled_segs, cur_p, p, &b.init_blocks);
                    st.stores.spill_blocks(spill, &self.spilled_segs, cur_p, p, &b.succ_blocks);
                }
            }
        }
    }

    /// Stage one admitted initial state into stratum `p`'s open writer.
    #[inline(never)]
    pub(super) fn stage_init(&self, cur_p: u32, stratum: u32, task: Task<S>, fp: u64) {
        let mut st = self.state.lock();
        if st.buckets.get(&stratum).is_none_or(|b| b.init_open.is_none()) {
            self.evict_excess_open_writer(&mut st, cur_p, stratum);
        }
        let StagingState { buckets, open_writers, stores } = &mut *st;
        let b = buckets.entry(stratum).or_default();
        if b.init_open.is_none() {
            b.init_open = Some(self.queue.writer());
            *open_writers += 1;
        }
        let w = b.init_open.as_mut().unwrap();
        self.queue.push(w, task, fp);
        b.init_count += 1;
        if w.sealed_blocks() > 0 {
            let start = b.init_blocks.len();
            for blk in w.take_sealed() {
                Block::push_compacted(&mut b.init_blocks, blk);
            }
            if let Some(spill) = self.active_spill() {
                stores.spill_blocks(spill, &self.spilled_segs, cur_p, stratum, &b.init_blocks[start..]);
            }
        }
        self.staged_count.fetch_add(1, Ordering::Relaxed);
    }

    /// Submit a batch of cross-stratum `(task, fp)` items from a worker into
    /// stratum `stratum`.
    #[inline(never)]
    pub(super) fn push_succ_batch(&self, cur_p: u32, stratum: u32, batch: Vec<(Task<S>, u64)>) {
        if batch.is_empty() {
            return;
        }
        let count = batch.len() as u64;
        let mut st = self.state.lock();
        if st.buckets.get(&stratum).is_none_or(|b| b.succ_open.is_none()) {
            self.evict_excess_open_writer(&mut st, cur_p, stratum);
        }
        let StagingState { buckets, open_writers, stores } = &mut *st;
        let b = buckets.entry(stratum).or_default();
        if b.succ_open.is_none() {
            b.succ_open = Some(self.queue.writer());
            *open_writers += 1;
        }
        let w = b.succ_open.as_mut().unwrap();
        for (task, fp) in batch {
            self.queue.push(w, task, fp);
        }
        b.succ_count += count;
        if w.sealed_blocks() > 0 {
            let start = b.succ_blocks.len();
            for blk in w.take_sealed() {
                Block::push_compacted(&mut b.succ_blocks, blk);
            }
            if let Some(spill) = self.active_spill() {
                stores.spill_blocks(spill, &self.spilled_segs, cur_p, stratum, &b.succ_blocks[start..]);
            }
        }
        self.staged_count.fetch_add(count, Ordering::Relaxed);
    }

    /// Pop the lowest-progress non-empty future stratum bucket, freezing any
    /// open writers on it and rotating generational spill stores. Remaining
    /// buckets keep their bounded open writers (capped at
    /// `MAX_OPEN_BUCKET_WRITERS`) so long-lived far strata pack smoothly
    /// across steps rather than fragmenting into per-stratum tail files.
    pub(super) fn pop_next(&self) -> Option<(u32, StratumBucket<S>)> {
        let mut st = self.state.lock();
        let (p, mut bucket) = st.buckets.pop_first()?;
        let closed = bucket.open_writer_count();
        bucket.freeze_open(&self.queue);
        st.open_writers = st.open_writers.saturating_sub(closed);
        st.stores.rotate();
        let n = bucket.init_count + bucket.succ_count;
        self.staged_count.fetch_sub(n, Ordering::Relaxed);
        Some((p, bucket))
    }

    /// Collect all strata currently present in `buckets` (sorted ascending)
    /// and freeze all open init writers.
    pub(super) fn freeze_all_init_strata(&self) -> Vec<u32> {
        let mut st = self.state.lock();
        let mut closed = 0usize;
        for b in st.buckets.values_mut() {
            closed += b.open_writer_count();
            b.freeze_open(&self.queue);
            b.shrink_trailing_objects();
        }
        st.open_writers = st.open_writers.saturating_sub(closed);
        st.buckets.keys().copied().collect()
    }

    /// Take the `init_blocks` of stratum `p` for independent per-stratum dedup.
    pub(super) fn take_init_blocks(&self, stratum: u32) -> Vec<Block<S>> {
        let mut st = self.state.lock();
        let Some(b) = st.buckets.get_mut(&stratum) else {
            return Vec::new();
        };
        let n = std::mem::take(&mut b.init_count);
        self.staged_count.fetch_sub(n, Ordering::Relaxed);
        std::mem::take(&mut b.init_blocks)
    }

    /// Stream deduplicated `init_blocks` incrementally back into stratum
    /// `stratum`, compacting sparse objects and immediately spilling newly
    /// sealed encoded segments through `StorePool` when spilling is active.
    pub(super) fn append_dedup_init_blocks(&self, cur_p: u32, stratum: u32, blocks: Vec<Block<S>>, count: u64) {
        if blocks.is_empty() && count == 0 {
            return;
        }
        let mut st = self.state.lock();
        let StagingState { buckets, stores, .. } = &mut *st;
        let b = buckets.entry(stratum).or_default();
        let start = b.init_blocks.len();
        for blk in blocks {
            Block::push_compacted(&mut b.init_blocks, blk);
        }
        if let Some(last) = b.init_blocks.last_mut() {
            last.shrink_objects();
        }
        if let Some(spill) = self.active_spill() {
            stores.spill_blocks(spill, &self.spilled_segs, cur_p, stratum, &b.init_blocks[start..]);
        }
        b.init_count += count;
        self.staged_count.fetch_add(count, Ordering::Relaxed);
    }

    pub(super) fn remaining_init_count(&self) -> u64 {
        self.state.lock().buckets.values().map(|b| b.init_count).sum()
    }

    pub(super) fn rotate_stores(&self) {
        self.state.lock().stores.rotate();
    }

    /// Toggle compression for new staging blocks under memory pressure.
    pub(in crate::explore) fn squeeze(&self, on: bool) {
        self.queue.squeeze(on);
    }

    /// Toggle disk spilling for staging segments under memory pressure.
    /// Returns whether spilling is now enabled.
    pub(in crate::explore) fn spill_on(&self, on: bool) -> bool {
        let on = on && self.spill.is_some() && self.queue.can_encode();
        self.spilling.store(on, Ordering::Relaxed);
        on
    }

    /// Whether staging segments are currently spilling to disk.
    pub(in crate::explore) fn is_spilling(&self) -> bool {
        self.spilling.load(Ordering::Relaxed)
    }

    /// Freeze open writers and spill all resident encoded staging blocks across
    /// every waiting stratum to disk under memory pressure.
    pub(in crate::explore) fn spill_existing(&self, cur_p: u32) {
        let mut st = self.state.lock();
        let strata: Vec<u32> = st.buckets.keys().copied().collect();
        let mut closed = 0usize;
        for p in strata {
            let Some(b) = st.buckets.get_mut(&p) else { continue };
            closed += b.open_writer_count();
            b.freeze_open(&self.queue);
            b.shrink_trailing_objects();
        }
        st.open_writers = st.open_writers.saturating_sub(closed);
        let Some(spill) = self.active_spill() else {
            return;
        };
        let StagingState { buckets, stores, .. } = &mut *st;
        for (&p, b) in buckets.iter() {
            stores.spill_blocks(spill, &self.spilled_segs, cur_p, p, &b.init_blocks);
            stores.spill_blocks(spill, &self.spilled_segs, cur_p, p, &b.succ_blocks);
        }
    }

    /// Clear idle pooled segment buffers, returning freed capacity.
    pub(in crate::explore) fn clear_pool(&self) -> usize {
        self.queue.mem().clear_pool()
    }

    /// Total staging segments spilled to disk.
    pub(in crate::explore) fn spilled_segments(&self) -> u64 {
        self.spilled_segs.load(Ordering::Relaxed)
    }

    /// Non-destructively visit all staged states (committed blocks and open
    /// writers) for `StoreGc` root enumeration.
    pub(in crate::explore) fn visit_states(
        &self,
        cache: &mut SegCache,
        prev: &mut XorPrev,
        visit: &mut dyn FnMut(StateRef<'_, S>),
    ) -> Result<(), IoError> {
        let st = self.state.lock();
        for b in st.buckets.values() {
            for blk in &b.init_blocks {
                blk.visit_states(cache, prev, visit)?;
            }
            if let Some(w) = &b.init_open {
                w.visit_states(cache, prev, visit)?;
            }
            for blk in &b.succ_blocks {
                blk.visit_states(cache, prev, visit)?;
            }
            if let Some(w) = &b.succ_open {
                w.visit_states(cache, prev, visit)?;
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn resident_encoded_segments(&self) -> usize {
        let st = self.state.lock();
        let mut seen = Vec::new();
        for b in st.buckets.values() {
            for blk in b.init_blocks.iter().chain(b.succ_blocks.iter()) {
                if let Some(ptr) = blk.resident_seg_ptr() {
                    if !seen.contains(&ptr) {
                        seen.push(ptr);
                    }
                }
            }
        }
        seen.len()
    }
}

/// Pending cross-stratum outdegree credit for one expanded parent state whose
/// staged forward candidates have not yet all been drained.
struct ParentCredit {
    admitted: u32,
    pending: u32,
}

/// One sorted, self-checksummed run of `(parent: LogRef, count: u8)` records on
/// disk. Holds zero per-block `BlockRef` indexes in RAM (`O(1)` metadata).
struct SortedRun {
    store: Arc<BlockStore>,
    end: u64,
}

/// Streaming writer producing one `SortedRun` in ~4 KiB self-checksummed chunks.
struct RunWriter {
    store: Arc<BlockStore>,
    end: u64,
    buf: Vec<u8>,
}

impl RunWriter {
    fn new(spill: &Spill) -> Result<Self, IoError> {
        Ok(Self { store: spill.store("sweepline-outdeg")?, end: 0, buf: Vec::with_capacity(OUTDEGREE_RUN_CHUNK_BYTES) })
    }

    fn push(&mut self, parent: LogRef, count: u8) -> Result<(), IoError> {
        self.buf.extend_from_slice(&parent.to_le_bytes());
        self.buf.push(count);
        if self.buf.len() >= OUTDEGREE_RUN_CHUNK_BYTES {
            self.end = self.store.append_stream_chunk(&self.buf)?;
            self.buf.clear();
        }
        Ok(())
    }

    fn finish(mut self) -> Result<SortedRun, IoError> {
        if !self.buf.is_empty() {
            self.end = self.store.append_stream_chunk(&self.buf)?;
            self.buf.clear();
        }
        Ok(SortedRun { store: self.store, end: self.end })
    }
}

/// Streaming reader decoding `(parent: LogRef, count: u8)` records one ~4 KiB
/// chunk at a time from a `SortedRun`.
struct RunReader {
    run: SortedRun,
    off: u64,
    buf: Vec<u8>,
    pos: usize,
}

impl RunReader {
    fn new(run: SortedRun) -> Self {
        Self { run, off: 0, buf: Vec::new(), pos: 0 }
    }

    fn next(&mut self) -> Result<Option<(LogRef, u8)>, IoError> {
        while self.pos + OUTDEGREE_REC_LEN > self.buf.len() {
            self.pos = 0;
            if !self.run.store.read_stream_chunk(&mut self.off, self.run.end, &mut self.buf)? {
                return Ok(None);
            }
        }
        let rec = &self.buf[self.pos..self.pos + OUTDEGREE_REC_LEN];
        let parent = u64::from_le_bytes(rec[0..8].try_into().unwrap());
        let count = rec[8];
        self.pos += OUTDEGREE_REC_LEN;
        Ok(Some((parent, count)))
    }
}

/// Sort `entries` by `parent` and collapse duplicate `parent` keys in place,
/// saturating summed counts at 31 (matching `OutdegreeHist`).
fn sort_and_collapse(entries: &mut Vec<(LogRef, u8)>) {
    if entries.len() <= 1 {
        return;
    }
    entries.sort_unstable_by_key(|&(parent, _)| parent);
    let mut w = 0usize;
    for r in 1..entries.len() {
        if entries[r].0 == entries[w].0 {
            entries[w].1 = entries[w].1.saturating_add(entries[r].1).min(31);
        } else {
            w += 1;
            entries[w] = entries[r];
        }
    }
    entries.truncate(w + 1);
}

/// Stream-merge sorted disk runs plus an optional sorted in-RAM `extra` slice
/// in strictly bounded memory (`O(runs.len())` heap + `4 KiB` buffer per run),
/// combining identical `parent` keys and delivering each `(parent, total)` to
/// `emit`. Returns the peak merge-heap size observed.
fn merge_runs(
    runs: Vec<SortedRun>,
    extra: Vec<(LogRef, u8)>,
    mut emit: impl FnMut(LogRef, u8) -> Result<(), IoError>,
) -> Result<usize, IoError> {
    let extra_idx = runs.len();
    let mut readers: Vec<RunReader> = runs.into_iter().map(RunReader::new).collect();
    let mut extra_iter = extra.into_iter();
    let mut heap: BinaryHeap<Reverse<(LogRef, u8, usize)>> = BinaryHeap::with_capacity(readers.len() + 1);
    for (i, reader) in readers.iter_mut().enumerate() {
        if let Some((parent, count)) = reader.next()? {
            heap.push(Reverse((parent, count, i)));
        }
    }
    if let Some((parent, count)) = extra_iter.next() {
        heap.push(Reverse((parent, count, extra_idx)));
    }
    let mut peak_heap = heap.len();
    let mut cur: Option<(LogRef, u8)> = None;
    while let Some(Reverse((parent, count, src))) = heap.pop() {
        match cur {
            Some((cp, ref mut cc)) if cp == parent => {
                *cc = cc.saturating_add(count).min(31);
            }
            Some((cp, cc)) => {
                emit(cp, cc)?;
                cur = Some((parent, count));
            }
            None => cur = Some((parent, count)),
        }
        let next = if src == extra_idx { extra_iter.next() } else { readers[src].next()? };
        if let Some((np, nc)) = next {
            heap.push(Reverse((np, nc, src)));
            peak_heap = peak_heap.max(heap.len());
        }
    }
    if let Some((cp, cc)) = cur {
        emit(cp, cc)?;
    }
    Ok(peak_heap)
}

/// Bounded, spillable deferred outdegree accounting for parents that staged
/// forward cross-stratum candidates.
///
/// Small runs resolve parents entirely in memory in `parents`. When disk
/// spilling is enabled and resident entries reach `OUTDEGREE_MEM_CAP` (or
/// memory relief fires), `parents` + `spilled_adds` flush as a sorted
/// self-checksummed run with `K = 16` level compaction; `finish()` performs a
/// streaming K-way merge directly into `OutdegreeHist` with zero hash map and
/// zero per-block `BlockRef` indexes. When `SpillMode::Off`, all parent credits
/// remain in memory so exact outdegrees are never dropped.
pub(super) struct PendingOutdegree {
    spill: Option<Spill>,
    parents: FxMap<LogRef, ParentCredit>,
    spilled_adds: Vec<LogRef>,
    levels: Vec<Vec<SortedRun>>,
    hist: OutdegreeHist,
    spilled_records: u64,
    spilled_once: bool,
    #[cfg(test)]
    peak_resident: usize,
    #[cfg(test)]
    peak_live_runs: usize,
    #[cfg(test)]
    peak_merge_heap: usize,
}

impl PendingOutdegree {
    pub(super) fn new(spill: &Spill) -> Self {
        Self {
            spill: spill.enabled().then(|| spill.clone()),
            parents: FxMap::default(),
            spilled_adds: Vec::new(),
            levels: Vec::new(),
            hist: OutdegreeHist::new(),
            spilled_records: 0,
            spilled_once: false,
            #[cfg(test)]
            peak_resident: 0,
            #[cfg(test)]
            peak_live_runs: 0,
            #[cfg(test)]
            peak_merge_heap: 0,
        }
    }

    #[cfg(test)]
    fn record_peaks(&mut self) {
        self.peak_resident = self.peak_resident.max(self.parents.len() + self.spilled_adds.len());
        let live: usize = self.levels.iter().map(Vec::len).sum();
        self.peak_live_runs = self.peak_live_runs.max(live);
    }

    pub(super) fn register_batch(&mut self, entries: Vec<(LogRef, u32, u32)>) {
        for (parent, intra_admitted, pending) in entries {
            debug_assert!(pending > 0);
            self.parents
                .entry(parent)
                .and_modify(|c| {
                    c.admitted = c.admitted.saturating_add(intra_admitted);
                    c.pending = c.pending.saturating_add(pending);
                })
                .or_insert(ParentCredit { admitted: intra_admitted, pending });
            #[cfg(test)]
            self.record_peaks();
            if self.spill.is_some() && self.parents.len() + self.spilled_adds.len() >= OUTDEGREE_MEM_CAP {
                self.spill_parents();
            }
        }
    }

    pub(super) fn resolve_batch(&mut self, resolved: &mut Vec<(LogRef, bool)>) {
        for (parent, admitted) in resolved.drain(..) {
            let done_admitted = if let Some(c) = self.parents.get_mut(&parent) {
                if admitted {
                    c.admitted = c.admitted.saturating_add(1);
                }
                c.pending = c.pending.saturating_sub(1);
                (c.pending == 0).then_some(c.admitted)
            } else {
                if admitted && self.spilled_once {
                    self.spilled_adds.push(parent);
                    #[cfg(test)]
                    self.record_peaks();
                    if self.parents.len() + self.spilled_adds.len() >= OUTDEGREE_MEM_CAP {
                        self.spill_parents();
                    }
                }
                continue;
            };
            if let Some(total) = done_admitted {
                self.parents.remove(&parent);
                self.hist.add(total as u64);
            }
        }
    }

    fn drain_resident_sorted(&mut self) -> Vec<(LogRef, u8)> {
        let mut entries = Vec::with_capacity(self.parents.len() + self.spilled_adds.len());
        for (parent, c) in self.parents.drain() {
            entries.push((parent, c.admitted.min(31) as u8));
        }
        self.parents = FxMap::default();
        for parent in self.spilled_adds.drain(..) {
            entries.push((parent, 1));
        }
        self.spilled_adds = Vec::new();
        sort_and_collapse(&mut entries);
        entries
    }

    fn compact_levels(&mut self) -> Result<(), IoError> {
        let Some(spill) = self.spill.clone() else {
            return Ok(());
        };
        let mut lvl = 0usize;
        while lvl < self.levels.len() && self.levels[lvl].len() >= OUTDEGREE_MERGE_FANIN {
            let inputs = std::mem::take(&mut self.levels[lvl]);
            let mut writer = RunWriter::new(&spill)?;
            let peak_heap = merge_runs(inputs, Vec::new(), |parent, count| writer.push(parent, count))?;
            #[cfg(test)]
            {
                self.peak_merge_heap = self.peak_merge_heap.max(peak_heap);
            }
            let _ = peak_heap;
            let merged = writer.finish()?;
            if lvl + 1 == self.levels.len() {
                self.levels.push(Vec::new());
            }
            self.levels[lvl + 1].push(merged);
            #[cfg(test)]
            self.record_peaks();
            lvl += 1;
        }
        Ok(())
    }

    /// Spill all resident `parents` and `spilled_adds` entries into a sorted
    /// disk run when spilling is enabled. Under `SpillMode::Off`, retains exact
    /// credits in memory and returns `false`.
    pub(super) fn spill_parents(&mut self) -> bool {
        if self.parents.is_empty() && self.spilled_adds.is_empty() {
            return false;
        }
        let Some(spill) = self.spill.clone() else {
            return false;
        };
        let entries = self.drain_resident_sorted();
        let write_res = (|| -> Result<SortedRun, IoError> {
            let mut writer = RunWriter::new(&spill)?;
            for &(parent, count) in &entries {
                writer.push(parent, count)?;
            }
            writer.finish()
        })();
        match write_res {
            Ok(run) => {
                self.spilled_records += entries.len() as u64;
                if self.levels.is_empty() {
                    self.levels.push(Vec::new());
                }
                self.levels[0].push(run);
                self.spilled_once = true;
                #[cfg(test)]
                self.record_peaks();
                let _ = self.compact_levels();
                true
            }
            Err(_) => {
                // Spill I/O failure is already recorded on `Spill`; fold
                // unsent entries cleanly so cleanup never leaks or panics.
                for (_, count) in entries {
                    self.hist.add(count as u64);
                }
                false
            }
        }
    }

    pub(super) fn maybe_shrink(&mut self) {
        if self.parents.is_empty() {
            if self.parents.capacity() > 64 {
                self.parents = FxMap::default();
            }
        } else if self.parents.capacity() > 1024 && self.parents.len().saturating_mul(4) < self.parents.capacity() {
            self.parents.shrink_to_fit();
        }
    }

    /// Flush any still-pending parents, stream-merge all spilled runs directly
    /// into `OutdegreeHist` with strictly bounded memory, and return the final
    /// histogram.
    pub(super) fn finish(&mut self) -> OutdegreeHist {
        let all_runs: Vec<SortedRun> = self.levels.drain(..).flatten().collect();
        if all_runs.is_empty() {
            for (_, c) in self.parents.drain() {
                self.hist.add(c.admitted as u64);
            }
            self.parents = FxMap::default();
            self.spilled_adds = Vec::new();
        } else {
            #[cfg(test)]
            self.record_peaks();
            let extra = self.drain_resident_sorted();
            let mut hist = std::mem::replace(&mut self.hist, OutdegreeHist::new());
            if let Ok(peak_heap) = merge_runs(all_runs, extra, |_, count| {
                hist.add(count as u64);
                Ok(())
            }) {
                #[cfg(test)]
                {
                    self.peak_merge_heap = self.peak_merge_heap.max(peak_heap);
                }
                let _ = peak_heap;
            }
            return hist;
        }
        std::mem::replace(&mut self.hist, OutdegreeHist::new())
    }

    #[cfg(test)]
    pub(super) fn peak_resident(&self) -> usize {
        self.peak_resident
    }

    #[cfg(test)]
    pub(super) fn peak_live_runs(&self) -> usize {
        self.peak_live_runs
    }

    #[cfg(test)]
    pub(super) fn peak_merge_heap(&self) -> usize {
        self.peak_merge_heap
    }

    #[cfg(test)]
    pub(super) fn spilled_records(&self) -> u64 {
        self.spilled_records
    }

    #[cfg(test)]
    pub(super) fn did_spill(&self) -> bool {
        self.spilled_once
    }
}
