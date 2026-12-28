//! Memory-pressure relief and fingerprint-set growth (docs/scale.md §5, §9).
//!
//! The search's components give memory back in the order of `crate::mem`: the
//! archive, the evaluation caches, the trace logs and liveness edges, the
//! frontier and its representatives' candidates, and finally the fingerprint
//! set (grow, rotate to disk, or drop its old table). The budget monitor
//! applies the stages every 50 ms, and the initial phase applies them as it
//! generates states. `grow_seen` and `insert_exclusive` make room in the seen
//! set at a safepoint or while no worker runs.

use std::sync::atomic::Ordering;
use std::time::Duration;

use super::frontier::Local;
use super::safepoint::Crew;
use super::tracelog::TraceLog;
use super::{Failure, Outcome, Shared, NO_PARENT, SP_DROP_OLD, SP_STORE_GC};
use crate::cache_mem;
use crate::fpset::{FpSet, Full};
use crate::io::SpillMode;
use crate::mem::Stage;
use crate::model::Model;

/// A fingerprint set growing from at least this many home slots at a
/// safepoint of fewer workers than the search has is rehashed by as many
/// threads as the search has workers (`Shared::grow_seen`).
const GROW_HELPERS_FROM: usize = 1 << 20;

/// The smallest table of a fingerprint set that rotates to disk under
/// memory pressure (512 KiB; less only if its limit is less, as with
/// `-spill always`): smaller tables would rotate too often.
const ROTATE_MIN_SLOTS: usize = 1 << 16;

/// The tables of a fingerprint set that rotates to disk get at least this
/// share of the memory budget (1/4).
const TABLES_SHARE: usize = 4;

impl<M: Model> Shared<'_, M> {
    /// Make room in the seen set (at a safepoint: `crew`; or while no
    /// worker runs: None) within the memory budget, once its table reached
    /// its high watermark: grow it twice as large if the replacement table
    /// and bounded rehash chunk slack fit, else, after the earlier stages
    /// of memory pressure, grow into the remaining budget if that adds at
    /// least an eighth more slots, else stage 5: rotate it to disk
    /// (`rotate_seen`), or without a disk tier stop growing and fill up to
    /// its hard limit. A set that rotated rotates from then on. Also
    /// installs a finished merge of the disk tier's runs.
    pub(super) fn grow_seen(&self, crew: Option<&Crew<'_>>) {
        let seen = &self.seen;
        // SAFETY: every active worker is parked (or none runs), the
        // others hold no reference into the set.
        unsafe { seen.install_merge(false) };
        if !seen.at_high() {
            return;
        }
        // A large table changed at a safepoint with fewer workers than the
        // search's (in a narrow level expanded by one worker, the others
        // wait at the level barrier; or before the workers start): rehashed
        // or written by as many threads.
        let threads =
            if crew.map_or(0, |c| c.size()) < self.slots.len() && seen.slots() >= GROW_HELPERS_FROM { self.slots.len() } else { 0 };
        if seen.spilling() {
            if seen.rotatable() {
                self.rotate_seen(crew, threads);
            }
            return;
        }
        let parts = crew.map_or(1, |c| c.size()).max(threads).max(1);
        let mut slots = seen.next_slots();
        if self.budget.limited() {
            let old = seen.bytes();
            let peak = seen.grow_peak_bytes(slots, parts);
            // The memory left for the fingerprint set.
            let room = |others: usize| self.budget.total().saturating_sub(others);
            let mut others = self.budget.used().saturating_sub(old);
            if peak > room(others) {
                let mut freed = self.frontier.queue_mem().clear_pool();
                if let Some(sl) = &self.sweepline {
                    freed += sl.staging.clear_pool();
                }
                if freed > 0 || self.budget.stage() != Stage::None {
                    self.budget.request_worker_purge();
                }
                self.budget.sample();
                others = self.budget.used().saturating_sub(old);
            }
            if peak > room(others) {
                // Pressure: the earlier stages first.
                if let Some(order) = &self.order {
                    order.shrink();
                    tlx_base::heap::flush_current_thread();
                    others = self.budget.used().saturating_sub(old);
                }
                if self.relieve_archive() {
                    self.budget.reach(Stage::Archive);
                }
                if peak > room(others) {
                    // (The workers write their logs out as soon as the
                    // safepoint ends.)
                    let _ = self.start_spilling(true);
                }
                if peak > room(others) {
                    self.frontier.squeeze(true);
                    if let Some(sl) = &self.sweepline {
                        sl.staging.squeeze(true);
                    }
                    self.spill_candidates();
                    self.budget.reach(Stage::Frontier);
                    let _ = self.spill_frontier();
                }
                if peak > room(others) {
                    let fit = seen.grow_fit_slots(room(others), parts);
                    let n = seen.slots();
                    if fit >= n + n / 8 && seen.grow_peak_bytes(fit, parts) <= room(others) {
                        slots = fit;
                        if !seen.rotatable() {
                            seen.cap(slots);
                        }
                    } else {
                        self.budget.reach(Stage::FpSet);
                        if seen.rotatable() {
                            self.rotate_seen(crew, threads);
                            return;
                        }
                        slots = n;
                        seen.cap(slots);
                    }
                }
            }
        }
        if slots <= seen.slots() && seen.rotatable() {
            // (At its limit, the budget aside: `-spill always`.)
            self.rotate_seen(crew, threads);
            return;
        }
        // SAFETY: every active worker is parked, the others hold no
        // reference into the set; other threads only read its length.
        unsafe { seen.grow_to(crew, threads, slots) };
    }

    /// Stage 5 of memory pressure with the disk tier: rotate the seen set's
    /// table to disk (see `fpset`). The tables (the one that becomes the
    /// old table, and the new one) share the room the budget leaves (at
    /// least `1 / TABLES_SHARE` of the budget, whatever the other
    /// components hold): the new table gets half of it if the old one fits
    /// beside, else what is
    /// left beside the old one if that is at least a quarter of the room,
    /// else (the old table is then dropped) half of it; at least
    /// `ROTATE_MIN_SLOTS` (or the set's limit, if less), at most the limit.
    /// An IO error stops the search.
    fn rotate_seen(&self, crew: Option<&Crew<'_>>, threads: usize) {
        let mut freed = self.frontier.queue_mem().clear_pool();
        if let Some(sl) = &self.sweepline {
            freed += sl.staging.clear_pool();
        }
        if freed > 0 && self.budget.limited() {
            self.budget.request_worker_purge();
            self.budget.sample();
        }
        let seen = &self.seen;
        let limit = seen.limit();
        let floor = ROTATE_MIN_SLOTS.min(limit);
        let cur = seen.slots();
        let (slots, keep) = if self.budget.limited() {
            let others = self.budget.used().saturating_sub(seen.bytes());
            // (The runs' Bloom filters and indexes stay; the next run's
            // come. The other components gave back what they could: the
            // tables get at least a quarter of the budget, else most
            // lookups would go to disk.)
            let total = self.budget.total();
            let room = total.saturating_sub(others + seen.index_bytes() + seen.next_run_bytes()).max(total / TABLES_SHARE);
            let cur_bytes = seen.table_bytes_now();
            let of = FpSet::slots_for_bytes;
            let half = of(room / 2).clamp(floor, limit.max(floor));
            let beside = of(room.saturating_sub(cur_bytes));
            if cur_bytes + FpSet::table_bytes(half) <= room {
                (half, true)
            } else if beside >= floor.max(half / 2) {
                (beside.min(limit.max(floor)), true)
            } else {
                (half, false)
            }
        } else {
            (cur.clamp(floor, limit.max(floor)), true)
        };
        // SAFETY: every active worker is parked (or none runs), the others
        // hold no reference into the set; other threads only read its length.
        if let Err(e) = unsafe { seen.rotate(crew, threads, slots, keep) } {
            self.fail(Outcome::Io(e.0), NO_PARENT);
        }
    }

    /// Insert `fp` into the seen set while no worker runs (initial states,
    /// resuming), making room in it as a safepoint would (`grow_seen`).
    /// Err: it is full (or its disk tier failed).
    pub(super) fn insert_exclusive(&self, fp: u64) -> Result<bool, Full> {
        let seen = &self.seen;
        loop {
            let mut high = false;
            match seen.insert(fp, &mut 0, || high = true) {
                Ok(new) => {
                    if high {
                        self.grow_seen(None);
                    }
                    return Ok(new);
                }
                Err(Full) => {
                    let epoch = seen.epoch();
                    if seen.can_make_room() {
                        self.grow_seen(None);
                    }
                    if seen.epoch() == epoch {
                        return Err(Full);
                    }
                }
            }
        }
    }

    /// Stage 1 of memory pressure for the archive: its segments go to disk
    /// (if its states are encoded and the disk may be used), else it is
    /// dropped (every worker drops its part at its next check). Whether
    /// this happened now.
    pub(super) fn relieve_archive(&self) -> bool {
        let r = &self.retention;
        if !r.on || r.off() || self.frontier.archive_spilling() {
            return false;
        }
        if self.frontier.spill_archive() {
            return true;
        }
        if r.drop_archive() {
            self.clear_continued_unarchived();
            return true;
        }
        false
    }

    /// Stage 4 of memory pressure, after compressing: the queue's segments
    /// go to disk (the workers write the next level out, the current one
    /// goes now). Whether they do.
    fn spill_frontier(&self) -> bool {
        let f = &self.frontier;
        let mut spilling = false;
        if f.queue_spilling() || f.spill_queue(true) {
            f.spill_tail();
            spilling = true;
        }
        if let Some(sl) = &self.sweepline {
            if sl.staging.spill_on(true) {
                sl.staging.spill_existing(sl.cur_stratum());
                spilling = true;
            }
            if sl.spill_outdegree() {
                spilling = true;
            }
        }
        spilling
    }

    /// Stage 4 of memory pressure: the workers write the full segments of
    /// their representatives' candidates (VIEW/SYMMETRY, a whole level of
    /// new states) to disk from now on. Whether this started now.
    fn spill_candidates(&self) -> bool {
        self.opts.spill.enabled() && self.order.as_ref().is_some_and(|o| o.spill(true))
    }

    /// Stages 2 and 3 of memory pressure: the trace logs, then (`both`, or
    /// if they are spilled already) the liveness edges go to disk. Whether
    /// a stage started (false if both had, or the disk may not be used).
    fn start_spilling(&self, both: bool) -> bool {
        if !self.opts.spill.enabled() {
            return false;
        }
        let mut started = false;
        if !self.spill_logs.swap(true, Ordering::Relaxed) {
            self.budget.reach(Stage::TraceLog);
            started = true;
            if !both {
                return true;
            }
        }
        if self.live_atoms.is_some() && !self.spill_edges.swap(true, Ordering::Relaxed) {
            self.budget.reach(Stage::LiveEdges);
            started = true;
        }
        started
    }

    /// Request `SP_STORE_GC` during an over-budget episode whenever the value
    /// store has accumulated enough uncollected growth (or retained archive-
    /// pinned live bytes once the archive is dropped / `Stage::Frontier` is
    /// reached). Coalesces with an in-flight collection (`store_gc_in_flight`)
    /// so 50 ms monitor ticks cannot queue a redundant back-to-back sweep after
    /// `Safepoint::execute` clears `SP_STORE_GC`. Sets `store_gc_drop_archive`
    /// once the archive is dropped or `Stage::Frontier` has been reached so
    /// dead archived levels cannot pin `ValueStore` memory under heavy
    /// pressure.
    fn maybe_request_pressure_store_gc(&self, total: usize) {
        let Some(gc) = self.store_gc else { return };
        if self.store_gc_in_flight.load(Ordering::Acquire) {
            return;
        }
        let drop_archive = self.retention.off() || self.budget.stage() >= Stage::Frontier;
        let archive_threshold = (total / 32).clamp(1, 256 << 20);
        let archive_pinned = drop_archive && self.store_gc_archive_live.load(Ordering::Relaxed) >= archive_threshold;
        if (self.control().requests() & SP_STORE_GC) != 0 {
            if drop_archive && (archive_pinned || gc.should_collect_on_pressure(total)) {
                self.store_gc_drop_archive.store(true, Ordering::Release);
            }
            return;
        }
        if archive_pinned || gc.should_collect_on_pressure(total) {
            if drop_archive {
                self.store_gc_drop_archive.store(true, Ordering::Release);
            }
            self.control().request(SP_STORE_GC);
        }
    }

    /// Apply the memory budget (at the start of the search, then on the
    /// monitor thread): over budget, the components give memory back in
    /// the order of `crate::mem` (the fingerprint set's stage applies when
    /// it grows).
    pub(super) fn relieve(&self) {
        if !self.store_gc_in_flight.load(Ordering::Acquire)
            && (self.control().requests() & SP_STORE_GC) == 0
            && self.store_gc.is_some_and(|gc| gc.needs_gc())
        {
            self.control().request(SP_STORE_GC);
        }
        let b = &self.budget;
        if !b.limited() {
            return;
        }
        b.sample();
        let mut used = b.used();
        let total = b.total();
        if used > total {
            let _ = self.frontier.queue_mem().clear_pool();
            if let Some(sl) = &self.sweepline {
                let _ = sl.staging.clear_pool();
            }
            // Return idle buffers and allocator-retained pages to the OS
            // before escalating pressure stages: on this thread now, and on
            // every worker at its next low-frequency boundary (a purge only
            // reaches the calling thread's allocator heap).
            b.request_worker_purge();
            b.sample();
            used = b.used();
        }
        if used <= total {
            b.reset_cache_yield();
            // (Some slack before compressing, and spilling, no more.)
            if used < total / 8 * 7 && self.opts.spill.mode() != SpillMode::Always {
                if self.frontier.squeezed() {
                    self.frontier.squeeze(false);
                    self.frontier.spill_queue(false);
                    if let Some(sl) = &self.sweepline {
                        sl.staging.squeeze(false);
                        sl.staging.spill_on(false);
                    }
                }
                // (As the queue: candidates already on disk stay there.)
                if let Some(o) = &self.order {
                    o.spill(false);
                }
            }
            return;
        }
        self.maybe_request_pressure_store_gc(total);
        if self.relieve_archive() {
            // (The next period sees what this freed: the workers write the
            // archive out at their next tick, and segments it shares with
            // other blocks, e.g. those kept for the liveness edges of a
            // resumed search, stay.)
            b.reach(Stage::Archive);
            return;
        }
        // Stage 1 cache relief (with the archive's stage: caches are
        // recomputable). Give workers at most one monitor period per
        // over-budget episode to observe the new cache epoch so continuous
        // cache repopulation cannot starve Stages 2-5.
        if cache_mem::has_populated() && cache_mem::shrink() {
            b.reach(Stage::Archive);
            if b.try_yield_for_caches() {
                return;
            }
        }
        // Stages 2 and 3: the logs to disk, one stage per period of the
        // monitor (so that the next one sees the effect). Without the disk,
        // they are only recorded.
        if self.opts.spill.enabled() {
            if self.start_spilling(false) {
                return;
            }
        } else {
            b.reach(if self.live_atoms.is_some() { Stage::LiveEdges } else { Stage::TraceLog });
        }
        // Stage 4: the queue's new blocks are compressed, and the
        // representatives' candidates (VIEW/SYMMETRY) go to disk; if that is
        // not enough (the next period), the queue's segments go to disk.
        b.reach(Stage::Frontier);
        self.maybe_request_pressure_store_gc(total);
        if let Some(o) = &self.order {
            o.shrink();
        }
        if self.spill_candidates() {
            return;
        }
        if !self.frontier.squeezed() {
            self.frontier.squeeze(true);
            if let Some(sl) = &self.sweepline {
                sl.staging.squeeze(true);
            }
            return;
        }
        let already_spilling = self.frontier.queue_spilling();
        if self.spill_frontier() && !already_spilling {
            return;
        }
        // Every stage is reached: what is left over budget the components
        // cannot write out (the representatives' candidates of a wide
        // level, say). The fingerprint set's old table is only a cache of
        // its run on disk: it goes, at the next safepoint.
        if self.seen.old_bytes() > 0 {
            self.control().request(SP_DROP_OLD);
        }
        // Near the physical memory the process can have, the kernel would kill
        // it: stop instead, keeping the last checkpoint to recover with more.
        // Compare sampled OS RSS (not logical allocations, which may include
        // untouched pages) against the physical/cgroup ceiling.
        if let Some(mut why) = over_ceiling(b.rss(), total, crate::mem::physical_bytes()) {
            if self.opts.checkpoint.as_ref().is_some_and(|c| c.keep_last()) {
                why.push_str(", recovering the last checkpoint, which is kept");
            }
            self.fail(Outcome::Io(why), NO_PARENT);
        }
    }
}

/// Apply the memory budget while the initial states are generated (on this
/// thread: the budget monitor starts with the workers), so that many
/// initial states are subject to the pressure stages as the states of a
/// level are: the queued ones are compressed and go to disk, and so do the
/// full blocks of their trace log. A failure if a write failed.
pub(super) fn init_relieve<M: Model>(shared: &Shared<'_, M>, seed: &mut Local<'_, '_, M::State>, log: &mut TraceLog) -> Option<Failure> {
    shared.relieve();
    seed.spill();
    let spill = &shared.opts.spill;
    if shared.spill_logs.load(Ordering::Relaxed) {
        if let Err(e) = log.spill(spill, false) {
            return Some((Outcome::Io(e.0), NO_PARENT));
        }
    }
    spill.error().map(|e| (Outcome::Io(e.0), NO_PARENT))
}

/// Why a search over its budget `total` stops, holding `used` bytes of the
/// `limit` the process can have (its control group's, else the machine's):
/// within a margin of it (1/16, at least 2 GiB, capped at 1/4 for limits
/// under 8 GiB: memory grows between the budget's looks every 50 ms), the
/// kernel would kill the process next.
fn over_ceiling(used: usize, total: usize, limit: usize) -> Option<String> {
    const MIB: usize = 1 << 20;
    let margin = (limit / 16).max(2 << 30).min(limit / 4);
    if used <= total || used < limit.saturating_sub(margin) {
        return None;
    }
    Some(format!(
        "out of memory: the process holds {} MiB, within {} MiB of the {} MiB it can have, past its budget of {} MiB (-maxmem); \
         what it cannot write to disk (the representatives' candidates of a wide level, say) grew past the budget: rerun with more memory",
        used / MIB,
        margin / MIB,
        limit / MIB,
        total / MIB
    ))
}

/// Apply the memory budget every 50 ms (`Shared::relieve`) until `done`.
pub(super) fn budget_monitor<M: Model>(shared: &Shared<'_, M>, done: &tlx_base::par::Done) {
    tlx_base::par::every(Duration::from_millis(50), done, || shared.relieve());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::explore::frontier::Task;
    use crate::explore::{run, Options, Start};
    use crate::fpset::FpConfig;
    use crate::io::{Spill, SpillConfig};
    use crate::model::{Caps, ModelError, StateFormat};
    use crate::queue::StateCodec;
    use std::time::Instant;

    struct DummyModel;
    impl StateCodec<u64> for DummyModel {
        fn words(&self) -> usize {
            1
        }
        fn encode(&self, s: &u64, out: &mut [u64]) -> u64 {
            out[0] = *s;
            *s
        }
        fn decode(&self, w: &[u64], _depth: u32, _fp: u64) -> u64 {
            w[0]
        }
    }
    impl Model for DummyModel {
        type State = u64;
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
            out(1);
            Ok(())
        }
        fn successors(&self, _s: &u64, _out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
            Ok(())
        }
        fn fingerprint(&self, s: &u64) -> u64 {
            *s
        }
        fn check_invariants(&self, _s: &u64) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, s: &u64) -> String {
            s.to_string()
        }
        fn caps(&self) -> Caps<'_, u64> {
            Caps { format: Some(StateFormat::Words(self)), ..Default::default() }
        }
    }

    /// A grid of `(n + 1) * (n + 1)` states: enough states and levels that
    /// every worker keeps expanding after the seen set reaches its high
    /// watermark (which requests a purge epoch under pressure).
    struct Grid {
        n: u32,
    }

    impl Model for Grid {
        type State = (u32, u32);
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut((u32, u32))) -> Result<(), ModelError> {
            out((0, 0));
            Ok(())
        }
        fn successors(&self, &(a, b): &(u32, u32), out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<(), ModelError> {
            if a < self.n && !out((a + 1, b), 0) {
                return Ok(());
            }
            if b < self.n {
                out((a, b + 1), 1);
            }
            Ok(())
        }
        fn fingerprint(&self, &(a, b): &(u32, u32)) -> u64 {
            ((a as u64) << 32 | b as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x5EED
        }
        fn check_invariants(&self, _s: &(u32, u32)) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, &(a, b): &(u32, u32)) -> String {
            format!("({a},{b})")
        }
    }

    /// Relief requests allocator purge epochs through the budget: over it, the
    /// stages request one (the calling thread purges at once, and the workers
    /// at their next boundary); within it, no purge is ever requested, so the
    /// search pays nothing.
    #[cfg_attr(miri, ignore)]
    #[test]
    fn relief_requests_worker_purge_epochs_only_under_pressure() {
        for maxmem in [1, usize::MAX] {
            let opts = Options {
                workers: 2,
                maxmem,
                fp: FpConfig::growing(4096).with_initial(1024),
                spill: Spill::new(SpillConfig { mode: SpillMode::Off, ..Default::default() }),
                ..Default::default()
            };
            let r = run::prepare(&DummyModel, &opts, &Start::Init, false, None, Instant::now());
            let epoch = r.shared.budget.purge_epoch();
            if maxmem == usize::MAX {
                assert_eq!(epoch, 0, "no purge requested within the budget");
            } else {
                assert!(epoch > 0, "the relief stages request a purge epoch over the budget");
            }
        }
    }

    /// Over the budget every active worker purges its own allocator heap (the
    /// purge of the relief thread does not reach the workers' arenas); within
    /// it no worker purges.
    #[cfg_attr(miri, ignore)]
    #[test]
    fn pressure_purges_every_worker_local_heap() {
        use super::super::worker::test_purges;

        // (The purge records are process-wide: the tests that read them run
        // one at a time, and this clears them.)
        let _purges = test_purges::lock();

        let m = Grid { n: 40 };
        let explore_with = |opts: &Options| {
            let r = crate::explore::explore(&m, opts);
            assert_eq!(r.outcome, Outcome::Ok);
            assert_eq!(r.stats.distinct, 41 * 41);
        };
        let open = Options { workers: 4, check_deadlock: false, ..Default::default() };
        explore_with(&open);
        assert!(test_purges::take().is_empty(), "a search within the budget must not purge");

        let dir = tlx_testkit::TempDir::new("relief-worker-purge");
        let opts = Options {
            workers: 4,
            check_deadlock: false,
            maxmem: 1,
            fp: FpConfig::growing(1 << 20).with_initial(1024),
            spill: Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path("spill")), ..Default::default() }),
            safepoint_every: 1,
            ..Default::default()
        };
        explore_with(&opts);
        let mut purged = test_purges::take();
        purged.sort_unstable();
        purged.dedup();
        assert_eq!(purged, [0, 1, 2, 3], "every worker purges its own heap under pressure");
    }

    /// A worker that serves a safepoint which requests a purge epoch (growing
    /// the seen set while over budget) purges its own heap before it expands
    /// again, not only at its next tick.
    #[cfg_attr(miri, ignore)]
    #[test]
    fn a_worker_purges_after_serving_a_safepoint_that_requests_it() {
        use super::super::worker::{test_purges, WorkerState};
        use super::super::SP_GROW;

        let _purges = test_purges::lock();

        let opts = Options {
            workers: 1,
            maxmem: 1,
            fp: FpConfig::growing(1024).with_initial(1024),
            spill: Spill::new(SpillConfig { mode: SpillMode::Off, ..Default::default() }),
            ..Default::default()
        };
        let r = run::prepare(&DummyModel, &opts, &Start::Init, false, None, Instant::now());
        let shared = &r.shared;
        // (At its high watermark: growing it now is what requests the purge.)
        let mut probes = 0;
        for fp in 1..=shared.seen.slots() as u64 {
            if shared.seen.at_high() {
                break;
            }
            shared.seen.insert(fp, &mut probes, || {}).unwrap();
        }
        assert!(shared.seen.at_high());
        shared.history.lock().prepare(Vec::new(), 1, None, opts.queue.seg_bytes);
        let local = shared.frontier.local(0, false);
        let shard = shared.history.lock().take(0);
        let mut worker = WorkerState::new(shared, 0, local, shard);

        // (The worker's observation on entry sees no new epoch; serving the
        // safepoint requests one, which it observes before expanding.)
        shared.control().request(SP_GROW);
        assert!(worker.proceed(), "the search goes on");
        assert_eq!(test_purges::take(), [0], "the worker purged after serving the safepoint");
    }

    #[test]
    fn pressure_drains_idle_queue_segments() {
        for growth in [false, true] {
            let opts = Options {
                workers: 1,
                maxmem: 1,
                queue: crate::queue::Config { seg_bytes: 4096, kinds: crate::queue::BlockKinds::Raw },
                fp: FpConfig::growing(4096).with_initial(1024),
                spill: Spill::new(SpillConfig { mode: SpillMode::Off, ..Default::default() }),
                ..Default::default()
            };
            let r = run::prepare(&DummyModel, &opts, &Start::Init, false, None, Instant::now());
            let shared = &r.shared;
            {
                let mut local = shared.frontier.local(0, false);
                for state in 1..=400 {
                    local.push_new(Task { state, log: state, depth: 1 }, state);
                }
                local.advance();
                let mut count = 0;
                while local.pop().is_some() {
                    count += 1;
                }
                assert_eq!(count, 400);
            }
            assert!(shared.frontier.queue_mem().pooled_len() > 0, "idle buffers remain pooled");
            if growth {
                let mut probes = 0;
                for fp in 1..=shared.seen.slots() as u64 {
                    if shared.seen.at_high() {
                        break;
                    }
                    shared.seen.insert(fp, &mut probes, || {}).unwrap();
                }
                assert!(shared.seen.at_high());
                shared.grow_seen(None);
            } else {
                shared.relieve();
            }
            assert_eq!(shared.frontier.queue_mem().pooled_len(), 0, "growth={growth}");
        }
    }

    #[test]
    fn first_rotation_at_slot_limit_drains_idle_queue_segments() {
        for maxmem in [0, 1 << 30] {
            let dir = tlx_testkit::TempDir::new("rotation-queue-pool");
            let opts = Options {
                workers: 1,
                maxmem,
                queue: crate::queue::Config { seg_bytes: 4096, kinds: crate::queue::BlockKinds::Raw },
                fp: FpConfig::growing(1024).with_initial(1024),
                spill: Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path("spill")), ..Default::default() }),
                ..Default::default()
            };
            let r = run::prepare(&DummyModel, &opts, &Start::Init, false, None, Instant::now());
            let shared = &r.shared;
            {
                let mut local = shared.frontier.local(0, false);
                for state in 1..=400 {
                    local.push_new(Task { state, log: state, depth: 1 }, state);
                }
                local.advance();
                while local.pop().is_some() {}
            }
            assert!(shared.frontier.queue_mem().pooled_len() > 0);
            let mut probes = 0;
            for fp in 1..=shared.seen.slots() as u64 {
                if shared.seen.at_high() {
                    break;
                }
                shared.seen.insert(fp, &mut probes, || {}).unwrap();
            }
            assert!(shared.seen.at_high());
            assert_eq!(shared.seen.next_slots(), shared.seen.slots());
            assert!(!shared.seen.spilling(), "first rotation has not happened yet");
            shared.budget.sample();
            shared.grow_seen(None);
            assert!(shared.seen.spilling(), "the slot limit triggers the first rotation");
            assert_eq!(shared.frontier.queue_mem().pooled_len(), 0);
            drop(r);
            opts.spill.wait_for_writes();
            opts.spill.wait_for_reads();
        }
    }

    #[test]
    fn ceilings() {
        const G: usize = 1 << 30;
        // RS_pack_zombie2: 58 GiB held of 58.5, past a 46.8 GiB budget.
        let why = over_ceiling(58 * G, 46 * G, 58 * G + G / 2).expect("stops");
        assert!(why.starts_with("out of memory: the process holds 59392 MiB, within 3744 MiB of the 59904 MiB"), "{why}");
        // Within budget, or with room left before the margin: it goes on.
        assert_eq!(over_ceiling(58 * G, 59 * G, 58 * G + G / 2), None);
        assert_eq!(over_ceiling(54 * G, 46 * G, 58 * G + G / 2), None);
        // A small limit keeps a margin of 2 GiB down to 8 GiB, and 1/4 below.
        assert!(over_ceiling(7 * G, 6 * G, 8 * G).is_some());
        assert_eq!(over_ceiling(6 * G - 1, 5 * G, 8 * G), None);
        assert_eq!(over_ceiling(G, G / 2, 2 * G), None);
        assert_eq!(over_ceiling(700 << 20, G, 2 * G), None);
        let small = over_ceiling(3 * G / 2, G, 2 * G).expect("stops at 3/4 of 2 GiB");
        assert!(small.contains("within 512 MiB of the 2048 MiB"), "{small}");
    }

    /// Regression test: once queue spilling is already active, `relieve` must
    /// not return early before requesting `SP_DROP_OLD`.
    #[test]
    fn relieve_requests_drop_old_while_frontier_spills() {
        let _lock = cache_mem::test_util::lock();
        let dir = tlx_testkit::TempDir::new("relieve-drop-old");
        let opts = Options {
            workers: 1,
            maxmem: 512 << 10,
            fp: FpConfig::default().with_disk_slots(1024),
            spill: Spill::new(SpillConfig { mode: SpillMode::Always, dir: Some(dir.child_path("spill")), ..Default::default() }),
            ..Default::default()
        };
        let r = run::prepare(&DummyModel, &opts, &Start::Init, false, None, Instant::now());
        let shared = &r.shared;
        assert!(shared.frontier.queue_spilling());
        shared.rotate_seen(None, 1);
        assert!(shared.seen.old_bytes() > 0, "rotation kept the old table");
        shared.relieve();
        assert_ne!(shared.control().requests() & SP_DROP_OLD, 0, "relieve must request SP_DROP_OLD even while frontier spills");
        drop(r);
        opts.spill.wait_for_writes();
        opts.spill.wait_for_reads();
    }

    /// Regression test: continuous worker cache repopulation must not starve
    /// escalation from Stage 1 to Stages 2-5 while over budget.
    #[cfg_attr(miri, ignore)]
    #[test]
    fn continuous_cache_churn_does_not_starve_escalation() {
        use std::sync::atomic::AtomicUsize;
        use std::sync::{Arc, Weak};

        struct AlwaysChurning(AtomicUsize);
        impl cache_mem::Shrinker for AlwaysChurning {
            fn shrink(&self) -> bool {
                self.0.fetch_add(1, Ordering::Relaxed);
                true
            }
        }

        let _lock = cache_mem::test_util::lock();
        let shrinker = Arc::new(AlwaysChurning(AtomicUsize::new(0)));
        let _guard = cache_mem::register_shrinker(Arc::downgrade(&shrinker) as Weak<dyn cache_mem::Shrinker>);
        let opts = Options {
            workers: 1,
            maxmem: 1,
            fp: FpConfig::growing(4096).with_initial(1024),
            spill: Spill::new(SpillConfig { mode: SpillMode::Off, ..Default::default() }),
            ..Default::default()
        };
        let r = run::prepare(&DummyModel, &opts, &Start::Init, false, None, Instant::now());
        assert!(shrinker.0.load(Ordering::Relaxed) >= 2, "Stage 1 cache shrinker should run across ticks");
        assert!(r.shared.budget.stage() >= Stage::Frontier, "expected Stage::Frontier, got {:?}", r.shared.budget.stage());
    }

    /// Under `-maxmem` pressure, `relieve` activates frontier squeezing and
    /// disk spilling for `StateFormat::Bytes` models while leaving the archive
    /// unspilled (object-backed).
    #[cfg_attr(miri, ignore)]
    #[test]
    fn relieve_activates_squeeze_and_spill_for_bytes_model() {
        struct BytesDummy;
        impl crate::model::Persist<u64> for BytesDummy {
            fn write_state(&self, s: &u64, out: &mut Vec<u8>) -> Result<(), String> {
                out.extend_from_slice(&s.to_le_bytes());
                Ok(())
            }
            fn read_state(&self, b: &[u8], _depth: u32, _fp: u64) -> Result<u64, String> {
                Ok(u64::from_le_bytes(b.try_into().map_err(|_| "8 bytes".to_string())?))
            }
        }
        impl Model for BytesDummy {
            type State = u64;
            crate::model_without_checks!();
            fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
                out(1);
                Ok(())
            }
            fn successors(&self, _s: &u64, _out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
                Ok(())
            }
            fn fingerprint(&self, s: &u64) -> u64 {
                *s
            }
            fn check_invariants(&self, _s: &u64) -> Result<Option<usize>, ModelError> {
                Ok(None)
            }
            fn invariant_names(&self) -> &[String] {
                &[]
            }
            fn action_names(&self) -> &[String] {
                &[]
            }
            fn render(&self, s: &u64) -> String {
                s.to_string()
            }
            fn caps(&self) -> Caps<'_, u64> {
                Caps { format: Some(StateFormat::Bytes(self)), ..Default::default() }
            }
        }

        let dir = tlx_testkit::TempDir::new("relieve-bytes-spill");
        let opts = Options {
            workers: 1,
            maxmem: 1,
            fp: FpConfig::fixed_mib(1),
            spill: Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path("spill")), ..Default::default() }),
            ..Default::default()
        };
        let r = run::prepare(&BytesDummy, &opts, &Start::Init, true, None, Instant::now());
        assert!(r.shared.frontier.squeezed(), "pressure must activate frontier squeeze for StateFormat::Bytes");
        assert!(r.shared.frontier.queue_spilling(), "pressure must activate frontier spilling for StateFormat::Bytes");
        assert!(!r.shared.frontier.archive_spilling(), "Bytes models do not spill the object archive");
    }

    /// Regression test: logical usage above the physical ceiling threshold must
    /// not abort the search when sampled OS RSS remains safely below it.
    #[cfg_attr(miri, ignore)]
    #[test]
    fn logical_usage_above_ceiling_does_not_stop_when_rss_is_below() {
        if !std::env::args().any(|a| a == "--exact") {
            let exe = std::env::current_exe().expect("test binary path");
            let st = std::process::Command::new(exe)
                .args(["--exact", "explore::relief::tests::logical_usage_above_ceiling_does_not_stop_when_rss_is_below", "--nocapture"])
                .status()
                .expect("spawn isolated ceiling child");
            assert!(st.success(), "isolated ceiling test child failed: {st}");
            return;
        }
        struct AnonMmapGuard(usize);
        impl Drop for AnonMmapGuard {
            fn drop(&mut self) {
                tlx_base::heap::sub_anon_mmap(self.0);
            }
        }

        let phys = crate::mem::physical_bytes();
        let total = (1 << 20).min(phys / 4).max(1);
        let opts = Options {
            workers: 1,
            maxmem: total,
            fp: FpConfig::growing(4096).with_initial(1024),
            spill: Spill::new(SpillConfig { mode: SpillMode::Off, ..Default::default() }),
            ..Default::default()
        };
        let r = run::prepare(&DummyModel, &opts, &Start::Init, false, None, Instant::now());
        let shared = &r.shared;
        // Inject logical allocation exceeding the physical ceiling while actual
        // OS RSS stays at this tiny unit test's footprint.
        tlx_base::heap::add_anon_mmap(phys);
        let _guard = AnonMmapGuard(phys);
        shared.relieve();

        let used = shared.budget.used();
        let rss = shared.budget.rss();
        assert!(used >= phys, "logical usage should reach physical ceiling: used={used}, phys={phys}");
        assert!(over_ceiling(used, total, phys).is_some(), "logical usage alone would cross over_ceiling if passed instead of rss");
        assert!(over_ceiling(rss, total, phys).is_none(), "test process RSS ({rss}) must be below ceiling ({phys})");
        assert!(!shared.control().stopped(), "relieve() must not stop on logical usage while OS RSS is below ceiling");
    }

    struct PressureGcModel {
        growth: std::sync::atomic::AtomicUsize,
        needs: std::sync::atomic::AtomicBool,
        live_after_keep: usize,
        gc_cycles: std::sync::atomic::AtomicUsize,
        pause: Option<(std::sync::Arc<std::sync::Barrier>, std::sync::Arc<std::sync::Barrier>)>,
    }

    impl PressureGcModel {
        fn new(growth: usize, live_after_keep: usize) -> Self {
            Self {
                growth: std::sync::atomic::AtomicUsize::new(growth),
                needs: std::sync::atomic::AtomicBool::new(false),
                live_after_keep,
                gc_cycles: std::sync::atomic::AtomicUsize::new(0),
                pause: None,
            }
        }
    }

    impl StateCodec<u64> for PressureGcModel {
        fn words(&self) -> usize {
            1
        }
        fn encode(&self, s: &u64, out: &mut [u64]) -> u64 {
            out[0] = *s;
            *s
        }
        fn decode(&self, w: &[u64], _depth: u32, _fp: u64) -> u64 {
            w[0]
        }
    }

    impl crate::model::StoreGc<u64> for PressureGcModel {
        fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync> {
            Box::new(())
        }
        fn needs_gc(&self) -> bool {
            self.needs.load(Ordering::Acquire)
        }
        fn should_collect_on_pressure(&self, _mem_budget: usize) -> bool {
            self.needs_gc() || self.growth.load(Ordering::Relaxed) >= 4 << 20
        }
        fn mark_full(&self) {}
        fn mark_state(&self, _s: &u64, _mark: &mut dyn FnMut(u64)) {}
        fn mark_words(&self, _words: &[u64], _mark: &mut dyn FnMut(u64)) {}
        fn collect(
            &self,
            visit_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>,
        ) -> Result<crate::model::GcResult, String> {
            visit_roots(&mut |_| {})?;
            let cycle = self.gc_cycles.fetch_add(1, Ordering::Relaxed);
            if cycle == 0 {
                if let Some((entered, release)) = &self.pause {
                    // Pause BEFORE resetting `growth` / `needs` so a concurrent
                    // `relieve()` tick sees the exact in-flight collection state.
                    entered.wait();
                    release.wait();
                }
            }
            self.growth.store(0, Ordering::Relaxed);
            self.needs.store(false, Ordering::Release);
            Ok(crate::model::GcResult { live_bytes: self.live_after_keep, budget: 1 << 30, reclaimed_bytes: 0, full: false })
        }
    }

    impl Model for PressureGcModel {
        type State = u64;
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
            out(1);
            Ok(())
        }
        fn successors(&self, _s: &u64, _out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
            Ok(())
        }
        fn fingerprint(&self, s: &u64) -> u64 {
            *s
        }
        fn check_invariants(&self, _s: &u64) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, s: &u64) -> String {
            s.to_string()
        }
        fn caps(&self) -> Caps<'_, u64> {
            Caps { format: Some(StateFormat::Words(self)), gc: Some(self), ..Default::default() }
        }
    }

    /// Under `-maxmem` pressure when `StoreGc::needs_gc()` stays false:
    /// - below the uncollected-growth threshold, `relieve()` avoids thrashing;
    /// - once `should_collect_on_pressure` returns true at `Stage::Frontier`,
    ///   `relieve()` requests `SP_STORE_GC` and drops archive roots;
    /// - `gc_store()` advances `budget.purge_epoch()` under `-maxmem` (and
    ///   never under an unlimited budget).
    #[cfg_attr(miri, ignore)]
    #[test]
    fn pressure_relief_triggers_store_gc_purges_and_avoids_thrashing() {
        // 1. Below threshold (`growth < 4 MiB`): no SP_STORE_GC thrashing even at Stage::Frontier.
        let dir1 = tlx_testkit::TempDir::new("relieve-gc-no-thrash");
        let quiet_model = PressureGcModel::new(1 << 20, 0);
        let opts_limited = |dir: &tlx_testkit::TempDir| Options {
            workers: 1,
            maxmem: 1,
            fp: FpConfig::growing(4096).with_initial(1024),
            spill: Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path("spill")), ..Default::default() }),
            ..Default::default()
        };
        let opts1 = opts_limited(&dir1);
        let r1 = run::prepare(&quiet_model, &opts1, &Start::Init, true, None, Instant::now());
        assert!(r1.shared.budget.stage() >= Stage::Frontier);
        assert_eq!(r1.shared.control().requests() & SP_STORE_GC, 0, "below-threshold store must not thrash SP_STORE_GC");
        assert_eq!(quiet_model.gc_cycles.load(Ordering::Relaxed), 0);
        drop(r1);

        // 2. Above threshold at Stage::Frontier: requests SP_STORE_GC, drops archive, advances purge_epoch.
        let dir2 = tlx_testkit::TempDir::new("relieve-gc-pressure");
        let model = PressureGcModel::new(0, 8 << 20);
        let opts2 = opts_limited(&dir2);
        let r2 = run::prepare(&model, &opts2, &Start::Init, true, None, Instant::now());
        let shared = &r2.shared;
        assert!(!shared.retention.off(), "spill-auto must keep archive spilled before Stage 4 store GC");
        assert_eq!(shared.control().requests() & SP_STORE_GC, 0);

        model.growth.store(5 << 20, Ordering::Relaxed);
        shared.relieve();
        assert_ne!(shared.control().requests() & SP_STORE_GC, 0, "over-budget growth must request SP_STORE_GC");
        assert!(shared.store_gc_drop_archive.load(Ordering::Acquire), "Stage::Frontier pressure must set store_gc_drop_archive");
        let purge_before = shared.budget.purge_epoch();
        shared.gc_store();
        assert_eq!(model.gc_cycles.load(Ordering::Relaxed), 1);
        assert!(shared.retention.off(), "gc_store must drop archive when store_gc_drop_archive was set");
        assert!(shared.budget.purge_epoch() > purge_before, "gc_store under -maxmem must advance purge_epoch");

        assert_eq!(shared.control().requests() & SP_STORE_GC, 0);
        shared.relieve();
        assert_eq!(shared.control().requests() & SP_STORE_GC, 0, "post-GC zero growth must not re-trigger SP_STORE_GC");
        drop(r2);

        // 3. Unlimited budget (`maxmem = usize::MAX`): gc_store() must NOT advance purge_epoch.
        let model4 = PressureGcModel::new(0, 0);
        let opts4 = Options {
            workers: 1,
            maxmem: usize::MAX,
            fp: FpConfig::growing(4096).with_initial(1024),
            spill: Spill::new(SpillConfig { mode: SpillMode::Off, ..Default::default() }),
            ..Default::default()
        };
        let r4 = run::prepare(&model4, &opts4, &Start::Init, false, None, Instant::now());
        assert_eq!(r4.shared.budget.purge_epoch(), 0);
        r4.shared.gc_store();
        assert_eq!(model4.gc_cycles.load(Ordering::Relaxed), 1);
        assert_eq!(r4.shared.budget.purge_epoch(), 0, "unlimited run must not purge allocator heaps on gc_store");
    }

    /// An archive-keeping Stage-1 sweep that leaves significant store bytes
    /// pinned triggers a one-shot archive-dropping `SP_STORE_GC` once pressure
    /// reaches `Stage::Frontier`, even with zero new store growth, and stops
    /// re-triggering once the archive is dropped.
    #[cfg_attr(miri, ignore)]
    #[test]
    fn stage_frontier_drops_archive_pinned_store_bytes_once() {
        let dir = tlx_testkit::TempDir::new("relieve-gc-archive-pinned");
        let model = PressureGcModel::new(0, 8 << 20);
        let opts = Options {
            workers: 1,
            maxmem: 1,
            fp: FpConfig::growing(4096).with_initial(1024),
            spill: Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path("spill")), ..Default::default() }),
            ..Default::default()
        };
        let r = run::prepare(&model, &opts, &Start::Init, true, None, Instant::now());
        let shared = &r.shared;
        shared.gc_store();
        assert_eq!(model.gc_cycles.load(Ordering::Relaxed), 1);
        assert!(!shared.retention.off(), "first sweep without force_drop must keep archive");
        assert_eq!(shared.store_gc_archive_live.load(Ordering::Relaxed), 8 << 20);
        assert_eq!(model.growth.load(Ordering::Relaxed), 0);

        shared.relieve();
        assert_ne!(shared.control().requests() & SP_STORE_GC, 0, "archive-pinned bytes at Stage::Frontier must trigger SP_STORE_GC");
        assert!(shared.store_gc_drop_archive.load(Ordering::Acquire));
        shared.gc_store();
        assert_eq!(model.gc_cycles.load(Ordering::Relaxed), 2);
        assert!(shared.retention.off());
        assert_eq!(shared.store_gc_archive_live.load(Ordering::Relaxed), 0);

        shared.relieve();
        assert_eq!(shared.control().requests() & SP_STORE_GC, 0, "must not re-trigger after archive is dropped");
    }

    /// Regression test: a monitor `relieve()` tick arriving after
    /// `Safepoint::execute` clears `SP_STORE_GC` and before `collect()` resets
    /// uncollected growth / `needs_gc()` must coalesce with the in-flight
    /// collection so `WorkerState::proceed_slow()` does not loop into a second
    /// redundant sweep, while genuine post-sweep archive escalation still runs.
    #[cfg_attr(miri, ignore)]
    #[test]
    fn relieve_during_in_flight_gc_coalesces_without_second_sweep() {
        use super::super::worker::{test_purges, WorkerState};
        use std::sync::{Arc, Barrier};

        // Hold the process-wide `test_purges` lock because `worker.proceed()`
        // under `maxmem: 1` records worker heap purges in the shared test log.
        let _purges = test_purges::lock();

        // 1. Archive already dropped at Stage::Frontier, both `growth >= 4 MiB`
        //    and `needs_gc() == true`: pause `collect()` before resetting either,
        //    tick `relieve()` concurrently, then finish -> exactly 1 sweep.
        let entered = Arc::new(Barrier::new(2));
        let release = Arc::new(Barrier::new(2));
        let mut model = PressureGcModel::new(0, 0);
        model.pause = Some((Arc::clone(&entered), Arc::clone(&release)));
        let opts = Options {
            workers: 1,
            maxmem: 1,
            fp: FpConfig::growing(4096).with_initial(1024),
            spill: Spill::new(SpillConfig { mode: SpillMode::Off, ..Default::default() }),
            ..Default::default()
        };
        let r = run::prepare(&model, &opts, &Start::Init, false, None, Instant::now());
        let shared = &r.shared;
        shared.history.lock().prepare(Vec::new(), 1, None, opts.queue.seg_bytes);
        let local = shared.frontier.local(0, false);
        let shard = shared.history.lock().take(0);
        let mut worker = WorkerState::new(shared, 0, local, shard);

        model.growth.store(5 << 20, Ordering::Relaxed);
        model.needs.store(true, Ordering::Release);
        shared.relieve();
        assert_ne!(shared.control().requests() & SP_STORE_GC, 0);

        std::thread::scope(|s| {
            let monitor = s.spawn(|| {
                entered.wait();
                // `Safepoint::execute` has already cleared `SP_STORE_GC`, while
                // `growth` and `needs_gc()` are still set inside `collect()`.
                assert_eq!(shared.control().requests() & SP_STORE_GC, 0);
                assert!(model.needs.load(Ordering::Acquire));
                assert!(model.growth.load(Ordering::Relaxed) >= 4 << 20);
                shared.relieve();
                shared.relieve();
                assert_eq!(
                    shared.control().requests() & SP_STORE_GC,
                    0,
                    "relieve() must coalesce with an in-flight store GC for both needs_gc and pressure growth"
                );
                release.wait();
            });
            assert!(worker.proceed(), "worker resumes cleanly after single safepoint");
            monitor.join().unwrap();
        });
        assert_eq!(model.gc_cycles.load(Ordering::Relaxed), 1, "proceed_slow must not loop into a second sweep");
        assert!(test_purges::take().contains(&0), "worker must purge its local heap after gc_store()");
        drop(worker);
        drop(r);

        // 2. Archive-keeping collection in flight: monitor tick coalesces during
        //    sweep 1 (keeping archive), and once sweep 1 finishes leaving
        //    archive-pinned bytes at Stage::Frontier, the next `relieve()` tick
        //    escalates cleanly to drop the archive in sweep 2.
        let dir = tlx_testkit::TempDir::new("relieve-inflight-escalate");
        let entered2 = Arc::new(Barrier::new(2));
        let release2 = Arc::new(Barrier::new(2));
        let mut model2 = PressureGcModel::new(0, 8 << 20);
        model2.pause = Some((Arc::clone(&entered2), Arc::clone(&release2)));
        let opts2 = Options {
            workers: 1,
            maxmem: 1,
            fp: FpConfig::growing(4096).with_initial(1024),
            spill: Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path("spill")), ..Default::default() }),
            ..Default::default()
        };
        let r2 = run::prepare(&model2, &opts2, &Start::Init, true, None, Instant::now());
        let shared2 = &r2.shared;
        shared2.history.lock().prepare(Vec::new(), 1, None, opts2.queue.seg_bytes);
        let local2 = shared2.frontier.local(0, true);
        let shard2 = shared2.history.lock().take(0);
        let mut worker2 = WorkerState::new(shared2, 0, local2, shard2);

        // Queue an archive-keeping collection (`store_gc_drop_archive == false`).
        model2.growth.store(5 << 20, Ordering::Relaxed);
        shared2.control().request(SP_STORE_GC);
        std::thread::scope(|s| {
            let monitor = s.spawn(|| {
                entered2.wait();
                shared2.relieve();
                assert_eq!(shared2.control().requests() & SP_STORE_GC, 0, "monitor tick during sweep 1 must coalesce");
                release2.wait();
            });
            assert!(worker2.proceed());
            monitor.join().unwrap();
        });
        assert_eq!(model2.gc_cycles.load(Ordering::Relaxed), 1);
        assert!(!shared2.retention.off(), "sweep 1 kept archive");
        assert_eq!(shared2.store_gc_archive_live.load(Ordering::Relaxed), 8 << 20);

        // Next tick after sweep 1 completes sees Stage::Frontier + archive-pinned bytes -> drops archive.
        shared2.relieve();
        assert_ne!(shared2.control().requests() & SP_STORE_GC, 0);
        assert!(shared2.store_gc_drop_archive.load(Ordering::Acquire));
        assert!(worker2.proceed());
        assert_eq!(model2.gc_cycles.load(Ordering::Relaxed), 2);
        assert!(shared2.retention.off(), "post-sweep archive escalation must drop archive");
        let _ = test_purges::take();
    }
}
