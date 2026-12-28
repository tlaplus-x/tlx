//! Reclamation of the model's value store (`StoreGc`) at a safepoint or while
//! no worker runs (docs/scale.md §6).
//!
//! A collection pass marks every live root: the frontier's queued and staged
//! states, the workers' parked containers (or, before the workers start, the
//! initial phase's local queue), the unarchived `-continue` states, the
//! pre-resume archive states, and the caller's in-flight states and
//! thread-local emit buffers. The two-pass protocol below owns the
//! archive-eviction policy all callers share: a proactive collection keeps the
//! layout-miss archive rooted up to 3/4 of the budget, then drops it and
//! collects again once it is over that bound (or when a hard allocation retry
//! forces an archive-free collection).

use std::sync::atomic::Ordering;
use std::time::Instant;

use super::frontier::Local;
use super::resume::Pre;
use super::{Outcome, Shared, StoreGcInFlightGuard, TransientFallbackGuard, UnarchivedState, NO_PARENT};
use crate::model::{GcResult, Model, ModelError, StoreGc, StoreGcRetry};
use crate::queue::codec::XorPrev;
use crate::queue::{SegCache, StateRef};

/// Retry a value-store-allocating operation across [`StoreGcRetry::STAGES`],
/// invoking `collect(force_drop_archive)` before each retry stage and enabling
/// [`TransientFallbackGuard`] on stages that request transient fallback.
///
/// Returning `false` from `collect` stops retrying and returns the last
/// `StoreFull` error without latching [`StoreGc::mark_full`], letting each
/// caller define root marking and the meaning of an interrupted or failed
/// collection.
pub(crate) fn retry_store_gc<S, T>(
    gc: Option<&dyn StoreGc<S>>,
    mut op: impl FnMut() -> Result<T, ModelError>,
    mut collect: impl FnMut(bool) -> bool,
) -> Result<T, ModelError> {
    match op() {
        Err(mut last) if last.is_store_full() => {
            let Some(gc) = gc else {
                return Err(last);
            };
            for stage in StoreGcRetry::STAGES {
                if !collect(stage.force_drop_archive) {
                    return Err(last);
                }
                let _fb = stage.transient_fallback.then(|| TransientFallbackGuard::enter(gc));
                match op() {
                    Err(e) if e.is_store_full() => last = e,
                    other => return other,
                }
            }
            gc.mark_full();
            Err(last)
        }
        other => other,
    }
}

impl<M: Model> Shared<'_, M> {
    /// The archive-eviction decision shared by every collection: a full store,
    /// or a live set over 3/4 of the budget, needs an archive-free collection.
    fn should_drop_archive(res: &GcResult) -> bool {
        res.full || res.live_bytes > res.budget / 4 * 3
    }

    /// Drop the roots kept only for the layout-miss archive: the workers'
    /// parked archive writers, the staged blocks' archive half, and the
    /// unarchived `-continue` payloads.
    fn drop_archive_roots(&self) {
        for slot in self.gc_roots.iter() {
            slot.lock().archive = None;
        }
        self.frontier.clear_staged_archiving();
        self.clear_continued_unarchived();
    }

    /// The two-pass archive-eviction protocol every collection shares: collect
    /// with the archive rooted unless a hard allocation retry forces it away,
    /// then drop the archive and collect again when it is over its bound.
    /// `run(include_archive)` performs one pass, dropping the collecting
    /// thread's own archive when `include_archive` is false.
    fn store_gc_two_pass(&self, force_drop: bool, run: &mut dyn FnMut(bool) -> Result<GcResult, String>) -> Result<(), String> {
        let mut keep_archive = self.retention.on && !self.retention.off();
        if keep_archive && force_drop {
            self.retention.drop_archive();
            keep_archive = false;
        }
        let res = run(keep_archive)?;
        if keep_archive && Self::should_drop_archive(&res) {
            self.retention.drop_archive();
            run(false)?;
            self.store_gc_archive_live.store(0, Ordering::Relaxed);
        } else if keep_archive {
            self.store_gc_archive_live.store(res.live_bytes, Ordering::Relaxed);
        } else {
            self.store_gc_archive_live.store(0, Ordering::Relaxed);
        }
        Ok(())
    }

    /// Record GC timing and, when `-maxmem` is active, purge freed pages on
    /// this thread and bump the worker purge epoch before re-sampling RSS.
    fn finish_store_gc(&self, t0: Instant) {
        crate::stats::add_secs("value store GC", t0.elapsed());
        if self.budget.limited() {
            self.budget.request_worker_purge();
            self.budget.sample();
        }
    }

    /// Visit the frontier's queued and staged states; a compressed staged block
    /// keeps its consumed records rooted while its owner still archives.
    fn visit_frontier(
        &self,
        include_archive: bool,
        owner_archiving: impl Fn(usize) -> bool,
        cache: &mut SegCache,
        prev: &mut XorPrev,
        visit: &mut dyn FnMut(StateRef<'_, M::State>),
    ) -> Result<(), String> {
        self.frontier.visit_queued(cache, prev, visit).map_err(|e| e.0)?;
        self.frontier.visit_staged(include_archive, owner_archiving, cache, prev, visit).map_err(|e| e.0)
    }

    /// Visit the `-continue` payloads kept outside the archive: they are roots
    /// only while the archive is kept (dropping it clears them).
    fn visit_continued(&self, include_archive: bool, visit: &mut dyn FnMut(StateRef<'_, M::State>)) {
        if !include_archive {
            return;
        }
        for rec in self.continued.lock().iter() {
            if let Some(u) = &rec.unarchived {
                match u {
                    UnarchivedState::Words { words, .. } => visit(StateRef::Words(words)),
                    UnarchivedState::Obj(st) => visit(StateRef::Obj(st)),
                }
            }
        }
    }

    /// Visit the states of the levels below a resumed search's resume point.
    fn visit_pre(
        &self,
        pre: &[Pre<M::State>],
        cache: &mut SegCache,
        prev: &mut XorPrev,
        visit: &mut dyn FnMut(StateRef<'_, M::State>),
    ) -> Result<(), String> {
        for p in pre {
            p.visit_states(cache, prev, visit).map_err(|e| e.0)?;
        }
        Ok(())
    }

    /// Run safepoint value-store reclamation across all parked workers and
    /// shared queues. A hard allocation retry (`store_gc_drop_archive`) forces
    /// an archive-free collection before the search may declare exhaustion.
    pub(super) fn gc_store(&self) {
        let Some(gc) = self.store_gc else { return };
        let _in_flight = StoreGcInFlightGuard::enter(&self.store_gc_in_flight);
        let t0 = Instant::now();
        let force_drop = self.store_gc_drop_archive.swap(false, Ordering::AcqRel);
        let mut run = |include_archive: bool| {
            if !include_archive {
                self.drop_archive_roots();
            }
            self.run_store_gc_with(gc, include_archive, None, &[], &[])
        };
        let res = self.store_gc_two_pass(force_drop, &mut run);
        match res {
            Ok(()) => self.finish_store_gc(t0),
            Err(e) => self.fail(Outcome::Io(e), NO_PARENT),
        }
        // Clear any stale `SP_STORE_GC` bit queued in the brief window between
        // `Safepoint::execute`'s `take_requests()` and `StoreGcInFlightGuard::enter()`
        // (or before a level-barrier `gc_store()`): all active workers are
        // parked or at the barrier, so no worker can have a newer allocation retry.
        self.control().clear(super::SP_STORE_GC);
        self.store_gc_epoch.fetch_add(1, Ordering::Release);
    }

    /// Collect the value store during a quiescent `Periodic::check` while
    /// re-expanding `pre` (keeping every frontier, parked worker, continued,
    /// `pre`, and in-flight state rooted).
    pub(super) fn collect_for_pre_replay(
        &self,
        gc: &dyn StoreGc<M::State>,
        pre: &[Pre<M::State>],
        force_drop_archive: bool,
        extra: &[&M::State],
    ) -> Result<(), ModelError> {
        let _in_flight = StoreGcInFlightGuard::enter(&self.store_gc_in_flight);
        let t0 = Instant::now();
        let mut tls = Vec::new();
        gc.take_thread_roots(&mut tls);
        let mut run = |include_archive: bool| {
            if !include_archive {
                self.drop_archive_roots();
            }
            self.run_store_gc_with(gc, include_archive, Some(pre), extra, &tls)
        };
        self.store_gc_two_pass(force_drop_archive, &mut run).map_err(ModelError::new)?;
        self.finish_store_gc(t0);
        Ok(())
    }

    /// One collection pass for the safepoint and pre-replay callers: the
    /// workers' parked containers plus the shared roots; `pre_override` is the
    /// caller's own pre-resume slice (locking `live_pre` then would deadlock).
    fn run_store_gc_with(
        &self,
        gc: &dyn StoreGc<M::State>,
        include_archive: bool,
        pre_override: Option<&[Pre<M::State>]>,
        extra: &[&M::State],
        extra_tls: &[u64],
    ) -> Result<GcResult, String> {
        let mut cache = SegCache::default();
        let mut prev = self.frontier.scratch();
        gc.collect(&mut |mark| {
            let mut visit = |s: StateRef<'_, M::State>| match s {
                StateRef::Obj(st) => gc.mark_state(st, mark),
                StateRef::Words(w) => gc.mark_words(w, mark),
            };
            self.visit_frontier(include_archive, |i| self.gc_roots[i].lock().archive.is_some(), &mut cache, &mut prev, &mut visit)?;
            if let Some(sl) = &self.sweepline {
                sl.staging.visit_states(&mut cache, &mut prev, &mut visit).map_err(|e| e.0)?;
            }
            for slot in self.gc_roots.iter() {
                let mut roots = slot.lock();
                if let Some(r) = &roots.reader {
                    let keep_consumed = include_archive && roots.archive.is_some() && r.compressed();
                    r.visit_states(keep_consumed, &mut cache, &mut prev, &mut visit).map_err(|e| e.0)?;
                }
                for t in &roots.batch {
                    visit(StateRef::Obj(&t.state));
                }
                if let Some(w) = &roots.writer {
                    w.visit_states(&mut cache, &mut prev, &mut visit).map_err(|e| e.0)?;
                }
                if include_archive {
                    if let Some(a) = &roots.archive {
                        a.visit_states(&mut cache, &mut prev, &mut visit).map_err(|e| e.0)?;
                    }
                }
                if let Some(cs) = &mut roots.cands {
                    cs.visit_states(&mut visit).map_err(|e| e.0)?;
                }
                for s in &roots.in_flight {
                    visit(StateRef::Obj(s));
                }
            }
            self.visit_continued(include_archive, &mut visit);
            match pre_override {
                Some(pre) => self.visit_pre(pre, &mut cache, &mut prev, &mut visit)?,
                None => self.visit_pre(self.live_pre.lock().as_slice(), &mut cache, &mut prev, &mut visit)?,
            }
            for &s in extra {
                visit(StateRef::Obj(s));
            }
            for slot in self.gc_roots.iter() {
                for &h in &slot.lock().extra_handles {
                    mark(h);
                }
            }
            for &h in extra_tls {
                mark(h);
            }
            Ok(())
        })
    }

    /// One collection pass while no worker runs (the initial phase): the
    /// shared roots plus this thread's local queue (`seed`).
    fn run_store_gc_exclusive(
        &self,
        gc: &dyn StoreGc<M::State>,
        seed: &Local<'_, '_, M::State>,
        include_archive: bool,
        extra: &[&M::State],
        extra_tls: &[u64],
    ) -> Result<GcResult, String> {
        let mut cache = SegCache::default();
        let mut prev = self.frontier.scratch();
        gc.collect(&mut |mark| {
            let mut visit = |s: StateRef<'_, M::State>| match s {
                StateRef::Obj(st) => gc.mark_state(st, mark),
                StateRef::Words(w) => gc.mark_words(w, mark),
            };
            self.visit_frontier(include_archive, |_| seed.archiving(), &mut cache, &mut prev, &mut visit)?;
            if let Some(sl) = &self.sweepline {
                sl.staging.visit_states(&mut cache, &mut prev, &mut visit).map_err(|e| e.0)?;
            }
            seed.visit_local(include_archive, &mut cache, &mut prev, &mut visit).map_err(|e| e.0)?;
            for &s in extra {
                visit(StateRef::Obj(s));
            }
            self.visit_continued(include_archive, &mut visit);
            self.visit_pre(self.live_pre.lock().as_slice(), &mut cache, &mut prev, &mut visit)?;
            for &h in extra_tls {
                mark(h);
            }
            Ok(())
        })
    }

    /// Single-threaded value-store collection during `init_phase` (no workers
    /// running yet), sharing the archive-eviction protocol with `gc_store`.
    pub(super) fn gc_store_exclusive(
        &self,
        seed: &mut Local<'_, '_, M::State>,
        extra: &[&M::State],
        force_drop: bool,
    ) -> Result<(), String> {
        let Some(gc) = self.store_gc else { return Ok(()) };
        let t0 = Instant::now();
        let mut thread_roots = Vec::new();
        gc.take_thread_roots(&mut thread_roots);
        let mut run = |include_archive: bool| {
            if !include_archive {
                seed.stop_archiving();
                self.clear_continued_unarchived();
            }
            self.run_store_gc_exclusive(gc, seed, include_archive, extra, &thread_roots)
        };
        self.store_gc_two_pass(force_drop, &mut run)?;
        self.finish_store_gc(t0);
        Ok(())
    }
}
