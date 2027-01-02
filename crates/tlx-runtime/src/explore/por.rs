//! Partial-order reduction runtime for level-synchronous BFS exploration.
//!
//! Implements three cooperating mechanisms behind [`TransitionPor<S>`]:
//!
//! 1. **Multi-Arrival BFS Sleep-Set Intersection & Delta Wakeup ([`PorTable`]):**
//!    Each admitted fingerprint `fp` is tracked in a 64-way sharded open-addressed
//!    table storing `(scheduled, dispatched, flags)` with safe atomics (`CODE-07`).
//!    When `fp` arrives with incoming sleep mask `S`, `unslept = full_mask & !S`
//!    is ORed into `scheduled`. Concurrent arrivals before `fp` is popped coalesce
//!    in place into the already-queued `Task`; arrivals after `fp` was popped wake
//!    `fp` with a lightweight `Task` that claims only `scheduled & !dispatched`.
//!    No `Queue` / `Block` / `XorPrev` wire-format changes are needed.
//! 2. **No-Mutual-Sleeping Wakeup Propagation:**
//!    Each claimed batch `(to_run, still_slept = full_mask & !scheduled)` initializes
//!    `cur_sleep = still_slept` — deliberately excluding previously dispatched
//!    actions (`prev_dispatched`) — so an action woken by a later arrival never
//!    sleeps an action that previously slept it, guaranteeing complete reachability
//!    across arbitrary worker schedules (`1w`–`16w`).
//! 3. **Parallel GSEA Open/Closed BFS Cycle Proviso (`Bošnački et al., STTT 2009`):**
//!    `FLAG_CLOSED` is set atomically with `Ordering::SeqCst` when a state is
//!    claimed for expansion (before generating any successors) and read with
//!    `Ordering::SeqCst` on every admitted successor arrival. By total `SeqCst`
//!    ordering, in any directed cycle of length `k >= 1` (including self-loops and
//!    same-level concurrent cycles), the last-claimed state on the cycle is
//!    guaranteed to observe its cyclic successor as `CLOSED` and fall back to full
//!    unslept expansion before completing.

use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use parking_lot::RwLock;

use super::frontier::Task;
use super::worker::{CheckedSuccessor, WorkerState};
use super::{retry_store_gc, Failure, Options, Outcome};
use crate::fpset::encode_fp;
use crate::model::{GcEvent, Model, PorSelection, TransitionPor, MAX_POR_ACTIONS};
use crate::stats::{self, T};

/// Number of independent hash shards in [`PorTable`].
///
/// The test-sized shard geometry under Miri keeps the same growth and freeze
/// paths cheap enough to execute on the sanitizer job.
const NUM_SHARDS: usize = if cfg!(miri) { 4 } else { 64 };
/// Shift extracting the top bits of a mixed 64-bit hash into `0..NUM_SHARDS`.
const SHARD_SHIFT: u32 = 64 - NUM_SHARDS.trailing_zeros();
/// Initial slot capacity of a lazily allocated shard (power of two).
const INITIAL_SHARD_CAP: usize = if cfg!(miri) { 8 } else { 64 };

/// Packed state flag: a `Task` for this `fp` is currently queued in `Frontier`.
const FLAG_QUEUED: u64 = 1 << 0;
/// Packed state flag: this `fp` has been claimed for expansion (GSEA `CLOSED`).
const FLAG_CLOSED: u64 = 1 << 1;

const _: () = {
    assert!(NUM_SHARDS.is_power_of_two());
    assert!(INITIAL_SHARD_CAP.is_power_of_two());
    assert!(FLAG_QUEUED & FLAG_CLOSED == 0);
    assert!(MAX_POR_ACTIONS == 64);
};

/// Mix a non-zero fingerprint so sequential or structured test fingerprints
/// spread uniformly across shards and probe start indices.
#[inline]
fn mix_fp(fp: u64) -> u64 {
    let mut h = fp;
    h ^= h >> 30;
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= h >> 27;
    h = h.wrapping_mul(0x94d0_49bb_1331_11eb);
    h ^ (h >> 31)
}

/// Bitmask covering actions `0..n_actions` (`1 <= n_actions <= 64`).
#[inline]
pub(super) fn full_action_mask(n_actions: usize) -> u64 {
    debug_assert!((1..=MAX_POR_ACTIONS).contains(&n_actions));
    u64::MAX >> (MAX_POR_ACTIONS - n_actions)
}

/// One open-addressed slot in a [`PorTable`] shard (`32 B`, zero `unsafe`).
struct PorSlot {
    /// `0` = empty; otherwise `encode_fp(raw_fp)`.
    fp: AtomicU64,
    /// Monotone bitmask of actions requested unslept on at least one arrival.
    scheduled: AtomicU64,
    /// Monotone bitmask of actions already claimed by a worker for expansion.
    dispatched: AtomicU64,
    /// Bitflags (`FLAG_QUEUED | FLAG_CLOSED`).
    flags: AtomicU64,
}

impl PorSlot {
    fn empty() -> Self {
        Self { fp: AtomicU64::new(0), scheduled: AtomicU64::new(0), dispatched: AtomicU64::new(0), flags: AtomicU64::new(0) }
    }

    fn with_values(fp: u64, scheduled: u64, dispatched: u64, flags: u64) -> Self {
        Self {
            fp: AtomicU64::new(fp),
            scheduled: AtomicU64::new(scheduled),
            dispatched: AtomicU64::new(dispatched),
            flags: AtomicU64::new(flags),
        }
    }
}

struct ShardTable {
    slots: Box<[PorSlot]>,
    len: AtomicUsize,
    frozen: bool,
}

impl ShardTable {
    fn new() -> Self {
        Self { slots: Box::new([]), len: AtomicUsize::new(0), frozen: false }
    }
}

/// Result of recording one state arrival in [`PorTable`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct PorArrival {
    /// Whether the caller must enqueue a `Task` for this state into the next level.
    pub(super) enqueue: bool,
    /// Whether this state was already `CLOSED` (claimed for expansion) — used by
    /// the GSEA Open/Closed BFS cycle proviso.
    pub(super) is_closed: bool,
    /// Whether this enqueue is a delta wakeup of an already-closed state.
    pub(super) is_wakeup: bool,
    /// Whether the shard was frozen under `MemBudget` and fell back to `FpSet`.
    pub(super) frozen_fallback: bool,
}

/// Work claimed by a worker popping a `Task` for `fp` from `Frontier`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Claim {
    /// Coalesced/spurious wakeup whose scheduled bits were already dispatched.
    Empty,
    /// Initial expansion of `fp`.
    Initial { to_run: u64, still_slept: u64 },
    /// Delta-wakeup expansion of `fp` (`still_slept` excludes prior dispatched bits).
    Wakeup { to_run: u64, still_slept: u64 },
    /// Untracked state (shard froze under `MemBudget`): expand all actions unslept.
    Untracked,
}

/// Sharded concurrent open-addressed table tracking per-`fp` unslept masks and
/// GSEA `CLOSED` status with safe atomics and `MemBudget` byte accounting.
pub(super) struct PorTable {
    shards: Box<[RwLock<ShardTable>]>,
    slot_bytes: AtomicUsize,
    max_bytes: usize,
}

impl PorTable {
    /// Create a lazily allocated table capped at `max_bytes` of slot storage.
    pub(super) fn new(max_bytes: usize) -> Self {
        let shards = (0..NUM_SHARDS).map(|_| RwLock::new(ShardTable::new())).collect();
        Self { shards, slot_bytes: AtomicUsize::new(0), max_bytes }
    }

    /// Total heap bytes currently held by slot arrays in this table.
    pub(super) fn slot_bytes(&self) -> usize {
        self.slot_bytes.load(Ordering::Relaxed)
    }

    /// Total bytes accounted for this table (shard array + live slot arrays).
    pub(super) fn allocated_bytes(&self) -> usize {
        self.slot_bytes().saturating_add(self.shards.len() * std::mem::size_of::<RwLock<ShardTable>>())
    }

    /// Total number of tracked fingerprints across all shards.
    pub(super) fn len(&self) -> usize {
        self.shards.iter().map(|s| s.read().len.load(Ordering::Relaxed)).sum()
    }

    /// Record an arrival at `raw_fp` with non-zero `unslept` action bitmask.
    ///
    /// `is_new_in_fpset` is consulted only if the target shard froze under
    /// `MemBudget` before tracking `raw_fp`: in that case, the unique `FpSet`
    /// winner enqueues `raw_fp` once for untracked full expansion.
    pub(super) fn record_arrival(&self, raw_fp: u64, unslept: u64, is_new_in_fpset: bool) -> PorArrival {
        debug_assert!(unslept != 0);
        let norm_fp = encode_fp(raw_fp);
        let h = mix_fp(norm_fp);
        let shard = &self.shards[(h >> SHARD_SHIFT) as usize];
        loop {
            {
                let guard = shard.read();
                let cap = guard.slots.len();
                if cap > 0 {
                    let start = (h as usize) & (cap - 1);
                    let mut need_grow = false;
                    for step in 0..cap {
                        let slot = &guard.slots[(start + step) & (cap - 1)];
                        let cur_fp = slot.fp.load(Ordering::Acquire);
                        if cur_fp == norm_fp {
                            return apply_arrival(slot, unslept);
                        }
                        if cur_fp == 0 {
                            if guard.frozen {
                                return PorArrival { enqueue: is_new_in_fpset, is_closed: true, is_wakeup: false, frozen_fallback: true };
                            }
                            if guard.len.load(Ordering::Relaxed) * 4 >= cap * 3 {
                                need_grow = true;
                                break;
                            }
                            match slot.fp.compare_exchange(0, norm_fp, Ordering::AcqRel, Ordering::Acquire) {
                                Ok(_) => {
                                    guard.len.fetch_add(1, Ordering::Relaxed);
                                    return apply_arrival(slot, unslept);
                                }
                                Err(other_fp) if other_fp == norm_fp => {
                                    return apply_arrival(slot, unslept);
                                }
                                Err(_) => continue,
                            }
                        }
                    }
                    if !need_grow && guard.frozen {
                        return PorArrival { enqueue: is_new_in_fpset, is_closed: true, is_wakeup: false, frozen_fallback: true };
                    }
                } else if guard.frozen {
                    return PorArrival { enqueue: is_new_in_fpset, is_closed: true, is_wakeup: false, frozen_fallback: true };
                }
            }
            self.grow_shard(shard);
        }
    }

    /// Atomically claim all scheduled-but-undispatched actions for `raw_fp`
    /// and mark it `CLOSED` (with `SeqCst` ordering for parallel GSEA).
    pub(super) fn claim_task(&self, raw_fp: u64, full_mask: u64) -> Claim {
        let norm_fp = encode_fp(raw_fp);
        let h = mix_fp(norm_fp);
        let shard = &self.shards[(h >> SHARD_SHIFT) as usize];
        let guard = shard.read();
        let cap = guard.slots.len();
        if cap == 0 {
            return Claim::Untracked;
        }
        let start = (h as usize) & (cap - 1);
        for step in 0..cap {
            let slot = &guard.slots[(start + step) & (cap - 1)];
            let cur_fp = slot.fp.load(Ordering::Acquire);
            if cur_fp == norm_fp {
                // C1: clear QUEUED and set CLOSED atomically (SeqCst) BEFORE reading
                // scheduled (C2), pairing with Producer's P1 (or scheduled) -> P3 (or QUEUED)
                // and Dekker-ordering parallel GSEA cycle detection.
                let prev_flags = slot
                    .flags
                    .fetch_update(Ordering::SeqCst, Ordering::SeqCst, |f| Some((f & !FLAG_QUEUED) | FLAG_CLOSED))
                    .expect("infallible flags update");
                let is_first = (prev_flags & FLAG_CLOSED) == 0;
                // C2: read scheduled actions after clearing QUEUED.
                let sched = slot.scheduled.load(Ordering::SeqCst);
                // C3: claim all scheduled bits not yet dispatched.
                let prev_disp = slot.dispatched.fetch_or(sched, Ordering::SeqCst);
                let to_run = sched & !prev_disp;
                if to_run == 0 {
                    return Claim::Empty;
                }
                let still_slept = full_mask & !sched;
                return if is_first { Claim::Initial { to_run, still_slept } } else { Claim::Wakeup { to_run, still_slept } };
            }
            if cur_fp == 0 {
                return Claim::Untracked;
            }
        }
        Claim::Untracked
    }

    fn grow_shard(&self, shard: &RwLock<ShardTable>) {
        let mut guard = shard.write();
        if guard.frozen {
            return;
        }
        let old_cap = guard.slots.len();
        let len = guard.len.load(Ordering::Relaxed);
        if old_cap > 0 && len * 4 < old_cap * 3 {
            return;
        }
        let Some(new_cap) = (if old_cap == 0 { Some(INITIAL_SHARD_CAP) } else { old_cap.checked_mul(2) }) else {
            guard.frozen = true;
            return;
        };
        let slot_size = std::mem::size_of::<PorSlot>();
        let old_bytes = old_cap.saturating_mul(slot_size);
        let Some(new_bytes) = new_cap.checked_mul(slot_size) else {
            guard.frozen = true;
            return;
        };
        let delta = new_bytes - old_bytes;
        if !self.try_reserve_bytes(delta) {
            guard.frozen = true;
            return;
        }
        let mut new_slots: Vec<PorSlot> = Vec::with_capacity(new_cap);
        for _ in 0..new_cap {
            new_slots.push(PorSlot::empty());
        }
        let mut new_slots = new_slots.into_boxed_slice();
        let mask = new_cap - 1;
        for slot in guard.slots.iter() {
            let fp = slot.fp.load(Ordering::Relaxed);
            if fp == 0 {
                continue;
            }
            let sched = slot.scheduled.load(Ordering::Relaxed);
            let disp = slot.dispatched.load(Ordering::Relaxed);
            let flags = slot.flags.load(Ordering::Relaxed);
            let start = (mix_fp(fp) as usize) & mask;
            for step in 0..new_cap {
                let dst = &mut new_slots[(start + step) & mask];
                if dst.fp.load(Ordering::Relaxed) == 0 {
                    *dst = PorSlot::with_values(fp, sched, disp, flags);
                    break;
                }
            }
        }
        guard.slots = new_slots;
    }

    fn try_reserve_bytes(&self, delta: usize) -> bool {
        if self.max_bytes == usize::MAX {
            self.slot_bytes.fetch_add(delta, Ordering::Relaxed);
            return true;
        }
        self.slot_bytes
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
                let next = cur.checked_add(delta)?;
                (next <= self.max_bytes).then_some(next)
            })
            .is_ok()
    }
}

/// Apply an arrival's `unslept` mask onto an existing `PorSlot` using the
/// Dekker-ordered `SeqCst` protocol (`P1 -> P2 -> P3`) paired with `claim_task`.
#[inline]
fn apply_arrival(slot: &PorSlot, unslept: u64) -> PorArrival {
    // P1: publish newly unslept action bits first.
    let prev_sched = slot.scheduled.fetch_or(unslept, Ordering::SeqCst);
    let new_sched = prev_sched | unslept;
    if new_sched == prev_sched {
        let flags = slot.flags.load(Ordering::SeqCst);
        return PorArrival { enqueue: false, is_closed: (flags & FLAG_CLOSED) != 0, is_wakeup: false, frozen_fallback: false };
    }
    // P2: if a consumer already dispatched all of our new bits, no wakeup needed.
    let disp = slot.dispatched.load(Ordering::SeqCst);
    if (new_sched & !disp) == 0 {
        let flags = slot.flags.load(Ordering::SeqCst);
        return PorArrival { enqueue: false, is_closed: (flags & FLAG_CLOSED) != 0, is_wakeup: false, frozen_fallback: false };
    }
    // P3: coalesce concurrent wakeups behind FLAG_QUEUED.
    let prev_flags = slot.flags.fetch_or(FLAG_QUEUED, Ordering::SeqCst);
    let is_closed = (prev_flags & FLAG_CLOSED) != 0;
    let enqueue = (prev_flags & FLAG_QUEUED) == 0;
    PorArrival { enqueue, is_closed, is_wakeup: enqueue && is_closed, frozen_fallback: false }
}

/// Shared partial-order reduction coordinator stored on `Shared` when
/// `Model::transition_por()` is active and compatible with the run.
pub(super) struct PorCoordinator<'m, S> {
    por: &'m dyn TransitionPor<S>,
    full_mask: u64,
    sleep_enabled: bool,
    table: PorTable,
    wakeups: AtomicU64,
    proviso_fallbacks: AtomicU64,
    frozen_fallbacks: AtomicU64,
}

impl<'m, S> PorCoordinator<'m, S> {
    pub(super) fn new(por: &'m dyn TransitionPor<S>, n_actions: usize, coarse_fingerprint: bool, opts: &Options) -> Self {
        let max_bytes = if opts.maxmem == usize::MAX { usize::MAX } else { opts.maxmem / 2 };
        Self {
            por,
            full_mask: full_action_mask(n_actions),
            sleep_enabled: !coarse_fingerprint || por.sleep_set_coarse_safe(),
            table: PorTable::new(max_bytes),
            wakeups: AtomicU64::new(0),
            proviso_fallbacks: AtomicU64::new(0),
            frozen_fallbacks: AtomicU64::new(0),
        }
    }

    #[inline]
    pub(super) fn full_mask(&self) -> u64 {
        self.full_mask
    }

    #[cfg(test)]
    pub(super) fn sleep_enabled(&self) -> bool {
        self.sleep_enabled
    }

    /// Certified symmetric independence mask for `action`, clamped to
    /// `0..n_actions` and irreflexive (`bit action == 0`).
    #[inline]
    fn independent_mask(&self, action: u32) -> u64 {
        self.por.independent_with(action) & self.full_mask & !(1u64 << action)
    }

    /// Register an admitted initial state (`in_sleep = 0`, `unslept = full_mask`).
    pub(super) fn record_init(&self, fp: u64) {
        let arr = self.table.record_arrival(fp, self.full_mask, true);
        if arr.frozen_fallback {
            self.frozen_fallbacks.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Record a successor arrival with `child_sleep`.
    fn record_arrival(&self, fp: u64, child_sleep: u64, is_new_in_fpset: bool) -> PorArrival {
        let unslept = self.full_mask & !child_sleep;
        debug_assert!(unslept != 0, "at least the firing action must remain unslept");
        let arr = self.table.record_arrival(fp, unslept, is_new_in_fpset);
        if arr.is_wakeup {
            self.wakeups.fetch_add(1, Ordering::Relaxed);
        }
        if arr.frozen_fallback {
            self.frozen_fallbacks.fetch_add(1, Ordering::Relaxed);
        }
        arr
    }

    fn claim_task(&self, fp: u64) -> Claim {
        self.table.claim_task(fp, self.full_mask)
    }

    /// Total heap bytes currently allocated by `PorTable`.
    #[cfg(test)]
    pub(super) fn allocated_bytes(&self) -> usize {
        self.table.allocated_bytes()
    }

    /// Report POR runtime metrics for `-stats`.
    pub(super) fn report_stats(&self) {
        stats::set("POR: tracked states", stats::Metric::Count(self.table.len() as u64));
        stats::set("POR: table memory", stats::Metric::Bytes(self.table.allocated_bytes() as u64));
        stats::set("POR: sleep-set delta wakeups", stats::Metric::Count(self.wakeups.load(Ordering::Relaxed)));
        stats::set("POR: GSEA cycle-proviso fallbacks", stats::Metric::Count(self.proviso_fallbacks.load(Ordering::Relaxed)));
        let frozen = self.frozen_fallbacks.load(Ordering::Relaxed);
        if frozen > 0 {
            stats::set("POR: budget-frozen fallbacks", stats::Metric::Count(frozen));
        }
    }
}

impl<M: Model> WorkerState<'_, '_, M> {
    /// Expand `task` under `TransitionPor` (stubborn selection, GSEA Open/Closed
    /// cycle proviso fallback, sleep-set propagation, and delta wakeups).
    #[inline(never)]
    pub(super) fn expand_with_por<const STATS: bool>(&mut self, task: &Task<M::State>) -> Result<(), Failure> {
        let por = self.shared.por.as_ref().expect("POR coordinator");
        let from_fp = self.shared.model.fingerprint(&task.state);
        let claim = por.claim_task(from_fp);
        match claim {
            Claim::Empty => Ok(()),
            Claim::Untracked => {
                let mut count = 0u64;
                let mut cur_sleep = 0u64;
                let mut non_closed = false;
                let completed = self.expand_por_mask::<STATS>(task, por.full_mask(), false, &mut cur_sleep, &mut count, &mut non_closed)?;
                if completed && count == 0 && self.shared.opts.check_deadlock {
                    return Err((Outcome::Deadlock, task.log));
                }
                Ok(())
            }
            Claim::Wakeup { to_run, still_slept } => {
                // Start cur_sleep from still_slept only (excluding previously
                // dispatched actions) so woken actions never sleep actions that
                // previously slept them.
                let mut count = 0u64;
                let mut cur_sleep = still_slept;
                let mut non_closed = false;
                let _ = self.expand_por_mask::<STATS>(task, to_run, por.sleep_enabled, &mut cur_sleep, &mut count, &mut non_closed)?;
                Ok(())
            }
            Claim::Initial { to_run, still_slept } => self.expand_por_initial::<STATS>(task, to_run, still_slept),
        }
    }

    fn expand_por_initial<const STATS: bool>(&mut self, task: &Task<M::State>, to_run: u64, still_slept: u64) -> Result<(), Failure> {
        let por = self.shared.por.as_ref().expect("POR coordinator");
        let full_mask = por.full_mask();
        let sleep_enabled = por.sleep_enabled;
        let Some(sel) = self.por_select_actions(task)? else {
            return Ok(());
        };
        let stubborn = sel.stubborn_mask & full_mask;
        let is_strict_stubborn = stubborn != full_mask;

        let mut count = 0u64;
        let mut cur_sleep = still_slept;
        let mut has_non_closed_admitted = false;

        // Per Valmari / Godefroid Persistent+Sleep soundness: never restrict to a
        // strict stubborn subset when any stubborn action is slept (`stubborn &
        // still_slept != 0`). Expand all unslept actions in ascending order instead.
        let completed = if !is_strict_stubborn || (stubborn & still_slept) != 0 {
            self.expand_por_mask::<STATS>(task, to_run, sleep_enabled, &mut cur_sleep, &mut count, &mut has_non_closed_admitted)?
        } else {
            let phase1_done =
                self.expand_por_mask::<STATS>(task, stubborn, sleep_enabled, &mut cur_sleep, &mut count, &mut has_non_closed_admitted)?;
            if !phase1_done {
                return Ok(());
            }
            let rest_mask = to_run & !stubborn;
            let cycle_fallback = sel.requires_cycle_proviso && !has_non_closed_admitted;
            let empty_fallback = count == 0;
            if (cycle_fallback || empty_fallback) && rest_mask != 0 {
                if cycle_fallback {
                    por.proviso_fallbacks.fetch_add(1, Ordering::Relaxed);
                }
                self.expand_por_mask::<STATS>(task, rest_mask, sleep_enabled, &mut cur_sleep, &mut count, &mut has_non_closed_admitted)?
            } else {
                true
            }
        };

        if !completed {
            return Ok(());
        }
        if count == 0 && self.shared.opts.check_deadlock && (still_slept == 0 || !self.probe_slept_has_successor(task, still_slept)?) {
            return Err((Outcome::Deadlock, task.log));
        }
        Ok(())
    }

    /// Invoke `TransitionPor::select_actions` through the shared `retry_store_gc`
    /// protocol when `store_gc` is active. Returns `Ok(None)` if the search
    /// stopped while parked for GC.
    fn por_select_actions(&mut self, task: &Task<M::State>) -> Result<Option<PorSelection>, Failure> {
        let por = self.shared.por.as_ref().expect("POR coordinator").por;
        let mut stopped = false;
        let res = retry_store_gc(
            self.shared.store_gc,
            || por.select_actions(&task.state),
            |force_drop| {
                self.park_for_store_gc(&[&task.state], force_drop);
                stopped = self.shared.control().stopped();
                !stopped
            },
        );
        match res {
            Ok(sel) => Ok(Some(sel)),
            Err(e) if stopped && e.is_store_full() => Ok(None),
            Err(e) => Err((Outcome::Error(e.in_next_state()), task.log)),
        }
    }

    /// Expand every action bit set in `mask` in ascending index order.
    ///
    /// Returns `Ok(true)` if all actions finished cleanly, `Ok(false)` if an
    /// external stop halted expansion mid-way, or `Err(failure)` on violation/error.
    fn expand_por_mask<const STATS: bool>(
        &mut self,
        task: &Task<M::State>,
        mask: u64,
        propagate_sleep: bool,
        cur_sleep: &mut u64,
        count: &mut u64,
        has_non_closed_admitted: &mut bool,
    ) -> Result<bool, Failure> {
        let mut rem = mask;
        while rem != 0 {
            let a = rem.trailing_zeros();
            rem &= rem - 1;
            let child_sleep = if propagate_sleep {
                let por = self.shared.por.as_ref().expect("POR coordinator");
                *cur_sleep & por.independent_mask(a)
            } else {
                0
            };
            let go = self.expand_por_action::<STATS>(task, a, child_sleep, count, has_non_closed_admitted)?;
            if !go || self.shared.control().stopped() {
                return Ok(false);
            }
            if propagate_sleep {
                *cur_sleep |= 1u64 << a;
            }
        }
        Ok(true)
    }

    /// Expand a single action `action` on `task.state`, routing each successor
    /// through `add_por_successor`.
    fn expand_por_action<const STATS: bool>(
        &mut self,
        task: &Task<M::State>,
        action: u32,
        child_sleep: u64,
        count: &mut u64,
        has_non_closed_admitted: &mut bool,
    ) -> Result<bool, Failure> {
        let model = self.shared.model;
        let mut failure = None;
        let res = if let Some(gc) = self.shared.store_gc {
            model
                .action_successors_gc(&task.state, action, &mut |ev| match ev {
                    GcEvent::Emit(t, a) => self.por_emit::<STATS>(task, t, a, child_sleep, count, has_non_closed_admitted, &mut failure),
                    GcEvent::Collect { force_drop_archive } => {
                        self.park_for_store_gc(&[&task.state], force_drop_archive);
                        !self.shared.control().stopped()
                    }
                })
                .inspect_err(|e| {
                    if e.is_store_full() && !self.shared.control().stopped() {
                        gc.mark_full();
                    }
                })
        } else {
            model.action_successors(&task.state, action, &mut |t, a| {
                self.por_emit::<STATS>(task, t, a, child_sleep, count, has_non_closed_admitted, &mut failure)
            })
        };
        if let Some(f) = failure {
            return Err(f);
        }
        res.map_err(|e| (Outcome::Error(e.in_next_state()), task.log))
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn por_emit<const STATS: bool>(
        &mut self,
        task: &Task<M::State>,
        t: M::State,
        action: u32,
        child_sleep: u64,
        count: &mut u64,
        has_non_closed_admitted: &mut bool,
        failure: &mut Option<Failure>,
    ) -> bool {
        self.record_generated_successor::<STATS, false>(action, count);
        let span = if STATS { stats::span() } else { stats::Span::Off };
        let r = self.add_por_successor::<STATS>(task, t, action, child_sleep, has_non_closed_admitted);
        span.end(T::Successor);
        match r {
            Ok(()) => true,
            Err(f) => {
                *failure = Some(f);
                false
            }
        }
    }

    /// Process one POR successor via the worker's shared admission and safety
    /// bookkeeping, then record every admitted arrival in `PorTable` to check
    /// GSEA `CLOSED` status and schedule initial/wakeup frontier tasks.
    fn add_por_successor<const STATS: bool>(
        &mut self,
        task: &Task<M::State>,
        t: M::State,
        action: u32,
        child_sleep: u64,
        has_non_closed_admitted: &mut bool,
    ) -> Result<(), Failure> {
        let fp = self.shared.model.fingerprint(&t);
        let in_model = self.admit_successor::<STATS>(task, &t, fp)?;
        let CheckedSuccessor { in_model, new: is_new_in_fpset, lr } =
            self.check_admitted_successor::<STATS, false, false, false>(task, &t, action, fp, 0, in_model)?;
        if !in_model {
            drop(t);
            if self.shared.store_gc.is_some_and(|gc| gc.needs_gc()) {
                self.park_for_store_gc(&[&task.state], false);
            }
            return Ok(());
        }
        let por = self.shared.por.as_ref().expect("POR coordinator");
        let arrival = por.record_arrival(fp, child_sleep, is_new_in_fpset);
        if !arrival.is_closed {
            *has_non_closed_admitted = true;
        }
        if arrival.enqueue {
            let log = lr.unwrap_or_else(|| self.append_log(task.log, fp));
            self.local.push_new(Task { state: t, log, depth: task.depth + 1 }, fp);
        } else {
            drop(t);
            if self.shared.store_gc.is_some_and(|gc| gc.needs_gc()) {
                self.park_for_store_gc(&[&task.state], false);
            }
        }
        Ok(())
    }

    /// Probe slept actions when `to_run` produced 0 successors under
    /// `check_deadlock`: returns `Ok(true)` as soon as any slept action emits a
    /// successor (proving `task.state` is sleep-set blocked, not deadlocked).
    fn probe_slept_has_successor(&mut self, task: &Task<M::State>, slept_mask: u64) -> Result<bool, Failure> {
        let model = self.shared.model;
        let mut rem = slept_mask;
        while rem != 0 {
            let a = rem.trailing_zeros();
            rem &= rem - 1;
            let mut found = false;
            let res = if let Some(gc) = self.shared.store_gc {
                model
                    .action_successors_gc(&task.state, a, &mut |ev| match ev {
                        GcEvent::Emit(_, _) => {
                            found = true;
                            false
                        }
                        GcEvent::Collect { force_drop_archive } => {
                            self.park_for_store_gc(&[&task.state], force_drop_archive);
                            !self.shared.control().stopped()
                        }
                    })
                    .inspect_err(|e| {
                        if e.is_store_full() {
                            gc.mark_full();
                        }
                    })
            } else {
                model.action_successors(&task.state, a, &mut |_, _| {
                    found = true;
                    false
                })
            };
            res.map_err(|e| (Outcome::Error(e.in_next_state()), task.log))?;
            if found || self.shared.control().stopped() {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_action_mask_covers_boundaries() {
        assert_eq!(full_action_mask(1), 1);
        assert_eq!(full_action_mask(10), 0x3ff);
        assert_eq!(full_action_mask(63), (1u64 << 63) - 1);
        assert_eq!(full_action_mask(64), u64::MAX);
    }

    #[test]
    fn por_table_coalesces_arrivals_and_wakes_newly_unslept_bits() {
        let t = PorTable::new(usize::MAX);
        let full = full_action_mask(4); // 0b1111
        assert_eq!(t.slot_bytes(), 0, "lazy table starts with 0 slot bytes");

        // Arrival 1: action 2 slept -> unslept = 0b1011.
        let a1 = t.record_arrival(42, 0b1011, true);
        assert!(a1.enqueue);
        assert!(!a1.is_closed);
        assert!(!a1.is_wakeup);
        assert!(t.slot_bytes() > 0);

        // Arrival 2 before pop: action 2 still slept, action 3 unslept -> coalesces with no extra enqueue.
        let a2 = t.record_arrival(42, 0b1001, false);
        assert!(!a2.enqueue);
        assert!(!a2.is_closed);

        // Arrival 3 before pop: action 2 unslept -> widens scheduled in place without pushing a second Task!
        let a3 = t.record_arrival(42, 0b0100, false);
        assert!(!a3.enqueue);
        assert!(!a3.is_closed);

        // Pop claims all 4 actions at once on initial expansion and sets CLOSED.
        assert_eq!(t.claim_task(42, full), Claim::Initial { to_run: 0b1111, still_slept: 0 });

        // Further arrival sees CLOSED and zero newly unslept bits.
        let a4 = t.record_arrival(42, 0b1111, false);
        assert!(!a4.enqueue);
        assert!(a4.is_closed);
        assert!(!a4.is_wakeup);
    }

    #[test]
    fn por_table_wakes_post_close_asymmetric_arrival_once() {
        let t = PorTable::new(usize::MAX);
        let full = full_action_mask(4);

        // Initial arrival sleeps actions 2 and 3 (unslept = 0b0011).
        let a1 = t.record_arrival(0, 0b0011, true);
        assert!(a1.enqueue && !a1.is_closed);

        // Initial claim dispatches 0b0011, leaving 0b1100 still slept, and marks CLOSED.
        assert_eq!(t.claim_task(0, full), Claim::Initial { to_run: 0b0011, still_slept: 0b1100 });

        // Post-close arrival unsleeps action 2 -> wakes up once!
        let a2 = t.record_arrival(0, 0b0111, false);
        assert!(a2.enqueue && a2.is_closed && a2.is_wakeup);

        // Second post-close arrival before wakeup pop unsleeps action 3 -> coalesces!
        let a3 = t.record_arrival(0, 0b1000, false);
        assert!(!a3.enqueue && a3.is_closed && !a3.is_wakeup);

        // Wakeup claim returns both newly unslept bits (0b1100) and still_slept == 0
        // (excluding previously dispatched 0b0011!).
        assert_eq!(t.claim_task(0, full), Claim::Wakeup { to_run: 0b1100, still_slept: 0 });
    }

    #[test]
    fn por_table_respects_budget_cap_and_freezes_soundly() {
        let slot_size = std::mem::size_of::<PorSlot>();
        // Allow at most 2 shards of initial capacity before freezing.
        let cap_bytes = 2 * INITIAL_SHARD_CAP * slot_size;
        let t = PorTable::new(cap_bytes);
        let full = full_action_mask(4);
        let n: u64 = if cfg!(miri) { 64 } else { 5_000 };

        let mut froze = false;
        for fp in 1u64..=n {
            let arr = t.record_arrival(fp, full, true);
            assert!(arr.enqueue, "every new fp must enqueue whether tracked or frozen");
            if arr.frozen_fallback {
                froze = true;
                assert!(arr.is_closed, "frozen fallback must conservatively report CLOSED");
                assert_eq!(t.claim_task(fp, full), Claim::Untracked);
                // Re-arrival to untracked fp skips enqueue (FpSet winner already enqueued full).
                let re = t.record_arrival(fp, full, false);
                assert!(!re.enqueue);
                assert!(re.is_closed);
            }
        }
        assert!(froze, "tight byte cap must trigger shard freezing");
        assert!(t.slot_bytes() <= cap_bytes, "slot bytes {} exceeded cap {}", t.slot_bytes(), cap_bytes);
    }

    #[test]
    fn por_table_grows_shards_and_preserves_state() {
        let t = PorTable::new(usize::MAX);
        let full = full_action_mask(8);
        // Insert enough entries to force multiple shard doublings. Under Miri
        // the shards start smaller and the count is scaled to match.
        let n: u64 = if cfg!(miri) { 128 } else { 8_000 };
        for fp in 1u64..=n {
            let arr = t.record_arrival(fp, 0b0000_1111, true);
            assert!(arr.enqueue && !arr.is_closed);
        }
        assert_eq!(t.len(), n as usize);
        assert!(
            t.slot_bytes() > NUM_SHARDS * INITIAL_SHARD_CAP * std::mem::size_of::<PorSlot>(),
            "expected shards to grow past their initial capacity"
        );
        for fp in 1u64..=n {
            assert_eq!(t.claim_task(fp, full), Claim::Initial { to_run: 0b0000_1111, still_slept: 0b1111_0000 });
            let wake = t.record_arrival(fp, 0b0011_0000, false);
            assert!(wake.enqueue && wake.is_closed && wake.is_wakeup);
            assert_eq!(t.claim_task(fp, full), Claim::Wakeup { to_run: 0b0011_0000, still_slept: 0b1100_0000 });
        }
    }
}
