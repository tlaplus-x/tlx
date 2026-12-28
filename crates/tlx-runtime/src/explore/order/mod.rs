//! The representatives of the fingerprint classes in a search of several
//! workers when representative choice can affect the explored graph
//! (`Model::representative_order`, e.g. uncertified VIEW/SYMMETRY or `-tlc`)
//! or when `-coverage` attributes each new state to its BFS-first action.
//!
//! The first state of a class found in BFS order represents it (as in TLC
//! with one worker): it is checked against the invariants, expanded, and on
//! the traces; another state of the class may enable other actions, so the
//! results depend on that choice. With one worker, the first found is the
//! first in BFS order; in the level-synchronous search, it would depend on
//! the scheduling. Instead every successor of a state of level k whose
//! class is new at level k + 1 (a candidate) gets its place in BFS order,
//! its key `(position of its parent in level k, index of the successor
//! among the parent's)`, and the class keeps the least key offered
//! (`Order::best`, which the seen-set insertion is serialized with). A
//! worker buffers its candidates that had the least key when offered; once
//! all workers have expanded level k, each keeps those whose key is still
//! the least (`WorkerState::filter_candidates`, `WorkerState::resolve_kept`):
//! they are logged, checked against the invariants and queued as one worker
//! would have done. Candidates from the first parent of a level (`pos == 0`)
//! that win `Order::best` cannot be displaced by any smaller key, so their
//! invariants are checked eagerly during expansion (halting before any later
//! action on `pos == 0` can error) and skipped in `resolve_kept`. Non-system
//! expansion failures on `pos > 0` parents are deferred on `Order` so earlier
//! parents finish and `resolve_kept` resolves winning candidates with smaller
//! `(pos, idx)` keys before reporting the canonical earliest failure.
//!
//! Positions: the states of a level are numbered in BFS order, i.e. by key.
//! Resolving a level records, for every state kept, its parent's position
//! and its rank among the parent's states kept (a `Table` per worker, by
//! trace-log entry: a worker logs the states it keeps one after the
//! other), and per parent the number of states kept (`Order::counts`);
//! their prefix sums, computed before the next level (`Order::advance`),
//! give each parent the position of its first state, hence every state its
//! position (`Positions::pos`).
//!
//! Compact layouts:
//! - Keys `(pos, idx)` pack into a single order-preserving `u64`
//!   (`(pos << 24) | idx` for `pos < (1 << 40) - 1` and `idx < (1 << 24)`),
//!   with `u64::MAX` as an overflow sentinel backed by a cold side table of
//!   exact `(u64, u64)` tuples. Mixed fast/overflow comparisons always unpack
//!   so `(5, 1 << 24) < (6, 0)` holds strictly.
//! - `OrderLocal` stores candidate metadata in SoA vectors (`keys`, `ats`,
//!   `fps`: 20 B/cand) plus a cold overflow map keyed by candidate index.
//! - `ranks`, `Table` entries, and `Counts` use 32-bit storage in the common
//!   case (4 B/cand, 8 B/state, 4 B/parent) with exact 64-bit fallbacks.
//!
//! The candidates, the classes' keys and the tables cost memory and time
//! only in this mode; otherwise the fingerprint is the state and the first
//! inserter is as good as any.
//!
//! The states of the candidates of a level are held until the level is
//! resolved, i.e. a whole level of new states at a time, which is what a
//! model with wide states and wide levels pays for: `CandStore` (`store.rs`)
//! keeps them the way the queue does, XOR-varint encoded (10-100x smaller),
//! and `resolve` visits the candidates in the order they were offered, the
//! order the encoded states can be decoded in. The keys, not that order,
//! give the states of the level their BFS positions and the counts.
//!
//! Most successors are of classes already found (KVSSafetyMedium: 95% of
//! them). One of a class found at an earlier level is not a candidate;
//! telling it from one of a class new at this level should not write shared
//! memory, or every successor moves a cache line between the cores (the
//! shard's lock, at least). So `offer` takes the
//! lock only for a class that may be new at this level: one that is not in
//! the seen set yet, or whose bit is set in `NewClasses`, a filter on the
//! fingerprints of the classes inserted into the seen set at this level.
//!
//! Counting the coverage (`Options::coverage`) uses this mode too, with a
//! fingerprint that is the state: the action credited with a new state is
//! the representative's. The liveness edges are then recorded as by one
//! worker: a state expanded records its steps (`EdgeRec::successor`, `end`,
//! which do not depend on the representatives), and a candidate kept gets
//! the atoms of the tableaux evaluated when it is resolved (`EdgeRec::found`),
//! as one worker does when it finds a new state.

mod positions;
mod store;

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;

use parking_lot::Mutex;
use tlx_base::hash::{FxMap, IdMap as FpMap};
use tlx_base::padded::Padded;

pub use positions::Positions;
use positions::{Counts, NewClasses, Table, TableEntries};
pub(super) use store::CandStore;
use store::Meta;

use super::coverage::{bump, generated_at};
use super::frontier::Task;
use super::live_probe::edge_error;
use super::tracelog::{LogRef, NO_PARENT};
use super::worker::{SafetyHit, WorkerState};
use super::{fp_set_full, invariant_failure, Failure, Outcome, OutdegreeHist, SP_GROW};
use crate::fpset::Full;
use crate::model::Model;
use crate::queue::StateCodec;
use crate::stats::{self, T};

/// The place of a candidate in BFS order: the position of its parent in
/// the parent's level, and the index of the successor among the parent's
/// successors (as generated).
type Key = (u64, u64);

/// Result of offering a successor `(pos, idx)` for class `fp` to [`Order`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum OfferOutcome {
    /// Class `fp` was seen at an earlier level or already has a strictly
    /// smaller key at this level.
    Rejected,
    /// Class `fp` is new at this level and currently holds the least key at
    /// `pos > 0`, but an earlier parent (`pos' < pos`) may still displace it.
    Tentative,
    /// Class `fp` is new at this level at `pos == 0`: no smaller key can
    /// arrive, so this state is the guaranteed final BFS representative.
    GuaranteedWinner,
}

/// Intra-`(pos, idx)` ordering between a kept representative's invariant check
/// and expansion-time failures at the same successor index.
///
/// In single-worker BFS, checking invariants on a newly discovered successor
/// `(pos, idx)` happens strictly before checking its transition / action
/// property at `(pos, idx)`, which happens strictly before `(pos, idx + 1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum FailPhase {
    /// Invariant check on a kept representative at `(pos, idx)`.
    Invariant = 0,
    /// Expansion-time failure (constraint error, outside-model invariant,
    /// action property, `Next` evaluation error, deadlock, or observer error)
    /// at `(pos, idx)`.
    Expand = 1,
}

/// Earliest canonical failure recorded during an ordered BFS level.
struct LevelFailure {
    key: Key,
    phase: FailPhase,
    failure: Failure,
}

/// Whether `outcome` can be deferred to [`Order`]'s level-end canonical
/// resolution when raised by a `pos > 0` parent.
///
/// Resource/system limits (`FpSetFull`, `Io`, `StoreFull`) and restartable
/// layout misses (`Caps::interrupts`) always halt immediately.
#[inline]
pub(super) fn is_deferrable_failure<M: Model>(outcome: &Outcome, model: &M) -> bool {
    match outcome {
        Outcome::InvariantViolated(_) | Outcome::ActionPropertyViolated(_) | Outcome::Deadlock => true,
        Outcome::Error(e) => !e.is_store_full() && !model.caps().interrupts(e),
        Outcome::Ok
        | Outcome::InitPropertyViolated(_)
        | Outcome::TemporalViolated { .. }
        | Outcome::FpSetFull { .. }
        | Outcome::Io(_)
        | Outcome::NoInitInConstraint => false,
    }
}

/// Low bits reserved for `succ_idx` inside a packed `u64` key `(pos << 24) | idx`.
const IDX_BITS: u32 = 24;
const IDX_LIMIT: u64 = 1u64 << IDX_BITS;
const IDX_MASK: u64 = IDX_LIMIT - 1;
/// Upper bound (exclusive) on inline `parent_pos`; reserving `(1 << 40) - 1`
/// guarantees `OVERFLOW_KEY = u64::MAX` never collides with a valid inline key.
const POS_LIMIT: u64 = (1u64 << (64 - IDX_BITS)) - 1;
/// Packed-key sentinel indicating the exact `(u64, u64)` key lives in a cold
/// overflow side table.
const OVERFLOW_KEY: u64 = u64::MAX;

#[inline]
fn pack_key((pos, idx): Key) -> u64 {
    if pos < POS_LIMIT && idx < IDX_LIMIT {
        (pos << IDX_BITS) | idx
    } else {
        OVERFLOW_KEY
    }
}

#[inline]
fn unpack_fast(packed: u64) -> Key {
    debug_assert_ne!(packed, OVERFLOW_KEY);
    (packed >> IDX_BITS, packed & IDX_MASK)
}

/// Shards of `Order::best` (chosen by bits of the fingerprint the shard's
/// map does not use much: hashbrown takes the low and the top bits).
const SHARDS: usize = 256;

#[inline]
fn shard(fp: u64) -> usize {
    (fp >> 32) as usize % SHARDS
}

/// One shard of `Order::best`: 8 B packed keys in `packed`, plus a cold side
/// table for keys whose `pos >= POS_LIMIT` or `idx >= IDX_LIMIT`.
#[derive(Default)]
struct BestShard {
    packed: FpMap<u64>,
    overflow: Option<Box<FpMap<Key>>>,
}

impl BestShard {
    /// If `fp` is already in this shard, update it when `key` is strictly less
    /// than its current best and return `Some(updated)`; return `None` if `fp`
    /// is not yet present.
    #[inline]
    fn update_if_less(&mut self, fp: u64, key: Key, packed_key: u64) -> Option<bool> {
        let slot = self.packed.get_mut(&fp)?;
        if *slot != OVERFLOW_KEY && packed_key != OVERFLOW_KEY {
            let less = packed_key < *slot;
            if less {
                *slot = packed_key;
            }
            return Some(less);
        }
        Some(self.update_if_less_cold(fp, key, packed_key))
    }

    #[cold]
    #[inline(never)]
    fn update_if_less_cold(&mut self, fp: u64, key: Key, packed_key: u64) -> bool {
        let slot = self.packed.get_mut(&fp).expect("existing best entry");
        let cur = if *slot == OVERFLOW_KEY {
            *self.overflow.as_ref().and_then(|ov| ov.get(&fp)).expect("overflow best entry")
        } else {
            unpack_fast(*slot)
        };
        if key < cur {
            if packed_key == OVERFLOW_KEY {
                *slot = OVERFLOW_KEY;
                self.overflow.get_or_insert_with(Default::default).insert(fp, key);
            } else {
                *slot = packed_key;
                if let Some(ov) = &mut self.overflow {
                    ov.remove(&fp);
                }
            }
            true
        } else {
            false
        }
    }

    /// Insert a newly discovered class `fp` into this shard.
    #[inline]
    fn insert_new(&mut self, fp: u64, key: Key, packed_key: u64) {
        self.packed.insert(fp, packed_key);
        if packed_key == OVERFLOW_KEY {
            self.overflow.get_or_insert_with(Default::default).insert(fp, key);
        }
    }

    #[inline]
    fn get_packed(&self, fp: u64) -> Option<u64> {
        self.packed.get(&fp).copied()
    }

    fn get_key(&self, fp: u64) -> Option<Key> {
        let &packed = self.packed.get(&fp)?;
        if packed == OVERFLOW_KEY {
            self.overflow.as_ref().and_then(|ov| ov.get(&fp).copied())
        } else {
            Some(unpack_fast(packed))
        }
    }

    #[inline]
    fn is_empty_and_unallocated(&self) -> bool {
        self.packed.capacity() == 0 && self.overflow.is_none()
    }

    /// Drop the shard's backing hash table and overflow side table immediately
    /// so `Order::best` does not overlap with `resolve_kept`'s next-level tables.
    fn clear(&mut self) {
        self.packed = FpMap::default();
        self.overflow = None;
    }
}

/// The shared state of the choice of representatives (see the module).
pub(super) struct Order {
    /// The classes new at the level being expanded: the least key offered.
    best: Box<[Padded<Mutex<BestShard>>]>,
    /// A filter on the classes new at the level being expanded (`None` once
    /// `release_after_expand` drops it before `resolve`).
    new: Mutex<Option<Arc<NewClasses>>>,
    /// The positions of the states of the level being expanded (`None` once
    /// `release_after_expand(true)` drops them on non-resumable runs).
    current: Mutex<Option<Arc<Positions>>>,
    /// Per state of the level being expanded (by position), the number of
    /// its successors kept.
    counts: Mutex<Option<Arc<Counts>>>,
    /// Per worker, its table of the states of the next level.
    next: Mutex<Vec<Option<Arc<Table>>>>,
    /// Smallest parent BFS position that has recorded a deferred failure on
    /// the current level (`u64::MAX` when no deferred failure has occurred).
    /// Always written under `level_fail`'s lock so readers using `Acquire`
    /// observe a consistent upper bound without taking the mutex on the hot path.
    min_fail_pos: AtomicU64,
    /// Earliest canonical deferred failure on the current level (reset at
    /// `start` / `advance`).
    level_fail: Mutex<Option<LevelFailure>>,
    shrink: AtomicBool,
    /// Memory pressure: the workers write their full segments of
    /// candidates to disk (`CandStore`), while over the budget.
    spill: AtomicBool,
    workers: usize,
}

impl Order {
    pub(super) fn new(workers: usize) -> Order {
        Order {
            best: (0..SHARDS).map(|_| Padded(Mutex::new(BestShard::default()))).collect(),
            new: Mutex::new(None),
            current: Mutex::new(None),
            counts: Mutex::new(None),
            next: Mutex::new(vec![None; workers]),
            min_fail_pos: AtomicU64::new(u64::MAX),
            level_fail: Mutex::new(None),
            shrink: AtomicBool::new(false),
            spill: AtomicBool::new(false),
            workers,
        }
    }

    #[inline]
    fn min_fail_pos(&self) -> u64 {
        self.min_fail_pos.load(Ordering::Acquire)
    }

    #[inline]
    fn has_level_failure(&self) -> bool {
        self.min_fail_pos() != u64::MAX
    }

    fn level_fail_bound(&self) -> Option<(Key, FailPhase)> {
        self.level_fail.lock().as_ref().map(|f| (f.key, f.phase))
    }

    fn record_level_failure(&self, key: Key, phase: FailPhase, failure: Failure) {
        let mut guard = self.level_fail.lock();
        let better = match guard.as_ref() {
            None => true,
            Some(cur) => (key, phase) < (cur.key, cur.phase),
        };
        if better {
            *guard = Some(LevelFailure { key, phase, failure });
            self.min_fail_pos.store(key.0, Ordering::Release);
        }
    }

    fn take_level_failure(&self) -> Option<Failure> {
        if !self.has_level_failure() {
            return None;
        }
        let mut guard = self.level_fail.lock();
        let fail = guard.take().map(|f| f.failure);
        if fail.is_some() {
            self.min_fail_pos.store(u64::MAX, Ordering::Release);
        }
        fail
    }

    fn reset_level_failure(&self) {
        let mut guard = self.level_fail.lock();
        *guard = None;
        self.min_fail_pos.store(u64::MAX, Ordering::Release);
    }

    pub(super) fn shrink(&self) {
        self.shrink.store(true, Ordering::Relaxed);
    }

    fn shrinking(&self) -> bool {
        self.shrink.load(Ordering::Relaxed)
    }

    /// Have the workers write their full segments of candidates to disk
    /// from now on (`on`), or no more (under the budget again: only what
    /// exceeds it goes to disk, and is read back); whether this changed.
    pub(super) fn spill(&self, on: bool) -> bool {
        self.spill.swap(on, Ordering::Relaxed) != on
    }

    fn spilling(&self) -> bool {
        self.spill.load(Ordering::Relaxed)
    }

    /// Start with the states of the first level at `positions` (before the
    /// workers start).
    pub(super) fn start(&self, positions: Arc<Positions>) {
        self.reset_level_failure();
        *self.counts.lock() = Some(Counts::zeros(positions.len));
        *self.new.lock() = Some(Arc::new(NewClasses::new(positions.len)));
        *self.current.lock() = Some(positions);
    }

    /// The positions of the states of the level being expanded.
    pub(super) fn current(&self) -> Arc<Positions> {
        self.current.lock().clone().expect("level positions active")
    }

    /// Release expansion-only shared metadata (`NewClasses`, and parent-level
    /// `Positions` when `release_current` is true because layout-miss resume
    /// archiving is inactive) once every worker has finished expanding the
    /// level.
    pub(super) fn release_after_expand(&self, release_current: bool) {
        *self.new.lock() = None;
        if release_current {
            *self.current.lock() = None;
        }
    }

    /// Release every `Order::best` shard's backing table once all workers have
    /// finished `filter_candidates`, before `resolve_kept` allocates
    /// next-level tables. Idempotent.
    pub(super) fn clear_best(&self) {
        for b in self.best.iter() {
            let mut b = b.lock();
            if b.is_empty_and_unallocated() {
                continue;
            }
            b.clear();
        }
    }

    /// The packed least key offered for class `fp` at this level.
    #[inline]
    fn best_packed(&self, fp: u64) -> Option<u64> {
        self.best[shard(fp)].lock().get_packed(fp)
    }

    /// The unpacked least key offered for class `fp` at this level (once every
    /// worker has expanded the level: the representative's).
    fn best_of(&self, fp: u64) -> Option<Key> {
        self.best[shard(fp)].lock().get_key(fp)
    }

    /// Make the next level (resolved by every worker) the current one:
    /// called by a single worker, the others waiting.
    pub(super) fn advance(&self) {
        self.reset_level_failure();
        // Drop old `current` (if kept for layout-miss resume) and old `counts`
        // before allocating next-level `first`, `Counts`, and `NewClasses`.
        *self.current.lock() = None;
        let mut counts = self.counts.lock();
        let (first, len) = counts.take().map_or_else(|| (Box::from([]), 0), |c| c.prefix_sums());
        let tables = std::mem::replace(&mut *self.next.lock(), vec![None; self.workers]);
        let positions = Arc::new(Positions::from_parts(tables, first, len));
        *self.current.lock() = Some(positions);
        *counts = Some(Counts::zeros(len));
        *self.new.lock() = Some(Arc::new(NewClasses::new(len)));
        self.clear_best();
    }
}

/// While a level is resolved, the next level's segments are offered to the
/// disk every this many states queued (as `worker::TICK` while expanding).
const RESOLVE_TICK: usize = 1024;

/// Structure-of-arrays buffer of one worker's candidate metadata for a level:
/// 20 bytes per candidate (`keys` 8 B + `ats` 4 B + `fps` 8 B), plus a cold
/// side table of exact `(u64, u64)` keys for candidates whose packed key is
/// `OVERFLOW_KEY` and a compact sorted index list of candidates whose
/// invariants were already checked eagerly (`pos == 0` guaranteed winners).
#[derive(Default)]
struct CandBuf {
    /// Packed BFS keys `(pos << 24) | idx`, or `OVERFLOW_KEY`.
    keys: Vec<u64>,
    /// Indices returned by `CandStore::push`.
    ats: Vec<u32>,
    /// Class fingerprints.
    fps: Vec<u64>,
    /// Strictly ascending candidate indices whose invariants already ran
    /// eagerly during expansion (non-empty only on the worker that expanded
    /// `pos == 0`, so zero allocation on all other workers).
    inv_checked: Vec<u32>,
    /// Exact keys for candidate indices whose `keys[i] == OVERFLOW_KEY`.
    overflow: Option<Box<FxMap<usize, Key>>>,
}

impl CandBuf {
    #[inline]
    fn len(&self) -> usize {
        self.keys.len()
    }

    #[inline]
    fn push(&mut self, key: Key, at: u32, fp: u64, inv_checked: bool) {
        let index = self.keys.len();
        let packed = pack_key(key);
        if packed == OVERFLOW_KEY {
            self.overflow.get_or_insert_with(Default::default).insert(index, key);
        }
        if inv_checked {
            self.inv_checked.push(u32::try_from(index).expect("candidate count fits in u32"));
        }
        self.keys.push(packed);
        self.ats.push(at);
        self.fps.push(fp);
    }

    /// Report whether candidate `i` (queried in strictly ascending `i` order)
    /// already had its invariants checked eagerly during expansion.
    #[inline]
    fn take_inv_checked(&self, i: usize, cursor: &mut usize) -> bool {
        if self.inv_checked.get(*cursor).is_some_and(|&idx| idx as usize == i) {
            *cursor += 1;
            true
        } else {
            false
        }
    }

    #[inline]
    fn has_overflow(&self) -> bool {
        self.overflow.as_ref().is_some_and(|ov| !ov.is_empty())
    }

    #[inline]
    fn key_at(&self, i: usize) -> Key {
        let packed = self.keys[i];
        if packed == OVERFLOW_KEY {
            self.overflow.as_ref().expect("overflow candidate key")[&i]
        } else {
            unpack_fast(packed)
        }
    }

    #[inline]
    fn pos_at(&self, i: usize) -> u64 {
        let packed = self.keys[i];
        if packed == OVERFLOW_KEY {
            self.overflow.as_ref().expect("overflow candidate key")[&i].0
        } else {
            packed >> IDX_BITS
        }
    }

    #[inline]
    fn at(&self, i: usize) -> u32 {
        self.ats[i]
    }

    #[inline]
    fn fp(&self, i: usize) -> u64 {
        self.fps[i]
    }

    /// Keep only candidates whose key still matches `order.best`, compacting
    /// the parallel vectors and remapping any surviving overflow/checked indices.
    fn retain_best(&mut self, order: &Order) {
        let len = self.keys.len();
        let mut kept_overflow = Vec::new();
        let mut write = 0usize;
        let mut chk_r = 0usize;
        let mut chk_w = 0usize;
        for read in 0..len {
            let was_checked = self.inv_checked.get(chk_r).is_some_and(|&idx| idx as usize == read);
            if was_checked {
                chk_r += 1;
            }
            let packed = self.keys[read];
            let fp = self.fps[read];
            let keep = if packed != OVERFLOW_KEY {
                order.best_packed(fp) == Some(packed)
            } else {
                let key = self.overflow.as_ref().expect("overflow candidate key")[&read];
                if order.best_of(fp) == Some(key) {
                    kept_overflow.push((write, key));
                    true
                } else {
                    false
                }
            };
            if keep {
                if write != read {
                    self.keys[write] = packed;
                    self.ats[write] = self.ats[read];
                    self.fps[write] = fp;
                }
                if was_checked {
                    self.inv_checked[chk_w] = write as u32;
                    chk_w += 1;
                }
                write += 1;
            }
        }
        self.keys.truncate(write);
        self.ats.truncate(write);
        self.fps.truncate(write);
        self.inv_checked.truncate(chk_w);
        if let Some(ov) = &mut self.overflow {
            ov.clear();
            ov.extend(kept_overflow);
        }
    }

    fn clear(&mut self) {
        self.keys.clear();
        self.ats.clear();
        self.fps.clear();
        self.inv_checked.clear();
        if let Some(ov) = &mut self.overflow {
            ov.clear();
        }
    }

    fn shrink_to_fit(&mut self) {
        self.keys.shrink_to_fit();
        self.ats.shrink_to_fit();
        self.fps.shrink_to_fit();
        self.inv_checked.shrink_to_fit();
        if self.overflow.as_ref().is_some_and(|ov| ov.is_empty()) {
            self.overflow = None;
        } else if let Some(ov) = &mut self.overflow {
            ov.shrink_to_fit();
        }
    }
}

/// Per-kept-candidate rank among its parent's kept successors: 4 B/cand in the
/// common case (`<= u32::MAX`), widening to 8 B/cand if a single parent keeps
/// more than `u32::MAX` successors.
enum Ranks {
    Narrow(Vec<u32>),
    Wide(Vec<u64>),
}

impl Ranks {
    fn new(len: usize) -> Ranks {
        Ranks::Narrow(vec![0u32; len])
    }

    #[inline]
    fn set(&mut self, index: usize, rank: u64) {
        match self {
            Ranks::Narrow(v) => {
                if let Ok(r) = u32::try_from(rank) {
                    v[index] = r;
                } else {
                    self.widen();
                    let Ranks::Wide(w) = self else { unreachable!() };
                    w[index] = rank;
                }
            }
            Ranks::Wide(v) => v[index] = rank,
        }
    }

    #[cold]
    #[inline(never)]
    fn widen(&mut self) {
        if let Ranks::Narrow(v) = self {
            let wide: Vec<u64> = v.iter().map(|&x| x as u64).collect();
            *self = Ranks::Wide(wide);
        }
    }

    #[inline]
    fn get(&self, index: usize) -> u64 {
        match self {
            Ranks::Narrow(v) => v[index] as u64,
            Ranks::Wide(v) => v[index],
        }
    }

    #[cfg(test)]
    fn is_wide(&self) -> bool {
        matches!(self, Ranks::Wide(_))
    }
}

/// Compute per-parent ranks, store per-parent kept counts, update outdegree
/// histograms, and return `(ranks, wide_table)` for `resolve`.
fn rank_and_count_kept(cands: &CandBuf, counts: &Counts, outdegree: &mut OutdegreeHist) -> (Ranks, bool) {
    let n = u32::try_from(cands.len()).expect("candidate count fits in u32");
    let mut by_key: Vec<u32> = (0..n).collect();
    // Unstable sorting is in place (no auxiliary allocation).
    if cands.has_overflow() {
        by_key.sort_unstable_by_key(|&i| cands.key_at(i as usize));
    } else {
        by_key.sort_unstable_by_key(|&i| cands.keys[i as usize]);
    }
    let mut ranks = Ranks::new(cands.len());
    let mut k = 0u64;
    let mut prev_pos = 0u64;
    let mut max_pos = 0u64;
    let mut max_rank = 0u64;
    for (j, &i) in by_key.iter().enumerate() {
        let pos = cands.pos_at(i as usize);
        k = if j > 0 && prev_pos == pos { k + 1 } else { 0 };
        prev_pos = pos;
        ranks.set(i as usize, k);
        max_pos = max_pos.max(pos);
        max_rank = max_rank.max(k);
        if by_key.get(j + 1).is_none_or(|&next| cands.pos_at(next as usize) != pos) {
            counts.store(pos as usize, k + 1);
            outdegree.replace(0, k + 1);
        }
    }
    (ranks, max_pos > u32::MAX as u64 || max_rank > u32::MAX as u64)
}

/// A worker's part of the choice of representatives.
pub(super) struct OrderLocal<'m, S> {
    /// The positions of the level being expanded (`Some` only while expanding),
    /// and the counts of its states' successors kept (`Some` from `order_level`
    /// until `resolve_kept` consumes them).
    positions: Option<Arc<Positions>>,
    counts: Option<Arc<Counts>>,
    /// The filter on the classes new at the level (`Some` only while expanding).
    new: Option<Arc<NewClasses>>,
    /// The position of the state being expanded.
    pos: u64,
    /// The candidates buffered at this level, in the order they were offered.
    cands: CandBuf,
    /// Their states.
    store: CandStore<'m, S>,
    /// The fingerprints of the states expanded at this level, by their log
    /// entry: the parents of the buffered candidates. Filled only when the
    /// observer asks for the parent fingerprint (`-difftrace`).
    parent_fps: std::collections::HashMap<u64, u64>,
}

impl<'m, S> OrderLocal<'m, S> {
    /// The part of a worker, its candidates' states encoded by `codec` (if
    /// any) in segments of `seg_bytes`.
    pub(super) fn new(codec: Option<&'m dyn StateCodec<S>>, seg_bytes: usize) -> OrderLocal<'m, S> {
        OrderLocal {
            positions: None,
            counts: None,
            new: None,
            pos: 0,
            cands: CandBuf::default(),
            store: CandStore::new(codec, seg_bytes),
            parent_fps: std::collections::HashMap::new(),
        }
    }

    pub(super) fn take_store(&mut self) -> CandStore<'m, S> {
        std::mem::replace(&mut self.store, CandStore::new(None, 0))
    }

    pub(super) fn restore_store(&mut self, store: CandStore<'m, S>) {
        self.store = store;
    }
}

impl<'m, M: Model> WorkerState<'_, 'm, M> {
    /// Before expanding a level: latch its positions, counts, and new-class filter.
    pub(super) fn order_level(&mut self) {
        if let (Some(o), Some(order)) = (&mut self.order, &self.shared.order) {
            o.positions = Some(order.current());
            o.counts = Some(order.counts.lock().clone().expect("level counts active"));
            o.new = Some(order.new.lock().clone().expect("level new-classes active"));
            if order.shrinking() || order.spilling() {
                o.cands.shrink_to_fit();
                o.store.shrink();
            }
        }
        self.maybe_purge_local_heap();
    }

    /// Right after expanding a level: release this worker's handles to
    /// parent-level `Positions` and `NewClasses` before `resolve`.
    pub(super) fn release_expand_order(&mut self) {
        if let Some(o) = &mut self.order {
            o.positions = None;
            o.new = None;
        }
    }

    /// Under memory pressure (`Order::spill`, every `TICK` states): write
    /// the full segments of the candidates to disk. An IO error stops the
    /// search.
    pub(super) fn spill_candidates(&mut self) {
        let (Some(o), Some(order)) = (&mut self.order, &self.shared.order) else { return };
        if !order.spilling() {
            return;
        }
        if let Err(e) = o.store.spill(&self.shared.opts.spill) {
            self.shared.fail(Outcome::Io(e.0), NO_PARENT);
        }
    }

    /// Before expanding `task`: latch its BFS position and return `true` if a
    /// strictly earlier parent on this level has already recorded a deferred
    /// failure (so `task` can be skipped without expanding).
    #[inline]
    pub(super) fn prepare_order_task(&mut self, task: &Task<M::State>) -> bool {
        let (Some(o), Some(order)) = (&mut self.order, &self.shared.order) else {
            return false;
        };
        let pos = o.positions.as_ref().expect("level positions active").pos(task.log);
        o.pos = pos;
        pos >= order.min_fail_pos()
    }

    /// Under `ORDERED`, defer a non-system failure from a `pos > 0` parent to
    /// `Order`'s canonical level-failure coordinator so strictly earlier
    /// parents (`pos' < pos`) and earlier buffered candidates of the same
    /// parent (`(pos, idx') <= (pos, fail_idx)`) are resolved first.
    ///
    /// At `pos == 0`, every earlier candidate was already checked eagerly and
    /// no earlier parent exists, so failures halt the search immediately.
    /// System/restartable failures (`FpSetFull`, `Io`, `StoreFull`, layout
    /// miss) also halt immediately.
    #[inline]
    pub(super) fn finish_expand_failure<const ORDERED: bool>(&self, failure: Failure, fail_idx: u64) -> Result<(), Failure> {
        if !ORDERED {
            return Err(failure);
        }
        let (Some(o), Some(order)) = (&self.order, &self.shared.order) else {
            return Err(failure);
        };
        if o.pos == 0 || !is_deferrable_failure(&failure.0, self.shared.model) {
            return Err(failure);
        }
        order.record_level_failure((o.pos, fail_idx), FailPhase::Expand, failure);
        Ok(())
    }

    /// After `run_levels` finishes all level barriers, commit any canonical
    /// deferred failure recorded on the terminating level into `shared.failure`.
    pub(super) fn finish_order_failure(&self) {
        if let Some(order) = &self.shared.order {
            if let Some((outcome, at)) = order.take_level_failure() {
                self.shared.fail(outcome, at);
            }
        }
    }

    /// Offer class `fp` at key `(o.pos, idx)` to `Order::best` and the shared
    /// seen set without consuming the successor state yet.
    ///
    /// Returns [`OfferOutcome::GuaranteedWinner`] iff `o.pos == 0` and `(0, idx)`
    /// won `Order::best` (either as a new insertion or by displacing a concurrent
    /// `pos > 0` arrival): no smaller key can arrive on this level, so the
    /// caller may check invariants eagerly.
    pub(super) fn offer_key<const STATS: bool>(&mut self, task: &Task<M::State>, fp: u64, idx: u64) -> Result<OfferOutcome, Failure> {
        let shared = self.shared;
        let order = shared.order.as_ref().expect("ordered search");
        let o = self.order.as_mut().expect("ordered search");
        if shared.observer.is_some_and(|obs| obs.needs_parent_fingerprint()) {
            o.parent_fps.entry(task.log).or_insert_with(|| shared.model.fingerprint(&task.state));
        }
        let key = (o.pos, idx);
        let packed_key = pack_key(key);
        let seen = &shared.seen;
        let new = o.new.as_ref().expect("level new-classes active");
        // A class found at an earlier level, told without writing shared
        // memory (see `NewClasses`; the disk tier is asked by `insert` only).
        if !seen.spilling() && seen.contains(fp) && !new.may_hold(fp) {
            return Ok(OfferOutcome::Rejected);
        }
        let high = || shared.control().request(SP_GROW);
        let mut parked = false;
        let s = shard(fp);
        let keep = loop {
            // (The class is inserted into the seen set and into `best`
            // atomically: a class in the seen set and not in `best` is of
            // an earlier level.)
            let mut best = order.best[s].lock();
            if let Some(less) = best.update_if_less(fp, key, packed_key) {
                break less;
            }
            new.mark(fp);
            match if STATS { stats::fp_insert(seen, self.me, fp, high) } else { seen.insert_by(self.me, fp, &mut 0, high) } {
                Ok(true) => {
                    best.insert_new(fp, key, packed_key);
                    break true;
                }
                Ok(false) => break false,
                Err(Full) => {
                    // At its hard limit: grow the set at a safepoint (not
                    // holding the shard) and insert again (see
                    // `insert_when_full`).
                    drop(best);
                    if !seen.can_make_room() || (parked && shared.control().stopped()) {
                        return Err(fp_set_full(seen));
                    }
                    shared.control().request(SP_GROW);
                    shared.mid_task_parked.fetch_add(1, Ordering::AcqRel);
                    shared.safepoint.park(|req, crew| shared.serve_safepoint(req, crew));
                    shared.mid_task_parked.fetch_sub(1, Ordering::AcqRel);
                    parked = true;
                }
            }
        };
        if !keep {
            Ok(OfferOutcome::Rejected)
        } else if key.0 == 0 {
            Ok(OfferOutcome::GuaranteedWinner)
        } else {
            Ok(OfferOutcome::Tentative)
        }
    }

    /// Check safety properties for an admitted (`in_model`) successor under
    /// `Order`: eager invariant + transition check for `GuaranteedWinner`
    /// (`pos == 0`), and transition check only for `Tentative` / `Rejected`
    /// (whose invariants, if kept, run at level end in `resolve_kept`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_ordered_successor<const STATS: bool, const COV: bool, const OBS: bool>(
        &mut self,
        task: &Task<M::State>,
        t: &M::State,
        action: u32,
        fp: u64,
        from: u64,
        offer: OfferOutcome,
    ) -> Result<(), Failure> {
        let depth = task.depth + 1;
        let check_inv = offer == OfferOutcome::GuaranteedWinner;
        if check_inv && depth > self.max_depth {
            self.max_depth = depth;
            self.slot.max_depth.store(depth as u64, Ordering::Relaxed);
        }
        self.check_successor_safety::<STATS>(task, t, check_inv, |w, hit| match hit {
            SafetyHit::Invariant(outcome) => {
                let r = w.append_log(task.log, fp);
                if w.shared.opts.continue_on_violation && matches!(outcome, Outcome::InvariantViolated(_)) {
                    w.shared.record_continued(outcome, r, task.depth, false, depth, Some(t));
                    Ok(())
                } else {
                    if COV {
                        bump(&w.slot.cov, generated_at(action) + 1);
                    }
                    if let (true, Some(o)) = (OBS, w.shared.observer) {
                        o.on_new_state(t, fp, depth, Some(from));
                    }
                    Err((outcome, r))
                }
            }
            SafetyHit::Transition(outcome) => {
                let r = w.append_log(task.log, fp);
                if w.shared.opts.continue_on_violation && matches!(outcome, Outcome::ActionPropertyViolated(_)) {
                    w.shared.record_continued(outcome, r, task.depth, false, depth, Some(t));
                    Ok(())
                } else {
                    if check_inv {
                        if COV {
                            bump(&w.slot.cov, generated_at(action) + 1);
                        }
                        if let (true, Some(o)) = (OBS, w.shared.observer) {
                            o.on_new_state(t, fp, depth, Some(from));
                        }
                    }
                    Err((outcome, r))
                }
            }
        })
    }

    /// Buffer a winning/tentative candidate state into this worker's
    /// `CandStore` and `CandBuf`, recording whether its invariants already ran
    /// eagerly (`inv_checked`).
    pub(super) fn buffer_candidate(
        &mut self,
        task: &Task<M::State>,
        t: M::State,
        fp: u64,
        action: u32,
        idx: u64,
        inv_checked: bool,
    ) -> Result<(), Failure> {
        let shared = self.shared;
        let order = shared.order.as_ref().expect("ordered search");
        let o = self.order.as_mut().expect("ordered search");
        // (Under memory pressure, the full segments of candidates go to
        // the disk as they roll over: no blocking settle happens here, and
        // no `BestShard` lock is held.)
        let spill = order.spilling().then_some(&shared.opts.spill);
        let meta = Meta { parent: task.log, depth: task.depth + 1, action };
        let at = match o.store.push(t, fp, meta, spill) {
            Ok(at) => at,
            Err(e) => return Err((Outcome::Io(e.0), NO_PARENT)),
        };
        o.cands.push((o.pos, idx), at, fp, inv_checked);
        Ok(())
    }

    /// Phase 1 of representative resolution (after every worker has expanded the
    /// level): retain only candidates whose key still matches `Order::best`.
    /// This is the sole read of `Order::best`, so `Order::clear_best()` can
    /// release all shards before `resolve_kept()` allocates next-level tables.
    pub(super) fn filter_candidates(&mut self) {
        let (Some(o), Some(order)) = (&mut self.order, &self.shared.order) else { return };
        o.cands.retain_best(order);
        if order.shrinking() {
            o.cands.shrink_to_fit();
        }
    }

    /// Poll safepoints / stop flag during `resolve_kept`, temporarily restoring
    /// `store` into `self.order` so `deposit_roots` can scan it for `StoreGc`.
    fn resolve_safepoint(&mut self, store: &mut CandStore<'m, M::State>) -> bool {
        let shared = self.shared;
        if shared.store_gc.is_some() {
            if shared.store_gc.is_some_and(|gc| gc.needs_gc()) {
                shared.control().request(super::SP_STORE_GC);
            }
            if shared.control().get() != 0 {
                let taken = std::mem::replace(store, CandStore::new(None, 0));
                self.order.as_mut().unwrap().restore_store(taken);
                let go = self.proceed();
                *store = self.order.as_mut().unwrap().take_store();
                return go;
            }
            true
        } else {
            !shared.control().stopped()
        }
    }

    /// Run timed (and GC-aware) invariant checks for a kept candidate during
    /// `resolve_kept`, restoring `store` across any mid-check GC safepoint.
    fn check_candidate_invariant(
        &mut self,
        store: &mut CandStore<'m, M::State>,
        state: &M::State,
        parent: LogRef,
        r: LogRef,
    ) -> Option<Failure> {
        let shared = self.shared;
        let model = shared.model;
        let span = stats::span();
        // (`TLCExt!Trace` on the state: its parent's path and the state.)
        let f = if let Some(gc) = shared.store_gc {
            let mut store_opt = Some(std::mem::replace(store, CandStore::new(None, 0)));
            let mut stopped = false;
            let res = shared.with_path_of(parent, || {
                super::invariant_failure_gc(model, state, r, &mut |force_drop| {
                    self.order.as_mut().unwrap().restore_store(store_opt.take().unwrap());
                    self.park_for_store_gc(&[state], force_drop);
                    store_opt = Some(self.order.as_mut().unwrap().take_store());
                    stopped = shared.control().stopped();
                    !stopped
                })
            });
            *store = store_opt.unwrap();
            if matches!(&res, Some((Outcome::Error(e), _)) if e.is_store_full()) && !stopped {
                gc.mark_full();
            }
            res
        } else {
            shared.with_path_of(parent, || invariant_failure(model, state, r))
        };
        span.end(T::Invariants);
        f
    }

    /// Resolve only kept candidates that precede the earliest deferred failure
    /// on this level (`(key, Invariant) < (bound_key, bound_phase)`), skipping
    /// candidates already checked eagerly (`inv_checked`) and leaving the next
    /// level empty so workers terminate cleanly at the outer level barrier.
    fn resolve_kept_on_failure(&mut self, cands: &CandBuf, store: &mut CandStore<'m, M::State>) {
        let shared = self.shared;
        let order = shared.order.as_ref().expect("ordered search");
        let model = shared.model;
        let mut chk = 0usize;
        for i in 0..cands.len() {
            if !self.resolve_safepoint(store) {
                break;
            }
            let inv_checked = cands.take_inv_checked(i, &mut chk);
            if inv_checked || cands.pos_at(i) > order.min_fail_pos() {
                continue;
            }
            let Some((bound_key, bound_phase)) = order.level_fail_bound() else {
                break;
            };
            let key = cands.key_at(i);
            if (key, FailPhase::Invariant) >= (bound_key, bound_phase) {
                continue;
            }
            let at = cands.at(i);
            let fp = cands.fp(i);
            let (state, Meta { parent, depth, action }) = match store.get(at, fp, &shared.opts.spill) {
                Ok(x) => x,
                Err(e) => {
                    shared.fail(Outcome::Io(e.0), NO_PARENT);
                    break;
                }
            };
            let r = self.append_log(parent, fp);
            bump(&self.slot.cov, generated_at(action) + 1);
            if depth > self.max_depth {
                self.max_depth = depth;
                self.slot.max_depth.store(depth as u64, Ordering::Relaxed);
            }
            let parent_fp = self.order.as_ref().and_then(|o| o.parent_fps.get(&parent)).copied();
            if let Some(obs) = shared.observer {
                obs.on_new_state(&state, fp, depth, parent_fp);
            }
            if let Some((outcome, at)) = self.check_candidate_invariant(store, &state, parent, r) {
                if shared.opts.continue_on_violation && matches!(outcome, Outcome::InvariantViolated(_)) {
                    shared.record_continued(outcome, at, depth - 1, false, depth, None);
                } else if !is_deferrable_failure(&outcome, model) {
                    shared.fail(outcome, at);
                    break;
                } else {
                    order.record_level_failure(key, FailPhase::Invariant, (outcome, at));
                }
            }
        }
    }

    /// Phase 2 of representative resolution (after `Order::clear_best()` has
    /// released `Order::best`): rank the kept candidates in BFS order, log,
    /// count (outdegrees, depth, coverage), check and queue them, and install
    /// this worker's next-level position `Table`. A failure stops the search.
    pub(super) fn resolve_kept(&mut self) {
        let shared = self.shared;
        let (Some(o), Some(order)) = (&mut self.order, &shared.order) else { return };
        // (Both are put back below, their buffers kept for the next level.)
        let mut cands = std::mem::take(&mut o.cands);
        let counts = o.counts.take().expect("level counts active");
        let mut store = std::mem::replace(&mut o.store, CandStore::new(None, 0));
        if order.has_level_failure() {
            drop(counts);
            self.resolve_kept_on_failure(&cands, &mut store);
            store.clear();
            cands.clear();
            if order.shrinking() || order.spilling() {
                store.shrink();
                cands.shrink_to_fit();
            }
            if let Some(o) = &mut self.order {
                o.cands = cands;
                o.store = store;
                o.parent_fps.clear();
            }
            self.maybe_purge_local_heap();
            return;
        }
        // The successors kept per parent: their ranks, counts, and the
        // outdegrees of the parents (counted as 0 when expanded). The
        // candidates are visited by key (as by one worker); their states,
        // which are visited in the order they were offered below, do not
        // take part.
        let (ranks, wide_table) = rank_and_count_kept(&cands, &counts, &mut self.outdegree);
        drop(counts);
        let model = shared.model;
        let resolve_tableau = self.should_probe_tableau_in_resolve();
        let start = self.shard.log.len();
        let mut entries = TableEntries::with_capacity(cands.len(), wide_table);
        let mut chk = 0usize;
        for i in 0..cands.len() {
            if !self.resolve_safepoint(&mut store) {
                break;
            }
            let inv_checked = cands.take_inv_checked(i, &mut chk);
            let at = cands.at(i);
            let fp = cands.fp(i);
            let pos = cands.pos_at(i);
            let (state, Meta { parent, depth, action }) = match store.get(at, fp, &shared.opts.spill) {
                Ok(x) => x,
                Err(e) => {
                    shared.fail(Outcome::Io(e.0), NO_PARENT);
                    break;
                }
            };
            let r = self.append_log(parent, fp);
            entries.push(pos, ranks.get(i));
            bump(&self.slot.cov, generated_at(action) + 1);
            // Counted before the checks: TLC reports the depth of a
            // violating state.
            if depth > self.max_depth {
                self.max_depth = depth;
                self.slot.max_depth.store(depth as u64, Ordering::Relaxed);
            }
            // (The parent state itself is not resident here; the observer
            // asked for its fingerprint when it renders `-difftrace`.)
            let parent_fp = self.order.as_ref().and_then(|o| o.parent_fps.get(&parent)).copied();
            if let Some(obs) = shared.observer {
                obs.on_new_state(&state, fp, depth, parent_fp);
            }
            if !inv_checked {
                if let Some((outcome, at)) = self.check_candidate_invariant(&mut store, &state, parent, r) {
                    if shared.opts.continue_on_violation && matches!(outcome, Outcome::InvariantViolated(_)) {
                        shared.record_continued(outcome, at, depth - 1, false, depth, None);
                    } else {
                        shared.fail(outcome, at);
                        break;
                    }
                }
            }
            // Evaluate tableau atoms on the kept representative after safety
            // invariants pass (matching single-worker `worker::add_successor`).
            if resolve_tableau {
                let first = self.live_eval().map_or(Ok(()), |mut live| live.found(&state));
                let edge_res = match first {
                    Err(e) if e.is_store_full() => {
                        self.order.as_mut().unwrap().restore_store(store);
                        let r = self.retry_edge(&[&state], e, |live| live.found(&state));
                        store = self.order.as_mut().unwrap().take_store();
                        r
                    }
                    other => other,
                };
                if let Err((outcome, at)) = edge_error(model, edge_res, parent) {
                    shared.fail(outcome, at);
                    break;
                }
                if self.live_eval_has_error() {
                    shared.note_live_atom_error(None);
                }
            }
            if shared.paths.is_some() {
                let path = shared.paths.as_ref().and_then(|p| p.lock().get(parent));
                shared.note_path(r, depth, &state, Some(action), path);
            }
            self.local.push_new(Task { state, log: r, depth }, fp);
            if (i + 1) % RESOLVE_TICK == 0 {
                // (No states are expanded meanwhile, so no `tick`: the next
                // level queued here, a whole level at once, goes to disk as
                // it is queued while the queue spills.)
                self.local.spill();
            }
        }
        drop(ranks);
        store.clear();
        cands.clear();
        if order.shrinking() || order.spilling() {
            store.shrink();
            cands.shrink_to_fit();
        }
        if let Some(o) = &mut self.order {
            o.cands = cands;
            o.store = store;
            o.parent_fps.clear();
        }
        let table = Arc::new(Table::new(start, entries));
        order.next.lock()[self.me] = Some(table);
        self.maybe_purge_local_heap();
    }
}

#[cfg(test)]
mod tests;
