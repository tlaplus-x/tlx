//! Memory-pressure coordination for evaluation and compiler caches
//! (`docs/scale.md §2`).
//!
//! Supports two complementary mechanisms during the Stage 1 -> Stage 2
//! transition:
//! - **Pressure-epoch & `Shrinker` bus:** thread-local caches poll [`epoch`]
//!   with one relaxed atomic load and drop their entries when it advances,
//!   signaling non-empty state once via [`mark_populated`]; shared `Sync`
//!   caches register a [`Weak<dyn Shrinker>`] via [`register_shrinker`] whose
//!   [`ShrinkerGuard`] unregisters on `Drop`.
//! - **Legacy allowance & `Published` gauge** (retired once all caches migrate
//!   onto `epoch` / `Shrinker`).

use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Weak};

use parking_lot::Mutex;

use crate::mem::Gauge;

/// The bytes each thread's caches may hold (`usize::MAX`: no limit but
/// their own).
static SHARE: AtomicUsize = AtomicUsize::new(usize::MAX);
/// The threads the allowance is shared by.
static THREADS: AtomicUsize = AtomicUsize::new(1);
/// The bytes held by the caches of all threads (as published), and the
/// most held at a time.
static GAUGE: Gauge = Gauge::new();

/// Monotonic pressure-shrink generation polled by thread-local caches.
static CACHE_EPOCH: AtomicU64 = AtomicU64::new(0);
/// Set once when an empty thread-local cache inserts an entry; cleared on
/// [`shrink`].
static NON_EMPTY: AtomicBool = AtomicBool::new(false);
/// Next unique identifier for a [`ShrinkerGuard`] registration.
static NEXT_SHRINKER_ID: AtomicU64 = AtomicU64::new(1);
/// Approximate count of registered shrinkers so [`has_populated`] stays
/// lock-free on the hot monitor path.
static SHRINKER_COUNT: AtomicUsize = AtomicUsize::new(0);
/// Shared `Sync` caches invoked synchronously by [`shrink`].
static SHRINKERS: Mutex<Vec<(u64, Weak<dyn Shrinker>)>> = Mutex::new(Vec::new());

/// The least share of a thread (a smaller cache is not worth keeping).
pub const MIN_SHARE: usize = 1 << 20;

/// The part of a search's memory budget that the caches may hold.
pub const BUDGET_FRACTION: usize = 8;

/// A shared (`Sync`) cache that can drop its entries synchronously under
/// Stage 1 memory pressure.
pub trait Shrinker: Send + Sync {
    /// Drop cached entries to release memory. Returns `true` if any entries
    /// were dropped.
    fn shrink(&self) -> bool;
}

/// RAII handle returned by [`register_shrinker`] that unregisters the shrinker
/// on `Drop`, preventing per-run interpreter instances from leaking entries.
#[must_use = "dropping ShrinkerGuard immediately unregisters the shrinker"]
pub struct ShrinkerGuard(u64);

impl Drop for ShrinkerGuard {
    fn drop(&mut self) {
        let mut guard = SHRINKERS.lock();
        guard.retain(|(id, w)| *id != self.0 && w.strong_count() > 0);
        SHRINKER_COUNT.store(guard.len(), Ordering::Relaxed);
    }
}

/// Register a shared [`Shrinker`] to be invoked by [`shrink`] under memory
/// pressure. Dropping the returned [`ShrinkerGuard`] unregisters it cleanly.
pub fn register_shrinker(s: Weak<dyn Shrinker>) -> ShrinkerGuard {
    let id = NEXT_SHRINKER_ID.fetch_add(1, Ordering::Relaxed);
    let mut guard = SHRINKERS.lock();
    guard.retain(|(_, w)| w.strong_count() > 0);
    guard.push((id, s));
    SHRINKER_COUNT.store(guard.len(), Ordering::Relaxed);
    ShrinkerGuard(id)
}

/// Monotonic pressure epoch polled by thread-local caches.
#[inline]
pub fn epoch() -> u64 {
    CACHE_EPOCH.load(Ordering::Relaxed)
}

/// Record that at least one thread-local cache has become non-empty.
#[inline]
pub fn mark_populated() {
    NON_EMPTY.store(true, Ordering::Relaxed);
}

/// Whether any thread-local cache signaled non-empty state or any shared
/// [`Shrinker`] is currently registered.
#[inline]
pub fn has_populated() -> bool {
    NON_EMPTY.load(Ordering::Relaxed) || SHRINKER_COUNT.load(Ordering::Relaxed) > 0
}

/// Share `total` bytes among `threads` threads (`usize::MAX`: no limit).
pub fn set_allowance(total: usize, threads: usize) {
    let threads = threads.max(1);
    THREADS.store(threads, Ordering::Relaxed);
    let share = if total == usize::MAX { usize::MAX } else { (total / threads).max(MIN_SHARE) };
    SHARE.store(share, Ordering::Relaxed);
}

/// The bytes the calling thread's caches may hold.
#[inline]
pub fn share() -> usize {
    SHARE.load(Ordering::Relaxed)
}

/// The threads the allowance is shared by (those of the last search; 1
/// before any).
#[inline]
pub fn threads() -> usize {
    THREADS.load(Ordering::Relaxed)
}

/// Shrink caches under Stage 1 memory pressure: drains `NON_EMPTY`, invokes all
/// live registered [`Shrinker`]s (pruning dead `Weak`s), halves the legacy
/// allowance, and advances [`epoch`] when any cache work shrank. Returns
/// whether any cache work shrank.
pub fn shrink() -> bool {
    let had_tls = NON_EMPTY.swap(false, Ordering::Relaxed);

    // Upgrade live shrinkers and prune dead `Weak`s under the lock, then
    // invoke `Shrinker::shrink` outside the lock to avoid lock-order cycles.
    let live: Vec<Arc<dyn Shrinker>> = if SHRINKER_COUNT.load(Ordering::Relaxed) > 0 {
        let mut guard = SHRINKERS.lock();
        let mut live = Vec::with_capacity(guard.len());
        guard.retain(|(_, w)| {
            if let Some(s) = w.upgrade() {
                live.push(s);
                true
            } else {
                false
            }
        });
        SHRINKER_COUNT.store(guard.len(), Ordering::Relaxed);
        live
    } else {
        Vec::new()
    };
    let mut had_sync = false;
    for s in live {
        if s.shrink() {
            had_sync = true;
        }
    }

    let cur = SHARE.load(Ordering::Relaxed);
    let cur = if cur == usize::MAX { (GAUGE.bytes() / THREADS.load(Ordering::Relaxed)).max(MIN_SHARE) } else { cur };
    let next = (cur / 2).max(MIN_SHARE);
    SHARE.store(next, Ordering::Relaxed);
    let share_shrank = next < cur;

    if had_tls || had_sync || share_shrank {
        CACHE_EPOCH.fetch_add(1, Ordering::Relaxed);
        true
    } else {
        false
    }
}

/// The allowance of all threads (bytes; `usize::MAX`: none).
pub fn allowance() -> usize {
    SHARE.load(Ordering::Relaxed).saturating_mul(THREADS.load(Ordering::Relaxed))
}

/// The bytes held by the caches of all threads (as published by their
/// `Published`), and the most held at a time.
pub fn gauge() -> &'static Gauge {
    &GAUGE
}

/// What a thread's cache has published of its size: it publishes when the
/// size moved by more than `STEP` since. (Its part of the gauge, as a
/// `mem::Part`, but owned by its thread and published in steps.)
#[derive(Default)]
pub struct Published(usize);

impl Published {
    const STEP: usize = 1 << 20;

    /// The cache now holds `bytes`.
    #[inline]
    pub fn update(&mut self, bytes: usize) {
        if bytes.abs_diff(self.0) >= Self::STEP || (bytes == 0 && self.0 != 0) {
            if bytes >= self.0 {
                GAUGE.add(bytes - self.0);
            } else {
                GAUGE.sub(self.0 - bytes);
            }
            self.0 = bytes;
        }
    }
}

impl Drop for Published {
    fn drop(&mut self) {
        GAUGE.sub(self.0);
    }
}

#[cfg(test)]
pub(crate) mod test_util {
    use super::*;

    /// Process-wide cache-pressure globals are shared across unit tests in
    /// `tlx-runtime`; serialize them and restore defaults on drop (`CODE-12`).
    static TEST_LOCK: Mutex<()> = Mutex::new(());

    pub(crate) struct TestGuard(#[allow(dead_code)] parking_lot::MutexGuard<'static, ()>);

    pub(crate) fn lock() -> TestGuard {
        let g = TEST_LOCK.lock();
        NON_EMPTY.store(false, Ordering::Relaxed);
        SHRINKERS.lock().clear();
        SHRINKER_COUNT.store(0, Ordering::Relaxed);
        set_allowance(usize::MAX, 1);
        TestGuard(g)
    }

    impl Drop for TestGuard {
        fn drop(&mut self) {
            NON_EMPTY.store(false, Ordering::Relaxed);
            SHRINKERS.lock().clear();
            SHRINKER_COUNT.store(0, Ordering::Relaxed);
            set_allowance(usize::MAX, 1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::test_util::lock as test_guard;
    use super::*;

    struct MockShrinker {
        populated: AtomicBool,
        calls: AtomicUsize,
    }

    impl MockShrinker {
        fn new(populated: bool) -> Arc<Self> {
            Arc::new(Self { populated: AtomicBool::new(populated), calls: AtomicUsize::new(0) })
        }
    }

    impl Shrinker for MockShrinker {
        fn shrink(&self) -> bool {
            self.calls.fetch_add(1, Ordering::Relaxed);
            self.populated.swap(false, Ordering::Relaxed)
        }
    }

    #[test]
    fn shares_and_publishing() {
        let _g = test_guard();
        set_allowance(64 << 20, 8);
        assert_eq!(share(), 8 << 20);
        assert_eq!(allowance(), 64 << 20);
        assert!(shrink());
        assert_eq!(share(), 4 << 20);
        set_allowance(1 << 20, 8);
        assert_eq!(share(), MIN_SHARE);
        assert!(!shrink());
        let before = gauge().bytes();
        {
            let mut p = Published::default();
            p.update(1000);
            assert_eq!(gauge().bytes(), before);
            p.update(3 << 20);
            assert!(gauge().bytes() >= before + (3 << 20));
        }
        set_allowance(usize::MAX, 1);
        assert_eq!(share(), usize::MAX);
    }

    #[test]
    fn shrinker_registration_advances_epoch_and_unregisters_cleanly() {
        let _g = test_guard();
        set_allowance(MIN_SHARE, 1);
        let s = MockShrinker::new(true);
        let guard = register_shrinker(Arc::downgrade(&s) as Weak<dyn Shrinker>);
        assert!(has_populated());
        assert_eq!(SHRINKERS.lock().len(), 1);

        let e0 = epoch();
        assert!(shrink(), "populated shrinker must trigger shrink");
        assert_eq!(s.calls.load(Ordering::Relaxed), 1);
        assert_eq!(epoch(), e0 + 1);

        // Now empty: a second shrink invokes the shrinker, gets false, and does
        // not advance the epoch.
        assert!(!shrink(), "already-empty shrinker at MIN_SHARE must return false");
        assert_eq!(s.calls.load(Ordering::Relaxed), 2);
        assert_eq!(epoch(), e0 + 1);

        // Dropping ShrinkerGuard removes the entry immediately.
        drop(guard);
        assert_eq!(SHRINKERS.lock().len(), 0);
        assert_eq!(SHRINKER_COUNT.load(Ordering::Relaxed), 0);
        assert!(!has_populated());

        // Dropping the Arc behind a registered Weak prunes cleanly on shrink.
        let s2 = MockShrinker::new(true);
        let _guard2 = register_shrinker(Arc::downgrade(&s2) as Weak<dyn Shrinker>);
        assert_eq!(SHRINKERS.lock().len(), 1);
        drop(s2);
        let e1 = epoch();
        assert!(!shrink(), "dead Weak must be pruned without advancing epoch");
        assert_eq!(epoch(), e1);
        assert_eq!(SHRINKERS.lock().len(), 0);
        assert_eq!(SHRINKER_COUNT.load(Ordering::Relaxed), 0);
        assert!(!has_populated());
    }

    #[test]
    fn empty_caches_return_false_and_mark_populated_advances_epoch() {
        let _g = test_guard();
        set_allowance(MIN_SHARE, 1);
        assert!(!has_populated());
        let e0 = epoch();
        assert!(!shrink());
        assert_eq!(epoch(), e0);

        // Populated TLS cache advances epoch once and clears NON_EMPTY.
        mark_populated();
        assert!(has_populated());
        assert!(shrink());
        assert_eq!(epoch(), e0 + 1);
        assert!(!has_populated());
        assert!(!shrink());
        assert_eq!(epoch(), e0 + 1);
    }
}
