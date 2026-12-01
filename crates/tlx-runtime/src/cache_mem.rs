//! Memory-pressure coordination for evaluation and compiler caches
//! (`docs/scale.md §2`).
//!
//! Coordinates two complementary reclamation mechanisms:
//! - **Pressure-epoch bus (thread-local caches):** caches poll [`epoch`] with
//!   one relaxed atomic load and drop/shrink their tables when it advances,
//!   halving per-thread caps via [`shrink_shift`] and signaling non-empty
//!   state once via [`mark_populated`].
//! - **`Shrinker` registry (shared `Sync` caches):** caches register a
//!   [`Weak<dyn Shrinker>`] via [`register_shrinker`] to be cleared
//!   synchronously by [`shrink`], with RAII unregistration on
//!   [`ShrinkerGuard`] drop.

use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Weak};

use parking_lot::Mutex;

/// The worker threads of the active search (1 before any).
static THREADS: AtomicUsize = AtomicUsize::new(1);

/// Monotonic pressure-shrink generation polled by thread-local caches.
static CACHE_EPOCH: AtomicU64 = AtomicU64::new(0);
/// Number of Stage 1 pressure shrink steps since the last [`reset_pressure`].
static SHRINK_SHIFT: AtomicU32 = AtomicU32::new(0);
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

/// Floor for per-thread byte-bounded caches under Stage 1 memory pressure
/// (a smaller table is not worth keeping).
pub const MIN_BUDGET: usize = 1 << 20;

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

/// Record the number of worker threads sharing per-thread cache budgets.
#[inline]
pub fn set_threads(threads: usize) {
    THREADS.store(threads.max(1), Ordering::Relaxed);
}

/// The worker threads of the last search (1 before any).
#[inline]
pub fn threads() -> usize {
    THREADS.load(Ordering::Relaxed)
}

/// Reset the Stage 1 pressure shrink shift to 0 at the start of a new search.
#[inline]
pub fn reset_pressure() {
    SHRINK_SHIFT.store(0, Ordering::Relaxed);
}

/// Monotonic pressure epoch polled by thread-local caches.
#[inline]
pub fn epoch() -> u64 {
    CACHE_EPOCH.load(Ordering::Relaxed)
}

/// Number of Stage 1 pressure shrink steps since the last [`reset_pressure`].
#[inline]
pub fn shrink_shift() -> u32 {
    SHRINK_SHIFT.load(Ordering::Relaxed)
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

/// Shrink caches under Stage 1 memory pressure: drains `NON_EMPTY`, invokes all
/// live registered [`Shrinker`]s (pruning dead `Weak`s), and increments
/// [`shrink_shift`] and [`epoch`] when any cache work shrank. Returns whether
/// any cache work shrank.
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

    if had_tls || had_sync {
        let _ = SHRINK_SHIFT.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |s| Some(s.saturating_add(1)));
        CACHE_EPOCH.fetch_add(1, Ordering::Relaxed);
        true
    } else {
        false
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
        set_threads(1);
        reset_pressure();
        TestGuard(g)
    }

    impl Drop for TestGuard {
        fn drop(&mut self) {
            NON_EMPTY.store(false, Ordering::Relaxed);
            SHRINKERS.lock().clear();
            SHRINKER_COUNT.store(0, Ordering::Relaxed);
            set_threads(1);
            reset_pressure();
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
    fn threads_and_pressure_shift_reset() {
        let _g = test_guard();
        assert_eq!(threads(), 1);
        set_threads(0);
        assert_eq!(threads(), 1, "thread count floors at 1");
        set_threads(8);
        assert_eq!(threads(), 8);

        assert_eq!(shrink_shift(), 0);
        mark_populated();
        assert!(shrink());
        assert_eq!(shrink_shift(), 1);
        mark_populated();
        assert!(shrink());
        assert_eq!(shrink_shift(), 2);

        reset_pressure();
        assert_eq!(shrink_shift(), 0);
    }

    #[test]
    fn shrinker_registration_advances_epoch_and_unregisters_cleanly() {
        let _g = test_guard();
        let s = MockShrinker::new(true);
        let guard = register_shrinker(Arc::downgrade(&s) as Weak<dyn Shrinker>);
        assert!(has_populated());
        assert_eq!(SHRINKERS.lock().len(), 1);

        let e0 = epoch();
        assert!(shrink(), "populated shrinker must trigger shrink");
        assert_eq!(s.calls.load(Ordering::Relaxed), 1);
        assert_eq!(epoch(), e0 + 1);
        assert_eq!(shrink_shift(), 1);

        // Now empty: a second shrink invokes the shrinker, gets false, and does
        // not advance the epoch or shrink shift.
        assert!(!shrink(), "already-empty shrinker must return false");
        assert_eq!(s.calls.load(Ordering::Relaxed), 2);
        assert_eq!(epoch(), e0 + 1);
        assert_eq!(shrink_shift(), 1);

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
        assert!(!has_populated());
        let e0 = epoch();
        assert!(!shrink());
        assert_eq!(epoch(), e0);
        assert_eq!(shrink_shift(), 0);

        // Populated TLS cache advances epoch and shift once and clears NON_EMPTY.
        mark_populated();
        assert!(has_populated());
        assert!(shrink());
        assert_eq!(epoch(), e0 + 1);
        assert_eq!(shrink_shift(), 1);
        assert!(!has_populated());
        assert!(!shrink());
        assert_eq!(epoch(), e0 + 1);
        assert_eq!(shrink_shift(), 1);
    }
}
