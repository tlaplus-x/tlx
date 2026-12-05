//! Fixed-capacity stack ring buffer for software-pipelined successor probing.
//!
//! Holding a small FIFO window (`PIPE_CAP = 16`) of generated successors lets
//! `WorkerState::expand` overlap `FpSet::prefetch` memory latency across up to
//! 16 cache lines with zero heap allocation and exact FIFO processing order.

use std::mem::MaybeUninit;

/// Software-pipeline lookahead depth for `FpSet::prefetch` overlap.
pub(super) const PIPE_CAP: usize = 16;

const _: () = assert!(PIPE_CAP > 0 && PIPE_CAP.is_power_of_two());

/// Fixed-capacity stack-allocated circular buffer with power-of-two capacity `N`.
///
/// # Invariant
/// - `N > 0 && N.is_power_of_two()` (enforced at compile time in [`Self::new`]).
/// - `self.head < N` and `self.len <= N`.
/// - The initialized elements are **exclusively** `buf[(head + i) & (N - 1)]`
///   for `0 <= i < len`; every other slot is uninitialized.
pub(super) struct PipeRing<T, const N: usize> {
    buf: [MaybeUninit<T>; N],
    head: usize,
    len: usize,
}

impl<T, const N: usize> PipeRing<T, N> {
    #[inline(always)]
    pub(super) fn new() -> Self {
        const {
            assert!(N > 0 && N.is_power_of_two(), "PipeRing capacity must be a non-zero power of two");
        }
        Self { buf: [const { MaybeUninit::uninit() }; N], head: 0, len: 0 }
    }

    #[inline(always)]
    pub(super) fn is_full(&self) -> bool {
        self.len == N
    }

    #[cfg(test)]
    #[inline(always)]
    pub(super) fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub(super) fn push(&mut self, val: T) {
        assert!(self.len < N, "PipeRing::push called on full ring");
        let tail = (self.head + self.len) & (N - 1);
        self.buf[tail].write(val);
        self.len += 1;
    }

    #[inline(always)]
    pub(super) fn pop_front(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let idx = self.head;
        self.head = (idx + 1) & (N - 1);
        self.len -= 1;
        // SAFETY: `self.len` was > 0 before decrementing, so `self.buf[idx]`
        // (the prior `head`) holds an initialized `T` per the `PipeRing`
        // invariant. Updating `head` and `len` before reading ensures the slot
        // is no longer considered initialized on any subsequent unwind.
        Some(unsafe { self.buf[idx].assume_init_read() })
    }

    #[inline]
    pub(super) fn clear(&mut self) {
        while self.len > 0 {
            let idx = self.head;
            self.head = (idx + 1) & (N - 1);
            self.len -= 1;
            // SAFETY: `idx` was at `self.head` with `self.len > 0`, so
            // `self.buf[idx]` is initialized. Updating `head` and `len` first
            // guarantees no double-drop if `T::drop` panics and `PipeRing::drop`
            // runs during unwinding.
            unsafe { self.buf[idx].assume_init_drop() };
        }
    }
}

impl<T, const N: usize> Drop for PipeRing<T, N> {
    fn drop(&mut self) {
        self.clear();
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::rc::Rc;

    use super::*;

    struct DropTracker {
        id: usize,
        drops: Rc<Cell<usize>>,
        dropped_once: bool,
    }

    impl DropTracker {
        fn new(id: usize, drops: &Rc<Cell<usize>>) -> Self {
            Self { id, drops: Rc::clone(drops), dropped_once: false }
        }
    }

    impl Drop for DropTracker {
        fn drop(&mut self) {
            assert!(!self.dropped_once, "double drop on DropTracker({})", self.id);
            self.dropped_once = true;
            self.drops.set(self.drops.get() + 1);
        }
    }

    #[test]
    fn wrap_around_fifo_and_exact_drop_count() {
        let drops = Rc::new(Cell::new(0));
        let mut created = 0usize;
        let mut expected_next = 0usize;
        {
            let mut ring: PipeRing<DropTracker, PIPE_CAP> = PipeRing::new();
            for i in 0..150usize {
                if ring.is_full() {
                    let popped = ring.pop_front().expect("full ring must pop");
                    assert_eq!(popped.id, expected_next);
                    expected_next += 1;
                }
                ring.push(DropTracker::new(i, &drops));
                created += 1;
            }
            assert_eq!(ring.len(), PIPE_CAP);
            while let Some(popped) = ring.pop_front() {
                assert_eq!(popped.id, expected_next);
                expected_next += 1;
            }
            assert_eq!(ring.len(), 0);
            assert!(ring.pop_front().is_none());
        }
        assert_eq!(expected_next, 150);
        assert_eq!(drops.get(), created);
    }

    #[test]
    fn partial_drain_clear_and_drop_cleanup() {
        let drops = Rc::new(Cell::new(0));
        let mut created = 0usize;
        {
            let mut ring: PipeRing<DropTracker, PIPE_CAP> = PipeRing::new();
            // Advance head past 0 so active elements wrap around the array end.
            for i in 0..12usize {
                ring.push(DropTracker::new(i, &drops));
                created += 1;
            }
            for i in 0..10usize {
                assert_eq!(ring.pop_front().unwrap().id, i);
            }
            for i in 12..25usize {
                ring.push(DropTracker::new(i, &drops));
                created += 1;
            }
            assert_eq!(ring.len(), 15);
            // Simulate early stop on error: clear drops all remaining elements.
            ring.clear();
            assert_eq!(ring.len(), 0);
            assert_eq!(drops.get(), created);

            // Reuse after clear and leave elements to be cleaned up by Drop.
            for i in 100..111usize {
                ring.push(DropTracker::new(i, &drops));
                created += 1;
            }
            assert_eq!(ring.len(), 11);
        }
        assert_eq!(drops.get(), created);
    }

    #[test]
    fn panic_during_processing_drops_remaining_elements_once() {
        let drops = Rc::new(Cell::new(0));
        let mut created = 0usize;
        let res = catch_unwind(AssertUnwindSafe(|| {
            let mut ring: PipeRing<DropTracker, PIPE_CAP> = PipeRing::new();
            for i in 0..20usize {
                if ring.is_full() {
                    let popped = ring.pop_front().unwrap();
                    if popped.id == 2 {
                        panic!("simulated failure on element 2");
                    }
                }
                ring.push(DropTracker::new(i, &drops));
                created += 1;
            }
        }));
        assert!(res.is_err());
        assert_eq!(drops.get(), created);
    }
}
