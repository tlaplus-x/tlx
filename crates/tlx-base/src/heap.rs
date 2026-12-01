//! Process-wide live-heap and anonymous-`mmap` byte accounting.
//!
//! `CountingAlloc<A>` wraps any [`GlobalAlloc`] and feeds net allocated bytes
//! into `LIVE_HEAP_BYTES` via a per-thread slack buffer (`TLS_SLACK = 256 KiB`)
//! so small allocations pay only thread-local instructions with no cross-thread
//! cache-line contention. Direct anonymous `mmap` regions allocated outside
//! `GlobalAlloc` (such as large `FpSet` tables and overflow arenas) report
//! their committed bytes disjointly via [`add_anon_mmap`] / [`sub_anon_mmap`].
//!
//! # Soft-limit contract
//!
//! `CountingAlloc` never returns null to enforce a soft `-maxmem` budget:
//! returning null from `GlobalAlloc::alloc` triggers Rust's `handle_alloc_error`
//! abort rather than staged disk spilling and checkpoint recovery.
//!
//! # TLS teardown order
//!
//! Other `thread_local!` destructors may run *after* this module's TLS flush
//! guard and call `GlobalAlloc::dealloc`. The hot-path buffer (`LOCAL_DELTA`)
//! and lifecycle state (`LOCAL_STATE`) are `const`-initialized `Cell`s with no
//! destructor, so they remain valid throughout thread teardown; once
//! `LOCAL_FLUSH` runs its `Drop` (or while it is registering), updates bypass
//! the thread-local buffer and update `LIVE_HEAP_BYTES` directly.

use core::alloc::{GlobalAlloc, Layout};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicIsize, AtomicUsize, Ordering};

/// Maximum magnitude of unflushed per-thread byte delta (`256 KiB`).
pub const TLS_SLACK: usize = 256 << 10;

/// Net live bytes allocated through `CountingAlloc` and C allocator hooks.
static LIVE_HEAP_BYTES: AtomicIsize = AtomicIsize::new(0);

/// Net committed bytes in direct anonymous `mmap`s outside `GlobalAlloc`.
static ANON_MMAP_BYTES: AtomicUsize = AtomicUsize::new(0);

/// Whether the process installed a `CountingAlloc` global allocator and
/// activated live-heap tracking (`activate_tracking`).
static TRACKING_ACTIVE: AtomicBool = AtomicBool::new(false);

const STATE_UNINIT: u8 = 0;
const STATE_REGISTERING: u8 = 1;
const STATE_READY: u8 = 2;
const STATE_TORN_DOWN: u8 = 3;

struct TlsFlush;

impl Drop for TlsFlush {
    fn drop(&mut self) {
        LOCAL_STATE.set(STATE_TORN_DOWN);
        let pending = LOCAL_DELTA.replace(0);
        if pending != 0 {
            LIVE_HEAP_BYTES.fetch_add(pending, Ordering::Relaxed);
        }
    }
}

thread_local! {
    /// Per-thread pending signed byte delta; `const`-initialized with no
    /// destructor so reads/writes never allocate or fail during TLS teardown.
    static LOCAL_DELTA: Cell<isize> = const { Cell::new(0) };
    /// Lifecycle state of this thread's `TlsFlush` hook (`STATE_*`).
    static LOCAL_STATE: Cell<u8> = const { Cell::new(STATE_UNINIT) };
    /// Destructor-bearing TLS hook that flushes `LOCAL_DELTA` on thread exit.
    static LOCAL_FLUSH: TlsFlush = const { TlsFlush };
}

/// Mark process-wide `CountingAlloc` heap tracking as active.
pub fn activate_tracking() {
    TRACKING_ACTIVE.store(true, Ordering::Relaxed);
}

/// Whether `CountingAlloc` live-heap tracking has been activated.
#[inline]
pub fn is_tracking_active() -> bool {
    TRACKING_ACTIVE.load(Ordering::Relaxed)
}

#[cold]
#[inline(never)]
fn record_small_delta_init(delta: isize) {
    LOCAL_STATE.set(STATE_REGISTERING);
    let registered = LOCAL_FLUSH.try_with(|_| ()).is_ok();
    if registered && LOCAL_STATE.get() == STATE_REGISTERING {
        LOCAL_STATE.set(STATE_READY);
        let next = LOCAL_DELTA.get() + delta;
        if next.unsigned_abs() >= TLS_SLACK {
            LOCAL_DELTA.set(0);
            LIVE_HEAP_BYTES.fetch_add(next, Ordering::Relaxed);
        } else {
            LOCAL_DELTA.set(next);
        }
    } else {
        LOCAL_STATE.set(STATE_TORN_DOWN);
        LIVE_HEAP_BYTES.fetch_add(delta, Ordering::Relaxed);
    }
}

#[inline]
fn record_small_delta(delta: isize) {
    debug_assert!(delta != 0 && delta.unsigned_abs() < TLS_SLACK);
    match LOCAL_STATE.get() {
        STATE_READY => {
            let next = LOCAL_DELTA.get() + delta;
            if next.unsigned_abs() >= TLS_SLACK {
                LOCAL_DELTA.set(0);
                LIVE_HEAP_BYTES.fetch_add(next, Ordering::Relaxed);
            } else {
                LOCAL_DELTA.set(next);
            }
        }
        STATE_UNINIT => record_small_delta_init(delta),
        _ => {
            LIVE_HEAP_BYTES.fetch_add(delta, Ordering::Relaxed);
        }
    }
}

/// Record `bytes` allocated on the heap.
#[inline]
pub fn record_alloc(bytes: usize) {
    if bytes == 0 {
        return;
    }
    if bytes >= TLS_SLACK {
        LIVE_HEAP_BYTES.fetch_add(bytes.min(isize::MAX as usize) as isize, Ordering::Relaxed);
    } else {
        record_small_delta(bytes as isize);
    }
}

/// Record `bytes` freed from the heap.
#[inline]
pub fn record_dealloc(bytes: usize) {
    if bytes == 0 {
        return;
    }
    if bytes >= TLS_SLACK {
        LIVE_HEAP_BYTES.fetch_sub(bytes.min(isize::MAX as usize) as isize, Ordering::Relaxed);
    } else {
        record_small_delta(-(bytes as isize));
    }
}

/// Record a successful heap reallocation from `old` bytes to `new` bytes.
#[inline]
pub fn record_realloc(old: usize, new: usize) {
    if new >= old {
        record_alloc(new - old);
    } else {
        record_dealloc(old - new);
    }
}

/// Flush the calling thread's buffered heap delta into `LIVE_HEAP_BYTES`.
#[inline]
pub fn flush_current_thread() {
    let pending = LOCAL_DELTA.replace(0);
    if pending != 0 {
        LIVE_HEAP_BYTES.fetch_add(pending, Ordering::Relaxed);
    }
}

/// Current net live heap bytes across all threads (clamped at 0).
#[inline]
pub fn live_heap_bytes() -> usize {
    LIVE_HEAP_BYTES.load(Ordering::Relaxed).max(0) as usize
}

/// Record `bytes` of committed direct anonymous `mmap` memory outside `GlobalAlloc`.
#[inline]
pub fn add_anon_mmap(bytes: usize) {
    if bytes > 0 {
        ANON_MMAP_BYTES.fetch_add(bytes, Ordering::Relaxed);
    }
}

/// Release `bytes` previously recorded with [`add_anon_mmap`].
#[inline]
pub fn sub_anon_mmap(bytes: usize) {
    if bytes > 0 {
        let prev = ANON_MMAP_BYTES.fetch_sub(bytes, Ordering::Relaxed);
        debug_assert!(prev >= bytes, "anon_mmap_bytes underflow: prev={prev} < sub={bytes}");
    }
}

/// Current committed direct anonymous `mmap` bytes outside `GlobalAlloc`.
#[inline]
pub fn anon_mmap_bytes() -> usize {
    ANON_MMAP_BYTES.load(Ordering::Relaxed)
}

/// Combined live heap and direct anonymous `mmap` bytes (`Heap ∩ AnonMmap = ∅`).
#[inline]
pub fn live_allocated_bytes() -> usize {
    live_heap_bytes().saturating_add(anon_mmap_bytes())
}

/// Generic [`GlobalAlloc`] wrapper that counts live heap bytes in `LIVE_HEAP_BYTES`.
pub struct CountingAlloc<A>(pub A);

// SAFETY: every method delegates unconditionally to `self.0` with the
// caller's original pointer and layout arguments, preserving all alignment,
// zeroing, reallocation, and lifetime invariants of `A`.
unsafe impl<A: GlobalAlloc> GlobalAlloc for CountingAlloc<A> {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: caller upholds `GlobalAlloc::alloc`'s layout preconditions for `self.0`.
        let ptr = unsafe { self.0.alloc(layout) };
        if !ptr.is_null() {
            record_alloc(layout.size());
        }
        ptr
    }

    #[inline]
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: caller upholds `GlobalAlloc::dealloc`'s pointer and layout preconditions for `self.0`.
        unsafe { self.0.dealloc(ptr, layout) };
        record_dealloc(layout.size());
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: caller upholds `GlobalAlloc::alloc_zeroed`'s layout preconditions for `self.0`.
        let ptr = unsafe { self.0.alloc_zeroed(layout) };
        if !ptr.is_null() {
            record_alloc(layout.size());
        }
        ptr
    }

    #[inline]
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: caller upholds `GlobalAlloc::realloc`'s pointer, layout, and `new_size` preconditions for `self.0`.
        let new_ptr = unsafe { self.0.realloc(ptr, layout, new_size) };
        if !new_ptr.is_null() {
            record_realloc(layout.size(), new_size);
        }
        new_ptr
    }
}
