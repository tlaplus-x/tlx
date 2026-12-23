//! The direct single-state search reads a file-backed CSR in place, so it
//! makes no `Product` copies of the retained edges: its peak allocation is the
//! reachability bitset plus the graph-sized SCC search arrays, and it fits a
//! live-heap budget of that size that `Product::build` exceeds (HARNESS-11).
//!
//! This module installs a `GlobalAlloc` wrapper that records the live-heap
//! high-water mark synchronously on every allocation, reallocation and
//! deallocation while `measure` is active on the calling thread (gated by a
//! `const`-initialized thread-local flag so concurrent tests in the shared
//! `integration` binary do not perturb the measurement), so the peak covers
//! the whole single-threaded call (including `Search`'s arrays and Tarjan's
//! node list) and is reproducible without a sampling thread.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use tlx_live::{
    check_lasso_csr_stats, check_lasso_csr_stats_reference, Bits, CheckStats, Csr, Exhausted, Ids, Lasso, Ltl, Offsets, SliceBuf, Stutter,
};

/// The live heap and its high-water mark, recorded by [`PeakAlloc`] while
/// `MEASURING` is enabled on the calling thread.
static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
static MEASURE_LOCK: Mutex<()> = Mutex::new(());

thread_local! {
    /// Zero-allocation `const` TLS flag gating `PeakAlloc` accounting to the
    /// thread currently inside `measure` (`CODE-12`).
    static MEASURING: Cell<bool> = const { Cell::new(false) };
}

struct PeakAlloc;

#[inline]
fn is_measuring() -> bool {
    MEASURING.try_with(Cell::get).unwrap_or(false)
}

#[inline]
fn grew(bytes: usize) {
    if is_measuring() {
        let live = LIVE.fetch_add(bytes, Ordering::Relaxed).saturating_add(bytes);
        PEAK.fetch_max(live, Ordering::Relaxed);
    }
}

#[inline]
fn shrank(bytes: usize) {
    if is_measuring() {
        let _ = LIVE.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |v| Some(v.saturating_sub(bytes)));
    }
}

// SAFETY: every method delegates to `System` with the caller's original
// pointer and layout and only updates two atomics between the delegation, so
// the inner allocator's contract is unchanged; the accounting itself allocates
// nothing and cannot panic.
unsafe impl GlobalAlloc for PeakAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: `layout` is the caller's valid layout for the inner allocator.
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            grew(layout.size());
        }
        ptr
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: `layout` is the caller's valid layout for the inner allocator.
        let ptr = unsafe { System.alloc_zeroed(layout) };
        if !ptr.is_null() {
            grew(layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        shrank(layout.size());
        // SAFETY: the caller's deallocation contract gives a pointer returned by
        // this allocator for `layout`; it is not used afterwards.
        unsafe { System.dealloc(ptr, layout) };
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: the caller's reallocation contract gives a pointer and layout
        // valid for `System` and a non-zero `new_size`.
        let new_ptr = unsafe { System.realloc(ptr, layout, new_size) };
        if !new_ptr.is_null() {
            if new_size >= layout.size() {
                grew(new_size - layout.size());
            } else {
                shrank(layout.size() - new_size);
            }
        }
        new_ptr
    }
}

#[global_allocator]
static GLOBAL: PeakAlloc = PeakAlloc;

fn live() -> usize {
    LIVE.load(Ordering::Relaxed)
}

/// Runs `f` and returns its value with the calling thread's live-heap
/// high-water mark during the call. An RAII guard disables `MEASURING` on
/// normal return or panic (`CODE-12`).
fn measure<R>(f: impl FnOnce() -> R) -> (R, usize) {
    let _lock = MEASURE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    struct Guard;
    impl Drop for Guard {
        fn drop(&mut self) {
            let _ = MEASURING.try_with(|c| c.set(false));
        }
    }
    LIVE.store(0, Ordering::Relaxed);
    PEAK.store(0, Ordering::Relaxed);
    MEASURING.with(|c| c.set(true));
    let _guard = Guard;
    let r = f();
    let peak = PEAK.load(Ordering::Relaxed);
    drop(_guard);
    (r, peak)
}

/// A star rooted at state 0: state 0 steps to every other state, and each
/// other state has `parallel` extra self-loops; every state also has an
/// implicit stuttering step. Every state is reachable, no SCC is non-trivial,
/// and Tarjan's stack stays two deep, so the search allocates only its
/// `n`-sized arrays (independent of the edge count).
fn star(n: usize, parallel: usize) -> Csr {
    let (mut off, mut tgt) = (Vec::with_capacity(n + 1), Vec::new());
    for s in 0..n {
        off.push(tgt.len());
        if s == 0 {
            tgt.extend((1..n).map(|t| t as u32));
        } else {
            tgt.extend(std::iter::repeat_n(s as u32, parallel));
        }
    }
    off.push(tgt.len());
    let edges = tgt.len();
    Csr {
        init: vec![0],
        off: Offsets::from(off),
        tgt: SliceBuf::mapped(Arc::new(tgt)),
        edge_pat: Ids::U8(SliceBuf::mapped(Arc::new(vec![0u8; edges]))),
        state_pat: Ids::U8(SliceBuf::mapped(Arc::new(vec![0u8; n]))),
        // Atom 0 (P) holds in every state: `<>[]P` holds and its negation,
        // `[]<>~P`, keeps every edge (a recurrence condition with no
        // persistence filter), so the reference product copies all of them.
        state_pats: vec![Bits::from_u64(1)],
        action_pats: vec![Bits::new()],
        stutter: Stutter::Implicit { nodes: n as u32, pat: 0 },
    }
}

type Outcome = Result<Result<(), Lasso>, Exhausted>;

/// Runs either path without a budget, measuring its peak live-heap growth.
fn peak(c: &Csr, prop: &Ltl, direct: bool) -> (Outcome, usize) {
    measure(|| {
        let mut st = CheckStats::default();
        if direct {
            check_lasso_csr_stats(c, prop, &[], 1, &mut |_, _, _| true, &mut st)
        } else {
            check_lasso_csr_stats_reference(c, prop, &[], 1, &mut |_, _, _| true, &mut st)
        }
    })
}

/// Runs either path under a live-heap budget of `limit` bytes over its
/// starting live heap: `(outcome, refused, peak)` where `refused` records that
/// a budget check declined an allocation.
fn budgeted(c: &Csr, prop: &Ltl, direct: bool, limit: usize) -> (Outcome, bool, usize) {
    let ((r, refused), peak) = measure(|| {
        let base = live();
        let mut refused = false;
        let mut st = CheckStats::default();
        let within = &mut |_, _, reserve: usize| {
            let ok = live().saturating_sub(base).saturating_add(reserve) <= limit;
            refused |= !ok;
            ok
        };
        let r = if direct {
            check_lasso_csr_stats(c, prop, &[], 1, within, &mut st)
        } else {
            check_lasso_csr_stats_reference(c, prop, &[], 1, within, &mut st)
        };
        (r, refused)
    });
    (r, refused, peak)
}

#[test]
#[cfg_attr(miri, ignore)]
fn direct_single_state_search_makes_no_product_edge_copies() {
    let n = 200_000usize;
    let prop = Ltl::Eventually(Box::new(Ltl::Always(Box::new(Ltl::State(0)))));

    // The direct peak is its graph-sized arrays (bitset, SCC arrays, the
    // search's live vector and Tarjan's node list), on both an edge-sparse and
    // an edge-dense star. The warm-up call pays one-time lazy initialization so
    // the two measured calls allocate identically.
    let sparse = star(n, 0);
    let dense = star(n, 3);
    let _ = peak(&sparse, &prop, true);
    let (sparse_direct, sparse_peak) = peak(&sparse, &prop, true);
    let (dense_direct, dense_peak) = peak(&dense, &prop, true);
    assert!(matches!(sparse_direct, Ok(Ok(()))), "P holds everywhere, so it holds infinitely often forever");
    assert!(matches!(dense_direct, Ok(Ok(()))));
    assert_eq!(sparse_peak, dense_peak, "edge density must not change the direct allocations");
    let direct_peak = sparse_peak;

    // A cap just above that measured high-water mark fits the direct search...
    let limit = direct_peak + 1_500_000;
    let (capped, refused, capped_peak) = budgeted(&sparse, &prop, true, limit);
    assert!(!refused, "the direct path must never exceed its own measured peak");
    assert!(matches!(capped, Ok(Ok(()))), "the direct path fits {limit} B");
    assert!(capped_peak <= limit, "direct peak {capped_peak} B against a {limit} B cap");

    // ...while the reference product's node and edge copies exceed it.
    let (reference, reference_refused, reference_peak) = budgeted(&sparse, &prop, false, limit);
    assert!(reference.is_err(), "Product::build's copies exceed the direct cap");
    assert!(reference_refused, "the reference path must stop at the budget");
    assert!(reference_peak > limit, "reference peak {reference_peak} B must exceed the {limit} B cap");

    // At a fixed node count, extra edges only grow the reference product: the
    // direct path allocates the same arrays and reads the extra edges in place.
    let (sparse_reference, sparse_reference_peak) = peak(&sparse, &prop, false);
    let (dense_reference, dense_reference_peak) = peak(&dense, &prop, false);
    assert!(matches!(sparse_reference, Ok(Ok(()))));
    assert!(matches!(dense_reference, Ok(Ok(()))));
    let extra_edges = 3 * (n - 1);
    assert!(
        dense_reference_peak > sparse_reference_peak + 2 * extra_edges,
        "reference peaks {sparse_reference_peak} -> {dense_reference_peak} B for {extra_edges} extra edges"
    );

    // A sparse one-state part under tightened and loosened live-heap caps:
    // only the initial state satisfies the tableau state's literal, but the
    // graph-sized arrays cover all `n` states. Each direct allocation is
    // declined in turn (10,000: the reachability bitset below its size;
    // 200,000: the graph-sized SCC arrays; 3,500,000: the prefix tree after
    // the SCC search found the counterexample), and the materialized product
    // still returns the same lasso, so raising the cap cannot turn a found
    // counterexample into `Exhausted`.
    let mut only_root = star(n, 0);
    let mut state_pat = vec![1u8; n];
    state_pat[0] = 0;
    only_root.state_pat = Ids::U8(SliceBuf::mapped(Arc::new(state_pat)));
    only_root.state_pats = vec![Bits::new(), Bits::from_u64(1)];
    let sparse_prop = Ltl::Eventually(Box::new(Ltl::State(0)));
    let (sparse_direct, _) = peak(&only_root, &sparse_prop, true);
    assert!(matches!(sparse_direct, Ok(Err(_))), "stuttering at the root violates <>P");
    let mut lassos = Vec::new();
    for cap in [10_000usize, 200_000, 3_500_000] {
        let (public, refused, public_peak) = budgeted(&only_root, &sparse_prop, true, cap);
        assert!(refused, "cap {cap}: a direct allocation must be declined");
        assert!(public_peak <= cap, "cap {cap}: the fallback fits ({public_peak} B)");
        let (reference, _, _) = budgeted(&only_root, &sparse_prop, false, cap);
        match (public, reference) {
            (Ok(Err(public)), Ok(Err(reference))) => {
                assert_eq!(public, reference, "cap {cap}: both paths must report the same lasso");
                lassos.push(public);
            }
            (public, reference) => panic!("cap {cap}: expected the counterexample, got {public:?} / {reference:?}"),
        }
    }
    assert!(lassos.windows(2).all(|w| w[0] == w[1]), "the lasso must not depend on the cap: {lassos:?}");

    eprintln!(
        "direct peaks {sparse_peak}/{dense_peak} B sparse/dense (cap {limit} B, capped {capped_peak} B); capped reference peak {reference_peak} B; unlimited reference peak {sparse_reference_peak} B sparse vs {dense_reference_peak} B dense ({extra_edges} more edges)"
    );
}
