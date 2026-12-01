//! Dedicated integration test binary verifying `CountingAlloc`, TLS-buffered
//! live-heap accounting, cross-thread handoff + TLS teardown ordering, and
//! disjoint anonymous-`mmap` composition.

use std::alloc::{alloc_zeroed, dealloc, realloc, Layout};
use std::cell::RefCell;
use std::sync::{mpsc, Arc};

use tlx_base::heap::{
    activate_tracking, add_anon_mmap, anon_mmap_bytes, flush_current_thread, is_tracking_active, live_allocated_bytes, live_heap_bytes,
    sub_anon_mmap, CountingAlloc, TLS_SLACK,
};

#[cfg(not(miri))]
#[global_allocator]
static GLOBAL: CountingAlloc<mimalloc::MiMalloc> = CountingAlloc(mimalloc::MiMalloc);

#[cfg(miri)]
#[global_allocator]
static GLOBAL: CountingAlloc<std::alloc::System> = CountingAlloc(std::alloc::System);

/// Guard holding heap allocations that are dropped during thread-local
/// teardown (both before and after `heap.rs`'s own TLS flush destructor).
struct DropStash(Vec<Arc<[u8]>>, Vec<Vec<u8>>);

impl Drop for DropStash {
    fn drop(&mut self) {
        self.0.clear();
        self.1.clear();
    }
}

thread_local! {
    static EARLY_STASH: RefCell<Option<DropStash>> = const { RefCell::new(None) };
    static LATE_STASH: RefCell<Option<DropStash>> = const { RefCell::new(None) };
}

fn check_single_thread_alloc_zeroed_realloc() {
    flush_current_thread();
    let base = live_heap_bytes();

    // Small (< TLS_SLACK) Vec allocation stays within +/- TLS_SLACK before
    // flush and becomes exact after flush_current_thread().
    let small_len = 100 << 10;
    let mut small = std::hint::black_box(Vec::<u8>::with_capacity(small_len));
    small.push(1);
    let before_flush = live_heap_bytes();
    assert!(
        before_flush.abs_diff(base + small_len) <= TLS_SLACK,
        "pre-flush delta out of slack bounds: before_flush={before_flush}, expected~{}",
        base + small_len
    );
    flush_current_thread();
    assert_eq!(live_heap_bytes(), base + small_len);

    // Box and large (>= TLS_SLACK) Vec flush immediately on allocation.
    let boxed = std::hint::black_box(Box::new([0u8; 4096]));
    let large_len = 512 << 10;
    let large = std::hint::black_box(Vec::<u8>::with_capacity(large_len));
    assert!(live_heap_bytes() >= base + small_len + large_len, "large allocation >= TLS_SLACK should flush immediately");
    flush_current_thread();
    assert_eq!(live_heap_bytes(), base + small_len + 4096 + large_len);

    // Direct alloc_zeroed + growing realloc + shrinking realloc + dealloc.
    let layout_init = Layout::from_size_align(64 << 10, 8).unwrap();
    // SAFETY: `layout_init` has non-zero size and power-of-two alignment.
    let ptr = std::hint::black_box(unsafe { alloc_zeroed(layout_init) });
    assert!(!ptr.is_null());
    // SAFETY: `alloc_zeroed` initialized all `64 KiB` bytes to zero.
    assert_eq!(unsafe { *ptr }, 0);
    flush_current_thread();
    assert_eq!(live_heap_bytes(), base + small_len + 4096 + large_len + (64 << 10));

    let grow_size = 320 << 10;
    // SAFETY: `ptr` was allocated with `layout_init` and `grow_size > 0`.
    let ptr = std::hint::black_box(unsafe { realloc(ptr, layout_init, grow_size) });
    assert!(!ptr.is_null());
    // SAFETY: `ptr` is writable for `grow_size` bytes.
    unsafe { ptr.add(grow_size - 1).write(42) };
    flush_current_thread();
    assert_eq!(live_heap_bytes(), base + small_len + 4096 + large_len + grow_size);

    let layout_grow = Layout::from_size_align(grow_size, 8).unwrap();
    let shrink_size = 16 << 10;
    // SAFETY: `ptr` was reallocated to `layout_grow` and `shrink_size > 0`.
    let ptr = std::hint::black_box(unsafe { realloc(ptr, layout_grow, shrink_size) });
    assert!(!ptr.is_null());
    // SAFETY: `ptr` is still readable for `shrink_size` bytes.
    assert_eq!(unsafe { *ptr }, 0);
    flush_current_thread();
    assert_eq!(live_heap_bytes(), base + small_len + 4096 + large_len + shrink_size);

    let layout_shrink = Layout::from_size_align(shrink_size, 8).unwrap();
    // SAFETY: `ptr` is live with `layout_shrink`.
    unsafe { dealloc(ptr, layout_shrink) };

    drop(std::hint::black_box(large));
    drop(std::hint::black_box(boxed));
    drop(std::hint::black_box(small));
    flush_current_thread();
    assert_eq!(live_heap_bytes(), base, "single-thread allocations must cancel to exact 0");
}

fn run_handoff_round(workers: usize, reverse: bool) {
    // Warm up thread spawn machinery once before capturing baseline so lazy
    // stdlib globals do not skew the delta.
    std::thread::spawn(|| {}).join().unwrap();
    flush_current_thread();
    let base = live_heap_bytes();

    let (senders, receivers): (Vec<_>, Vec<_>) = (0..workers).map(|_| mpsc::channel::<(Arc<[u8]>, Vec<Vec<u8>>)>()).unzip();
    let mut handles = Vec::with_capacity(workers);

    for (i, rx) in receivers.into_iter().enumerate() {
        let target = if reverse { workers - 1 - i } else { (i + 1) % workers };
        let tx = senders[target].clone();
        handles.push(std::thread::spawn(move || {
            // Register EARLY_STASH before our first heap allocation so its
            // destructor runs after `heap.rs`'s TLS flush on LIFO teardown.
            EARLY_STASH.with(|c| {
                *c.borrow_mut() = Some(DropStash(Vec::new(), Vec::new()));
            });

            // Mix small (< TLS_SLACK) and large (>= TLS_SLACK) allocations.
            let arc_len = if i % 2 == 0 { 48 << 10 } else { 300 << 10 };
            let shared: Arc<[u8]> = Arc::from(vec![i as u8; arc_len]);
            let nested: Vec<Vec<u8>> = (0..6).map(|k| vec![(i + k) as u8; (16 + k * 24) << 10]).collect();
            tx.send((shared, nested)).unwrap();
            drop(tx);

            // Receive another thread's allocations; split drops across normal
            // drop, EARLY_STASH (post-flush teardown), and LATE_STASH.
            let (recv_arc, mut recv_vecs) = rx.recv().unwrap();
            let half = recv_vecs.split_off(recv_vecs.len() / 2);
            let last_vec = recv_vecs.pop().unwrap();
            EARLY_STASH.with(|c| {
                let mut slot = c.borrow_mut();
                let stash = slot.as_mut().unwrap();
                stash.0.push(Arc::clone(&recv_arc));
                stash.1.push(last_vec);
            });
            LATE_STASH.with(|c| {
                *c.borrow_mut() = Some(DropStash(vec![recv_arc], half));
            });
            drop(recv_vecs);
        }));
    }
    drop(senders);

    for h in handles {
        h.join().unwrap();
    }
    flush_current_thread();
    assert_eq!(live_heap_bytes(), base, "cross-thread handoff (reverse={reverse}) must return to exact baseline");
}

fn check_anon_mmap_disjoint_composition() {
    flush_current_thread();
    let heap0 = live_heap_bytes();
    let mmap0 = anon_mmap_bytes();
    assert_eq!(live_allocated_bytes(), heap0 + mmap0);

    add_anon_mmap(3 << 20);
    assert_eq!(anon_mmap_bytes(), mmap0 + (3 << 20));
    assert_eq!(live_heap_bytes(), heap0, "anon_mmap must be disjoint from live_heap_bytes");
    assert_eq!(live_allocated_bytes(), heap0 + mmap0 + (3 << 20));

    let buf = std::hint::black_box(Vec::<u8>::with_capacity(1 << 20));
    flush_current_thread();
    assert_eq!(live_heap_bytes(), heap0 + (1 << 20));
    assert_eq!(anon_mmap_bytes(), mmap0 + (3 << 20));
    assert_eq!(live_allocated_bytes(), heap0 + (1 << 20) + mmap0 + (3 << 20));

    drop(std::hint::black_box(buf));
    flush_current_thread();
    sub_anon_mmap(1 << 20);
    assert_eq!(anon_mmap_bytes(), mmap0 + (2 << 20));
    sub_anon_mmap(2 << 20);
    assert_eq!(anon_mmap_bytes(), mmap0);
    assert_eq!(live_heap_bytes(), heap0);
    assert_eq!(live_allocated_bytes(), heap0 + mmap0);
}

#[test]
fn counting_alloc_tracks_live_heap_and_anon_mmap() {
    assert!(!is_tracking_active());
    activate_tracking();
    assert!(is_tracking_active());

    // Keep `LIVE_HEAP_BYTES` strictly positive above the `max(0)` clamp even
    // when the test harness's main thread still holds small unflushed positive
    // TLS slack for objects dropped on this worker thread.
    let anchor = std::hint::black_box(vec![0u8; 1 << 20]);
    flush_current_thread();

    check_single_thread_alloc_zeroed_realloc();
    let workers = if cfg!(miri) { 4 } else { 6 };
    run_handoff_round(workers, false);
    run_handoff_round(workers, true);
    check_anon_mmap_disjoint_composition();
    drop(std::hint::black_box(anchor));
}
