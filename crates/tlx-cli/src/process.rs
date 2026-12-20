//! Process-level setup for the `tlx` binary: the global allocator and its
//! tuning, the transparent-huge-page policy, panic reporting and the signal
//! dispositions (`SIGPIPE`, `SIGINT`/`SIGTERM`). The crate root's `main`
//! installs the stack-overflow fallback and the progress sink and then calls
//! `init` before dispatching to `check`; nothing here depends on the model or
//! the configuration.

// The interpreter is allocation-heavy; mimalloc scales far better than the
// system allocator across worker threads. Wrap it in `CountingAlloc` so
// `MemBudget` observes net live heap bytes without waiting for OS RSS purges.
#[global_allocator]
static GLOBAL: tlx_base::heap::CountingAlloc<mimalloc::MiMalloc> = tlx_base::heap::CountingAlloc(mimalloc::MiMalloc);

extern "C" {
    /// mimalloc (linked for `GLOBAL`): collect the calling thread's heap and,
    /// with `force`, purge the memory freed in its arenas now.
    fn mi_collect(force: bool);
    /// mimalloc: set an option (`mi_option_t`, a C enum).
    fn mi_option_set(option: std::ffi::c_int, value: std::ffi::c_long);
    // mimalloc's C allocation functions (for the parser's C library).
    fn mi_malloc(size: usize) -> *mut std::ffi::c_void;
    fn mi_calloc(n: usize, size: usize) -> *mut std::ffi::c_void;
    fn mi_realloc(p: *mut std::ffi::c_void, size: usize) -> *mut std::ffi::c_void;
    fn mi_free(p: *mut std::ffi::c_void);
    /// mimalloc: usable byte size of a live mimalloc block (0 for null).
    fn mi_usable_size(p: *const std::ffi::c_void) -> usize;
}

/// Tree-sitter `malloc` hook backed by mimalloc and accounted via
/// `mi_usable_size` so birth and death cancel exactly on `Tree` drop.
///
/// # Safety
/// Standard C `malloc(size)` contract; returned non-null blocks must be freed
/// or reallocated through `ts_free` / `ts_realloc`.
unsafe extern "C" fn ts_malloc(size: usize) -> *mut std::ffi::c_void {
    // SAFETY: `mi_malloc` accepts any byte count and returns either null or a
    // live mimalloc block; `mi_usable_size` is valid on any live block.
    unsafe {
        let p = mi_malloc(size);
        if !p.is_null() {
            tlx_base::heap::record_alloc(mi_usable_size(p));
        }
        p
    }
}

/// Tree-sitter `calloc` hook backed by mimalloc and accounted via
/// `mi_usable_size`.
///
/// # Safety
/// Standard C `calloc(n, size)` contract; returned non-null blocks must be
/// freed or reallocated through `ts_free` / `ts_realloc`.
unsafe extern "C" fn ts_calloc(n: usize, size: usize) -> *mut std::ffi::c_void {
    // SAFETY: `mi_calloc` accepts any counts and returns either null or a live
    // zeroed mimalloc block; `mi_usable_size` is valid on any live block.
    unsafe {
        let p = mi_calloc(n, size);
        if !p.is_null() {
            tlx_base::heap::record_alloc(mi_usable_size(p));
        }
        p
    }
}

/// Tree-sitter `realloc` hook backed by mimalloc and accounted via
/// `mi_usable_size`.
///
/// # Safety
/// `p` must be null or a live pointer previously returned by `ts_malloc`,
/// `ts_calloc`, or `ts_realloc`.
unsafe extern "C" fn ts_realloc(p: *mut std::ffi::c_void, size: usize) -> *mut std::ffi::c_void {
    // SAFETY: `p` is null or a live mimalloc pointer per caller contract; read
    // `mi_usable_size(p)` strictly before `mi_realloc` may move or free `p`.
    unsafe {
        let old = if p.is_null() { 0 } else { mi_usable_size(p) };
        let q = mi_realloc(p, size);
        if !q.is_null() {
            tlx_base::heap::record_realloc(old, mi_usable_size(q));
        } else if size == 0 && old > 0 {
            // `mi_realloc(p, 0)` frees `p` even if allocating a zero-sized block fails.
            tlx_base::heap::record_dealloc(old);
        }
        q
    }
}

/// Tree-sitter `free` hook backed by mimalloc and accounted via
/// `mi_usable_size`.
///
/// # Safety
/// `p` must be null or a live pointer previously returned by `ts_malloc`,
/// `ts_calloc`, or `ts_realloc`.
unsafe extern "C" fn ts_free(p: *mut std::ffi::c_void) {
    if !p.is_null() {
        // SAFETY: `p` is a live mimalloc pointer per caller contract; read its
        // usable size strictly before freeing it.
        unsafe {
            let old = mi_usable_size(p);
            mi_free(p);
            tlx_base::heap::record_dealloc(old);
        }
    }
}

/// mimalloc's `mi_option_purge_delay` (stable index in v2 and v3).
const MI_OPTION_PURGE_DELAY: std::ffi::c_int = 15;

/// How long (ms) mimalloc keeps freed memory committed before returning it
/// to the OS (`set_purge_delay`).
const PURGE_DELAY_MS: std::ffi::c_long = 100_000;

/// mimalloc returns freed memory to the OS after 1 s (v3's default); the
/// interpreter frees and reallocates the same memory all the time, and
/// each return costs a decommit and later page faults (MCCheckpointCoordinationFailure:
/// a few % of the instructions, more of the system time). A long delay keeps
/// it; under memory-budget pressure the budget purges explicitly
/// (`purge_allocator`, forced, which ignores the delay). (Not -1, "never
/// purge": that disables the forced purge too.) `MIMALLOC_PURGE_DELAY`
/// decides when set.
fn set_purge_delay() {
    if std::env::var_os("MIMALLOC_PURGE_DELAY").is_none() {
        // SAFETY: mi_option_set has no preconditions (an option is a plain
        // integer read at its next use).
        unsafe { mi_option_set(MI_OPTION_PURGE_DELAY, PURGE_DELAY_MS) }
    }
}

/// The memory budget's purge (`tlx_runtime::mem::purge`).
fn purge_allocator() {
    // SAFETY: mi_collect has no preconditions.
    unsafe { mi_collect(true) }
}

/// Below this memory budget plus `THP_BUDGET_PER_WORKER` per worker,
/// transparent huge pages are off (`set_huge_pages`).
const THP_BUDGET_BASE: usize = 512 << 20;
const THP_BUDGET_PER_WORKER: usize = 64 << 20;

/// Whether the process uses transparent huge pages (Linux; `TLX_THP`: `on`,
/// `off`, or by default by the memory budget). mimalloc asks for them for
/// its arenas, which costs some tens of MiB of resident memory more (about
/// 15-30 MiB with 1 worker, 25-55 MiB with 8, 10-20% on large runs) and
/// saves 1-10% of the time (measured 2026-10): off under an
/// explicit budget of which that baseline would take a noticeable share
/// (starting the pressure stages early), on otherwise. When
/// `MIMALLOC_ALLOW_THP` is set, it decides.
pub(crate) fn set_huge_pages(thp: Option<bool>, maxmem: Option<usize>, workers: usize) {
    let off = huge_pages_off(thp, maxmem, workers);
    #[cfg(target_os = "linux")]
    if off && std::env::var_os("MIMALLOC_ALLOW_THP").is_none() {
        // SAFETY: PR_SET_THP_DISABLE only sets a flag of the process (new
        // page faults are then served with small pages); it touches no
        // memory.
        unsafe { libc::prctl(libc::PR_SET_THP_DISABLE, 1, 0, 0, 0) };
    }
    #[cfg(not(target_os = "linux"))]
    let _ = off;
}

/// `set_huge_pages`'s choice: whether transparent huge pages are off.
fn huge_pages_off(thp: Option<bool>, maxmem: Option<usize>, workers: usize) -> bool {
    let small = maxmem.is_some_and(|m| m < THP_BUDGET_BASE.saturating_add(THP_BUDGET_PER_WORKER.saturating_mul(workers)));
    thp.map_or(small, |on| !on)
}

/// The signal, panic and allocator setup of the process, in the order it
/// needs: the signal dispositions before any other thread exists, the panic
/// hook before the first panic, and mimalloc as the parser's allocator before
/// any parse.
pub(crate) fn init() {
    // A closed stdout (`tlx check Spec.tla | head -3`) ends the process with
    // SIGPIPE instead of panicking on the failed write (the Rust runtime
    // ignores it).
    #[cfg(unix)]
    // SAFETY: setting a signal disposition has no preconditions.
    unsafe {
        libc::signal(libc::SIGPIPE, libc::SIG_DFL);
    }
    // (Blocked before any thread exists: the evaluation, spill IO and
    // compiled-tier threads all inherit the mask.)
    #[cfg(unix)]
    {
        let signals = block_termination_signals();
        spawn_signal_thread(signals);
    }
    install_panic_hook();
    tlx_base::heap::activate_tracking();
    tlx_runtime::mem::set_purge(purge_allocator);
    set_purge_delay();
    // SAFETY: `ts_*` wrap mimalloc's malloc family (aligned as malloc, null
    // only when out of memory, as tree-sitter's default), installed before any
    // parse and before the threads that parse exist.
    unsafe {
        tlx_front::parse::set_allocator(tlx_front::parse::Allocator {
            malloc: ts_malloc,
            calloc: ts_calloc,
            realloc: ts_realloc,
            free: ts_free,
        });
    }
}

/// Report a panic as one clean line: a panic in tlx is an internal error, and
/// the default hook's "note: run with `RUST_BACKTRACE=1`" hint is noise (a
/// Rust backtrace does not help the user; it is only useful to a developer,
/// who can still ask for it with RUST_BACKTRACE).
fn install_panic_hook() {
    std::panic::set_hook(Box::new(|info| {
        let payload = match info.payload().downcast_ref::<&str>() {
            Some(s) => (*s).to_string(),
            None => match info.payload().downcast_ref::<String>() {
                Some(s) => s.clone(),
                None => "<non-string panic payload>".to_string(),
            },
        };
        match info.location() {
            Some(l) => eprintln!("tlx: internal error: {payload} ({l})"),
            None => eprintln!("tlx: internal error: {payload}"),
        }
        if std::env::var_os("RUST_BACKTRACE").is_some_and(|v| v.to_str() != Some("0")) {
            eprint!("{}", std::backtrace::Backtrace::force_capture());
        }
    }));
}

/// Block SIGINT and SIGTERM in this thread. Called before any other thread
/// is spawned, so every thread inherits the mask and the signals are only
/// delivered to the `sigwait` of `spawn_signal_thread` (never to a default
/// disposition). Returns the set to wait for.
#[cfg(unix)]
fn block_termination_signals() -> libc::sigset_t {
    // SAFETY: `sigemptyset`/`sigaddset`/`pthread_sigmask` only touch the set
    // they are given, which is initialized first.
    unsafe {
        let mut set: libc::sigset_t = std::mem::zeroed();
        libc::sigemptyset(&mut set);
        libc::sigaddset(&mut set, libc::SIGINT);
        libc::sigaddset(&mut set, libc::SIGTERM);
        libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut());
        set
    }
}

// Exit ownership is claimed before signal reporting can block on the normal
// writer. Normal termination commits only after reporting and the eval-thread
// join; if sigwait already claimed a signal, that thread owns cleanup and exit.
#[cfg(unix)]
static EXIT_OWNER: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);

/// Commit normal process termination, or let an already claimed signal finish.
pub(crate) fn finish_exit() {
    #[cfg(unix)]
    {
        use std::sync::atomic::Ordering;
        if let Err(signal) = EXIT_OWNER.compare_exchange(0, -1, Ordering::AcqRel, Ordering::Acquire) {
            if signal > 0 {
                // The signal thread calls _exit after reporting and cleanup.
                loop {
                    std::thread::park();
                }
            }
        }
    }
}

/// Wait for SIGINT/SIGTERM on a dedicated thread and, on one, report partial
/// statistics if requested and remove the
/// spill directory this process created (the normal end of a run removes
/// the same directory) and exit with the conventional status (128 +
/// signal). With no spill directory the cleanup is a no-op.
#[cfg(unix)]
fn spawn_signal_thread(set: libc::sigset_t) {
    tlx_base::stack::spawn(std::thread::Builder::new().name("tlx-signals".into()), move || loop {
        let mut sig: libc::c_int = 0;
        // SAFETY: `sigwait` writes the signal number into `sig`.
        if unsafe { libc::sigwait(&set, &mut sig) } == 0 {
            use std::sync::atomic::Ordering;
            if EXIT_OWNER.compare_exchange(0, sig, Ordering::AcqRel, Ordering::Acquire).is_err() {
                // Normal exit has already committed; no report/cleanup is pending.
                return;
            }
            // Darwin sends a pipe-write SIGPIPE to the process, so masking
            // only the writer cannot protect other threads. Once shutdown is
            // claimed, ignore it process-wide until _exit completes cleanup.
            // SAFETY: setting a signal disposition has no preconditions; this
            // path never returns to normal execution or restores SIGPIPE.
            unsafe { libc::signal(libc::SIGPIPE, libc::SIG_IGN) };
            bounded_output(crate::stats::interrupted);
            let kept = tlx_runtime::io::cleanup_dir_on_signal();
            if !kept.is_empty() {
                bounded_output(move || {
                    use std::io::Write;
                    for d in kept {
                        let _ = writeln!(
                            std::io::stderr().lock(),
                            "tlx: the checkpoint in {} is kept; continue the run with -recover {}",
                            d.display(),
                            d.display()
                        );
                    }
                });
            }
            // SAFETY: `_exit` ends the process at once; the cleanup is
            // done and no other thread is relied on.
            unsafe { libc::_exit(128 + sig) };
        }
    })
    .expect("failed to spawn the signal thread");
}

/// Reporting must not hold shutdown hostage to a lock or a full pipe. The
/// helper may remain blocked; _exit ends it after the signal thread cleans up.
#[cfg(unix)]
fn bounded_output(f: impl FnOnce() + Send + 'static) {
    let (done, wait) = std::sync::mpsc::channel();
    let writer = tlx_base::stack::spawn(std::thread::Builder::new().name("tlx-final-output".into()), move || {
        f();
        let _ = done.send(());
    });
    if writer.is_ok() {
        let _ = wait.recv_timeout(std::time::Duration::from_secs(1));
    }
}

/// Used by the exiting evaluation thread. No caller resumes search. Claimed
/// signal shutdown separately ignores SIGPIPE process-wide for Darwin.
pub(crate) fn block_report_sigpipe() {
    #[cfg(unix)]
    // SAFETY: the initialized set is live for each call; pthread_sigmask
    // changes only this thread's mask. The thread exits without restoring it,
    // so a pending write-generated SIGPIPE cannot escape during shutdown.
    unsafe {
        let mut pipes: libc::sigset_t = std::mem::zeroed();
        libc::sigemptyset(&mut pipes);
        libc::sigaddset(&mut pipes, libc::SIGPIPE);
        libc::pthread_sigmask(libc::SIG_BLOCK, &pipes, std::ptr::null_mut());
    }
}

#[cfg(test)]
mod tests {
    use super::{huge_pages_off, ts_calloc, ts_free, ts_malloc, ts_realloc};

    // Test-only mimalloc C entry points from `mimalloc.h` (mimalloc 3.5.3).
    extern "C" {
        fn mi_version() -> std::ffi::c_int;
        fn mi_option_get(option: std::ffi::c_int) -> std::ffi::c_long;
        fn mi_reserve_os_memory_ex(
            size: usize,
            commit: bool,
            allow_large: bool,
            exclusive: bool,
            arena_id: *mut *mut std::ffi::c_void,
        ) -> std::ffi::c_int;
        fn mi_arena_contains(arena_id: *mut std::ffi::c_void, p: *const std::ffi::c_void) -> bool;
        fn mi_heap_new_in_arena(arena_id: *mut std::ffi::c_void) -> *mut std::ffi::c_void;
        fn mi_heap_malloc(heap: *mut std::ffi::c_void, size: usize) -> *mut std::ffi::c_void;
        fn mi_heap_delete(heap: *mut std::ffi::c_void);
    }

    #[test]
    fn huge_pages_off_under_small_budgets() {
        const MIB: usize = 1 << 20;
        // The default budget (none given): on.
        assert!(!huge_pages_off(None, None, 8));
        // 512 MiB + 64 MiB per worker.
        assert!(huge_pages_off(None, Some(128 * MIB), 1));
        assert!(!huge_pages_off(None, Some(576 * MIB), 1));
        assert!(huge_pages_off(None, Some(1023 * MIB), 8));
        assert!(!huge_pages_off(None, Some(1024 * MIB), 8));
        assert!(huge_pages_off(None, Some(4 << 30), 64));
        // TLX_THP decides.
        assert!(!huge_pages_off(Some(true), Some(128 * MIB), 8));
        assert!(huge_pages_off(Some(false), None, 1));
    }

    #[test]
    fn tree_sitter_allocator_hooks_cancel_to_zero() {
        if !std::env::args().any(|a| a == "--exact") {
            let exe = std::env::current_exe().expect("test binary path");
            let st = std::process::Command::new(exe)
                .args(["--exact", "process::tests::tree_sitter_allocator_hooks_cancel_to_zero", "--nocapture"])
                .status()
                .expect("spawn isolated allocator-hook child");
            assert!(st.success(), "isolated allocator-hook child failed: {st}");
            return;
        }
        // Keep `LIVE_HEAP_BYTES` strictly above the `max(0)` clamp despite any
        // unflushed positive TLS slack held by the test harness main thread.
        let anchor = std::hint::black_box(vec![0u8; 1 << 20]);
        tlx_base::heap::flush_current_thread();
        let baseline = tlx_base::heap::live_heap_bytes();
        // SAFETY: paired C allocator calls with live pointers returned by `ts_*`.
        unsafe {
            let a = ts_malloc(64 << 10);
            assert!(!a.is_null());
            let b = ts_calloc(4096, 8);
            assert!(!b.is_null());
            tlx_base::heap::flush_current_thread();
            assert!(tlx_base::heap::live_heap_bytes() >= baseline + (96 << 10));

            let a_big = ts_realloc(a, 512 << 10);
            assert!(!a_big.is_null());
            tlx_base::heap::flush_current_thread();
            assert!(tlx_base::heap::live_heap_bytes() >= baseline + (544 << 10));

            let a_small = ts_realloc(a_big, 4096);
            assert!(!a_small.is_null());
            let c = ts_realloc(std::ptr::null_mut(), 16 << 10);
            assert!(!c.is_null());
            let c_zero = ts_realloc(c, 0);
            ts_free(c_zero);
            ts_free(a_small);
            ts_free(b);
            ts_free(std::ptr::null_mut());
        }
        tlx_base::heap::flush_current_thread();
        assert_eq!(tlx_base::heap::live_heap_bytes(), baseline);
        drop(std::hint::black_box(anchor));
    }

    #[test]
    fn mimalloc_supports_16gib_arenas_and_purge_delay_option() {
        if !std::env::args().any(|a| a == "--exact") {
            let exe = std::env::current_exe().expect("test binary path");
            let st = std::process::Command::new(exe)
                .args(["--exact", "process::tests::mimalloc_supports_16gib_arenas_and_purge_delay_option", "--nocapture"])
                .env_remove("MIMALLOC_PURGE_DELAY")
                .status()
                .expect("spawn isolated mimalloc child");
            assert!(st.success(), "isolated mimalloc child failed: {st}");
            return;
        }
        // SAFETY: `mi_version` is a pure query with no preconditions.
        assert!(unsafe { mi_version() } >= 30400, "expected mimalloc >= 3.4.0");
        super::set_purge_delay();
        // SAFETY: `MI_OPTION_PURGE_DELAY` is a valid option index in the linked
        // mimalloc library and `mi_option_get` is a plain query.
        assert_eq!(unsafe { mi_option_get(super::MI_OPTION_PURGE_DELAY) }, super::PURGE_DELAY_MS);
        let mut tiny_arena: *mut std::ffi::c_void = std::ptr::null_mut();
        // SAFETY: `mi_reserve_os_memory_ex` accepts any size and writes only
        // the out-parameter on success.
        let tiny_rc = unsafe { mi_reserve_os_memory_ex(4096, false, false, true, &mut tiny_arena) };
        assert_ne!(tiny_rc, 0, "sub-minimum arena reservation must fail, got arena {tiny_arena:?}");
        #[cfg(all(unix, target_pointer_width = "64"))]
        {
            // 16 GiB = 262,144 64-KiB slices: the exact arena size rejected by
            // mimalloc 3.3.2's `info_slices >= MI_ARENA_MAX_CHUNK_OBJ_SLICES`.
            let mut arena16: *mut std::ffi::c_void = std::ptr::null_mut();
            // SAFETY: uncommitted (`commit = false`) reservation maps PROT_NONE
            // virtual space and commits only mimalloc's slice-bitmap header;
            // `arena16` is a valid out-parameter.
            let rc16 = unsafe { mi_reserve_os_memory_ex(16usize << 30, false, false, true, &mut arena16) };
            assert_eq!(rc16, 0, "16 GiB exclusive arena reservation failed");
            assert!(!arena16.is_null());
            // SAFETY: `arena16` is a live exclusive arena reserved above.
            let heap = unsafe { mi_heap_new_in_arena(arena16) };
            assert!(!heap.is_null(), "exclusive heap creation in 16 GiB arena failed");
            for size in [1000usize, 64 << 10] {
                // SAFETY: `heap` is a live exclusive heap from above; any size
                // is accepted.
                let p = unsafe { mi_heap_malloc(heap, size) };
                assert!(!p.is_null(), "allocation of {size} bytes in 16 GiB arena failed");
                // SAFETY: `p` is a live allocation of `size` bytes from `heap`,
                // so writing `size` bytes stays within its bounds.
                unsafe { std::ptr::write_bytes(p.cast::<u8>(), 0xa5, size) };
                // SAFETY: `arena16` and `p` are a live arena id and a live
                // pointer returned from that arena.
                assert!(unsafe { mi_arena_contains(arena16, p) });
                // SAFETY: `p` is a live block returned by `mi_heap_malloc`.
                unsafe { super::mi_free(p) };
            }
            // SAFETY: `heap` is a live exclusive heap created above.
            unsafe { mi_heap_delete(heap) };

            // 24 GiB > 16 GiB exercises the multi-subarena split of
            // `mi_manage_os_memory_ex2`.
            let mut arena24: *mut std::ffi::c_void = std::ptr::null_mut();
            // SAFETY: uncommitted exclusive reservation as above; 24 GiB is
            // split into 16 GiB + 8 GiB sub-arenas without touching physical
            // RSS.
            let rc24 = unsafe { mi_reserve_os_memory_ex(24usize << 30, false, false, true, &mut arena24) };
            assert_eq!(rc24, 0, "24 GiB exclusive arena reservation failed");
            assert!(!arena24.is_null());
        }
    }
}
