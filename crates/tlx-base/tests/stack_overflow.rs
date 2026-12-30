//! Run a real, unguarded overflow in a separate process: the handler must
//! terminate without unwinding, so this cannot run inside the unit harness.
#[cfg(any(target_os = "macos", target_os = "linux", target_os = "android"))]
fn main() {
    use std::os::unix::process::ExitStatusExt;
    #[inline(never)]
    fn recurse(n: usize) -> usize {
        let pad = std::hint::black_box([n; 128]);
        if std::hint::black_box(n) == usize::MAX {
            return 0;
        }
        recurse(n + 1).wrapping_add(std::hint::black_box(pad)[3])
    }

    if let Some(mode) = std::env::args().nth(1).filter(|a| !a.starts_with('-')) {
        // Avoid core files from the intentional default-signal deaths.
        // SAFETY: the initialized limit is readable for this call, which
        // changes only this isolated child process's core-dump resource limit.
        unsafe {
            let limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
            libc::setrlimit(libc::RLIMIT_CORE, &limit);
        }
        match mode.as_str() {
            "main" => {
                tlx_base::stack::install_current().unwrap();
                std::hint::black_box(recurse(0));
            }
            "eval" => {
                tlx_base::stack::run_on_big_stack(256 << 10, || std::hint::black_box(recurse(0)));
            }
            "scoped" => std::thread::scope(|scope| {
                tlx_base::stack::spawn_default(scope, || std::hint::black_box(recurse(0))).join().unwrap();
            }),
            "native-build" => {
                tlx_base::stack::spawn(std::thread::Builder::new().name("tlx-cc".into()).stack_size(256 << 10), || {
                    std::hint::black_box(recurse(0))
                })
                .unwrap()
                .join()
                .unwrap();
            }
            "parallel" => {
                let barrier = std::sync::Barrier::new(8);
                std::thread::scope(|scope| {
                    for id in 0..8 {
                        let barrier = &barrier;
                        tlx_base::stack::spawn_default(scope, move || {
                            barrier.wait();
                            if id == 7 {
                                std::hint::black_box(recurse(0));
                            }
                        });
                    }
                });
            }
            "segv" | "bus" | "unrelated" => {
                // SAFETY: this isolated fatal child owns any mapping below;
                // raise targets its own thread. The unrelated mode deliberately
                // violates the writable-address precondition of write_volatile
                // to provoke a protected-page OS fault. This negative fixture
                // is not a sound Rust access or a Miri target; only the isolated
                // child's signal death is observed, never continued execution.
                tlx_base::stack::run_on_big_stack(256 << 10, move || unsafe {
                    if mode == "unrelated" {
                        // A real protected-memory fault away from this
                        // thread's guard must retain SIGSEGV/SIGBUS death.
                        let mapping = libc::mmap(std::ptr::null_mut(), 16384, libc::PROT_NONE, libc::MAP_PRIVATE | libc::MAP_ANON, -1, 0);
                        assert_ne!(mapping, libc::MAP_FAILED);
                        std::ptr::write_volatile(mapping.cast::<u8>(), 1);
                    } else {
                        libc::raise(if mode == "segv" { libc::SIGSEGV } else { libc::SIGBUS });
                    }
                });
            }
            "exit-signal" => {
                run_exit_signal_regression();
                return;
            }
            _ => panic!("unknown child mode: {mode}"),
        }
        panic!("fatal child returned");
    }
    for mode in ["main", "eval", "scoped", "native-build", "parallel", "segv", "bus", "unrelated", "exit-signal"] {
        let result = std::process::Command::new(std::env::current_exe().unwrap()).arg(mode).output().unwrap();
        let stderr = String::from_utf8(result.stderr).unwrap();
        if mode == "exit-signal" {
            assert!(
                result.status.success(),
                "{mode}: expected exit 0, got status={:?} signal={:?} stderr={stderr}",
                result.status.code(),
                result.status.signal()
            );
        } else if matches!(mode, "segv" | "bus" | "unrelated") {
            let signal = result.status.signal().expect("unrelated fault must die by signal");
            if mode == "unrelated" {
                assert!(matches!(signal, libc::SIGSEGV | libc::SIGBUS), "{mode}: {signal}");
            } else {
                assert_eq!(signal, if mode == "segv" { libc::SIGSEGV } else { libc::SIGBUS });
            }
            assert!(!stderr.contains(tlx_base::stack::OVERFLOW_MESSAGE), "{mode}: {stderr}");
        } else {
            assert_eq!(result.status.code(), Some(tlx_base::stack::OVERFLOW_EXIT.into()), "{mode}: {stderr}");
            assert_eq!(stderr, format!("Error: {}\n", tlx_base::stack::OVERFLOW_MESSAGE), "{mode}");
        }
        println!("{mode}: passed");
    }
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "android")))]
fn main() {}

/// Late-teardown pthread TSD probe (and Linux/Android `SA_ONSTACK` signal
/// probe) shared by the `exit-signal` child mode.
#[cfg(any(target_os = "macos", target_os = "linux", target_os = "android"))]
mod exit_probe {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::OnceLock;

    static PROBES_COMPLETED: AtomicUsize = AtomicUsize::new(0);
    static ACTIVE_STACK_ERRORS: AtomicUsize = AtomicUsize::new(0);
    static CHECK_KEY: OnceLock<libc::pthread_key_t> = OnceLock::new();
    #[cfg(any(target_os = "linux", target_os = "android"))]
    static SIGUSR1_DELIVERED: AtomicUsize = AtomicUsize::new(0);
    #[cfg(any(target_os = "linux", target_os = "android"))]
    static SIGNAL_ERRORS: AtomicUsize = AtomicUsize::new(0);

    /// # Safety
    /// Invoked only by the OS as the `SIGUSR1` handler in this isolated test
    /// child; executes only a lock-free atomic increment.
    #[cfg(any(target_os = "linux", target_os = "android"))]
    unsafe extern "C" fn on_usr1(_sig: libc::c_int) {
        SIGUSR1_DELIVERED.fetch_add(1, Ordering::Relaxed);
    }

    /// # Safety
    /// Invoked only by pthread TSD teardown for `CHECK_KEY` with a non-null
    /// pass count encoded as a pointer value; `CHECK_KEY` is initialized before
    /// any thread arms this destructor.
    unsafe extern "C" fn on_thread_exit(value: *mut libc::c_void) {
        // Defer once via pthread_setspecific so this destructor runs on a
        // later TSD pass, strictly after both std's stack_overflow::Handler
        // drop and Rust thread_local! destructors on Linux and macOS.
        let remaining = value as usize;
        if remaining > 1 {
            let key = *CHECK_KEY.get().unwrap();
            // SAFETY: key was created by pthread_key_create and lives for this
            // process; remaining - 1 is a non-null pass counter.
            unsafe {
                libc::pthread_setspecific(key, (remaining - 1) as *mut libc::c_void);
            }
            return;
        }
        // SAFETY: querying this exiting thread's alternate signal stack (and on
        // Linux/Android, raising SIGUSR1 with our live SA_ONSTACK handler).
        unsafe {
            let mut st: libc::stack_t = std::mem::zeroed();
            if libc::sigaltstack(std::ptr::null(), &mut st) != 0 || (st.ss_flags & libc::SS_DISABLE) == 0 {
                ACTIVE_STACK_ERRORS.fetch_add(1, Ordering::Relaxed);
            }
            PROBES_COMPLETED.fetch_add(1, Ordering::Relaxed);
            // Darwin disables thread signals before running TSD destructors so
            // raise() fails with ESRCH there; on Linux/Android, delivering an
            // SA_ONSTACK signal faults with SIGSEGV if an unmapped stack stayed
            // registered.
            #[cfg(any(target_os = "linux", target_os = "android"))]
            if libc::raise(libc::SIGUSR1) != 0 {
                SIGNAL_ERRORS.fetch_add(1, Ordering::Relaxed);
            }
        }
    }

    pub(super) fn install() -> libc::pthread_key_t {
        // SAFETY: install a live SA_ONSTACK SIGUSR1 handler (Linux/Android) and
        // create a process-lifetime pthread TSD key in this isolated test child.
        let key = unsafe {
            #[cfg(any(target_os = "linux", target_os = "android"))]
            {
                let mut action: libc::sigaction = std::mem::zeroed();
                libc::sigemptyset(&mut action.sa_mask);
                action.sa_flags = libc::SA_ONSTACK;
                action.sa_sigaction = on_usr1 as *const () as libc::sighandler_t;
                assert_eq!(libc::sigaction(libc::SIGUSR1, &action, std::ptr::null_mut()), 0);
            }
            let mut key: libc::pthread_key_t = 0;
            assert_eq!(libc::pthread_key_create(&mut key, Some(on_thread_exit)), 0);
            key
        };
        CHECK_KEY.set(key).unwrap();
        key
    }

    pub(super) fn arm(key: libc::pthread_key_t) {
        // SAFETY: key is valid for this process; 2 is a non-null pass count.
        assert_eq!(unsafe { libc::pthread_setspecific(key, 2usize as *mut libc::c_void) }, 0);
    }

    pub(super) fn assert_passed(expected: usize) {
        assert_eq!(PROBES_COMPLETED.load(Ordering::Relaxed), expected, "every exiting thread must run the late TSD probe");
        assert_eq!(ACTIVE_STACK_ERRORS.load(Ordering::Relaxed), 0, "exiting thread left an alternate stack enabled");
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            assert_eq!(SIGNAL_ERRORS.load(Ordering::Relaxed), 0, "raise(SIGUSR1) failed during late thread teardown");
            assert_eq!(SIGUSR1_DELIVERED.load(Ordering::Relaxed), expected, "every exiting thread must deliver SA_ONSTACK SIGUSR1 cleanly");
        }
    }
}

/// Verify that dropping an `OverflowGuard` while a foreign alternate stack sits
/// on top leaves the foreign stack intact.
#[cfg(any(target_os = "macos", target_os = "linux", target_os = "android"))]
fn assert_foreign_stack_preserved_on_guard_drop() {
    const FOREIGN_SIZE: usize = 64 << 10;
    // SAFETY: this test thread owns `foreign_map` until after disabling
    // sigaltstack below; all calls run on this thread outside a handler.
    unsafe {
        let foreign_map =
            libc::mmap(std::ptr::null_mut(), FOREIGN_SIZE, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANON, -1, 0);
        assert_ne!(foreign_map, libc::MAP_FAILED);
        let foreign = libc::stack_t { ss_sp: foreign_map, ss_size: FOREIGN_SIZE, ss_flags: 0 };
        let guard = tlx_base::stack::install_guard().unwrap();
        assert_eq!(libc::sigaltstack(&foreign, std::ptr::null_mut()), 0);
        drop(guard);
        let mut cur: libc::stack_t = std::mem::zeroed();
        assert_eq!(libc::sigaltstack(std::ptr::null(), &mut cur), 0);
        assert_eq!(cur.ss_flags & libc::SS_DISABLE, 0);
        assert_eq!(cur.ss_sp, foreign_map);
        assert_eq!(cur.ss_size, FOREIGN_SIZE);
        let disabled = libc::stack_t { ss_sp: std::ptr::null_mut(), ss_size: FOREIGN_SIZE, ss_flags: libc::SS_DISABLE };
        assert_eq!(libc::sigaltstack(&disabled, std::ptr::null_mut()), 0);
        assert_eq!(libc::munmap(foreign_map, FOREIGN_SIZE), 0);
    }
}

/// Verify that exiting threads never leave a stale or unmapped alternate signal
/// stack registered during late thread teardown (and on Linux/Android, that an
/// SA_ONSTACK signal delivered during late teardown succeeds without SIGSEGV).
#[cfg(any(target_os = "macos", target_os = "linux", target_os = "android"))]
fn run_exit_signal_regression() {
    let key = exit_probe::install();

    // 1. tlx_base::stack::spawn (normal return)
    tlx_base::stack::spawn(std::thread::Builder::new().stack_size(256 << 10), move || {
        exit_probe::arm(key);
    })
    .unwrap()
    .join()
    .unwrap();

    // 2. tlx_base::stack::spawn (unwinding panic)
    let panicked = tlx_base::stack::spawn(std::thread::Builder::new().stack_size(256 << 10), move || {
        exit_probe::arm(key);
        panic!("expected unwind");
    })
    .unwrap()
    .join();
    assert!(panicked.is_err());

    // 3. tlx_base::stack::spawn_default
    std::thread::scope(|scope| {
        tlx_base::stack::spawn_default(scope, move || {
            exit_probe::arm(key);
        })
        .join()
        .unwrap();
    });

    // 4. tlx_base::stack::run_on_big_stack
    tlx_base::stack::run_on_big_stack(256 << 10, move || {
        exit_probe::arm(key);
    });

    // 5. Direct install_current() on a plain std::thread (TLS teardown path)
    std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(move || {
            exit_probe::arm(key);
            tlx_base::stack::install_current().unwrap();
        })
        .unwrap()
        .join()
        .unwrap();

    // 6. Foreign alternate stack installed on top of OverflowGuard stays intact
    // when the guard drops out of order.
    std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(move || {
            assert_foreign_stack_preserved_on_guard_drop();
            exit_probe::arm(key);
        })
        .unwrap()
        .join()
        .unwrap();

    exit_probe::assert_passed(6);
}
