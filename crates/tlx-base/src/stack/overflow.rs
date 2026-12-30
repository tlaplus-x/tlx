//! Fatal stack-fault reporting. All OS queries, mapping and registration
//! happen before work starts, never in the signal handler.

use std::cell::RefCell;
use std::io;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::OnceLock;

// Do not use Rust TLS in the handler: even a const TLS access can enter the
// dynamic loader on macOS. Instead identify the current thread by the local
// handler frame's address on its unique alternate stack. All records live
// forever and contain only lock-free native-word atomics; slots are reused
// after a thread restores its old alternate stack. Refuse excess threads
// loudly rather than silently leaving them unprotected.
struct Record {
    alt_lo: AtomicUsize,
    alt_hi: AtomicUsize,
    guard_lo: AtomicUsize,
    guard_hi: AtomicUsize,
}

static RECORDS: [Record; 4096] = [const {
    Record { alt_lo: AtomicUsize::new(0), alt_hi: AtomicUsize::new(0), guard_lo: AtomicUsize::new(0), guard_hi: AtomicUsize::new(0) }
}; 4096];

const ALT_SIZE: usize = 64 << 10;

struct Registration {
    slot: &'static Record,
    old: libc::stack_t,
    alt_sp: *mut libc::c_void,
    mapping: *mut libc::c_void,
    size: usize,
    torn_down: bool,
}

fn disabled_stack() -> libc::stack_t {
    // macOS requires at least MINSIGSTKSZ even when disabling an alternate
    // stack (POSIX says ss_size is ignored in that case).
    libc::stack_t { ss_sp: std::ptr::null_mut(), ss_size: ALT_SIZE, ss_flags: libc::SS_DISABLE }
}

impl Registration {
    /// Tear down this thread's alternate stack registration.
    ///
    /// When `restore_old` is true (scoped uninstall while the caller's frame
    /// and its previous alternate stack are still live), restores `self.old`
    /// if our stack is still active. When `restore_old` is false (TLS teardown
    /// at thread exit, after outer frames such as `std`'s stack-overflow
    /// handler may already have disabled and unmapped `self.old`), disables
    /// the alternate stack instead of restoring `self.old`.
    fn teardown(&mut self, restore_old: bool) {
        if self.torn_down {
            return;
        }
        self.torn_down = true;
        // SAFETY: this registration owns `self.mapping`, runs on its creating
        // thread, and queries the thread's current alternate stack before
        // deciding whether to change it or unmap `self.mapping`.
        unsafe {
            let mut current: libc::stack_t = std::mem::zeroed();
            if libc::sigaltstack(std::ptr::null(), &mut current) != 0 {
                // Cannot observe the current stack: retain mapping and slot.
                return;
            }
            if current.ss_flags & libc::SS_ONSTACK != 0 {
                // Never modify or unmap while executing on an alternate stack.
                return;
            }
            if current.ss_flags & libc::SS_DISABLE != 0 {
                // Already disabled (for example, by std's thread-exit handler
                // before TLS destructors run). Do not re-enable `self.old`,
                // which may already be unmapped; our mapping is inactive and
                // safe to release.
                self.slot.alt_lo.store(0, Ordering::Release);
                libc::munmap(self.mapping, self.size);
                return;
            }
            if current.ss_sp == self.alt_sp && current.ss_size == ALT_SIZE {
                let target = if restore_old { self.old } else { disabled_stack() };
                if libc::sigaltstack(&target, std::ptr::null_mut()) == 0 {
                    self.slot.alt_lo.store(0, Ordering::Release);
                    libc::munmap(self.mapping, self.size);
                }
                // If sigaltstack fails, retain the mapping and slot: freeing an
                // active signal stack would be unsafe.
            }
            // Otherwise, another enabled alternate stack sits on top of ours:
            // leave it intact and retain our mapping and slot in case that
            // stack's owner later restores ours.
        }
    }
}

impl Drop for Registration {
    fn drop(&mut self) {
        self.teardown(false);
    }
}

thread_local! {
    static REGISTRATION: RefCell<Option<Registration>> = const { RefCell::new(None) };
}

#[cfg(miri)]
pub(super) fn install() -> io::Result<bool> {
    // Miri cannot emulate the alternate signal stack, `sigaction` or `mmap`;
    // the fallback is exercised by the native tests (docs/unsafe-audit.md).
    Ok(false)
}

#[cfg(miri)]
pub(super) fn uninstall() {}

#[cfg(not(miri))]
pub(super) fn install() -> io::Result<bool> {
    REGISTRATION.with(|registration| {
        let mut registration = registration.borrow_mut();
        if registration.is_some() {
            return Ok(false);
        }
        // SAFETY: queries of this thread's stack and the process page size.
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if page <= 0 {
            return Err(io::Error::last_os_error());
        }
        let page = page as usize;
        let (lo, _) = super::bounds().ok_or_else(|| io::Error::other("cannot query stack bounds"))?;
        let (guard_lo, guard_hi) = guard(lo, page)?;
        let slot = RECORDS
            .iter()
            .find(|r| r.alt_lo.compare_exchange(0, usize::MAX, Ordering::Acquire, Ordering::Relaxed).is_ok())
            .ok_or_else(|| io::Error::other("too many threads for stack-overflow fallback"))?;
        // SAFETY: anonymous private mapping with a positive page-multiple
        // length and no backing descriptor. Check MAP_FAILED before use;
        // the registration owns this mapping until successful stack restore.
        let mapping = unsafe {
            libc::mmap(std::ptr::null_mut(), ALT_SIZE + page, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANON, -1, 0)
        };
        if mapping == libc::MAP_FAILED {
            slot.alt_lo.store(0, Ordering::Release);
            return Err(io::Error::last_os_error());
        }
        // SAFETY: the page-aligned mapping spans ALT_SIZE + page bytes;
        // mprotect covers only its first page. The remaining live writable
        // bytes form this thread's stack. Zeroed stack_t is a valid output
        // object, and sigaltstack copies alt/old without retaining references.
        unsafe {
            let mut old: libc::stack_t = std::mem::zeroed();
            let alt_sp = mapping.cast::<u8>().add(page).cast();
            let alt = libc::stack_t { ss_sp: alt_sp, ss_size: ALT_SIZE, ss_flags: 0 };
            if libc::mprotect(mapping, page, libc::PROT_NONE) != 0 || libc::sigaltstack(&alt, &mut old) != 0 {
                let error = io::Error::last_os_error();
                slot.alt_lo.store(0, Ordering::Release);
                libc::munmap(mapping, ALT_SIZE + page);
                return Err(error);
            }
            if old.ss_flags & libc::SS_DISABLE != 0 {
                old = disabled_stack();
            }
            let lo = alt_sp as usize;
            slot.alt_hi.store(lo + ALT_SIZE, Ordering::Relaxed);
            slot.guard_lo.store(guard_lo, Ordering::Relaxed);
            slot.guard_hi.store(guard_hi, Ordering::Relaxed);
            slot.alt_lo.store(lo, Ordering::Release);
            *registration = Some(Registration { slot, old, alt_sp, mapping, size: ALT_SIZE + page, torn_down: false });
        }
        static HANDLERS: OnceLock<Result<(), i32>> = OnceLock::new();
        let result = HANDLERS.get_or_init(install_handlers).map_err(io::Error::from_raw_os_error);
        if result.is_err() {
            if let Some(mut reg) = registration.take() {
                reg.teardown(true);
            }
        }
        result.map(|()| true)
    })
}

#[cfg(not(miri))]
pub(super) fn uninstall() {
    let reg = REGISTRATION.try_with(|registration| registration.borrow_mut().take()).ok().flatten();
    if let Some(mut reg) = reg {
        reg.teardown(true);
    }
}

#[cfg(target_os = "macos")]
fn guard(lo: usize, page: usize) -> io::Result<(usize, usize)> {
    // Rust protects the first stack page of the main thread at startup;
    // pthread-created stacks have the OS guard immediately below the base.
    // SAFETY: plain query about the calling thread.
    Ok(if unsafe { libc::pthread_main_np() } != 0 { (lo, lo + page) } else { (lo - page, lo) })
}

#[cfg(any(target_os = "linux", target_os = "android"))]
fn guard(lo: usize, page: usize) -> io::Result<(usize, usize)> {
    // SAFETY: initialize/query/destroy attributes of the calling thread.
    unsafe {
        let mut attr = std::mem::zeroed();
        let code = libc::pthread_getattr_np(libc::pthread_self(), &mut attr);
        if code != 0 {
            return Err(io::Error::from_raw_os_error(code));
        }
        let mut size = 0;
        let code = libc::pthread_attr_getguardsize(&attr, &mut size);
        libc::pthread_attr_destroy(&mut attr);
        if code != 0 {
            return Err(io::Error::from_raw_os_error(code));
        }
        // A zero-sized main-thread guard is the kernel's stack limit. musl
        // and modern glibc guards are below the base; glibc < 2.27 included
        // the guard inside the reported stack. Like std's overflow handler,
        // accept both glibc conventions, but never a null/synthetic fault.
        let hi = if cfg!(target_env = "gnu") && size > 0 { lo + size } else { lo };
        let size = size.max(page);
        Ok((lo.saturating_sub(size), hi))
    }
}

fn install_handlers() -> Result<(), i32> {
    // SAFETY: initialized sigaction with a matching SA_SIGINFO C callback;
    // sigemptyset initializes its mask. The kernel copies the struct, and
    // the callback code and atomic registry live for the entire process.
    unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        libc::sigemptyset(&mut action.sa_mask);
        action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
        action.sa_sigaction = handler as *const () as libc::sighandler_t;
        for sig in [libc::SIGSEGV, libc::SIGBUS] {
            if libc::sigaction(sig, &action, std::ptr::null_mut()) != 0 {
                return Err(io::Error::last_os_error().raw_os_error().unwrap_or(libc::EINVAL));
            }
        }
    }
    Ok(())
}

/// # Safety
/// Only the kernel invokes this SA_SIGINFO callback for SIGSEGV/SIGBUS;
/// info is aligned, initialized and readable for this invocation. No Rust
/// allocation, TLS, locking, formatting or unwinding is allowed here.
unsafe extern "C" fn handler(sig: libc::c_int, info: *mut libc::siginfo_t, _: *mut libc::c_void) {
    let marker = 0u8;
    let sp = std::ptr::addr_of!(marker) as usize;
    // SAFETY: the kernel passes a valid siginfo for our SA_SIGINFO handler.
    let fault = unsafe { (*info).si_addr() as usize };
    // SAFETY: the same live siginfo contains the initialized signal code.
    if fault != 0 && unsafe { (*info).si_code } > 0 {
        for record in &RECORDS {
            let lo = record.alt_lo.load(Ordering::Acquire);
            if lo != 0 && lo != usize::MAX && sp >= lo && sp < record.alt_hi.load(Ordering::Relaxed) {
                if fault >= record.guard_lo.load(Ordering::Relaxed) && fault < record.guard_hi.load(Ordering::Relaxed) {
                    // SAFETY: static byte strings, no allocation, TLS,
                    // formatting, locking, unwinding or Rust IO. Only the
                    // async-signal-safe write and _exit syscalls are used.
                    unsafe {
                        write_all(b"Error: ");
                        write_all(super::OVERFLOW_MESSAGE.as_bytes());
                        write_all(b"\n");
                        libc::_exit(super::OVERFLOW_EXIT.into());
                    }
                }
                break;
            }
        }
    }
    // Unrelated faults retain the default signal death (including a core
    // dump where enabled). sigaction and raise are async-signal-safe; raise
    // also handles synthetic signals which would not fault again on return.
    // SAFETY: sig is one of our registered signals; the initialized local
    // action is copied by sigaction. Neither syscall unwinds into Rust.
    unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = libc::SIG_DFL;
        libc::sigaction(sig, &action, std::ptr::null_mut());
        libc::raise(sig);
    }
}

/// # Safety
/// Called only with live static diagnostic bytes from the signal handler;
/// must remain allocation-, TLS-, lock- and panic-free even on write failure.
unsafe fn write_all(mut bytes: &[u8]) {
    while !bytes.is_empty() {
        // SAFETY: bytes is a live static string. Avoid errno/TLS on failure;
        // error reporting is best effort, termination must still happen.
        let n = unsafe { libc::write(libc::STDERR_FILENO, bytes.as_ptr().cast(), bytes.len()) };
        if n <= 0 {
            break;
        }
        bytes = &bytes[n as usize..];
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn query_altstack() -> libc::stack_t {
        // SAFETY: querying only this thread's alternate signal stack into an
        // initialized local stack_t.
        unsafe {
            let mut st: libc::stack_t = std::mem::zeroed();
            assert_eq!(libc::sigaltstack(std::ptr::null(), &mut st), 0);
            st
        }
    }

    #[test]
    fn restores_alternate_stack_and_reuses_registration_slots() {
        // More registrations than the entire registry can hold: sequential
        // work must release slots, including when a thread initially has no
        // alternate stack. Each installation is also idempotent.
        // SAFETY: query/change only this test thread's alternate stack,
        // outside a handler. All stack_t objects are initialized and live;
        // old's original backing stack is retained until restored below.
        unsafe {
            let old = query_altstack();
            let disabled = disabled_stack();
            for _ in 0..=RECORDS.len() {
                assert_eq!(libc::sigaltstack(&disabled, std::ptr::null_mut()), 0);
                assert!(install().unwrap());
                assert!(!install().unwrap());
                uninstall();
                let restored = query_altstack();
                assert_ne!(restored.ss_flags & libc::SS_DISABLE, 0);
            }
            assert_eq!(libc::sigaltstack(&old, std::ptr::null_mut()), 0);
        }
    }

    #[test]
    fn scoped_guard_restores_live_previous_alternate_stack() {
        // SAFETY: this test thread owns `prev_map` until after restoring `saved`
        // below; all sigaltstack calls run on this thread outside a handler.
        unsafe {
            let saved = query_altstack();
            let prev_map =
                libc::mmap(std::ptr::null_mut(), ALT_SIZE, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANON, -1, 0);
            assert_ne!(prev_map, libc::MAP_FAILED);
            let prev = libc::stack_t { ss_sp: prev_map, ss_size: ALT_SIZE, ss_flags: 0 };
            assert_eq!(libc::sigaltstack(&prev, std::ptr::null_mut()), 0);

            {
                let _outer = super::super::install_guard().unwrap();
                let during = query_altstack();
                assert_eq!(during.ss_flags & libc::SS_DISABLE, 0);
                assert_ne!(during.ss_sp, prev_map);
                {
                    // Nested guard/current install is a no-op and must not
                    // tear down the outer registration early.
                    let _inner = super::super::install_guard().unwrap();
                    super::super::install_current().unwrap();
                }
                let still_ours = query_altstack();
                assert_eq!(still_ours.ss_sp, during.ss_sp);
                assert_eq!(still_ours.ss_size, ALT_SIZE);
            }

            let after = query_altstack();
            assert_eq!(after.ss_flags & libc::SS_DISABLE, 0);
            assert_eq!(after.ss_sp, prev_map);
            assert_eq!(after.ss_size, ALT_SIZE);

            assert_eq!(libc::sigaltstack(&saved, std::ptr::null_mut()), 0);
            assert_eq!(libc::munmap(prev_map, ALT_SIZE), 0);
        }
    }

    #[test]
    fn teardown_after_external_disable_does_not_reenable_old_stack() {
        // Simulates std's thread-exit Handler::drop(): the previous stack is
        // disabled and unmapped before Registration teardown runs. Repeating
        // beyond `RECORDS.len()` proves slots are released without racing
        // against parallel test threads.
        // SAFETY: this test thread owns `prev_map` and unmaps it only after
        // disabling sigaltstack; `saved` remains live throughout.
        unsafe {
            let saved = query_altstack();
            let disabled = disabled_stack();
            for i in 0..=RECORDS.len() {
                let prev_map = if i == 0 {
                    let m = libc::mmap(
                        std::ptr::null_mut(),
                        ALT_SIZE,
                        libc::PROT_READ | libc::PROT_WRITE,
                        libc::MAP_PRIVATE | libc::MAP_ANON,
                        -1,
                        0,
                    );
                    assert_ne!(m, libc::MAP_FAILED);
                    let prev = libc::stack_t { ss_sp: m, ss_size: ALT_SIZE, ss_flags: 0 };
                    assert_eq!(libc::sigaltstack(&prev, std::ptr::null_mut()), 0);
                    Some(m)
                } else {
                    None
                };

                assert!(install().unwrap());
                assert_eq!(libc::sigaltstack(&disabled, std::ptr::null_mut()), 0);
                if let Some(m) = prev_map {
                    assert_eq!(libc::munmap(m, ALT_SIZE), 0);
                }

                // Drop Registration (TLS teardown path): must keep SS_DISABLE
                // and release the slot instead of re-registering `old`.
                REGISTRATION.with(|r| r.borrow_mut().take());

                let after = query_altstack();
                assert_ne!(after.ss_flags & libc::SS_DISABLE, 0);
            }
            assert_eq!(libc::sigaltstack(&saved, std::ptr::null_mut()), 0);
        }
    }

    #[test]
    fn tls_teardown_disables_active_stack_instead_of_restoring_old() {
        // Even if an outer owner unmapped `old` without disabling sigaltstack,
        // TLS teardown (`Drop`) disables sigaltstack rather than restoring
        // `old`, and releases the registration slot.
        // SAFETY: this test thread owns `prev_map` and `dummy_map`; `prev_map`
        // is unmapped while our registration's stack is active, `dummy_map`
        // stays mapped until restored, and `saved` remains live throughout.
        unsafe {
            let saved = query_altstack();
            let dummy_map =
                libc::mmap(std::ptr::null_mut(), ALT_SIZE, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANON, -1, 0);
            assert_ne!(dummy_map, libc::MAP_FAILED);
            let dummy = libc::stack_t { ss_sp: dummy_map, ss_size: ALT_SIZE, ss_flags: 0 };

            for i in 0..=RECORDS.len() {
                let unmap_prev = if i == 0 {
                    let m = libc::mmap(
                        std::ptr::null_mut(),
                        ALT_SIZE,
                        libc::PROT_READ | libc::PROT_WRITE,
                        libc::MAP_PRIVATE | libc::MAP_ANON,
                        -1,
                        0,
                    );
                    assert_ne!(m, libc::MAP_FAILED);
                    let prev = libc::stack_t { ss_sp: m, ss_size: ALT_SIZE, ss_flags: 0 };
                    assert_eq!(libc::sigaltstack(&prev, std::ptr::null_mut()), 0);
                    Some(m)
                } else {
                    assert_eq!(libc::sigaltstack(&dummy, std::ptr::null_mut()), 0);
                    None
                };

                assert!(install().unwrap());
                if let Some(m) = unmap_prev {
                    assert_eq!(libc::munmap(m, ALT_SIZE), 0);
                }

                REGISTRATION.with(|r| r.borrow_mut().take());

                let after = query_altstack();
                assert_ne!(after.ss_flags & libc::SS_DISABLE, 0);
            }

            assert_eq!(libc::sigaltstack(&saved, std::ptr::null_mut()), 0);
            assert_eq!(libc::munmap(dummy_map, ALT_SIZE), 0);
        }
    }
}
