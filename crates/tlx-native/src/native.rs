//! Loading a generated model library and calling it through the C ABI.
//!
//! Safety contract with the generated code (see `docs/unsafe-audit.md`):
//! - unsafe construction establishes that the library implements this ABI;
//!   neither successful compilation of arbitrary C nor a matching version
//!   or table hash proves that its pointers and functions are safe;
//! - every state argument points to `words` readable `u64`s (checked here
//!   with `assert!`, so safe callers cannot cause out-of-bounds reads), and
//!   the generated functions read at most `words` words through it;
//! - the generated code has no mutable global state (only `static const`
//!   tables and automatic buffers), so its functions may run concurrently;
//! - the `cx` pointer passed back to the host callbacks is the `CallCtx`
//!   given to that same call, used only during it;
//! - mixed mode (ABI v3): the library was generated for the region table
//!   whose hash it reports (`regions_hash`, checked at load and on every
//!   call), so the `args` of `host->eval` hold the inputs its signature
//!   describes, `out` has room for its result, and `s0`/`s1` are NULL or
//!   point to `words` words.

use std::ffi::{c_char, c_int, c_void, CStr};
use std::mem::MaybeUninit;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use libloading::Library;

use crate::callbacks::{
    truncate_action_tail, ActionScratch, CallCtx, DedupFlatSink, DedupTaggedSink, EmitSink, FlatSink, FlatTaggedSink, HOST,
};
use crate::mixed::{Arg, MixedCx, RefOps, Regions};
use crate::probe::{initial_slab_states, truncate_dedup_action_tail, INITIAL_SLAB_STATES};
pub use crate::probe::{
    DedupBuffers, DedupFlatResult, DedupNextAllResult, FpFn, OrbitByteLutOp, OrbitCtx, OrbitShiftOp, OrbitWideAtomOp, OrbitWordPerm,
    ProbeCtx, RawProbe, COMPACT_LINE_LO_OFFSET, COMPACT_LINE_SIZE, COMPACT_PUBLISHED_BASE, COMPACT_SLOTS_PER_LINE, ORBIT_CTX_ALIGN,
    ORBIT_CTX_SIZE, ORBIT_MAX_WORDS, PROBE_CAP, PROBE_COMPACT48, PROBE_CTX_ALIGN, PROBE_CTX_SIZE, PROBE_NONE, PROBE_RAW64,
};

/// Host callbacks (`tlx_host` in tlx_abi.h).
#[repr(C)]
pub struct Host {
    pub emit: unsafe extern "C" fn(cx: *mut c_void, state: *const u64, action: u32) -> c_int,
    pub error: unsafe extern "C" fn(cx: *mut c_void, err_id: u32),
    pub miss: unsafe extern "C" fn(cx: *mut c_void, var: u32),
    pub eval: unsafe extern "C" fn(cx: *mut c_void, rid: u32, s0: *const u64, s1: *const u64, args: *const Arg, out: *mut u64) -> c_int,
    pub elems: unsafe extern "C" fn(cx: *mut c_void, set: u64, sorted: u32, first: *mut u64, n: *mut u64) -> c_int,
    pub mark: unsafe extern "C" fn(cx: *mut c_void) -> u64,
    pub release: unsafe extern "C" fn(cx: *mut c_void, mark: u64),
    pub ref_op: unsafe extern "C" fn(cx: *mut c_void, op: u32, args: *const u64, out: *mut u64) -> c_int,
    pub ref_elems: unsafe extern "C" fn(cx: *mut c_void, set: u64, first: *mut *const u64, n: *mut u64) -> c_int,
}

/// One callback of [`Host`] (`tlx_host` in `tlx_abi.h`), in field order.
///
/// The C header owns the ABI, [`Host`] mirrors its layout and this enum names
/// its fields: [`HostFn::offset`] and [`HostFn::abi`] are the facts the JIT
/// backend loads the callback pointers and builds their call signatures with.
/// `tlx_abi.h` pins the layout it declares, and `tests/native.rs` compiles it
/// and compares every C offset/size/alignment and prototype against these
/// facts, so the Rust, C and JIT views cannot drift apart.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum HostFn {
    Emit,
    Error,
    Miss,
    Eval,
    Elems,
    Mark,
    Release,
    RefOp,
    RefElems,
}

/// Kind of one host-callback parameter or result, named by its C type in
/// `tlx_abi.h`. The Cranelift backend maps everything but the 32-bit kinds
/// to `i64`, and [`HostArg::bits`] is the width the C ABI gives it, so a
/// consumer can derive either without a second type table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HostArg {
    /// `tlx_ctx *`: the per-call host context, first in every callback.
    Ctx,
    /// `const uint64_t *`: a state.
    State,
    /// `uint64_t *`: a word out-parameter.
    WordOut,
    /// `const tlx_arg *`: the region arguments.
    Args,
    /// `const uint64_t **`: the element-handles out-parameter.
    ElemsOut,
    /// `uint64_t`: a handle, a mark or an element count.
    U64,
    /// `uint32_t`: an id, an action or a flag.
    U32,
    /// `int`: a return code.
    I32,
}

impl HostArg {
    /// Its width in the C ABI: 32 bits for the 32-bit kinds, 64 otherwise.
    pub const fn bits(self) -> u32 {
        match self {
            HostArg::U32 | HostArg::I32 => 32,
            HostArg::Ctx | HostArg::State | HostArg::WordOut | HostArg::Args | HostArg::ElemsOut | HostArg::U64 => 64,
        }
    }
}

/// Machine-independent signature of one host callback, as `tlx_abi.h`
/// declares it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HostSignature {
    /// Parameters in call order, the `tlx_ctx *` first.
    pub params: &'static [HostArg],
    /// `None` for `void`.
    pub ret: Option<HostArg>,
}

impl HostFn {
    /// Every callback, in `tlx_host` field order.
    pub const ALL: [HostFn; 9] = [
        HostFn::Emit,
        HostFn::Error,
        HostFn::Miss,
        HostFn::Eval,
        HostFn::Elems,
        HostFn::Mark,
        HostFn::Release,
        HostFn::RefOp,
        HostFn::RefElems,
    ];

    /// Offset of the function pointer in `tlx_host` ([`Host`]).
    pub const fn offset(self) -> usize {
        match self {
            HostFn::Emit => std::mem::offset_of!(Host, emit),
            HostFn::Error => std::mem::offset_of!(Host, error),
            HostFn::Miss => std::mem::offset_of!(Host, miss),
            HostFn::Eval => std::mem::offset_of!(Host, eval),
            HostFn::Elems => std::mem::offset_of!(Host, elems),
            HostFn::Mark => std::mem::offset_of!(Host, mark),
            HostFn::Release => std::mem::offset_of!(Host, release),
            HostFn::RefOp => std::mem::offset_of!(Host, ref_op),
            HostFn::RefElems => std::mem::offset_of!(Host, ref_elems),
        }
    }

    /// The callback's declared C signature (`tlx_abi.h`).
    pub const fn abi(self) -> HostSignature {
        use HostArg::*;
        match self {
            HostFn::Emit => HostSignature { params: &[Ctx, State, U32], ret: Some(I32) },
            HostFn::Error => HostSignature { params: &[Ctx, U32], ret: None },
            HostFn::Miss => HostSignature { params: &[Ctx, U32], ret: None },
            HostFn::Eval => HostSignature { params: &[Ctx, U32, State, State, Args, WordOut], ret: Some(I32) },
            HostFn::Elems => HostSignature { params: &[Ctx, U64, U32, WordOut, WordOut], ret: Some(I32) },
            HostFn::Mark => HostSignature { params: &[Ctx], ret: Some(U64) },
            HostFn::Release => HostSignature { params: &[Ctx, U64], ret: None },
            HostFn::RefOp => HostSignature { params: &[Ctx, U32, State, WordOut], ret: Some(I32) },
            HostFn::RefElems => HostSignature { params: &[Ctx, U64, ElemsOut, WordOut], ret: Some(I32) },
        }
    }
}

/// `sizeof(tlx_host)`.
pub const HOST_SIZE: usize = std::mem::size_of::<Host>();
/// `_Alignof(tlx_host)`.
pub const HOST_ALIGN: usize = std::mem::align_of::<Host>();

// Compile-time check of [`Host`] against [`HostFn`]: the callbacks are exactly
// the struct, in field order, with no gap, extra field or padding (`tlx_abi.h`
// holds the same fact in C and `tests/native.rs` compares both with the
// compiled header).
const _: () = {
    type Cb = unsafe extern "C" fn();
    let stride = std::mem::size_of::<Cb>();
    let mut off = 0;
    let mut i = 0;
    while i < HostFn::ALL.len() {
        assert!(HostFn::ALL[i].offset() == off, "Host holds its callbacks in HostFn order, back to back");
        off += stride;
        i += 1;
    }
    assert!(HOST_SIZE == off, "Host holds only its callbacks");
    assert!(HOST_ALIGN == std::mem::align_of::<Cb>(), "Host is aligned like the function pointers it holds");
};

/// `tlx_spec_info` in tlx_abi.h.
#[repr(C)]
struct SpecInfo {
    abi_version: u32,
    words: u32,
    n_actions: u32,
    n_invariants: u32,
    action_names: *const *const c_char,
    invariant_names: *const *const c_char,
    n_errors: u32,
    error_msgs: *const *const c_char,
    n_regions: u32,
    regions_hash: u64,
    n_refops: u32,
    refops_hash: u64,
}

// Return codes of generated functions (tlx_abi.h).
pub const OK: c_int = 0;
pub const STOP: c_int = 1;
/// Returned by generated per-action functions (`act_i`) when the action
/// emitted at least one successor (`TLX_OK_EMITTED` in `tlx_abi.h`),
/// normalized to [`OK`] by `tlx_next` and consumed by `tlx_next_all` for
/// tau-action prioritization.
pub const OK_EMITTED: c_int = 2;
pub const ERR: c_int = -1;
pub const MISS: c_int = -2;
/// Returned by generated code for actions/predicates it does not implement
/// (`TLX_UNSUPPORTED`, defined by the code generator), and by
/// `action_property_raw` when the library has no action properties.
pub const UNSUPPORTED: c_int = -3;

// Compile-time check that all ABI return codes are pairwise distinct (ARCH-07).
const _: () = {
    const CODES: [c_int; 6] = [OK, STOP, OK_EMITTED, ERR, MISS, UNSUPPORTED];
    let mut i = 0;
    while i < CODES.len() {
        let mut j = i + 1;
        while j < CODES.len() {
            assert!(CODES[i] != CODES[j], "ABI return codes must be pairwise distinct");
            j += 1;
        }
        i += 1;
    }
};

pub type InitFn = unsafe extern "C" fn(*const Host, *mut c_void) -> c_int;
pub type NextFn = unsafe extern "C" fn(*const Host, *mut c_void, *const u64, u32) -> c_int;
pub type InvFn = unsafe extern "C" fn(*const Host, *mut c_void, *const u64, u32) -> c_int;
pub type APropFn = unsafe extern "C" fn(*const Host, *mut c_void, *const u64, *const u64, u32) -> c_int;
pub type NextAllFn = unsafe extern "C" fn(*const Host, *mut c_void, *const u64, u32, *mut u32) -> c_int;
pub type InvAllFn = unsafe extern "C" fn(*const Host, *mut c_void, *const u64, u32, u32, *mut c_int) -> c_int;

/// The entry points of an in-process implementation of the ABI (the
/// Cranelift JIT, `TLX_JIT`), with the same contract as the symbols of a
/// generated library, and the size and hash of the region table it calls
/// (`tlx_spec_info`).
pub struct EntryPoints {
    pub init: InitFn,
    pub next: NextFn,
    pub inv: InvFn,
    pub aprop: Option<APropFn>,
    pub next_all: Option<NextAllFn>,
    pub inv_all: Option<InvAllFn>,
    pub n_regions: u32,
    pub regions_hash: u64,
    /// The value store operation table the code calls (None: none).
    pub refops: Option<Arc<dyn RefOps>>,
}

/// A loaded generated model.
pub struct NativeLib {
    /// What keeps the code alive (the loaded library, or JIT memory).
    _lib: Box<dyn std::any::Any + Send + Sync>,
    words: usize,
    action_names: Vec<String>,
    invariant_names: Vec<String>,
    error_msgs: Vec<String>,
    /// Number of host regions the code calls (0: no mixed mode).
    n_regions: u32,
    /// Hash of the region table the code was generated for.
    regions_hash: u64,
    /// The value store operations the code calls (`host->ref_op`).
    refops: Option<Arc<dyn RefOps>>,
    init: InitFn,
    next: NextFn,
    inv: InvFn,
    aprop: Option<APropFn>,
    next_all: Option<NextAllFn>,
    inv_all: Option<InvAllFn>,
    /// Total `host->emit` fallback callback invocations observed across calls
    /// to this library (updated only when a call actually entered `emit_cb`).
    emit_cb_calls: AtomicU64,
}

// `NativeLib` is `Send + Sync` (its fields are): calling its functions from
// several threads at once relies on the generated code having no mutable
// global state (see the module documentation).

/// # Safety
/// `p` must point to `n` pointers to NUL-terminated strings.
unsafe fn strings(p: *const *const c_char, n: u32) -> Vec<String> {
    // SAFETY: the caller's contract.
    (0..n as usize).map(|i| unsafe { CStr::from_ptr(*p.add(i)) }.to_string_lossy().into_owned()).collect()
}

/// The mixed-mode side of a call: the worker's `MixedCx`, the library's
/// region table and the level of the state(s) the call is about.
pub struct Mixed<'a> {
    pub cx: &'a mut MixedCx,
    pub regions: &'a dyn Regions,
    pub level: u32,
}

/// Outcome of a flat-slab `init_flat` / `next_flat` / `*_mixed_flat` call:
/// the ABI return code and the number of states appended to `out` (needed so
/// callers know the exact state count even when `NativeLib::words() == 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlatResult {
    pub rc: c_int,
    pub states: usize,
}

/// Default live word budget for fused `next_all_flat` expansion (65,536 words =
/// 512 KiB). Once committed actions reach this budget, the next distinct action
/// pauses at its first emit so callers can deliver the committed prefix and
/// fall back to per-action expansion for the remaining actions.
pub const DEFAULT_FUSED_WORD_BUDGET: usize = 65_536;

/// Outcome of a fused `tlx_next_all` flat-slab call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NextAllResult {
    /// `OK`, `STOP`, or negative (`ERR`, `MISS`, `UNSUPPORTED`).
    pub rc: c_int,
    /// Number of committed states appended by this call (after discarding any
    /// partial states emitted by `failed_action` or `paused_action`).
    pub states: usize,
    /// Total states accepted by `emit_cb` during this call before any trailing
    /// partial-action rollback (equals `states` when nothing was rolled back).
    pub raw_emitted: usize,
    /// When `rc < 0`, the index of the first failing action.
    pub failed_action: Option<u32>,
    /// When the live word budget paused fused expansion (`rc == STOP`), the
    /// exact action index to resume via per-action expansion (any partial
    /// states emitted by that action have already been truncated from the slab).
    pub paused_action: Option<u32>,
}

/// Outcome of a fused `tlx_inv_all` call over `start .. start + count`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvAllResult {
    /// Every invariant in `start .. start + count` returned `1` (holds).
    AllHold,
    /// First invariant in `start .. start + count` that did not return `1`:
    /// its index and raw status (`0` = violated, negative = error/unsupported).
    Stopped { idx: u32, status: c_int },
}

/// Outcome of one call into generated code.
struct Call {
    rc: c_int,
    /// Number of states appended when the sink was `EmitSink::Flat*` / `Dedup*`.
    emitted: usize,
    /// Error id reported through `host->error`.
    error: Option<u32>,
    /// Variable reported through `host->miss`.
    miss: Option<u32>,
}

/// Panic unless `s` has the `words` words generated code reads through it.
#[inline]
#[track_caller]
fn check_len(s: &[u64], words: usize) {
    assert_eq!(s.len(), words, "state of {} words passed to a native library of {words}-word states", s.len());
}

/// Panic unless `probe` is active and its optional `OrbitCtx` fits `words`.
#[inline]
#[track_caller]
fn check_probe(probe: &RawProbe<'_>, words: usize) {
    assert!(probe.ctx.mode != PROBE_NONE, "dedup native call requires an active RawProbe");
    if let Some(ref orbit) = probe.orbit {
        assert!(words > 0 && words <= ORBIT_MAX_WORDS, "OrbitCtx requires 1..={ORBIT_MAX_WORDS} state words, got {words}");
        assert!(orbit.num_perms > 0 && orbit.num_word_groups > 0, "OrbitCtx requires non-empty perms and word groups");
    }
}

impl NativeLib {
    /// Read-only metadata of the loaded generated model.
    pub fn words(&self) -> usize {
        self.words
    }

    /// Read-only metadata of the loaded generated model.
    pub fn action_names(&self) -> &[String] {
        &self.action_names
    }

    /// Read-only metadata of the loaded generated model.
    pub fn invariant_names(&self) -> &[String] {
        &self.invariant_names
    }

    /// Read-only metadata of the loaded generated model.
    pub fn error_msgs(&self) -> &[String] {
        &self.error_msgs
    }

    /// Read-only metadata of the loaded generated model.
    pub fn n_regions(&self) -> u32 {
        self.n_regions
    }

    /// Read-only metadata of the loaded generated model.
    pub fn regions_hash(&self) -> u64 {
        self.regions_hash
    }

    /// Whether the library exports the fused `tlx_next_all` entry point.
    pub fn has_next_all(&self) -> bool {
        self.next_all.is_some()
    }

    /// Whether the library exports the fused `tlx_inv_all` entry point.
    pub fn has_inv_all(&self) -> bool {
        self.inv_all.is_some()
    }

    /// Cumulative number of `host->emit` callback invocations observed by this
    /// library (`0` when generated code emits exclusively through pre-allocated
    /// `ProbeCtx` slabs).
    pub fn emit_cb_calls(&self) -> u64 {
        self.emit_cb_calls.load(Ordering::Relaxed)
    }

    /// Load a library without host regions.
    ///
    /// # Safety
    /// The caller must satisfy the code, metadata and environment trust
    /// requirements of [`Self::load_with`]. No region or refop table is supplied.
    ///
    /// ```compile_fail,E0133
    /// use tlx_native::native::NativeLib;
    /// let _ = NativeLib::load(std::path::Path::new("model.so"));
    /// ```
    pub unsafe fn load(path: &Path) -> Result<NativeLib, String> {
        // SAFETY: the caller supplies the same trust proof as load_with.
        unsafe { Self::load_with(path, None, None) }
    }

    /// Load a library generated for the region table `regions` and the
    /// value store operation table `refops` (None: one without). A library
    /// of another ABI version, region table or operation table is refused.
    ///
    /// # Safety
    /// The caller must trust the library, its dependencies and their load/unload
    /// initializers, as well as the compiler, cache and path resolution (including
    /// replacement between build and load). A content hash is a cache key, not
    /// authentication; `build::build` accepts arbitrary C and proves no ABI contract.
    ///
    /// `tlx_info` must have the declared C signature and return a non-null,
    /// aligned pointer to a readable ABI-version `u32`. If that version matches,
    /// it must point to a fully initialized `tlx_spec_info` of our ABI, with valid
    /// counts and readable arrays of pointers to NUL-terminated strings, all
    /// immutable and live while the library is loaded. If the table checks pass,
    /// every entry point must implement the module's state, callback, lifetime
    /// and concurrency contract, with the declared signatures. Callback buffers
    /// must match the actual region/refop signatures, not merely their hashes.
    /// Metadata checks detect incompatibility; they do not establish this proof.
    ///
    /// ```compile_fail,E0133
    /// use tlx_native::native::NativeLib;
    /// let _ = NativeLib::load_with(std::path::Path::new("model.so"), None, None);
    /// ```
    pub unsafe fn load_with(path: &Path, regions: Option<&dyn Regions>, refops: Option<Arc<dyn RefOps>>) -> Result<NativeLib, String> {
        // SAFETY: the caller establishes load/unload safety, the tlx_info
        // signature and readable metadata, and (if checks pass) every symbol's
        // ABI and callback contract. The Library is retained with the function
        // pointers, so neither code nor its static data is unloaded early.
        unsafe {
            let lib = Library::new(path).map_err(|e| format!("cannot load {}: {e}", path.display()))?;
            let info: libloading::Symbol<unsafe extern "C" fn() -> *const SpecInfo> = lib.get(b"tlx_info").map_err(|e| e.to_string())?;
            let info = info();
            // Read only the version prefix until we know the metadata layout.
            let version = info.cast::<u32>().read();
            if version != crate::ABI_VERSION {
                return Err(format!("ABI version mismatch: library {} vs host {}", version, crate::ABI_VERSION));
            }
            let info = &*info;
            match regions {
                None if info.n_regions != 0 => {
                    return Err(format!("the library calls {} host regions but no region table was given", info.n_regions))
                }
                Some(r) if (r.len(), r.hash()) != (info.n_regions, info.regions_hash) => {
                    return Err(format!(
                        "region table mismatch: library {} regions (hash {:016x}), host {} regions (hash {:016x})",
                        info.n_regions,
                        info.regions_hash,
                        r.len(),
                        r.hash()
                    ))
                }
                _ => {}
            }
            let (n, h) = refops.as_ref().map_or((0, 0), |r| (r.len(), r.hash()));
            if (n, h) != (info.n_refops, info.refops_hash) {
                return Err(format!(
                    "value store operation table mismatch: library {} operations (hash {:016x}), host {n} (hash {h:016x})",
                    info.n_refops, info.refops_hash
                ));
            }
            let init: InitFn = *lib.get::<InitFn>(b"tlx_init").map_err(|e| e.to_string())?;
            let next: NextFn = *lib.get::<NextFn>(b"tlx_next").map_err(|e| e.to_string())?;
            let inv: InvFn = *lib.get::<InvFn>(b"tlx_invariant").map_err(|e| e.to_string())?;
            let aprop: Option<APropFn> = lib.get::<APropFn>(b"tlx_action_property").ok().map(|f| *f);
            let next_all: Option<NextAllFn> = lib.get::<NextAllFn>(b"tlx_next_all").ok().map(|f| *f);
            let inv_all: Option<InvAllFn> = lib.get::<InvAllFn>(b"tlx_inv_all").ok().map(|f| *f);
            Ok(NativeLib {
                words: info.words as usize,
                action_names: strings(info.action_names, info.n_actions),
                invariant_names: strings(info.invariant_names, info.n_invariants),
                error_msgs: strings(info.error_msgs, info.n_errors),
                n_regions: info.n_regions,
                regions_hash: info.regions_hash,
                refops: refops.filter(|r| !r.is_empty()),
                init,
                next,
                inv,
                aprop,
                next_all,
                inv_all,
                emit_cb_calls: AtomicU64::new(0),
                _lib: Box::new(lib),
            })
        }
    }

    /// A library whose code was generated in-process.
    ///
    /// # Safety
    /// The entry points must implement the ABI of a generated library for
    /// states of `words` words, `action_names.len()` actions and
    /// `invariant_names.len()` invariants, and stay valid while `keep` lives.
    pub unsafe fn from_entry_points(
        keep: Box<dyn std::any::Any + Send + Sync>,
        words: usize,
        action_names: Vec<String>,
        invariant_names: Vec<String>,
        e: EntryPoints,
    ) -> NativeLib {
        NativeLib {
            _lib: keep,
            words,
            action_names,
            invariant_names,
            error_msgs: vec!["runtime error".into()],
            n_regions: e.n_regions,
            regions_hash: e.regions_hash,
            refops: e.refops,
            init: e.init,
            next: e.next,
            inv: e.inv,
            aprop: e.aprop,
            next_all: e.next_all,
            inv_all: e.inv_all,
            emit_cb_calls: AtomicU64::new(0),
        }
    }

    /// Call `f` with `HOST` and a fresh `CallCtx` that sends emitted states
    /// to `out`, without host regions.
    ///
    /// # Safety
    /// As `call_mixed`.
    #[inline]
    unsafe fn call(&self, out: EmitSink<'_, '_>, f: impl FnOnce(*const Host, *mut c_void) -> c_int) -> Call {
        // SAFETY: the caller's contract.
        unsafe { self.call_with_probe(None, out, f) }
    }

    /// Like [`Self::call`], installing optional `probe` pointer at offset 0 of `CallCtx`.
    ///
    /// # Safety
    /// As `call_mixed`.
    #[inline]
    unsafe fn call_with_probe(
        &self,
        probe: Option<&mut ProbeCtx>,
        out: EmitSink<'_, '_>,
        f: impl FnOnce(*const Host, *mut c_void) -> c_int,
    ) -> Call {
        let mut mx = MixedCx::new();
        // SAFETY: the caller's contract.
        unsafe { self.call_mixed_with_probe(&mut mx, None, 0, probe, out, f) }
    }

    /// Call `f` with `HOST` and a fresh `CallCtx` that sends emitted states
    /// to `out` and evaluates regions with `regions` in `mx`.
    ///
    /// # Safety
    /// `f` must call a generated function of this library, passing the host
    /// and context it receives; any state pointers it passes must point to
    /// `words` u64s.
    ///
    /// A panic of a callback (`EmitSink::Slice`, a region evaluation, a stale
    /// handle) is caught there (unwinding through C frames is not allowed),
    /// the call is told to stop (`emit`) or fails (`eval`, `elems`), and the
    /// panic is resumed here once the generated function has returned. The
    /// values made during the call are freed when it returns.
    #[inline]
    unsafe fn call_mixed(
        &self,
        mx: &mut MixedCx,
        regions: Option<&dyn Regions>,
        level: u32,
        out: EmitSink<'_, '_>,
        f: impl FnOnce(*const Host, *mut c_void) -> c_int,
    ) -> Call {
        // SAFETY: the caller's contract.
        unsafe { self.call_mixed_with_probe(mx, regions, level, None, out, f) }
    }

    /// Like [`Self::call_mixed`], installing optional `probe` pointer at offset 0 of `CallCtx`.
    ///
    /// # Safety
    /// As `call_mixed`.
    #[inline]
    unsafe fn call_mixed_with_probe(
        &self,
        mx: &mut MixedCx,
        regions: Option<&dyn Regions>,
        level: u32,
        probe: Option<&mut ProbeCtx>,
        out: EmitSink<'_, '_>,
        f: impl FnOnce(*const Host, *mut c_void) -> c_int,
    ) -> Call {
        if let Some(r) = regions {
            assert!(
                (r.len(), r.hash()) == (self.n_regions, self.regions_hash),
                "region table (hash {:016x}) is not the one the library was loaded for ({:016x})",
                r.hash(),
                self.regions_hash
            );
        }
        let probe_ptr = probe.map_or(std::ptr::null_mut(), |p| p as *mut ProbeCtx);
        if let Some(ops) = self.refops.as_deref() {
            return self.call_mixed_pinned(ops, regions, mx, probe_ptr, out, level, f);
        }
        let mut cx = CallCtx {
            probe: probe_ptr,
            words: self.words,
            out,
            error: None,
            miss: None,
            emit_cb_calls: 0,
            mx,
            regions,
            refops: None,
            level,
        };
        cx.arm_slab();
        let rc = f(&HOST, &mut cx as *mut CallCtx as *mut c_void);
        cx.commit_slab();
        if cx.emit_cb_calls > 0 {
            self.emit_cb_calls.fetch_add(cx.emit_cb_calls, Ordering::Relaxed);
        }
        let (error, miss) = (cx.error, cx.miss);
        let emitted = cx.out.emitted();
        cx.mx.end_call();
        if let Some(p) = cx.mx.panic.take() {
            std::panic::resume_unwind(p);
        }
        Call { rc, emitted, error, miss }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn call_mixed_pinned<F>(
        &self,
        ops: &dyn RefOps,
        regions: Option<&dyn Regions>,
        mx: &mut MixedCx,
        probe_ptr: *mut ProbeCtx,
        out: EmitSink<'_, '_>,
        level: u32,
        f: F,
    ) -> Call
    where
        F: FnOnce(*const Host, *mut c_void) -> i32,
    {
        let mut f = Some(f);
        let mut out = Some(out);
        let mut mx = Some(mx);
        let mut result = None;
        ops.with_scope(&mut |scope| {
            let f = f.take().expect("RefOps::with_scope invoked callback more than once");
            let out = out.take().unwrap();
            let mx = mx.take().unwrap();
            let mut cx = CallCtx {
                probe: probe_ptr,
                words: self.words,
                out,
                error: None,
                miss: None,
                emit_cb_calls: 0,
                mx,
                regions,
                refops: Some(scope),
                level,
            };
            cx.arm_slab();
            let rc = f(&HOST, &mut cx as *mut CallCtx as *mut c_void);
            cx.commit_slab();
            if cx.emit_cb_calls > 0 {
                self.emit_cb_calls.fetch_add(cx.emit_cb_calls, Ordering::Relaxed);
            }
            let (error, miss) = (cx.error, cx.miss);
            let emitted = cx.out.emitted();
            cx.mx.end_call();
            if let Some(p) = cx.mx.panic.take() {
                std::panic::resume_unwind(p);
            }
            result = Some(Call { rc, emitted, error, miss });
        });
        result.expect("RefOps::with_scope did not invoke callback")
    }

    /// Run Init, appending each emitted state's `words()` words contiguously to
    /// `out` without per-state heap allocation or hot-path `emit_cb` callbacks.
    pub fn init_flat(&self, out: &mut Vec<u64>) -> FlatResult {
        let mut probe_ctx = ProbeCtx::disabled();
        let sink = EmitSink::Flat(FlatSink { out, count: 0, next_chunk: initial_slab_states(self.words, None) });
        // SAFETY: calls a generated function with the given host and context;
        // `probe_ctx` lives on this stack frame for the duration of the call.
        let c = unsafe { self.call_with_probe(Some(&mut probe_ctx), sink, |h, cx| (self.init)(h, cx)) };
        FlatResult { rc: c.rc, states: c.emitted }
    }

    /// Run action `action` on state `s`, appending each emitted state's
    /// `words()` words contiguously to `out` without per-state heap allocation
    /// or hot-path `emit_cb` callbacks.
    /// Returns the ABI return code (`OK`, `STOP`, `ERR`, `MISS`, or a negative
    /// "unsupported" code) and the number of emitted states.
    pub fn next_flat(&self, s: &[u64], action: u32, out: &mut Vec<u64>) -> FlatResult {
        check_len(s, self.words);
        let mut probe_ctx = ProbeCtx::disabled();
        let sink = EmitSink::Flat(FlatSink { out, count: 0, next_chunk: initial_slab_states(self.words, None) });
        // SAFETY: as above; `s` has `words` elements and `probe_ctx` lives on this stack frame.
        let c = unsafe { self.call_with_probe(Some(&mut probe_ctx), sink, |h, cx| (self.next)(h, cx, s.as_ptr(), action)) };
        FlatResult { rc: c.rc, states: c.emitted }
    }

    /// Run action `action` on state `s` with in-kernel `FpSet` duplicate
    /// pre-filtering (`probe` for inline C/JIT probing, optional inline C
    /// `OrbitCtx` canonicalization / direct `fp_fn` hook, and direct slab
    /// writes).
    pub fn next_dedup(&self, s: &[u64], action: u32, probe: &RawProbe<'_>, bufs: DedupBuffers<'_>) -> DedupFlatResult {
        check_len(s, self.words);
        check_probe(probe, self.words);
        let mut probe_ctx = probe.bind_ctx(u64::MAX);
        let mut sink = DedupFlatSink {
            out: bufs.words,
            fps: bufs.fps,
            filtered_before: bufs.filtered_before,
            count: 0,
            next_chunk: initial_slab_states(self.words, None),
        };
        // SAFETY: `s` has `words` elements; `probe_ctx` lives on this stack
        // frame and borrows `probe.orbit` (if any) for the entire call.
        let c = unsafe {
            self.call_with_probe(Some(&mut probe_ctx), EmitSink::DedupFlat(&mut sink), |h, cx| (self.next)(h, cx, s.as_ptr(), action))
        };
        DedupFlatResult { rc: c.rc, states: c.emitted, trailing_filtered: probe_ctx.pending_filtered }
    }

    /// Like [`Self::next_all_flat_bounded`], with in-kernel `FpSet` duplicate
    /// pre-filtering (`probe` for inline C/JIT probing, optional inline C
    /// `OrbitCtx` canonicalization / direct `fp_fn` hook, and direct slab
    /// writes) and exact rollback of both unseen states and filtered counts
    /// when a trailing action fails or pauses on `word_budget`.
    #[allow(clippy::too_many_arguments)]
    pub fn next_all_dedup_bounded(
        &self,
        s: &[u64],
        prio_count: u32,
        word_budget: usize,
        probe: &RawProbe<'_>,
        mut bufs: DedupBuffers<'_>,
        runs: &mut Vec<(u32, usize)>,
    ) -> DedupNextAllResult {
        check_len(s, self.words);
        check_probe(probe, self.words);
        let Some(f) = self.next_all else {
            return DedupNextAllResult {
                rc: UNSUPPORTED,
                states: 0,
                raw_emitted: 0,
                trailing_filtered: 0,
                failed_action: Some(0),
                paused_action: None,
            };
        };
        let base_count = runs.last().map_or(0, |&(_, end)| end);
        let start_runs = runs.len();
        let start_words = bufs.words.len();
        let start_fps = bufs.fps.len();
        assert!(
            self.words == 0 || start_words == base_count * self.words,
            "tagged slab word length ({start_words}) disagrees with run count ({base_count}) * stride ({})",
            self.words
        );
        assert_eq!(start_fps, bufs.filtered_before.len(), "dedup fp/filtered_before buffer length mismatch");
        let budget_states = word_budget.div_ceil(self.words.max(1));
        let mut failed_action = 0u32;
        let mut probe_ctx = probe.bind_ctx(budget_states as u64);
        let mut action_stack = [MaybeUninit::<u32>::uninit(); INITIAL_SLAB_STATES];
        let c = {
            let mut sink = DedupTaggedSink {
                out: bufs.words,
                fps: bufs.fps,
                filtered_before: bufs.filtered_before,
                runs,
                base_count,
                start_runs,
                count: 0,
                next_chunk: initial_slab_states(self.words, Some(budget_states)),
                actions: ActionScratch::new(&mut action_stack),
            };
            // SAFETY: `s` has `words` elements (checked); `failed_action` and
            // `probe_ctx` (borrowing `probe.orbit`, if any) live on this stack
            // frame for the duration of the call.
            unsafe {
                self.call_with_probe(Some(&mut probe_ctx), EmitSink::DedupFlatTagged(&mut sink), |h, cx| {
                    f(h, cx, s.as_ptr(), prio_count, &mut failed_action)
                })
            }
        };
        let raw_emitted = c.emitted;
        if c.rc < 0 {
            let (states, trailing_filtered) = truncate_dedup_action_tail(
                &mut bufs,
                runs,
                start_runs,
                start_words,
                start_fps,
                base_count,
                self.words,
                failed_action,
                raw_emitted,
                &probe_ctx,
            );
            return DedupNextAllResult {
                rc: c.rc,
                states,
                raw_emitted,
                trailing_filtered,
                failed_action: Some(failed_action),
                paused_action: None,
            };
        }
        if let Some(k) = probe_ctx.paused_action() {
            let (states, trailing_filtered) = truncate_dedup_action_tail(
                &mut bufs,
                runs,
                start_runs,
                start_words,
                start_fps,
                base_count,
                self.words,
                k,
                raw_emitted,
                &probe_ctx,
            );
            return DedupNextAllResult { rc: c.rc, states, raw_emitted, trailing_filtered, failed_action: None, paused_action: Some(k) };
        }
        DedupNextAllResult {
            rc: c.rc,
            states: raw_emitted,
            raw_emitted,
            trailing_filtered: probe_ctx.pending_filtered,
            failed_action: None,
            paused_action: None,
        }
    }

    /// Run all pure-native actions `0..action_names().len()` on `s` in a single
    /// fused native call with [`DEFAULT_FUSED_WORD_BUDGET`], appending emitted
    /// states contiguously to `out` and recording run-length
    /// `(action_id, end_state_idx)` entries in `runs`.
    pub fn next_all_flat(&self, s: &[u64], prio_count: u32, out: &mut Vec<u64>, runs: &mut Vec<(u32, usize)>) -> NextAllResult {
        self.next_all_flat_bounded(s, prio_count, DEFAULT_FUSED_WORD_BUDGET, out, runs)
    }

    /// Like [`NativeLib::next_all_flat`], with an explicit live `word_budget`.
    ///
    /// If an action `a < prio_count` emits at least one state, stops early and
    /// returns `OK`. Once at least one earlier action has emitted and total
    /// emitted effective words reach `word_budget`, any subsequent action `k`
    /// pauses immediately (`rc == STOP`, `paused_action: Some(k)`), discarding
    /// any partial states emitted by `k` while keeping `0..k` committed intact.
    /// If action `k` returns a negative code (`ERR`/`MISS`/`UNSUPPORTED`),
    /// discards any partial states emitted by `k` while keeping `0..k` intact
    /// and returns `failed_action: Some(k)`.
    pub fn next_all_flat_bounded(
        &self,
        s: &[u64],
        prio_count: u32,
        word_budget: usize,
        out: &mut Vec<u64>,
        runs: &mut Vec<(u32, usize)>,
    ) -> NextAllResult {
        check_len(s, self.words);
        let Some(f) = self.next_all else {
            return NextAllResult { rc: UNSUPPORTED, states: 0, raw_emitted: 0, failed_action: Some(0), paused_action: None };
        };
        let base_count = runs.last().map_or(0, |&(_, end)| end);
        let start_runs = runs.len();
        let start_words = out.len();
        assert!(
            self.words == 0 || start_words == base_count * self.words,
            "tagged slab word length ({start_words}) disagrees with run count ({base_count}) * stride ({})",
            self.words
        );
        let budget_states = word_budget.div_ceil(self.words.max(1));
        let mut failed_action = 0u32;
        let mut probe_ctx = ProbeCtx { budget_cap: budget_states as u64, ..ProbeCtx::disabled() };
        let mut action_stack = [MaybeUninit::<u32>::uninit(); INITIAL_SLAB_STATES];
        let c = {
            let mut sink = FlatTaggedSink {
                out,
                runs,
                base_count,
                start_runs,
                count: 0,
                next_chunk: initial_slab_states(self.words, Some(budget_states)),
                actions: ActionScratch::new(&mut action_stack),
            };
            // SAFETY: `s` has `words` elements (checked); `failed_action` and
            // `probe_ctx` live on this stack frame for the duration of the call.
            unsafe {
                self.call_with_probe(Some(&mut probe_ctx), EmitSink::FlatTagged(&mut sink), |h, cx| {
                    f(h, cx, s.as_ptr(), prio_count, &mut failed_action)
                })
            }
        };
        let raw_emitted = c.emitted;
        if c.rc < 0 {
            let states = truncate_action_tail(out, runs, start_runs, start_words, base_count, self.words, failed_action, raw_emitted);
            return NextAllResult { rc: c.rc, states, raw_emitted, failed_action: Some(failed_action), paused_action: None };
        }
        if let Some(k) = probe_ctx.paused_action() {
            let states = truncate_action_tail(out, runs, start_runs, start_words, base_count, self.words, k, raw_emitted);
            return NextAllResult { rc: c.rc, states, raw_emitted, failed_action: None, paused_action: Some(k) };
        }
        NextAllResult { rc: c.rc, states: raw_emitted, raw_emitted, failed_action: None, paused_action: None }
    }

    /// Evaluate pure-native invariants `start .. start + count` on `s` in
    /// declaration order in a single fused native call.
    pub fn invariants_all_raw(&self, s: &[u64], start: u32, count: u32) -> InvAllResult {
        check_len(s, self.words);
        if count == 0 {
            return InvAllResult::AllHold;
        }
        if let Some(f) = self.inv_all {
            let mut status: c_int = 1;
            // SAFETY: `s` has `words` elements (checked); `status` is a valid
            // writable `c_int` for the duration of the call.
            let idx = unsafe { self.call(EmitSink::Discard, |h, cx| f(h, cx, s.as_ptr(), start, count, &mut status)).rc };
            if idx < 0 {
                return InvAllResult::AllHold;
            }
            return InvAllResult::Stopped { idx: idx as u32, status };
        }
        for k in 0..count {
            let Some(i) = start.checked_add(k) else {
                return InvAllResult::Stopped { idx: u32::MAX, status: UNSUPPORTED };
            };
            let rc = self.invariant_raw(s, i);
            if rc != 1 {
                return InvAllResult::Stopped { idx: i, status: rc };
            }
        }
        InvAllResult::AllHold
    }

    /// Evaluate invariant `i` (1 = holds, 0 = violated, negative = error/unsupported).
    pub fn invariant_raw(&self, s: &[u64], i: u32) -> c_int {
        self.invariant_call(s, i).rc
    }

    fn invariant_call(&self, s: &[u64], i: u32) -> Call {
        check_len(s, self.words);
        // SAFETY: as above; s has `words` elements.
        unsafe { self.call(EmitSink::Discard, |h, cx| (self.inv)(h, cx, s.as_ptr(), i)) }
    }

    /// Evaluate action property `i` on the transition `s -> t` (1 = holds,
    /// 0 = violated, negative = error/unsupported or not provided).
    pub fn action_property_raw(&self, s: &[u64], t: &[u64], i: u32) -> c_int {
        let Some(f) = self.aprop else { return UNSUPPORTED };
        check_len(s, self.words);
        check_len(t, self.words);
        // SAFETY: as above; s and t have `words` elements.
        unsafe { self.call(EmitSink::Discard, |h, cx| f(h, cx, s.as_ptr(), t.as_ptr(), i)).rc }
    }

    /// `init_flat` with host regions.
    pub fn init_mixed_flat(&self, m: Mixed<'_>, out: &mut Vec<u64>) -> FlatResult {
        let mut probe_ctx = ProbeCtx::disabled();
        let sink = EmitSink::Flat(FlatSink { out, count: 0, next_chunk: initial_slab_states(self.words, None) });
        // SAFETY: calls a generated function with the given host and context;
        // `probe_ctx` lives on this stack frame for the duration of the call.
        let c =
            unsafe { self.call_mixed_with_probe(m.cx, Some(m.regions), m.level, Some(&mut probe_ctx), sink, |h, cx| (self.init)(h, cx)) };
        FlatResult { rc: c.rc, states: c.emitted }
    }

    /// `next_flat` with host regions.
    pub fn next_mixed_flat(&self, m: Mixed<'_>, s: &[u64], action: u32, out: &mut Vec<u64>) -> FlatResult {
        check_len(s, self.words);
        let mut probe_ctx = ProbeCtx::disabled();
        let sink = EmitSink::Flat(FlatSink { out, count: 0, next_chunk: initial_slab_states(self.words, None) });
        // SAFETY: as above; `s` has `words` elements and `probe_ctx` lives on this stack frame.
        let c = unsafe {
            self.call_mixed_with_probe(m.cx, Some(m.regions), m.level, Some(&mut probe_ctx), sink, |h, cx| {
                (self.next)(h, cx, s.as_ptr(), action)
            })
        };
        FlatResult { rc: c.rc, states: c.emitted }
    }

    /// `next_dedup` with host regions.
    pub fn next_mixed_dedup(&self, m: Mixed<'_>, s: &[u64], action: u32, probe: &RawProbe<'_>, bufs: DedupBuffers<'_>) -> DedupFlatResult {
        check_len(s, self.words);
        check_probe(probe, self.words);
        let mut probe_ctx = probe.bind_ctx(u64::MAX);
        let mut sink = DedupFlatSink {
            out: bufs.words,
            fps: bufs.fps,
            filtered_before: bufs.filtered_before,
            count: 0,
            next_chunk: initial_slab_states(self.words, None),
        };
        // SAFETY: as above; `s` has `words` elements and `probe_ctx` (borrowing
        // `probe.orbit`, if any) lives on this stack frame.
        let c = unsafe {
            self.call_mixed_with_probe(m.cx, Some(m.regions), m.level, Some(&mut probe_ctx), EmitSink::DedupFlat(&mut sink), |h, cx| {
                (self.next)(h, cx, s.as_ptr(), action)
            })
        };
        DedupFlatResult { rc: c.rc, states: c.emitted, trailing_filtered: probe_ctx.pending_filtered }
    }

    /// `invariant_raw` with host regions.
    pub fn invariant_mixed(&self, m: Mixed<'_>, s: &[u64], i: u32) -> c_int {
        check_len(s, self.words);
        // SAFETY: as above; s has `words` elements.
        unsafe { self.call_mixed(m.cx, Some(m.regions), m.level, EmitSink::Discard, |h, cx| (self.inv)(h, cx, s.as_ptr(), i)).rc }
    }

    /// `action_property_raw` with host regions.
    pub fn action_property_mixed(&self, m: Mixed<'_>, s: &[u64], t: &[u64], i: u32) -> c_int {
        let Some(f) = self.aprop else { return UNSUPPORTED };
        check_len(s, self.words);
        check_len(t, self.words);
        // SAFETY: as above; s and t have `words` elements.
        unsafe { self.call_mixed(m.cx, Some(m.regions), m.level, EmitSink::Discard, |h, cx| f(h, cx, s.as_ptr(), t.as_ptr(), i)).rc }
    }

    // The `Model`-shaped view of the library (states are borrowed word slices).
    // tlx-runtime's `Model` impl lives in the crate's tests (`tests/common`),
    // which keeps tlx-native independent of tlx-runtime; these are the
    // runtime-free entry points it needs.

    /// Run Init, calling `out` with each emitted state slice (returning `false`
    /// to stop); `Err` is the failure message.
    pub fn init_states(&self, out: &mut dyn FnMut(&[u64], u32) -> bool) -> Result<(), String> {
        // SAFETY: calls a generated function with the given host and context.
        let c = unsafe { self.call(EmitSink::Slice(out), |h, cx| (self.init)(h, cx)) };
        self.check(&c)
    }

    /// Run each action of the library on `s`, calling `out` with each emitted
    /// state slice.
    pub fn successors(&self, s: &[u64], out: &mut dyn FnMut(&[u64], u32) -> bool) -> Result<(), String> {
        check_len(s, self.words);
        for a in 0..self.action_names.len() as u32 {
            let mut stopped = false;
            let mut o = |t: &[u64], act: u32| {
                let go = out(t, act);
                stopped |= !go;
                go
            };
            // SAFETY: as above; s has `words` elements (checked).
            let c = unsafe { self.call(EmitSink::Slice(&mut o), |h, cx| (self.next)(h, cx, s.as_ptr(), a)) };
            self.check(&c)?;
            if stopped {
                break;
            }
        }
        Ok(())
    }

    /// The index of the first violated invariant of `s` (checked in order).
    pub fn check_invariants(&self, s: &[u64]) -> Result<Option<usize>, String> {
        for i in 0..self.invariant_names.len() {
            let c = self.invariant_call(s, i as u32);
            match c.rc {
                ERR => return Err(self.error_message(&c)),
                0 => return Ok(Some(i)),
                _ => {}
            }
        }
        Ok(None)
    }

    fn check(&self, c: &Call) -> Result<(), String> {
        match c.rc {
            OK | STOP => Ok(()),
            _ => Err(self.error_message(c)),
        }
    }

    /// The message for a failed call (`rc` is neither OK nor STOP).
    fn error_message(&self, c: &Call) -> String {
        match c.rc {
            ERR => c.error.and_then(|i| self.error_msgs.get(i as usize).cloned()).unwrap_or_else(|| "runtime error".into()),
            MISS => format!("layout miss on variable {}", c.miss.unwrap_or(u32::MAX)),
            other => format!("generated code returned {other}"),
        }
    }
}
