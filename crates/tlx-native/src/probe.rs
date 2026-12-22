//! C-ABI descriptor (`ProbeCtx`, `OrbitCtx`, `RawProbe`) and pre-filtered /
//! direct-slab outcomes for in-kernel `FpSet` duplicate pre-filtering,
//! inline C `SmallOrbitTable` canonicalization, direct `fp_fn` symmetry
//! hooks, and zero-callback state emission.
//!
//! `CallCtx` stores an optional `*mut ProbeCtx` at byte offset `0`
//! (`tlx_ctx_hdr` in `tlx_abi.h`, `NULL` for `EmitSink::Slice` / `Discard`),
//! allowing generated C and Cranelift JIT code (`tlx_emit_state`) to
//! canonicalize/hash states, probe the active `FpSet` table inline, and append
//! emitted states directly into pre-reserved `Vec` spare capacity without
//! crossing `host->emit` except on cold slab overflow.

use std::ffi::{c_int, c_void};
use std::marker::PhantomData;
use std::mem::{align_of, offset_of, size_of};

pub use tlx_base::abi::{
    ByteLutOp, ShiftOp, WideAtomOp, WordPerm, COMPACT_LINE_LO_OFFSET, COMPACT_LINE_SIZE, COMPACT_PUBLISHED_BASE, COMPACT_SLOTS_PER_LINE,
    PROBE_CAP, PROBE_COMPACT48, PROBE_NONE, PROBE_RAW64,
};

/// Maximum state width (`u64` words) supported by inline C `tlxc_small_orbit_fp`
/// (`TLXC_ORBIT_MAX_WORDS` in `tlx_abi.h`).
pub const ORBIT_MAX_WORDS: usize = 8;

/// Direct non-unwinding fingerprint callback (`tlx_fp_fn` in `tlx_abi.h`).
pub type FpFn = unsafe extern "C" fn(fp_ctx: *const c_void, state: *const u64, words: u32) -> u64;

/// C-ABI descriptor for inline C `SmallOrbitTable` canonicalization
/// (`tlx_orbit_ctx` in `tlx_abi.h`).
#[repr(C)]
#[derive(Clone, Copy)]
pub struct OrbitCtx {
    pub word_offsets: *const u32,
    pub word_perms: *const WordPerm,
    pub shifts: *const ShiftOp,
    pub lut8s: *const ByteLutOp,
    pub lut8_data: *const [u8; 256],
    pub wide_ops: *const WideAtomOp,
    pub wide_data: *const u64,
    pub num_perms: u32,
    pub num_word_groups: u32,
}

/// Default initial direct-slab state capacity before the first cold grow
/// callback (`256` states = `2 KiB` for 1-word states, well under `StateBatch`'s
/// `MAX_RETAINED_WORDS = 8,192` pool ceiling).
pub(crate) const INITIAL_SLAB_STATES: usize = 256;
/// Minimum initial slab capacity when bounded by a small `word_budget`.
pub(crate) const MIN_SLAB_STATES: usize = 16;
/// Upper bound on words pre-reserved for the initial slab so wide states stay
/// inside `StateBatch`'s `MAX_RETAINED_WORDS` pool threshold (`CODE-15`).
pub(crate) const MAX_INITIAL_SLAB_WORDS: usize = 4096;
/// Maximum per-overflow growth chunk (states) for non-tagged direct slabs.
pub(crate) const MAX_SLAB_CHUNK: usize = 16_384;
/// Maximum per-overflow action-tag scratch capacity (states, `16 KiB`) for
/// fused `tlx_next_all` calls (`CODE-15`).
pub(crate) const MAX_ACTION_SCRATCH_CAP: usize = 4096;

/// Choose the initial direct-slab capacity in states for a `words`-word model,
/// optionally narrowed for a small fused `budget_states` ceiling.
#[inline(always)]
pub(crate) fn initial_slab_states(words: usize, budget_states: Option<usize>) -> usize {
    let by_words = if words == 0 { INITIAL_SLAB_STATES } else { (MAX_INITIAL_SLAB_WORDS / words).clamp(1, INITIAL_SLAB_STATES) };
    match budget_states {
        Some(b) => by_words.min(b.max(MIN_SLAB_STATES)),
        None => by_words,
    }
}

/// C-visible FpSet pre-filter and direct output slab header pointed to at
/// offset 0 of `CallCtx` (`tlx_probe_ctx` in `tlx_abi.h`).
#[repr(C)]
#[derive(Clone, Copy)]
pub struct ProbeCtx {
    pub table_ptr: *const u8,
    pub n: u64,
    pub len: u64,
    pub low_mask: u64,
    pub saved_pending_filtered: u64,
    pub saved_emitted_len: u64,
    pub emitted_count: u64,
    pub pending_filtered: u64,
    pub candidate_fp: u64,
    pub out_words: *mut u64,
    pub out_fps: *mut u64,
    pub out_filtered_before: *mut u64,
    pub out_actions: *mut u32,
    pub slab_base: u64,
    pub slab_cap: u64,
    pub budget_cap: u64,
    pub orbit: *const OrbitCtx,
    pub fp_fn: Option<FpFn>,
    pub fp_ctx: *const c_void,
    pub q_hi_bits: u32,
    pub last_action: u32,
    pub paused_action: u32,
    pub q_hi_mask: u16,
    pub mode: u8,
    pub has_candidate_fp: u8,
    pub has_paused: u8,
    pub _pad: [u8; 7],
}

impl ProbeCtx {
    #[inline(always)]
    pub const fn disabled() -> Self {
        Self {
            table_ptr: std::ptr::null(),
            n: 0,
            len: 0,
            low_mask: 0,
            saved_pending_filtered: 0,
            saved_emitted_len: 0,
            emitted_count: 0,
            pending_filtered: 0,
            candidate_fp: 0,
            out_words: std::ptr::null_mut(),
            out_fps: std::ptr::null_mut(),
            out_filtered_before: std::ptr::null_mut(),
            out_actions: std::ptr::null_mut(),
            slab_base: 0,
            slab_cap: 0,
            budget_cap: u64::MAX,
            orbit: std::ptr::null(),
            fp_fn: None,
            fp_ctx: std::ptr::null(),
            q_hi_bits: 0,
            last_action: u32::MAX,
            paused_action: 0,
            q_hi_mask: 0,
            mode: PROBE_NONE,
            has_candidate_fp: 0,
            has_paused: 0,
            _pad: [0; 7],
        }
    }

    #[inline(always)]
    pub(crate) fn note_action(&mut self, action: u32) {
        if action != self.last_action {
            self.last_action = action;
            self.saved_pending_filtered = self.pending_filtered;
            self.saved_emitted_len = self.emitted_count;
        }
    }

    /// Clear all raw slab pointers and set `slab_cap = 0` so no raw pointer
    /// aliases backing `Vec`s while Rust mutates or reallocates them.
    #[inline(always)]
    pub(crate) fn disarm_slab(&mut self) {
        self.out_words = std::ptr::null_mut();
        self.out_fps = std::ptr::null_mut();
        self.out_filtered_before = std::ptr::null_mut();
        self.out_actions = std::ptr::null_mut();
        self.slab_base = self.emitted_count;
        self.slab_cap = 0;
    }

    /// Record one state appended directly by `emit_cb` (already reflected in
    /// the Rust `Vec` lengths, so `slab_base` advances with `emitted_count`).
    #[inline(always)]
    pub(crate) fn record_host_emit(&mut self) {
        self.emitted_count += 1;
        self.slab_base = self.emitted_count;
    }

    /// Paused action recorded inline by C/JIT or `emit_cb` when `budget_cap`
    /// halted fused `tlx_next_all` expansion.
    #[inline(always)]
    pub(crate) fn paused_action(&self) -> Option<u32> {
        (self.has_paused != 0).then_some(self.paused_action)
    }
}

/// Lifetime-bounded C-ABI descriptor for read-only in-kernel `FpSet` probing
/// (optionally carrying a flat [`OrbitCtx`] for inline C `SmallOrbitTable`
/// canonicalization and/or a direct non-unwinding [`FpFn`] hook).
///
/// Every `RawProbe` represents an active `Raw64` or `Compact48` table view;
/// constructing one requires [`RawProbe::from_raw_parts`] (`unsafe fn`).
#[derive(Clone, Copy)]
pub struct RawProbe<'a> {
    pub(crate) ctx: ProbeCtx,
    pub(crate) orbit: Option<OrbitCtx>,
    _life: PhantomData<&'a ()>,
}

impl<'a> RawProbe<'a> {
    /// Construct an active `RawProbe` for inline C/JIT probing.
    ///
    /// # Safety
    /// - `mode` must be [`PROBE_RAW64`] or [`PROBE_COMPACT48`].
    /// - For [`PROBE_RAW64`], `table_ptr` must be 8-byte aligned and point to
    ///   at least `len` initialized `AtomicU64` slots (`0` = empty, non-zero =
    ///   encoded fp) valid for `'a` with monotonic insert-only concurrent writes.
    /// - For [`PROBE_COMPACT48`], `table_ptr` must be 64-byte aligned and point
    ///   to at least `len.div_ceil(COMPACT_SLOTS_PER_LINE)` initialized 64-byte
    ///   `Line` blocks valid for `'a` with `Release`-published headers
    ///   `>= COMPACT_PUBLISHED_BASE`, `q_hi_bits <= 11`, and
    ///   `q_hi_mask == ((1u32 << q_hi_bits) - 1) as u16`.
    /// - `n >= 2` and `len > n`.
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    pub unsafe fn from_raw_parts(
        table_ptr: *const u8,
        n: u64,
        len: u64,
        low_mask: u64,
        q_hi_bits: u32,
        q_hi_mask: u16,
        mode: u8,
    ) -> RawProbe<'a> {
        debug_assert!(!table_ptr.is_null());
        debug_assert!(mode == PROBE_RAW64 || mode == PROBE_COMPACT48);
        debug_assert!(n >= 2 && len > n);
        RawProbe {
            ctx: ProbeCtx { table_ptr, n, len, low_mask, q_hi_bits, q_hi_mask, mode, ..ProbeCtx::disabled() },
            orbit: None,
            _life: PhantomData,
        }
    }

    /// Attach a direct non-unwinding `extern "C"` fingerprint function for
    /// in-kernel pre-filtering (used by C when `orbit` is absent and by
    /// Cranelift JIT whenever installed).
    ///
    /// # Safety
    /// - `fp_ctx` must remain valid and immutable for the entire lifetime `'a`
    ///   and satisfy `fp_fn`'s expected pointer contract.
    /// - `fp_fn` must be thread-safe, must never unwind across the `extern "C"`
    ///   boundary, and must read at most `words` `u64`s from `state` (ignoring
    ///   `state` when `words == 0`).
    #[inline(always)]
    pub unsafe fn with_fp_fn(mut self, fp_fn: FpFn, fp_ctx: *const c_void) -> RawProbe<'a> {
        self.ctx.fp_fn = Some(fp_fn);
        self.ctx.fp_ctx = fp_ctx;
        self
    }

    /// Attach a flat C-ABI [`OrbitCtx`] for inline C `tlxc_small_orbit_fp`
    /// canonicalization (`1 <= words <= ORBIT_MAX_WORDS`).
    ///
    /// # Safety
    /// - `orbit.num_perms >= 1` and `1 <= orbit.num_word_groups <= ORBIT_MAX_WORDS`.
    /// - `orbit.word_offsets` must point to `num_word_groups` readable `u32`s
    ///   all `< words`, valid for `'a`.
    /// - `orbit.word_perms` must point to `num_word_groups * num_perms` readable
    ///   [`WordPerm`] entries in group-major order valid for `'a`, whose
    ///   `shifts_*`, `lut8s_*`, and `wide_*` ranges are all in-bounds of
    ///   `orbit.shifts`, `orbit.lut8s`/`orbit.lut8_data`, and
    ///   `orbit.wide_ops`/`orbit.wide_data` for `'a`, with every shift in
    ///   `-63..=63` (`!= 0`), every `src_shift`/`dst_shift < 64`, and every
    ///   `lut_idx` and `data_offset + data_len` in-bounds.
    #[inline(always)]
    pub unsafe fn with_orbit(mut self, orbit: OrbitCtx) -> RawProbe<'a> {
        debug_assert!(orbit.num_perms >= 1);
        debug_assert!(orbit.num_word_groups >= 1 && (orbit.num_word_groups as usize) <= ORBIT_MAX_WORDS);
        self.orbit = Some(orbit);
        self
    }

    /// Bind a per-call stack `ProbeCtx` borrowing `self.orbit` (if present) for
    /// the duration of the synchronous native call.
    #[inline(always)]
    pub(crate) fn bind_ctx(&self, budget_cap: u64) -> ProbeCtx {
        let mut ctx = ProbeCtx { budget_cap, ..self.ctx };
        if let Some(ref orbit) = self.orbit {
            ctx.orbit = orbit as *const OrbitCtx;
        }
        ctx
    }
}

/// Output buffers for pre-filtered flat successor emission (`next_dedup` /
/// `next_all_dedup_bounded`).
pub struct DedupBuffers<'a> {
    pub words: &'a mut Vec<u64>,
    pub fps: &'a mut Vec<u64>,
    pub filtered_before: &'a mut Vec<u64>,
}

/// Outcome of a pre-filtered single-action `next_dedup` / `next_mixed_dedup` call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DedupFlatResult {
    pub rc: c_int,
    pub states: usize,
    pub trailing_filtered: u64,
}

/// Outcome of a pre-filtered fused `tlx_next_all` call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DedupNextAllResult {
    pub rc: c_int,
    pub states: usize,
    pub raw_emitted: usize,
    pub trailing_filtered: u64,
    pub failed_action: Option<u32>,
    pub paused_action: Option<u32>,
}

/// `sizeof(tlx_probe_ctx)`.
pub const PROBE_CTX_SIZE: usize = size_of::<ProbeCtx>();
/// `_Alignof(tlx_probe_ctx)`.
pub const PROBE_CTX_ALIGN: usize = align_of::<ProbeCtx>();
/// `sizeof(tlx_orbit_ctx)`.
pub const ORBIT_CTX_SIZE: usize = size_of::<OrbitCtx>();
/// `_Alignof(tlx_orbit_ctx)`.
pub const ORBIT_CTX_ALIGN: usize = align_of::<OrbitCtx>();

const _: () = {
    assert!(ORBIT_CTX_SIZE == 64 && ORBIT_CTX_ALIGN == 8);
    assert!(offset_of!(OrbitCtx, word_offsets) == 0);
    assert!(offset_of!(OrbitCtx, word_perms) == 8);
    assert!(offset_of!(OrbitCtx, shifts) == 16);
    assert!(offset_of!(OrbitCtx, lut8s) == 24);
    assert!(offset_of!(OrbitCtx, lut8_data) == 32);
    assert!(offset_of!(OrbitCtx, wide_ops) == 40);
    assert!(offset_of!(OrbitCtx, wide_data) == 48);
    assert!(offset_of!(OrbitCtx, num_perms) == 56);
    assert!(offset_of!(OrbitCtx, num_word_groups) == 60);

    assert!(PROBE_CTX_SIZE == 176);
    assert!(PROBE_CTX_ALIGN == 8);
    assert!(offset_of!(ProbeCtx, table_ptr) == 0);
    assert!(offset_of!(ProbeCtx, n) == 8);
    assert!(offset_of!(ProbeCtx, len) == 16);
    assert!(offset_of!(ProbeCtx, low_mask) == 24);
    assert!(offset_of!(ProbeCtx, saved_pending_filtered) == 32);
    assert!(offset_of!(ProbeCtx, saved_emitted_len) == 40);
    assert!(offset_of!(ProbeCtx, emitted_count) == 48);
    assert!(offset_of!(ProbeCtx, pending_filtered) == 56);
    assert!(offset_of!(ProbeCtx, candidate_fp) == 64);
    assert!(offset_of!(ProbeCtx, out_words) == 72);
    assert!(offset_of!(ProbeCtx, out_fps) == 80);
    assert!(offset_of!(ProbeCtx, out_filtered_before) == 88);
    assert!(offset_of!(ProbeCtx, out_actions) == 96);
    assert!(offset_of!(ProbeCtx, slab_base) == 104);
    assert!(offset_of!(ProbeCtx, slab_cap) == 112);
    assert!(offset_of!(ProbeCtx, budget_cap) == 120);
    assert!(offset_of!(ProbeCtx, orbit) == 128);
    assert!(offset_of!(ProbeCtx, fp_fn) == 136);
    assert!(offset_of!(ProbeCtx, fp_ctx) == 144);
    assert!(offset_of!(ProbeCtx, q_hi_bits) == 152);
    assert!(offset_of!(ProbeCtx, last_action) == 156);
    assert!(offset_of!(ProbeCtx, paused_action) == 160);
    assert!(offset_of!(ProbeCtx, q_hi_mask) == 164);
    assert!(offset_of!(ProbeCtx, mode) == 166);
    assert!(offset_of!(ProbeCtx, has_candidate_fp) == 167);
    assert!(offset_of!(ProbeCtx, has_paused) == 168);
};

/// Discard any partial trailing run and filtered duplicate count belonging to
/// `action` from `(bufs, runs)` while keeping the committed prefix `0..action`
/// intact, returning `(committed_states, trailing_filtered)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn truncate_dedup_action_tail(
    bufs: &mut DedupBuffers<'_>,
    runs: &mut Vec<(u32, usize)>,
    start_runs: usize,
    start_words: usize,
    start_fps: usize,
    base_count: usize,
    words: usize,
    action: u32,
    raw_emitted: usize,
    probe: &ProbeCtx,
) -> (usize, u64) {
    if probe.last_action != action {
        return (raw_emitted, probe.pending_filtered);
    }
    let states = probe.saved_emitted_len as usize;
    if runs.len() > start_runs && runs.last().is_some_and(|&(act, _)| act == action) {
        runs.pop();
    }
    debug_assert_eq!(runs.last().map_or(base_count, |&(_, end)| end), base_count + states);
    bufs.words.truncate(start_words + states * words);
    bufs.fps.truncate(start_fps + states);
    bufs.filtered_before.truncate(start_fps + states);
    (states, probe.saved_pending_filtered)
}
