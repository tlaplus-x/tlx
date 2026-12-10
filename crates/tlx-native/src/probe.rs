//! C-ABI descriptor (`ProbeCtx`, `RawProbe`) and pre-filtered / direct-slab
//! outcomes for in-kernel `FpSet` duplicate pre-filtering and zero-callback
//! state emission.
//!
//! `CallCtx` stores an optional `*mut ProbeCtx` at byte offset `0`
//! (`tlx_ctx_hdr` in `tlx_abi.h`, `NULL` for `EmitSink::Slice` / `Discard`),
//! allowing generated C and Cranelift JIT code (`tlx_emit_state`) to hash
//! states, probe the active `FpSet` table inline, and append emitted states
//! directly into pre-reserved `Vec` spare capacity without crossing
//! `host->emit` except on cold slab overflow or custom Rust filters.

use std::ffi::c_int;
use std::marker::PhantomData;

/// Probe mode constants mirrored in `tlx_abi.h` (`TLXC_PROBE_*`).
pub const PROBE_NONE: u8 = 0;
pub const PROBE_RAW64: u8 = 1;
pub const PROBE_COMPACT48: u8 = 2;
/// Maximum read-only linear probe steps in C/JIT (`TLXC_PROBE_CAP`).
pub const PROBE_CAP: usize = 8;
/// `Compact48` schema constants mirrored in `tlx_abi.h` (`TLXC_COMPACT_*`).
pub const COMPACT_SLOTS_PER_LINE: usize = 10;
pub const COMPACT_PUBLISHED_BASE: u16 = 4096;
pub const COMPACT_LINE_SIZE: usize = 64;
pub const COMPACT_LINE_LO_OFFSET: usize = 24;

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

/// Lifetime-bounded C-ABI descriptor for read-only in-kernel `FpSet` probing.
///
/// Safe callers can construct only [`RawProbe::disabled`]; enabling an active
/// table pointer requires [`RawProbe::from_raw_parts`] (`unsafe fn`).
#[derive(Clone, Copy)]
pub struct RawProbe<'a> {
    pub(crate) ctx: ProbeCtx,
    _life: PhantomData<&'a ()>,
}

impl<'a> RawProbe<'a> {
    /// Disabled inline FpSet probe (dedup calls fall back to the Rust `filter`
    /// callback through `h->emit`).
    #[inline(always)]
    pub const fn disabled() -> RawProbe<'static> {
        RawProbe { ctx: ProbeCtx::disabled(), _life: PhantomData }
    }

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
        RawProbe { ctx: ProbeCtx { table_ptr, n, len, low_mask, q_hi_bits, q_hi_mask, mode, ..ProbeCtx::disabled() }, _life: PhantomData }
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
pub const PROBE_CTX_SIZE: usize = std::mem::size_of::<ProbeCtx>();
/// `_Alignof(tlx_probe_ctx)`.
pub const PROBE_CTX_ALIGN: usize = std::mem::align_of::<ProbeCtx>();

const _: () = {
    assert!(PROBE_CTX_SIZE == 152);
    assert!(PROBE_CTX_ALIGN == 8);
    assert!(std::mem::offset_of!(ProbeCtx, table_ptr) == 0);
    assert!(std::mem::offset_of!(ProbeCtx, n) == 8);
    assert!(std::mem::offset_of!(ProbeCtx, len) == 16);
    assert!(std::mem::offset_of!(ProbeCtx, low_mask) == 24);
    assert!(std::mem::offset_of!(ProbeCtx, saved_pending_filtered) == 32);
    assert!(std::mem::offset_of!(ProbeCtx, saved_emitted_len) == 40);
    assert!(std::mem::offset_of!(ProbeCtx, emitted_count) == 48);
    assert!(std::mem::offset_of!(ProbeCtx, pending_filtered) == 56);
    assert!(std::mem::offset_of!(ProbeCtx, candidate_fp) == 64);
    assert!(std::mem::offset_of!(ProbeCtx, out_words) == 72);
    assert!(std::mem::offset_of!(ProbeCtx, out_fps) == 80);
    assert!(std::mem::offset_of!(ProbeCtx, out_filtered_before) == 88);
    assert!(std::mem::offset_of!(ProbeCtx, out_actions) == 96);
    assert!(std::mem::offset_of!(ProbeCtx, slab_base) == 104);
    assert!(std::mem::offset_of!(ProbeCtx, slab_cap) == 112);
    assert!(std::mem::offset_of!(ProbeCtx, budget_cap) == 120);
    assert!(std::mem::offset_of!(ProbeCtx, q_hi_bits) == 128);
    assert!(std::mem::offset_of!(ProbeCtx, last_action) == 132);
    assert!(std::mem::offset_of!(ProbeCtx, paused_action) == 136);
    assert!(std::mem::offset_of!(ProbeCtx, q_hi_mask) == 140);
    assert!(std::mem::offset_of!(ProbeCtx, mode) == 142);
    assert!(std::mem::offset_of!(ProbeCtx, has_candidate_fp) == 143);
    assert!(std::mem::offset_of!(ProbeCtx, has_paused) == 144);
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
