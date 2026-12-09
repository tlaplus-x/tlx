//! C-ABI descriptor (`ProbeCtx`, `RawProbe`) and pre-filtered slab outcomes
//! for read-only in-kernel `FpSet` duplicate pre-filtering.
//!
//! `CallCtx` stores an optional `*mut ProbeCtx` at byte offset `0`
//! (`tlx_ctx_hdr` in `tlx_abi.h`, `NULL` for non-dedup calls), allowing
//! generated C code (`tlx_emit_state`) to hash states and probe the active
//! `FpSet` table inline without crossing `host->emit` for duplicate successors
//! and without bloating non-dedup `CallCtx` or `Call` frames.

use std::ffi::c_int;
use std::marker::PhantomData;

/// Probe mode constants mirrored in `tlx_abi.h` (`TLXC_PROBE_*`).
pub const PROBE_NONE: u8 = 0;
pub const PROBE_RAW64: u8 = 1;
pub const PROBE_COMPACT48: u8 = 2;
/// Maximum read-only linear probe steps in C (`TLXC_PROBE_CAP`).
pub const PROBE_CAP: usize = 8;
/// `Compact48` schema constants mirrored in `tlx_abi.h` (`TLXC_COMPACT_*`).
pub const COMPACT_SLOTS_PER_LINE: usize = 10;
pub const COMPACT_PUBLISHED_BASE: u16 = 4096;
pub const COMPACT_LINE_SIZE: usize = 64;
pub const COMPACT_LINE_LO_OFFSET: usize = 24;

/// C-visible FpSet pre-filter header placed at offset 0 of `CallCtx`
/// (`tlx_probe_ctx` in `tlx_abi.h`).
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
    pub q_hi_bits: u32,
    pub last_action: u32,
    pub q_hi_mask: u16,
    pub mode: u8,
    pub has_candidate_fp: u8,
    pub _pad: u32,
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
            q_hi_bits: 0,
            last_action: u32::MAX,
            q_hi_mask: 0,
            mode: PROBE_NONE,
            has_candidate_fp: 0,
            _pad: 0,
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
    /// Disabled inline C probe (generated C calls `h->emit` directly).
    #[inline(always)]
    pub const fn disabled() -> RawProbe<'static> {
        RawProbe { ctx: ProbeCtx::disabled(), _life: PhantomData }
    }

    /// Construct an active `RawProbe` for inline C probing.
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
    assert!(PROBE_CTX_SIZE == 88);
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
    assert!(std::mem::offset_of!(ProbeCtx, q_hi_bits) == 72);
    assert!(std::mem::offset_of!(ProbeCtx, last_action) == 76);
    assert!(std::mem::offset_of!(ProbeCtx, q_hi_mask) == 80);
    assert!(std::mem::offset_of!(ProbeCtx, mode) == 82);
    assert!(std::mem::offset_of!(ProbeCtx, has_candidate_fp) == 83);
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
