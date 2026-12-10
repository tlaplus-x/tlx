//! Host callbacks (`tlx_host` in `tlx_abi.h`), per-call context (`CallCtx`),
//! and direct-slab arm/commit/grow management for generated C and Cranelift JIT
//! code.

use std::ffi::{c_int, c_void};
use std::marker::PhantomData;
use std::mem::MaybeUninit;

use crate::mixed::{Arg, Args, Kind, MixedCx, Out, RefOpsScope, RegionEnv, Regions};
use crate::native::{Host, ERR, OK, STOP};
use crate::probe::{ProbeCtx, INITIAL_SLAB_STATES, MAX_ACTION_SCRATCH_CAP, MAX_SLAB_CHUNK, PROBE_NONE};

/// Discard any partial trailing run belonging to `action` from `(out, runs)`
/// while keeping the committed prefix `0..action` intact, returning the number
/// of committed states appended by the current call.
#[allow(clippy::too_many_arguments)]
pub(crate) fn truncate_action_tail(
    out: &mut Vec<u64>,
    runs: &mut Vec<(u32, usize)>,
    start_runs: usize,
    start_words: usize,
    base_count: usize,
    words: usize,
    action: u32,
    raw_emitted: usize,
) -> usize {
    if runs.len() > start_runs && runs.last().is_some_and(|&(act, _)| act == action) {
        runs.pop();
        let committed_end = if runs.len() > start_runs { runs.last().unwrap().1 } else { base_count };
        let states = committed_end - base_count;
        out.truncate(start_words + states * words);
        states
    } else {
        raw_emitted
    }
}

/// Append one emitted state's `action` tag ending at state index `end` to the
/// run-length `runs` table without mutating entries before `start_runs`.
#[inline(always)]
fn push_action_run(runs: &mut Vec<(u32, usize)>, start_runs: usize, action: u32, end: usize) {
    if runs.len() > start_runs {
        if let Some((act, prev_end)) = runs.last_mut() {
            if *act == action {
                *prev_end = end;
                return;
            }
        }
    }
    runs.push((action, end));
}

/// Per-call scratch storage for `ProbeCtx::out_actions` in fused `tlx_next_all`
/// calls: stays on the caller's stack (`1 KiB`) for `<= 256` states and
/// upgrades to a temporary heap `Vec<u32>` (capped at [`MAX_ACTION_SCRATCH_CAP`]
/// and dropped on call exit) only on large bursts (`CODE-15`).
///
/// The stack backing array is referenced only through a raw `stack_ptr`
/// (never via a live `&mut` inside `CallCtx`) so reborrowing `&mut CallCtx` in
/// FFI callbacks (`eval_cb`, `ref_op_cb`, etc.) cannot invalidate `out_actions`
/// under Stacked Borrows / Tree Borrows.
pub(crate) struct ActionScratch<'stack> {
    stack_ptr: *mut u32,
    heap: Vec<u32>,
    _stack: PhantomData<&'stack mut [MaybeUninit<u32>; INITIAL_SLAB_STATES]>,
}

impl<'stack> ActionScratch<'stack> {
    #[inline]
    pub(crate) fn new(stack: &'stack mut [MaybeUninit<u32>; INITIAL_SLAB_STATES]) -> Self {
        Self { stack_ptr: stack.as_mut_ptr().cast::<u32>(), heap: Vec::new(), _stack: PhantomData }
    }

    #[inline]
    fn prepare(&mut self, want: usize) -> usize {
        let want = want.clamp(1, MAX_ACTION_SCRATCH_CAP);
        if self.heap.capacity() == 0 && want <= INITIAL_SLAB_STATES {
            return INITIAL_SLAB_STATES;
        }
        debug_assert!(self.heap.is_empty());
        if self.heap.capacity() < want {
            self.heap.reserve(want - self.heap.len());
        }
        self.heap.capacity()
    }

    #[inline]
    fn as_mut_ptr(&mut self) -> *mut u32 {
        if self.heap.capacity() > 0 {
            self.heap.as_mut_ptr()
        } else {
            self.stack_ptr
        }
    }

    /// Fold `n` initialized action tags written by C/JIT into run-length `runs`.
    ///
    /// # Safety
    /// Exactly `n` `u32` elements starting at `self.as_mut_ptr()` must have
    /// been initialized by C/JIT since the last `prepare`/`fold_into_runs`.
    #[inline]
    unsafe fn fold_into_runs(&mut self, n: usize, mut end: usize, start_runs: usize, runs: &mut Vec<(u32, usize)>) {
        if self.heap.capacity() > 0 {
            assert!(n <= self.heap.capacity(), "inline action slab count {n} exceeds heap capacity {}", self.heap.capacity());
            // SAFETY: caller guarantees `0..n` were initialized by C/JIT.
            unsafe { self.heap.set_len(n) };
            for &act in self.heap.iter() {
                end += 1;
                push_action_run(runs, start_runs, act, end);
            }
            self.heap.clear();
        } else {
            assert!(n <= INITIAL_SLAB_STATES, "inline action slab count {n} exceeds stack capacity {INITIAL_SLAB_STATES}");
            for i in 0..n {
                // SAFETY: `self.stack_ptr` is valid for `INITIAL_SLAB_STATES`
                // aligned `u32`s for `'stack`, and caller guarantees `0..n`
                // were initialized by C/JIT.
                let act = unsafe { self.stack_ptr.add(i).read() };
                end += 1;
                push_action_run(runs, start_runs, act, end);
            }
        }
    }
}

/// Stack-owned state for `EmitSink::Flat`.
pub(crate) struct FlatSink<'buf> {
    pub(crate) out: &'buf mut Vec<u64>,
    pub(crate) count: usize,
    pub(crate) next_chunk: usize,
}

/// Stack-owned state for `EmitSink::FlatTagged`, kept out-of-line so `EmitSink`
/// and `CallCtx` stay small on non-tagged calls.
pub(crate) struct FlatTaggedSink<'buf> {
    pub(crate) out: &'buf mut Vec<u64>,
    pub(crate) runs: &'buf mut Vec<(u32, usize)>,
    pub(crate) base_count: usize,
    pub(crate) start_runs: usize,
    pub(crate) count: usize,
    pub(crate) next_chunk: usize,
    pub(crate) actions: ActionScratch<'buf>,
}

/// Stack-owned state for `EmitSink::DedupFlat`, kept out-of-line so `EmitSink`
/// and `CallCtx` do not bloat on non-dedup predicate/action calls.
pub(crate) struct DedupFlatSink<'buf> {
    pub(crate) out: &'buf mut Vec<u64>,
    pub(crate) fps: &'buf mut Vec<u64>,
    pub(crate) filtered_before: &'buf mut Vec<u64>,
    pub(crate) filter: &'buf dyn Fn(&[u64]) -> Option<u64>,
    pub(crate) count: usize,
    pub(crate) next_chunk: usize,
}

/// Stack-owned state for `EmitSink::DedupFlatTagged`, kept out-of-line so
/// `EmitSink` and `CallCtx` do not bloat on non-dedup predicate/action calls.
pub(crate) struct DedupTaggedSink<'buf> {
    pub(crate) out: &'buf mut Vec<u64>,
    pub(crate) fps: &'buf mut Vec<u64>,
    pub(crate) filtered_before: &'buf mut Vec<u64>,
    pub(crate) runs: &'buf mut Vec<(u32, usize)>,
    pub(crate) base_count: usize,
    pub(crate) start_runs: usize,
    pub(crate) filter: &'buf dyn Fn(&[u64]) -> Option<u64>,
    pub(crate) count: usize,
    pub(crate) next_chunk: usize,
    pub(crate) actions: ActionScratch<'buf>,
}

/// Destination for states emitted by generated code through direct `ProbeCtx`
/// slabs or `host->emit`.
pub(crate) enum EmitSink<'sink, 'buf> {
    /// Append `cx.words` words contiguously to `out` and count emitted states
    /// directly without `Box<[u64]>` allocation or per-transition `catch_unwind`.
    Flat(FlatSink<'buf>),
    /// Append `cx.words` words contiguously to `out` and record run-length
    /// `(action_id, end_state_idx)` spans in `runs` for fused multi-action calls,
    /// pausing cleanly at the next distinct action once `budget_cap` states have
    /// been emitted.
    FlatTagged(&'sink mut FlatTaggedSink<'buf>),
    /// Pre-filtered single-action flat slab: drops duplicates before touching
    /// `out` and records precomputed `fps` + `filtered_before` for unseen states.
    DedupFlat(&'sink mut DedupFlatSink<'buf>),
    /// Pre-filtered fused multi-action flat slab (`tlx_next_all`).
    DedupFlatTagged(&'sink mut DedupTaggedSink<'buf>),
    /// Invoke a host callback with a borrowed `&[u64]` slice under `catch_unwind`.
    Slice(&'sink mut dyn FnMut(&[u64], u32) -> bool),
    /// Ignore emitted states (predicates never emit).
    Discard,
}

impl EmitSink<'_, '_> {
    #[inline]
    pub(crate) fn emitted(&self) -> usize {
        match self {
            EmitSink::Flat(s) => s.count,
            EmitSink::FlatTagged(s) => s.count,
            EmitSink::DedupFlat(s) => s.count,
            EmitSink::DedupFlatTagged(s) => s.count,
            EmitSink::Slice(_) | EmitSink::Discard => 0,
        }
    }
}

/// Per-call context passed through the C ABI.
///
/// `probe` MUST remain the first field (`offset_of!(CallCtx, probe) == 0`) so
/// generated C and JIT code can read `((const tlx_ctx_hdr *)cx)->probe`
/// (`NULL` when direct-slab / inline pre-filtering is disabled).
#[repr(C)]
pub(crate) struct CallCtx<'a, 'sink, 'buf> {
    pub(crate) probe: *mut ProbeCtx,
    pub(crate) words: usize,
    pub(crate) out: EmitSink<'sink, 'buf>,
    pub(crate) error: Option<u32>,
    pub(crate) miss: Option<u32>,
    /// Number of times `emit_cb` was invoked during this call (`0` on the
    /// steady-state direct-slab fast path).
    pub(crate) emit_cb_calls: u64,
    /// Value arena, state cache and the panic of a callback (resumed after
    /// the call returns).
    pub(crate) mx: &'a mut MixedCx,
    pub(crate) regions: Option<&'a dyn Regions>,
    pub(crate) refops: Option<&'a dyn RefOpsScope>,
    pub(crate) level: u32,
}

const _: () = assert!(std::mem::offset_of!(CallCtx<'_, '_, '_>, probe) == 0);

#[inline(always)]
fn grow_chunk(chunk: usize) -> usize {
    chunk.saturating_mul(2).clamp(INITIAL_SLAB_STATES, MAX_SLAB_CHUNK)
}

#[inline(always)]
fn reserve_words_slab(out: &mut Vec<u64>, words: usize, chunk: usize) -> usize {
    if words == 0 {
        return chunk.max(1);
    }
    let max_states = (isize::MAX as usize / std::mem::size_of::<u64>()) / words;
    let want = chunk.clamp(1, max_states);
    let spare_states = (out.capacity() - out.len()) / words;
    if spare_states < want {
        out.reserve(want * words);
    }
    (out.capacity() - out.len()) / words
}

#[inline(always)]
fn reserve_u64_slab(buf: &mut Vec<u64>, chunk: usize) -> usize {
    let want = chunk.max(1);
    let spare = buf.capacity() - buf.len();
    if spare < want {
        buf.reserve(want);
    }
    buf.capacity() - buf.len()
}

#[inline(always)]
fn words_spare_ptr(out: &mut Vec<u64>, words: usize) -> *mut u64 {
    if words == 0 {
        std::ptr::null_mut()
    } else {
        // SAFETY: `out.len() <= out.capacity()`, and `reserve_words_slab` just
        // ensured at least `words` spare elements in `out`'s live allocation.
        unsafe { out.as_mut_ptr().add(out.len()) }
    }
}

#[inline(always)]
fn u64_spare_ptr(buf: &mut Vec<u64>) -> *mut u64 {
    // SAFETY: `buf.len() <= buf.capacity()`, and `reserve_u64_slab` just
    // ensured at least 1 spare element in `buf`'s live allocation.
    unsafe { buf.as_mut_ptr().add(buf.len()) }
}

impl CallCtx<'_, '_, '_> {
    /// Reserve spare capacity in `self.out`'s backing `Vec`s and publish direct
    /// writable pointers into `self.probe` right before entering C/JIT code.
    ///
    /// Called only after `self` is pinned at its final stack address so no
    /// subsequent move or `&mut Vec` reborrow invalidates the published raw
    /// pointers before C/JIT finishes or re-enters `emit_cb`.
    pub(crate) fn arm_slab(&mut self) {
        if self.probe.is_null() {
            return;
        }
        // SAFETY: `self.probe` points to the stack-owned `ProbeCtx` valid for
        // this entire native call, and generated code is not currently running.
        let probe = unsafe { &mut *self.probe };
        let words = self.words;
        match &mut self.out {
            EmitSink::Flat(s) => {
                let cap = reserve_words_slab(s.out, words, s.next_chunk);
                probe.out_words = words_spare_ptr(s.out, words);
                probe.out_fps = std::ptr::null_mut();
                probe.out_filtered_before = std::ptr::null_mut();
                probe.out_actions = std::ptr::null_mut();
                probe.slab_base = probe.emitted_count;
                probe.slab_cap = cap as u64;
            }
            EmitSink::FlatTagged(s) => {
                let want = s.next_chunk.min(MAX_ACTION_SCRATCH_CAP);
                let words_cap = reserve_words_slab(s.out, words, want);
                let act_cap = s.actions.prepare(want);
                let cap = words_cap.min(act_cap);
                probe.out_words = words_spare_ptr(s.out, words);
                probe.out_fps = std::ptr::null_mut();
                probe.out_filtered_before = std::ptr::null_mut();
                probe.out_actions = s.actions.as_mut_ptr();
                probe.slab_base = probe.emitted_count;
                probe.slab_cap = cap as u64;
            }
            EmitSink::DedupFlat(s) => {
                if probe.mode == PROBE_NONE {
                    probe.disarm_slab();
                    return;
                }
                let words_cap = reserve_words_slab(s.out, words, s.next_chunk);
                let fps_cap = reserve_u64_slab(s.fps, s.next_chunk);
                let fb_cap = reserve_u64_slab(s.filtered_before, s.next_chunk);
                let cap = words_cap.min(fps_cap).min(fb_cap);
                probe.out_words = words_spare_ptr(s.out, words);
                probe.out_fps = u64_spare_ptr(s.fps);
                probe.out_filtered_before = u64_spare_ptr(s.filtered_before);
                probe.out_actions = std::ptr::null_mut();
                probe.slab_base = probe.emitted_count;
                probe.slab_cap = cap as u64;
            }
            EmitSink::DedupFlatTagged(s) => {
                if probe.mode == PROBE_NONE {
                    probe.disarm_slab();
                    return;
                }
                let want = s.next_chunk.min(MAX_ACTION_SCRATCH_CAP);
                let words_cap = reserve_words_slab(s.out, words, want);
                let fps_cap = reserve_u64_slab(s.fps, want);
                let fb_cap = reserve_u64_slab(s.filtered_before, want);
                let act_cap = s.actions.prepare(want);
                let cap = words_cap.min(fps_cap).min(fb_cap).min(act_cap);
                probe.out_words = words_spare_ptr(s.out, words);
                probe.out_fps = u64_spare_ptr(s.fps);
                probe.out_filtered_before = u64_spare_ptr(s.filtered_before);
                probe.out_actions = s.actions.as_mut_ptr();
                probe.slab_base = probe.emitted_count;
                probe.slab_cap = cap as u64;
            }
            EmitSink::Slice(_) | EmitSink::Discard => {
                probe.disarm_slab();
            }
        }
    }

    /// Commit any states written directly into the armed `ProbeCtx` slab by
    /// C/JIT into the Rust `Vec` lengths (and fold action tags into `runs`),
    /// then clear all raw pointers on `self.probe`.
    ///
    /// Returns `true` if the armed slab was completely filled (`n == prev_cap > 0`),
    /// signaling that a cold overflow should grow `next_chunk`.
    pub(crate) fn commit_slab(&mut self) -> bool {
        if self.probe.is_null() {
            return false;
        }
        // SAFETY: `self.probe` points to the stack-owned `ProbeCtx` for this
        // call, and generated code is paused or returned while Rust executes.
        let probe = unsafe { &mut *self.probe };
        let prev_cap = probe.slab_cap;
        assert!(
            probe.emitted_count >= probe.slab_base,
            "ProbeCtx emitted_count ({}) regressed below slab_base ({})",
            probe.emitted_count,
            probe.slab_base
        );
        let n_u64 = probe.emitted_count - probe.slab_base;
        assert!(n_u64 <= prev_cap, "ProbeCtx wrote {n_u64} states exceeding armed slab_cap {prev_cap}");
        let n = n_u64 as usize;
        let words = self.words;
        if n > 0 {
            match &mut self.out {
                EmitSink::Flat(s) => {
                    commit_words(s.out, words, n);
                    s.count += n;
                }
                EmitSink::FlatTagged(s) => {
                    commit_words(s.out, words, n);
                    // SAFETY: `out_actions` was armed from `s.actions` with capacity
                    // `>= prev_cap >= n`, and C/JIT initialized slots `0..n`.
                    unsafe { s.actions.fold_into_runs(n, s.base_count + s.count, s.start_runs, s.runs) };
                    s.count += n;
                }
                EmitSink::DedupFlat(s) => {
                    commit_words(s.out, words, n);
                    commit_dedup_meta(s.fps, s.filtered_before, n);
                    s.count += n;
                }
                EmitSink::DedupFlatTagged(s) => {
                    commit_words(s.out, words, n);
                    commit_dedup_meta(s.fps, s.filtered_before, n);
                    // SAFETY: `out_actions` was armed from `s.actions` with capacity
                    // `>= prev_cap >= n`, and C/JIT initialized slots `0..n`.
                    unsafe { s.actions.fold_into_runs(n, s.base_count + s.count, s.start_runs, s.runs) };
                    s.count += n;
                }
                EmitSink::Slice(_) | EmitSink::Discard => {
                    unreachable!("non-slab EmitSink cannot have armed slab writes");
                }
            }
        }
        probe.disarm_slab();
        prev_cap > 0 && n_u64 == prev_cap
    }
}

#[inline(always)]
fn commit_words(out: &mut Vec<u64>, words: usize, n: usize) {
    if words > 0 {
        let new_len = out.len() + n * words;
        assert!(new_len <= out.capacity(), "inline slab word commit {new_len} exceeds capacity {}", out.capacity());
        // SAFETY: `arm_slab` reserved at least `slab_cap * words` spare words
        // at `out_words`, and C/JIT initialized the prefix `0..n * words` (`n <= slab_cap`).
        unsafe { out.set_len(new_len) };
    }
}

#[inline(always)]
fn commit_dedup_meta(fps: &mut Vec<u64>, filtered_before: &mut Vec<u64>, n: usize) {
    let new_fps = fps.len() + n;
    let new_fb = filtered_before.len() + n;
    assert!(new_fps <= fps.capacity() && new_fb <= filtered_before.capacity());
    // SAFETY: `arm_slab` reserved at least `slab_cap` spare `u64`s in both
    // `fps` and `filtered_before` when `mode != PROBE_NONE`, and C/JIT
    // initialized `0..n` (`n <= slab_cap`) in both buffers.
    unsafe {
        fps.set_len(new_fps);
        filtered_before.set_len(new_fb);
    }
}

/// Resolve a candidate state's fingerprint from either C/JIT's inline pre-probe
/// (`cx.probe.has_candidate_fp != 0`) or the Rust `filter` callback (catching
/// any panic before crossing `extern "C"`). Returns `Ok(Some(fp))` to emit,
/// `Ok(None)` if filtered as duplicate, or `Err(())` if `filter` panicked.
#[inline(always)]
fn resolve_dedup_fp(
    probe: &mut ProbeCtx,
    mx: &mut MixedCx,
    state: *const u64,
    words: usize,
    filter: &dyn Fn(&[u64]) -> Option<u64>,
) -> Result<Option<u64>, ()> {
    if probe.has_candidate_fp != 0 {
        probe.has_candidate_fp = 0;
        return Ok(Some(probe.candidate_fp));
    }
    let s: &[u64] = if words == 0 {
        &[]
    } else {
        // SAFETY: `words > 0`, so `state` points to `words` readable `u64`s
        // for the duration of this `emit_cb` call.
        unsafe { std::slice::from_raw_parts(state, words) }
    };
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| filter(s))) {
        Ok(res) => Ok(res),
        Err(p) => {
            mx.panic = Some(p);
            Err(())
        }
    }
}

#[inline(always)]
unsafe fn push_state_words(out: &mut Vec<u64>, state: *const u64, words: usize) {
    if words > 0 {
        // SAFETY: caller's contract (`words > 0`, so `state` points to `words`
        // readable `u64`s for the duration of this `emit_cb` call).
        let s = unsafe { std::slice::from_raw_parts(state, words) };
        out.extend_from_slice(s);
    }
}

// SAFETY: the callbacks are only called by generated code during a
// `NativeLib::call_mixed`, with the `CallCtx` of that call (exclusively
// borrowed by it for the whole call) and, for `emit`, a pointer to a state
// of `words` words (when `words > 0`); for `eval`, see `native.rs` module docs.

unsafe extern "C" fn emit_cb(cx: *mut c_void, state: *const u64, action: u32) -> c_int {
    // SAFETY: see above.
    let cx = unsafe { &mut *(cx as *mut CallCtx) };
    cx.emit_cb_calls += 1;
    if cx.mx.panic.is_some() {
        return STOP;
    }
    let overflowed = cx.commit_slab();
    let words = cx.words;
    let probe_ptr = cx.probe;
    let rearm = match &mut cx.out {
        EmitSink::Flat(s) => {
            // SAFETY: see above.
            unsafe { push_state_words(s.out, state, words) };
            s.count += 1;
            if !probe_ptr.is_null() {
                // SAFETY: `probe_ptr` points to the stack-owned `ProbeCtx` for this call.
                unsafe { (*probe_ptr).record_host_emit() };
                if overflowed {
                    s.next_chunk = grow_chunk(s.next_chunk);
                }
                true
            } else {
                false
            }
        }
        EmitSink::FlatTagged(s) => {
            debug_assert!(!probe_ptr.is_null());
            // SAFETY: `FlatTagged` is installed only by `next_all_flat_bounded`
            // with a stack-owned `&mut ProbeCtx` valid for the entire call.
            let probe = unsafe { &mut *probe_ptr };
            probe.note_action(action);
            if probe.emitted_count >= probe.budget_cap && probe.saved_emitted_len > 0 {
                probe.paused_action = action;
                probe.has_paused = 1;
                return STOP;
            }
            // SAFETY: see above.
            unsafe { push_state_words(s.out, state, words) };
            s.count += 1;
            probe.record_host_emit();
            push_action_run(s.runs, s.start_runs, action, s.base_count + s.count);
            if overflowed {
                s.next_chunk = grow_chunk(s.next_chunk);
            }
            true
        }
        EmitSink::DedupFlat(s) => {
            debug_assert!(!probe_ptr.is_null());
            // SAFETY: `DedupFlat` is installed only by `next_dedup` /
            // `next_mixed_dedup` with a stack-owned `&mut ProbeCtx` valid for
            // the entire call, and no other reference aliases it inside `emit_cb`.
            let probe = unsafe { &mut *probe_ptr };
            let fp = match resolve_dedup_fp(probe, cx.mx, state, words, s.filter) {
                Ok(Some(fp)) => fp,
                Ok(None) => {
                    probe.pending_filtered += 1;
                    return OK;
                }
                Err(()) => return STOP,
            };
            // SAFETY: see above.
            unsafe { push_state_words(s.out, state, words) };
            s.fps.push(fp);
            s.filtered_before.push(probe.pending_filtered);
            probe.pending_filtered = 0;
            s.count += 1;
            probe.record_host_emit();
            if probe.mode != PROBE_NONE {
                if overflowed {
                    s.next_chunk = grow_chunk(s.next_chunk);
                }
                true
            } else {
                false
            }
        }
        EmitSink::DedupFlatTagged(s) => {
            debug_assert!(!probe_ptr.is_null());
            // SAFETY: `DedupFlatTagged` is installed only by `next_all_dedup_bounded`
            // with a stack-owned `&mut ProbeCtx` valid for the entire call.
            let probe = unsafe { &mut *probe_ptr };
            let fp = match resolve_dedup_fp(probe, cx.mx, state, words, s.filter) {
                Ok(Some(fp)) => fp,
                Ok(None) => {
                    probe.note_action(action);
                    probe.pending_filtered += 1;
                    return OK;
                }
                Err(()) => return STOP,
            };
            probe.note_action(action);
            if probe.emitted_count >= probe.budget_cap && probe.saved_emitted_len > 0 {
                probe.paused_action = action;
                probe.has_paused = 1;
                return STOP;
            }
            // SAFETY: see above.
            unsafe { push_state_words(s.out, state, words) };
            s.fps.push(fp);
            s.filtered_before.push(probe.pending_filtered);
            probe.pending_filtered = 0;
            s.count += 1;
            probe.record_host_emit();
            push_action_run(s.runs, s.start_runs, action, s.base_count + s.count);
            if probe.mode != PROBE_NONE {
                if overflowed {
                    s.next_chunk = grow_chunk(s.next_chunk);
                }
                true
            } else {
                false
            }
        }
        EmitSink::Slice(cb) => {
            let s: &[u64] = if words == 0 {
                &[]
            } else {
                // SAFETY: see above (`words > 0`, so `state` points to
                // `words` readable `u64`s for the duration of this callback).
                unsafe { std::slice::from_raw_parts(state, words) }
            };
            return match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cb(s, action))) {
                Ok(true) => OK,
                Ok(false) => STOP,
                Err(p) => {
                    cx.mx.panic = Some(p);
                    STOP
                }
            };
        }
        EmitSink::Discard => return OK,
    };
    if rearm {
        cx.arm_slab();
    }
    OK
}

/// Run a mixed-mode callback body, catching a panic (kept in the
/// `MixedCx`, resumed after the call; the callback then returns `failed`).
/// After a panic, callbacks do nothing and return `failed`.
fn guarded<R>(cx: &mut CallCtx, failed: R, f: impl FnOnce(&mut CallCtx) -> R) -> R {
    if cx.mx.panic.is_some() {
        return failed;
    }
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(&mut *cx))) {
        Ok(r) => r,
        Err(p) => {
            cx.mx.panic = Some(p);
            failed
        }
    }
}

// SAFETY: called only by generated code with the `CallCtx` of the current
// `NativeLib::call_mixed` (see the contract on `emit_cb`).
unsafe extern "C" fn eval_cb(cx: *mut c_void, rid: u32, s0: *const u64, s1: *const u64, args: *const Arg, out: *mut u64) -> c_int {
    // SAFETY: see above.
    let cx = unsafe { &mut *(cx as *mut CallCtx) };
    guarded(cx, ERR, |cx| {
        let regions = cx.regions.expect("generated code called host->eval without a region table");
        assert!(rid < regions.len(), "region {rid} out of range ({} regions)", regions.len());
        let sig = regions.sig(rid);
        let words = cx.words;
        // SAFETY: see above: state pointers are NULL or point to `words`
        // words.
        let state = |p: *const u64| (!p.is_null()).then(|| unsafe { std::slice::from_raw_parts(p, words) });
        let mx = &mut *cx.mx;
        mx.evals += 1;
        let r = {
            // SAFETY: see above: `args` holds the region's inputs.
            let args = unsafe { Args::new(&sig.inputs, args, &mx.arena) };
            let mut env = RegionEnv { s0: state(s0), s1: state(s1), level: cx.level, cache: &mut mx.cache };
            regions.eval(rid, &args, &mut env)
        };
        let v = match r {
            Ok(v) => v,
            Err(e) => {
                mx.failed(e);
                return ERR;
            }
        };
        // SAFETY: see above: `out` has room for the region's result.
        unsafe {
            match (sig.result, v) {
                (Kind::Scalar, Out::Int(i)) => *out = i as u64,
                (Kind::Scalar, Out::Bool(b)) => *out = b as u64,
                (Kind::Words(n), Out::Words(w)) => {
                    assert_eq!(w.len(), n as usize, "region {rid}: result of {} words, expected {n}", w.len());
                    std::ptr::copy_nonoverlapping(w.as_ptr(), out, w.len());
                }
                (Kind::Handle, Out::Val(v)) => *out = mx.push(v),
                (k, v) => panic!("region {rid}: result {v:?} does not match its kind {k:?}"),
            }
        }
        OK
    })
}

// SAFETY: called only by generated code with the `CallCtx` of the current
// `NativeLib::call_mixed` (see the contract on `emit_cb`).
unsafe extern "C" fn elems_cb(cx: *mut c_void, set: u64, sorted: u32, first: *mut u64, n: *mut u64) -> c_int {
    // SAFETY: see above.
    let cx = unsafe { &mut *(cx as *mut CallCtx) };
    guarded(cx, ERR, |cx| match cx.mx.elems(set, sorted != 0) {
        Ok((f, k)) => {
            // SAFETY: the generated code passes pointers to two variables.
            unsafe {
                *first = f;
                *n = k;
            }
            OK
        }
        Err(e) => {
            cx.mx.failed(e);
            ERR
        }
    })
}

// SAFETY: called only by generated code with the `CallCtx` of the current
// `NativeLib::call_mixed` (see the contract on `emit_cb`).
unsafe extern "C" fn mark_cb(cx: *mut c_void) -> u64 {
    // SAFETY: see above.
    let cx = unsafe { &mut *(cx as *mut CallCtx) };
    cx.mx.mark()
}

// SAFETY: called only by generated code with the `CallCtx` of the current
// `NativeLib::call_mixed` (see the contract on `emit_cb`).
unsafe extern "C" fn release_cb(cx: *mut c_void, mark: u64) {
    // SAFETY: see above.
    let cx = unsafe { &mut *(cx as *mut CallCtx) };
    guarded(cx, (), |cx| cx.mx.release(mark))
}

// SAFETY: called only by generated code with the `CallCtx` of the current
// `NativeLib::call_mixed` (see the contract on `emit_cb`).
unsafe extern "C" fn error_cb(cx: *mut c_void, err_id: u32) {
    // SAFETY: see above.
    unsafe { (*(cx as *mut CallCtx)).error = Some(err_id) };
}

// SAFETY: called only by generated code with the `CallCtx` of the current
// `NativeLib::call_mixed` (see the contract on `emit_cb`).
unsafe extern "C" fn miss_cb(cx: *mut c_void, var: u32) {
    // SAFETY: see above.
    unsafe { (*(cx as *mut CallCtx)).miss = Some(var) };
}

// SAFETY: called only by generated code with the `CallCtx` of the current
// `NativeLib::call_mixed` (see the contract on `emit_cb`); `args` and `out`
// as `RefOps::run` requires (the library was generated for this table).
unsafe extern "C" fn ref_op_cb(cx: *mut c_void, op: u32, args: *const u64, out: *mut u64) -> c_int {
    // SAFETY: see above.
    let cx = unsafe { &mut *(cx as *mut CallCtx) };
    guarded(cx, ERR, |cx| {
        let ops = cx.refops.expect("generated code called host->ref_op without an operation table");
        assert!(op < ops.len(), "value store operation {op} out of range ({} operations)", ops.len());
        // SAFETY: see above.
        if unsafe { ops.run(op, args, out) } {
            OK
        } else {
            ERR
        }
    })
}

// SAFETY: called only by generated code with the `CallCtx` of the current
// `NativeLib::call_mixed` (see the contract on `emit_cb`).
unsafe extern "C" fn ref_elems_cb(cx: *mut c_void, set: u64, first: *mut *const u64, n: *mut u64) -> c_int {
    // SAFETY: see above.
    let cx = unsafe { &mut *(cx as *mut CallCtx) };
    guarded(cx, ERR, |cx| {
        let ops = cx.refops.expect("generated code called host->ref_elems without an operation table");
        match ops.elems(set) {
            Some(es) => {
                // SAFETY: the generated code passes pointers to two variables;
                // `RefOpsScope` pins the value store for the entire native call.
                unsafe {
                    *first = es.as_ptr();
                    *n = es.len() as u64;
                }
                OK
            }
            None => ERR,
        }
    })
}

/// Host callbacks; they expect a `CallCtx` as context.
pub(crate) static HOST: Host = Host {
    emit: emit_cb,
    error: error_cb,
    miss: miss_cb,
    eval: eval_cb,
    elems: elems_cb,
    mark: mark_cb,
    release: release_cb,
    ref_op: ref_op_cb,
    ref_elems: ref_elems_cb,
};
