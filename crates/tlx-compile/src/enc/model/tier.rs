//! Native and mixed-mode tier dispatch, adaptive per-function selection,
//! native statistics reporting, and deliberate mismatch injection.
//!
//! `EncModel` runs whole generated functions through the native library or,
//! for functions with host regions, through `mixed`; `choose` decides per
//! mixed function between native and fallback code from the adaptive
//! timings. The layout-miss and definition-shape checks live here because
//! they decide whether a native error widens the layout.

use std::ffi::{c_int, c_void};
use std::mem::{align_of, offset_of, size_of};
use std::sync::atomic::Ordering;
use std::time::Instant;

use tlx_layout::permute::{ByteLutOp, ShiftOp, WideAtomOp, WordPerm};
use tlx_layout::Layout;
use tlx_native::mixed::MixedCx;
use tlx_native::native::{
    DedupNextAllResult, InvAllResult, Mixed, NativeLib, NextAllResult, OrbitByteLutOp, OrbitCtx, OrbitShiftOp, OrbitWideAtomOp,
    OrbitWordPerm, RawProbe, ORBIT_MAX_WORDS,
};
use tlx_runtime::fpset::raw_probe as rt_probe;
use tlx_runtime::fpset::FpProbeView;
use tlx_runtime::stats::{self, Path};
use tlx_runtime::{Model, ModelError};

// Pin tlx-runtime FpSet probe and tlx-layout WordPerm ABI constants/layouts
// against tlx-native / tlx_abi.h (ARCH-01, ARCH-07).
const _: () = {
    use tlx_native::native as nat;
    assert!(rt_probe::PROBE_NONE == nat::PROBE_NONE);
    assert!(rt_probe::PROBE_RAW64 == nat::PROBE_RAW64);
    assert!(rt_probe::PROBE_COMPACT48 == nat::PROBE_COMPACT48);
    assert!(rt_probe::PROBE_CAP == nat::PROBE_CAP);
    assert!(rt_probe::COMPACT_SLOTS_PER_LINE == nat::COMPACT_SLOTS_PER_LINE);
    assert!(rt_probe::COMPACT_PUBLISHED_BASE == nat::COMPACT_PUBLISHED_BASE);
    assert!(rt_probe::COMPACT_LINE_SIZE == nat::COMPACT_LINE_SIZE);
    assert!(rt_probe::COMPACT_LINE_LO_OFFSET == nat::COMPACT_LINE_LO_OFFSET);

    assert!(ORBIT_MAX_WORDS == 8);

    assert!(size_of::<ShiftOp>() == size_of::<OrbitShiftOp>() && align_of::<ShiftOp>() == align_of::<OrbitShiftOp>());
    assert!(offset_of!(ShiftOp, src_mask) == offset_of!(OrbitShiftOp, src_mask));
    assert!(offset_of!(ShiftOp, shift) == offset_of!(OrbitShiftOp, shift));

    assert!(size_of::<ByteLutOp>() == size_of::<OrbitByteLutOp>() && align_of::<ByteLutOp>() == align_of::<OrbitByteLutOp>());
    assert!(offset_of!(ByteLutOp, lut_idx) == offset_of!(OrbitByteLutOp, lut_idx));
    assert!(offset_of!(ByteLutOp, src_shift) == offset_of!(OrbitByteLutOp, src_shift));
    assert!(offset_of!(ByteLutOp, mask) == offset_of!(OrbitByteLutOp, mask));
    assert!(offset_of!(ByteLutOp, dst_shift) == offset_of!(OrbitByteLutOp, dst_shift));

    assert!(size_of::<WideAtomOp>() == size_of::<OrbitWideAtomOp>() && align_of::<WideAtomOp>() == align_of::<OrbitWideAtomOp>());
    assert!(offset_of!(WideAtomOp, mask) == offset_of!(OrbitWideAtomOp, mask));
    assert!(offset_of!(WideAtomOp, data_offset) == offset_of!(OrbitWideAtomOp, data_offset));
    assert!(offset_of!(WideAtomOp, data_len) == offset_of!(OrbitWideAtomOp, data_len));
    assert!(offset_of!(WideAtomOp, src_shift) == offset_of!(OrbitWideAtomOp, src_shift));
    assert!(offset_of!(WideAtomOp, dst_shift) == offset_of!(OrbitWideAtomOp, dst_shift));

    assert!(size_of::<WordPerm>() == size_of::<OrbitWordPerm>() && align_of::<WordPerm>() == align_of::<OrbitWordPerm>());
    assert!(offset_of!(WordPerm, fixed_mask) == offset_of!(OrbitWordPerm, fixed_mask));
    assert!(offset_of!(WordPerm, shifts_off) == offset_of!(OrbitWordPerm, shifts_off));
    assert!(offset_of!(WordPerm, lut8s_off) == offset_of!(OrbitWordPerm, lut8s_off));
    assert!(offset_of!(WordPerm, wide_off) == offset_of!(OrbitWordPerm, wide_off));
    assert!(offset_of!(WordPerm, shifts_len) == offset_of!(OrbitWordPerm, shifts_len));
    assert!(offset_of!(WordPerm, lut8s_len) == offset_of!(OrbitWordPerm, lut8s_len));
    assert!(offset_of!(WordPerm, wide_len) == offset_of!(OrbitWordPerm, wide_len));
};

/// Borrowed context for `factor_sym_fp_cb` on the caller's stack for the
/// duration of a synchronous native dedup call.
pub(super) struct FactorFpCtx<'a> {
    pub(super) fsym: &'a FactorSymmetry,
    pub(super) layout: &'a Layout,
}

/// Borrowed context for `semi_factor_sym_fp_cb` on the caller's stack for the
/// duration of a synchronous native dedup call.
pub(super) struct SemiFactorFpCtx<'a> {
    pub(super) semi: &'a SemiFactorSymmetry,
    pub(super) layout: &'a Layout,
}

/// Borrowed context for `projected_view_fp_cb` on the caller's stack for the
/// duration of a synchronous native dedup call.
pub(super) struct ProjectedViewFpCtx<'a> {
    pub(super) view: &'a ProjectedView,
    pub(super) layout: &'a Layout,
}

/// Direct non-unwinding `extern "C"` fingerprint hook for `SmallOrbitTable`
/// (used by Cranelift JIT and by C when `plan_groups` is non-empty or
/// `words > ORBIT_MAX_WORDS`).
unsafe extern "C" fn small_orbit_fp_cb(fp_ctx: *const c_void, state: *const u64, words: u32) -> u64 {
    // SAFETY: `fp_ctx` is the `&SmallOrbitTable` installed by
    // `raw_probe_small_orbit` for the duration of this synchronous native call;
    // when `words > 0`, `state` points to `words` initialized `u64`s matching
    // the model's layout. `SmallOrbitTable::orbit_fp` is pure word arithmetic
    // and `extern "C"` aborts rather than unwinding across FFI.
    let tbl = unsafe { &*(fp_ctx as *const SmallOrbitTable) };
    let s = if words == 0 { &[] } else { unsafe { std::slice::from_raw_parts(state, words as usize) } };
    tbl.orbit_fp(s)
}

/// Direct non-unwinding `extern "C"` fingerprint hook for `FactorSymmetry`
/// (`|G| > 256` partition-refinement canonicalizer over plain-word states).
unsafe extern "C" fn factor_sym_fp_cb(fp_ctx: *const c_void, state: *const u64, words: u32) -> u64 {
    // SAFETY: `fp_ctx` is the `&FactorFpCtx` installed by
    // `raw_probe_factor_sym` for the duration of this synchronous native call;
    // when `words > 0`, `state` points to `words` initialized `u64`s matching
    // `ctx.layout` (`sem == None`). `orbit_fp_factorized` is infallible and
    // `extern "C"` aborts rather than unwinding across FFI.
    let ctx = unsafe { &*(fp_ctx as *const FactorFpCtx<'_>) };
    let s = if words == 0 { &[] } else { unsafe { std::slice::from_raw_parts(state, words as usize) } };
    orbit_fp_factorized(ctx.fsym, ctx.layout, s, None)
}

/// Direct non-unwinding `extern "C"` fingerprint hook for `SemiFactorSymmetry`
/// (`H x prod_g Sym(K_g)` canonicalizer over plain-word states with `|H| <= 16`).
unsafe extern "C" fn semi_factor_sym_fp_cb(fp_ctx: *const c_void, state: *const u64, words: u32) -> u64 {
    // SAFETY: `fp_ctx` is the `&SemiFactorFpCtx` installed by
    // `raw_probe_semi_factor_sym` for the duration of this synchronous native
    // call; when `words > 0`, `state` points to `words` initialized `u64`s
    // matching `ctx.layout` (`sem == None`). `orbit_fp_semi_factorized` is
    // infallible over non-`Ref`/non-`Dyn` layouts and `extern "C"` aborts
    // rather than unwinding across FFI.
    let ctx = unsafe { &*(fp_ctx as *const SemiFactorFpCtx<'_>) };
    let s = if words == 0 { &[] } else { unsafe { std::slice::from_raw_parts(state, words as usize) } };
    orbit_fp_semi_factorized(ctx.semi, ctx.layout, s, None)
}

/// Convert a lifetime-bounded [`FpProbeView`] into a matching C-ABI [`RawProbe`]
/// whose lifetime is strictly tied to `view`.
#[inline(always)]
pub(super) fn raw_probe_of<'a>(view: &'a FpProbeView<'_>) -> RawProbe<'a> {
    let p = view.raw_parts();
    // SAFETY: `view` borrows the active unspilled `Table` of `&FpSet` for
    // lifetime `'a` while this active worker is not parked at any safepoint
    // (`SP_GROW`/`rotate` cannot run until `view` is dropped before callbacks
    // return to the explorer), and the `const` block above pins all `Raw64` /
    // `Compact48` schema constants to `tlx-native` / `tlx_abi.h`.
    unsafe { RawProbe::from_raw_parts(p.table_ptr, p.n, p.len, p.low_mask, p.q_hi_bits, p.q_hi_mask, p.mode) }
}

/// Build a `RawProbe` for `DedupMode::SmallOrbit`, enabling inline C
/// `tlxc_small_orbit_fp` when `tbl` is pure word-group (`<= ORBIT_MAX_WORDS`)
/// and attaching `small_orbit_fp_cb` for Cranelift JIT and wide/plan tables.
#[inline(always)]
pub(super) fn raw_probe_small_orbit<'a>(view: &'a FpProbeView<'_>, tbl: &'a SmallOrbitTable) -> RawProbe<'a> {
    let raw = raw_probe_of(view);
    // SAFETY: `tbl` is borrowed for `'a` (the entire synchronous native call),
    // and `small_orbit_fp_cb` is thread-safe, non-unwinding `extern "C"`.
    let raw = unsafe { raw.with_fp_fn(small_orbit_fp_cb, (tbl as *const SmallOrbitTable).cast()) };
    if let Some(o) = tbl.raw_word_orbit(ORBIT_MAX_WORDS) {
        let orbit = OrbitCtx {
            word_offsets: o.word_offsets.as_ptr(),
            word_perms: o.word_perms.as_ptr().cast(),
            shifts: o.pool.shifts().as_ptr().cast(),
            lut8s: o.pool.lut8s().as_ptr().cast(),
            lut8_data: o.pool.lut8_data().as_ptr(),
            wide_ops: o.pool.wide_ops().as_ptr().cast(),
            wide_data: o.pool.wide_data().as_ptr(),
            num_perms: o.num_perms,
            num_word_groups: o.word_offsets.len() as u32,
        };
        // SAFETY: all slices in `o` borrow `tbl` for `'a`, `const` assertions
        // above pin `tlx-layout` `WordPerm`/*Op layouts bit-for-bit to
        // `tlx-native` `Orbit*` ABI types, and `SmallOrbitTable::build` /
        // `WordPermBuilder` guarantee all offsets, lengths, and shift ranges.
        unsafe { raw.with_orbit(orbit) }
    } else {
        raw
    }
}

/// Direct non-unwinding `extern "C"` fingerprint hook for plain `ProjectedView`
/// (no `ProjectedOrbit`, no `Shape::Ref`, no `Shape::Dyn`).
unsafe extern "C" fn projected_view_fp_cb(fp_ctx: *const c_void, state: *const u64, words: u32) -> u64 {
    // SAFETY: `fp_ctx` is the `&ProjectedViewFpCtx` installed by
    // `raw_probe_projected_view` for the duration of this synchronous native
    // call; when `words > 0`, `state` points to `words` initialized `u64`s
    // matching `ctx.layout`. `ProjectedView::plain_words_fp` is pure word
    // arithmetic over non-`Ref`/non-`Dyn` slots and `extern "C"` aborts rather
    // than unwinding across FFI.
    let ctx = unsafe { &*(fp_ctx as *const ProjectedViewFpCtx<'_>) };
    let s = if words == 0 { &[] } else { unsafe { std::slice::from_raw_parts(state, words as usize) } };
    ctx.view.plain_words_fp(ctx.layout, s)
}

/// Direct non-unwinding `extern "C"` fingerprint hook for `ProjectedOrbit`
/// (`SmallOrbitTable` or `FactorSymmetry`, no `Shape::Ref`, no `Shape::Dyn`).
unsafe extern "C" fn projected_orbit_fp_cb(fp_ctx: *const c_void, state: *const u64, words: u32) -> u64 {
    // SAFETY: `fp_ctx` is the `&ProjectedOrbit` installed by
    // `raw_probe_projected_orbit` for the duration of this synchronous native
    // call; when `words > 0`, `state` points to `words` initialized `u64`s
    // matching the model's full layout. `ProjectedOrbit::dedup_fp` is
    // infallible over non-`Ref`/non-`Dyn` slots and `extern "C"` aborts rather
    // than unwinding across FFI.
    let orb = unsafe { &*(fp_ctx as *const ProjectedOrbit) };
    let s = if words == 0 { &[] } else { unsafe { std::slice::from_raw_parts(state, words as usize) } };
    orb.dedup_fp(s)
}

/// Build a `RawProbe` for `DedupMode::FactorSym` attaching `factor_sym_fp_cb`.
#[inline(always)]
pub(super) fn raw_probe_factor_sym<'a>(view: &'a FpProbeView<'_>, ctx: &'a FactorFpCtx<'a>) -> RawProbe<'a> {
    let raw = raw_probe_of(view);
    // SAFETY: `ctx` is borrowed for `'a` (the entire synchronous native call),
    // and `factor_sym_fp_cb` is thread-safe, non-unwinding `extern "C"`.
    unsafe { raw.with_fp_fn(factor_sym_fp_cb, (ctx as *const FactorFpCtx<'a>).cast()) }
}

/// Build a `RawProbe` for `DedupMode::SemiFactorSym` attaching `semi_factor_sym_fp_cb`.
#[inline(always)]
pub(super) fn raw_probe_semi_factor_sym<'a>(view: &'a FpProbeView<'_>, ctx: &'a SemiFactorFpCtx<'a>) -> RawProbe<'a> {
    let raw = raw_probe_of(view);
    // SAFETY: `ctx` is borrowed for `'a` (the entire synchronous native call),
    // and `semi_factor_sym_fp_cb` is thread-safe, non-unwinding `extern "C"`.
    unsafe { raw.with_fp_fn(semi_factor_sym_fp_cb, (ctx as *const SemiFactorFpCtx<'a>).cast()) }
}

/// Build a `RawProbe` for `DedupMode::ProjectedView` attaching `projected_view_fp_cb`.
#[inline(always)]
pub(super) fn raw_probe_projected_view<'a>(view: &'a FpProbeView<'_>, ctx: &'a ProjectedViewFpCtx<'a>) -> RawProbe<'a> {
    let raw = raw_probe_of(view);
    // SAFETY: `ctx` is borrowed for `'a` (the entire synchronous native call),
    // and `projected_view_fp_cb` is thread-safe, non-unwinding `extern "C"`.
    unsafe { raw.with_fp_fn(projected_view_fp_cb, (ctx as *const ProjectedViewFpCtx<'a>).cast()) }
}

/// Build a `RawProbe` for `DedupMode::ProjectedOrbit` attaching `projected_orbit_fp_cb`.
#[inline(always)]
pub(super) fn raw_probe_projected_orbit<'a>(view: &'a FpProbeView<'_>, orb: &'a ProjectedOrbit) -> RawProbe<'a> {
    let raw = raw_probe_of(view);
    // SAFETY: `orb` is borrowed for `'a` (the entire synchronous native call),
    // and `projected_orbit_fp_cb` is thread-safe, non-unwinding `extern "C"`.
    unsafe { raw.with_fp_fn(projected_orbit_fp_cb, (orb as *const ProjectedOrbit).cast()) }
}

use super::symmetry::{orbit_fp_factorized, orbit_fp_semi_factorized, FactorSymmetry, SemiFactorSymmetry, SmallOrbitTable};
use super::view::{ProjectedOrbit, ProjectedView};
use super::{EState, EncModel, StateBatch, MIXED};
use crate::cgen::UNSUPPORTED;
use crate::enc::adapt::{self, Choice, ACTION, STATE_PRED, TRANS_PRED};
use crate::enc::mixed::{FastRegions, HostRegions};
use crate::enc::native::Native;
use crate::settings::InjectKind;

impl EncModel {
    // ------------------------------------------------------------------
    // testing: deliberate mismatches

    /// Whether the current eligible result (of an injection of one of
    /// `kinds`) is the one to corrupt.
    pub(super) fn inject_now(&self, kinds: &[InjectKind]) -> Option<InjectKind> {
        let j = self.inject.filter(|j| kinds.contains(&j.kind))?;
        (self.inject_seen.fetch_add(1, Ordering::Relaxed) == j.after).then_some(j.kind)
    }

    /// Corrupt the compiled successors `buf` of `s` (if it is their turn).
    #[cold]
    pub(super) fn inject_successors(&self, s: &EState, buf: &mut StateBatch) {
        if buf.is_empty() {
            return;
        }
        match self.inject_now(&[InjectKind::Drop, InjectKind::Dup, InjectKind::Stale]) {
            Some(InjectKind::Drop) => {
                buf.pop();
            }
            Some(InjectKind::Dup) => buf.dup_last(),
            Some(InjectKind::Stale) => buf.overwrite_last(&s.words),
            _ => {}
        }
    }

    // ------------------------------------------------------------------
    // native functions

    pub(super) fn native_lib(&self, has: impl FnOnce(&Native) -> bool) -> Option<&NativeLib> {
        self.native.as_deref().filter(|n| has(n)).and_then(|n| n.lib())
    }

    /// Run `f` with the mixed-mode side of a call of the native library at
    /// level `level`: this worker's `MixedCx` and the library's regions.
    /// `func`: the function called (`adapt` kind and index), whose region
    /// evaluations the statistics count.
    fn mixed<R>(&self, level: u32, func: Option<(usize, usize)>, f: impl FnOnce(Mixed<'_>) -> R) -> R {
        let table = self.native.as_deref().and_then(|n| n.regions.as_ref()).expect("a library with regions");
        let fast = Some(FastRegions { prog: &self.fast.prog, progs: &self.fast_regions });
        let regions = HostRegions { ip: &self.base.ip, typing: &self.typing, table, memo: self.memo.exec_id(), fast };
        let gc_gen = self.store_gc_gen();
        MIXED.with(|m| match m.try_borrow_mut() {
            Ok(mut m) => {
                let (id, gen, cx) = &mut *m;
                // The decoded-state cache holds states of this model's layout
                // (and pre-GC handles become stale after a value-store sweep).
                if *id != self.id || *gen != gc_gen {
                    *id = self.id;
                    *gen = gc_gen;
                    cx.cache.clear();
                }
                let r = f(Mixed { cx: &mut *cx, regions: &regions, level });
                if stats::on() {
                    let (evals, errors) = table.drain_counts();
                    if let Some((kind, i)) = func {
                        stats::regions(kind, i, evals, errors);
                    }
                }
                r
            }
            // (Not expected: a native call within a native call.)
            Err(_) => f(Mixed { cx: &mut MixedCx::new(), regions: &regions, level }),
        })
    }

    /// `NativeLib::init_flat`, with the library's regions if it has some.
    pub(super) fn lib_init(&self, lib: &NativeLib, buf: &mut StateBatch) -> c_int {
        debug_assert_eq!(buf.stride(), lib.words());
        buf.extend_from_flat(|words| {
            if lib.n_regions() == 0 {
                lib.init_flat(words)
            } else {
                self.mixed(0, None, |m| lib.init_mixed_flat(m, words))
            }
        })
    }

    /// `NativeLib::next_flat` on `s`, with the library's regions if any.
    /// (Inlined: see `compiled_successors`.)
    #[inline(always)]
    pub(super) fn lib_next(&self, lib: &NativeLib, s: &EState, i: usize, buf: &mut StateBatch) -> c_int {
        debug_assert_eq!(buf.stride(), lib.words());
        buf.extend_from_flat(|words| {
            if lib.n_regions() == 0 {
                lib.next_flat(&s.words, i as u32, words)
            } else {
                self.mixed(s.level, Some((ACTION, i)), |m| lib.next_mixed_flat(m, &s.words, i as u32, words))
            }
        })
    }

    /// `NativeLib::next_dedup` / `next_mixed_dedup` on `s` with read-only
    /// in-kernel `FpSet` duplicate pre-filtering.
    #[inline(always)]
    pub(super) fn lib_next_dedup(&self, lib: &NativeLib, s: &EState, i: usize, buf: &mut StateBatch, probe: &RawProbe<'_>) -> c_int {
        debug_assert_eq!(buf.stride(), lib.words());
        buf.extend_from_dedup(|bufs| {
            if lib.n_regions() == 0 {
                lib.next_dedup(&s.words, i as u32, probe, bufs)
            } else {
                self.mixed(s.level, Some((ACTION, i)), |m| lib.next_mixed_dedup(m, &s.words, i as u32, probe, bufs))
            }
        })
    }

    /// Fused `NativeLib::next_all_flat_bounded` on `s` for pure-native action models.
    #[inline(always)]
    pub(super) fn lib_next_all(&self, lib: &NativeLib, s: &EState, prio_count: u32, buf: &mut StateBatch) -> NextAllResult {
        debug_assert_eq!(buf.stride(), lib.words());
        buf.extend_from_flat_tagged(|words, runs| lib.next_all_flat_bounded(&s.words, prio_count, self.fused_word_budget, words, runs))
    }

    /// Fused `NativeLib::next_all_dedup_bounded` on `s` with read-only
    /// in-kernel `FpSet` duplicate pre-filtering.
    #[inline(always)]
    pub(super) fn lib_next_all_dedup(
        &self,
        lib: &NativeLib,
        s: &EState,
        prio_count: u32,
        buf: &mut StateBatch,
        probe: &RawProbe<'_>,
    ) -> DedupNextAllResult {
        debug_assert_eq!(buf.stride(), lib.words());
        buf.extend_from_dedup_tagged(|bufs, runs| {
            lib.next_all_dedup_bounded(&s.words, prio_count, self.fused_word_budget, probe, bufs, runs)
        })
    }

    /// `NativeLib::invariant_raw` (also constraints and liveness state
    /// atoms) on `s` at level `level`, with the library's regions if any.
    pub(super) fn lib_inv(&self, lib: &NativeLib, s: &EState, i: usize, level: u32) -> c_int {
        if lib.n_regions() == 0 {
            return lib.invariant_raw(&s.words, i as u32);
        }
        self.mixed(level, Some((STATE_PRED, i)), |m| lib.invariant_mixed(m, &s.words, i as u32))
    }

    /// Fused `NativeLib::invariants_all_raw` over pure-native invariants
    /// `start .. start + count`.
    #[inline(always)]
    pub(super) fn lib_inv_all(&self, lib: &NativeLib, s: &EState, start: usize, count: usize) -> InvAllResult {
        lib.invariants_all_raw(&s.words, start as u32, count as u32)
    }

    /// `NativeLib::action_property_raw` (also action constraints and
    /// liveness action atoms) on `s -> t` at level `level`, with the
    /// library's regions if any.
    pub(super) fn lib_aprop(&self, lib: &NativeLib, s: &EState, t: &EState, i: usize, level: u32) -> c_int {
        if lib.n_regions() == 0 {
            return lib.action_property_raw(&s.words, &t.words, i as u32);
        }
        self.mixed(level, Some((TRANS_PRED, i)), |m| lib.action_property_mixed(m, &s.words, &t.words, i as u32))
    }

    /// Whether function `i` of `kind` (`adapt::ACTION`, ...) is native and
    /// calls host regions.
    fn is_mixed(&self, kind: usize, i: usize) -> bool {
        self.native.as_deref().is_some_and(|n| {
            let v = match kind {
                ACTION => &n.has.mixed_actions,
                STATE_PRED => &n.has.mixed_invariants,
                _ => &n.has.mixed_action_properties,
            };
            v.get(i).copied().unwrap_or(false)
        })
    }

    /// How to run function `i` of `kind` now: natively (if it is), or, for
    /// a mixed function whose fallback is faster (`adapt`), by its
    /// fallback.
    #[inline]
    pub(super) fn choose(&self, kind: usize, i: usize) -> Choice {
        if self.adapt && self.is_mixed(kind, i) {
            if let Some(lib) = self.lib_id() {
                let warm = if self.memo.exec_id() != 0 { adapt::WARM } else { 0 };
                let choice = adapt::choose(self.id, lib, kind, i, warm);
                self.report_adaptive(kind, i);
                return choice;
            }
        }
        Choice { native: true, timed: false }
    }

    /// Catch accidental cross-model state use in debug builds. Release keeps
    /// the state/codec representation unchanged (see docs/unsafe-audit.md).
    #[inline]
    pub(super) fn check_state_model(&self, s: &EState) {
        #[cfg(debug_assertions)]
        assert_eq!(s.model, self.id, "EState belongs to another EncModel");
        #[cfg(not(debug_assertions))]
        let _ = s;
    }

    /// The identity of the native library in use (it changes when the C
    /// library replaces the JIT one).
    fn lib_id(&self) -> Option<usize> {
        self.native.as_deref().and_then(|n| n.lib_slot())
    }

    /// A timed call (`Choice::timed`) of function `i` of `kind` started at
    /// `t0`, of which `excluded` nanoseconds were spent outside it.
    pub(super) fn record(&self, kind: usize, i: usize, c: Choice, t0: Instant, excluded: u64) {
        let ns = (t0.elapsed().as_nanos() as u64).saturating_sub(excluded);
        adapt::record(self.id, self.lib_id().unwrap_or(0), kind, i, c.native, ns);
        self.report_adaptive(kind, i);
    }

    fn report_adaptive(&self, kind: usize, i: usize) {
        if stats::on() {
            let name = match kind {
                ACTION => self.base.action_names()[i].as_str(),
                STATE_PRED => self.invariants[i].name.as_ref(),
                _ => self.aprops[i].name.as_ref(),
            };
            adapt::report(self.id, kind, i, name);
        }
    }

    /// The statistics path of a native call of function `i` of `kind`.
    pub(super) fn native_path(&self, kind: usize, i: usize) -> Path {
        if self.is_mixed(kind, i) {
            Path::Mixed
        } else {
            Path::Native
        }
    }

    /// Name predicates at native indices, including constraints and escaped
    /// layouts. Each layout's registered region source is frozen on retirement.
    pub(in crate::enc) fn report_native_regions(&self) {
        // Search starts install the public property names. Extend them after
        // the run to name constraint tallies at their native predicate indices.
        stats::set_names(
            self.base.action_names(),
            &self.invariants.iter().map(|p| p.name.to_string()).collect::<Vec<_>>(),
            &self.aprops.iter().map(|p| p.name.to_string()).collect::<Vec<_>>(),
        );
        if !stats::on() {
            return;
        }
        if let Some(e) = &self.escape {
            for m in e.models() {
                m.report_native_regions();
            }
        }
    }

    /// `-stats`: the memo tables' hit rates and the host regions that took
    /// the most time, as report sections.
    pub(in crate::enc) fn report_stats(&self) {
        self.memo.report_stats();
        if let Some(e) = &self.escape {
            e.report();
            let vars: Vec<&str> = self.base.ip.prog.vars.iter().map(|v| &*v.name).collect();
            for (i, version) in e.models().iter().enumerate() {
                if let Some(t) = version.native.as_deref().and_then(|n| n.regions.as_ref()) {
                    stats::set_section(
                        &format!("escape version {i} mixed-mode regions by time (all workers; memo hits included)"),
                        t.report(&vars),
                    );
                    stats::set_section(
                        &format!("escape version {i} mixed-mode region evaluations by state variable read"),
                        t.report_by_var(&vars),
                    );
                }
            }
        }
        if let Some(t) = self.native.as_deref().and_then(|n| n.regions.as_ref()).filter(|_| stats::on()) {
            let vars: Vec<&str> = self.base.ip.prog.vars.iter().map(|v| &*v.name).collect();
            let text = t.report(&vars);
            if !text.is_empty() {
                stats::set_section("mixed-mode regions by time (all workers; memo hits included)", text);
                stats::set_section("mixed-mode region evaluations by state variable read", t.report_by_var(&vars));
            }
        }
        if let Some(t) = self.native.as_deref().and_then(|n| n.refops()).filter(|_| stats::on()) {
            let text = t.report();
            if !text.is_empty() {
                stats::set_section("value store operations called by native code", text);
            }
        }
    }

    /// Native build events since the last call, and whether a build is
    /// still running.
    pub(in crate::enc) fn native_events(&self) -> (Vec<String>, bool) {
        self.native.as_ref().map_or((Vec::new(), false), |n| n.take_events())
    }

    /// Interpret a native predicate's return code: Some(whether it holds),
    /// or None to evaluate it with the interpreter instead (unsupported, or
    /// a runtime error, which the interpreter reports exactly).
    pub(super) fn native_verdict(&self, rc: c_int, states: &[&EState]) -> Result<Option<bool>, ModelError> {
        match rc {
            1 => Ok(Some(true)),
            0 => Ok(Some(false)),
            UNSUPPORTED => Ok(None),
            _ => {
                // (After the search a miss widens nothing: the interpreter
                // decides, see `restartable`.)
                if self.restartable && self.escape.is_none() && !self.def_shapes.is_empty() {
                    self.check_def_fit(states)?;
                }
                Ok(None)
            }
        }
    }

    /// After a native predicate error: if a materialized definition's value
    /// does not fit its shape, record the miss (the run restarts widened).
    fn check_def_fit(&self, states: &[&EState]) -> Result<(), ModelError> {
        for s in states {
            // SAFETY: the matching encoder/program produced these words.
            // Active Dyn handles were published before this call.
            let vals = unsafe { self.layout.decode_state_unchecked(&s.words) };
            for (i, (d, shape)) in self.def_shapes.iter().enumerate() {
                if let Ok(v) = self.base.ip.eval_def_in_state(*d, &vals) {
                    if !shape.contains(&v) {
                        return Err(Self::record_miss(&self.def_miss, i, v));
                    }
                }
            }
        }
        Ok(())
    }
}
