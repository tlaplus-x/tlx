//! Read-only, lifetime-bounded pre-filter view over an active unspilled
//! [`FpSet`] table (`Raw64` or `Compact48`).
//!
//! Between `SP_GROW` safepoints, slots in the active `Table` transition
//! monotonically from empty to published (never deleted or moved):
//! - In `Raw64`, each `AtomicU64` slot transitions at most once from `0` to
//!   `encode_fp(fp)`. A relaxed load observing `val == encode_fp(fp)` proves
//!   `fp` is definitely present in `FpSet`.
//! - In `Compact48`, writers publish `lo` (Relaxed) before `hi` (Release) with
//!   `hi >= PUBLISHED_BASE`. An `Acquire` load of `hi` observing `want`
//!   (where `want >= PUBLISHED_BASE` and displacement `d < PROBE_CAP <= 29 <=
//!   d_inline_max`) synchronizes with that publication so a subsequent relaxed
//!   load of `lo` matching `q_lo` proves `fp` is definitely present in `FpSet`.
//!
//! False negatives (empty slot, in-flight claim `< PUBLISHED_BASE`, or probe
//! cluster longer than `PROBE_CAP`) return `false` and fall through to the
//! authoritative `FpSet::insert_by` path. False positives are impossible.

use std::marker::PhantomData;
use std::sync::atomic::{AtomicU64, Ordering};

use super::table::{Line, Storage, Table, PUBLISHED_BASE, SLOTS_48};
use super::FpSet;

/// Probe mode tag: pre-filtering disabled.
pub const PROBE_NONE: u8 = 0;
/// Probe mode tag: `Raw64` (`AtomicU64` slot array).
pub const PROBE_RAW64: u8 = 1;
/// Probe mode tag: `Compact48` (64-byte cache-line quotiented `Line` array).
pub const PROBE_COMPACT48: u8 = 2;

/// Maximum linear probe steps performed by the read-only pre-filter before
/// conservatively falling through to `FpSet::insert_by`. Strictly below the
/// minimum `Compact::d_inline_max` (`29`), so inline header tags never reach
/// the displacement-overflow tag `d_max_tag`.
pub const PROBE_CAP: usize = 8;

/// `Compact48` slots per 64-byte cache line (authoritative schema constant).
pub const COMPACT_SLOTS_PER_LINE: usize = SLOTS_48;
/// `Compact48` minimum published header value (authoritative schema constant).
pub const COMPACT_PUBLISHED_BASE: u16 = PUBLISHED_BASE;
/// `Compact48` cache-line block size in bytes.
pub const COMPACT_LINE_SIZE: usize = std::mem::size_of::<Line>();
/// Byte offset of `Line::lo` within `Line`.
pub const COMPACT_LINE_LO_OFFSET: usize = std::mem::offset_of!(Line, lo);

const _: () = {
    assert!(PROBE_NONE == 0 && PROBE_RAW64 == 1 && PROBE_COMPACT48 == 2);
    assert!(PROBE_CAP > 0 && PROBE_CAP <= 28, "PROBE_CAP must stay strictly below Compact::d_inline_max (min 29)");
    assert!(COMPACT_SLOTS_PER_LINE == 10);
    assert!(COMPACT_PUBLISHED_BASE == 4096);
    assert!(COMPACT_LINE_SIZE == 64);
    assert!(std::mem::offset_of!(Line, hi) == 0);
    assert!(COMPACT_LINE_LO_OFFSET == 24);
    assert!(encode_fp(0) == 1);
    assert!(encode_fp(1) == 1);
    assert!(encode_fp(u64::MAX) == u64::MAX);
};

/// Map a raw 64-bit fingerprint into `FpSet`'s non-zero slot encoding (`0 -> 1`).
#[inline(always)]
pub const fn encode_fp(fp: u64) -> u64 {
    if fp == 0 {
        1
    } else {
        fp
    }
}

/// Raw ABI-ready snapshot of an [`FpProbeView`] for crossing into C (`tlx_probe_ctx`).
#[derive(Clone, Copy, Debug)]
pub struct FpProbeParts {
    pub table_ptr: *const u8,
    pub n: u64,
    pub len: u64,
    pub low_mask: u64,
    pub q_hi_bits: u32,
    pub q_hi_mask: u16,
    pub mode: u8,
}

#[derive(Clone, Copy)]
enum ProbeStorage {
    Raw64,
    Compact48 { low_mask: u64, q_hi_bits: u32, q_hi_mask: u16 },
}

/// Lifetime-bounded read-only view of an active unspilled [`FpSet`] table.
///
/// The lifetime `'a` borrows the owning `&'a FpSet`. Callers must drop every
/// `FpProbeView` before parking at a safepoint or invoking any callback that
/// may trigger `SP_GROW` (`FpSet::grow_to` / `FpSet::rotate`).
#[derive(Clone, Copy)]
pub struct FpProbeView<'a> {
    ptr: *const u8,
    n: usize,
    len: usize,
    storage: ProbeStorage,
    _life: PhantomData<&'a FpSet>,
}

// SAFETY: `FpProbeView` holds only read-only atomic pointers into the live
// `Table` owned by `&'a FpSet`, which is `Sync` under `FpSet`'s exclusive-grow
// contract.
unsafe impl Send for FpProbeView<'_> {}
// SAFETY: Shared references perform only read-only atomic loads.
unsafe impl Sync for FpProbeView<'_> {}

impl<'a> FpProbeView<'a> {
    #[inline]
    pub(super) fn from_table(table: &'a Table) -> Self {
        match &table.storage {
            Storage::Raw64(raw) => FpProbeView {
                ptr: raw.buf.ptr.as_ptr().cast_const(),
                n: raw.n,
                len: raw.len,
                storage: ProbeStorage::Raw64,
                _life: PhantomData,
            },
            Storage::Compact48(c) => FpProbeView {
                ptr: c.buf.ptr.as_ptr().cast_const(),
                n: table.n,
                len: c.len,
                storage: ProbeStorage::Compact48 { low_mask: c.quot.low_mask, q_hi_bits: c.q_hi_bits, q_hi_mask: c.q_hi_mask },
                _life: PhantomData,
            },
        }
    }

    /// Raw parts for FFI (`tlx_probe_ctx`), valid only while `self` is live.
    #[inline(always)]
    pub fn raw_parts(&self) -> FpProbeParts {
        match self.storage {
            ProbeStorage::Raw64 => FpProbeParts {
                table_ptr: self.ptr,
                n: self.n as u64,
                len: self.len as u64,
                low_mask: 0,
                q_hi_bits: 0,
                q_hi_mask: 0,
                mode: PROBE_RAW64,
            },
            ProbeStorage::Compact48 { low_mask, q_hi_bits, q_hi_mask } => FpProbeParts {
                table_ptr: self.ptr,
                n: self.n as u64,
                len: self.len as u64,
                low_mask,
                q_hi_bits,
                q_hi_mask,
                mode: PROBE_COMPACT48,
            },
        }
    }

    /// Bounded read-only membership check (`<= PROBE_CAP` slots).
    ///
    /// Returns `true` ONLY if `raw_fp` is definitively present in the active
    /// `Table`. Returns `false` on an empty slot, an in-flight `Compact48`
    /// claim, or probe lengths exceeding `PROBE_CAP`.
    #[inline(always)]
    pub fn contains_fast(&self, raw_fp: u64) -> bool {
        let fp = encode_fp(raw_fp);
        let home = ((fp as u128 * self.n as u128) >> 64) as usize;
        let limit = (home + PROBE_CAP).min(self.len);
        match self.storage {
            ProbeStorage::Raw64 => {
                let slots = self.ptr.cast::<AtomicU64>();
                for i in home..limit {
                    // SAFETY: `self.ptr` points to `self.len` aligned,
                    // zero-initialized `AtomicU64` slots alive for `'a`, and
                    // `home <= i < limit <= self.len`. Relaxed monotonicity
                    // (`0 -> fp`) guarantees no false positives.
                    let cur = unsafe { (*slots.add(i)).load(Ordering::Relaxed) };
                    if cur == fp {
                        return true;
                    }
                    if cur == 0 {
                        return false;
                    }
                }
                false
            }
            ProbeStorage::Compact48 { low_mask, q_hi_bits, q_hi_mask } => {
                let lines = self.ptr.cast::<Line>();
                let low = fp & low_mask;
                let q_lo = low as u32;
                let q_hi = ((low >> 32) as u16) & q_hi_mask;
                let step = 1u16 << q_hi_bits;
                let mut want = PUBLISHED_BASE | q_hi;
                let mut g = home / SLOTS_48;
                let mut k = home % SLOTS_48;
                for _ in home..limit {
                    // SAFETY: `self.ptr` points to `self.len.div_ceil(SLOTS_48)`
                    // 64-byte-aligned `Line` blocks alive for `'a`, and every
                    // visited `home + d < limit <= self.len` keeps
                    // `g < self.len.div_ceil(SLOTS_48)` and `k < SLOTS_48`.
                    // `Acquire` on `hi` synchronizes with the writer's `Release`
                    // store/CAS after writing `lo`.
                    let ln = unsafe { &*lines.add(g) };
                    let cur = ln.hi[k].load(Ordering::Acquire);
                    if cur == want {
                        if ln.lo[k].load(Ordering::Relaxed) == q_lo {
                            return true;
                        }
                    } else if cur < PUBLISHED_BASE {
                        return false;
                    }
                    want = want.wrapping_add(step);
                    k += 1;
                    if k == SLOTS_48 {
                        k = 0;
                        g += 1;
                    }
                }
                false
            }
        }
    }
}

/// Safe, copyable read-only probe handle referencing an active [`FpSet`].
///
/// Passing `FpProbe<'a>` (rather than a long-lived `FpProbeView<'a>`) across
/// `Model::successors_pipelined_dedup` lets the model re-acquire a fresh
/// [`FpProbeView`] for each non-parking batch generation and drop it strictly
/// before delivering states to callbacks that may park at `SP_GROW`.
#[derive(Clone, Copy)]
pub struct FpProbe<'a>(&'a FpSet);

impl<'a> FpProbe<'a> {
    #[inline(always)]
    pub(super) fn new(set: &'a FpSet) -> Self {
        Self(set)
    }

    /// Borrow a read-only [`FpProbeView`] of the current unspilled `Table`, or
    /// `None` once the set has rotated to disk (`FpSet::spilling`).
    #[inline(always)]
    pub fn view(&self) -> Option<FpProbeView<'a>> {
        self.0.probe_view()
    }
}
