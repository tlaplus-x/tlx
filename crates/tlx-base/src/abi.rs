//! Shared C-ABI POD schemas and constants (`ARCH-07`).
//!
//! Pure layout-only definitions with zero TLA+ semantics and zero `unsafe`
//! code, shared between `tlx-layout`, `tlx-runtime`, `tlx-native`, and
//! `tlx-compile` so Rust, generated C (`tlx_abi.h`), and Cranelift JIT consume
//! one authoritative schema.

use std::mem::{align_of, offset_of, size_of};

/// Probe mode tag: pre-filtering disabled (`TLXC_PROBE_NONE`).
pub const PROBE_NONE: u8 = 0;
/// Probe mode tag: `Raw64` `AtomicU64` slot array (`TLXC_PROBE_RAW64`).
pub const PROBE_RAW64: u8 = 1;
/// Probe mode tag: `Compact48` 64-byte cache-line `Line` array (`TLXC_PROBE_COMPACT48`).
pub const PROBE_COMPACT48: u8 = 2;

/// Maximum read-only linear probe steps in Rust/C/JIT (`TLXC_PROBE_CAP`).
/// Strictly below `Compact::d_inline_max` (`29`) so inline header tags never
/// reach the displacement-overflow tag `d_max_tag`.
pub const PROBE_CAP: usize = 8;

/// `Compact48` slots per 64-byte cache line (`TLXC_COMPACT_SLOTS_PER_LINE`).
pub const COMPACT_SLOTS_PER_LINE: usize = 10;
/// `Compact48` minimum published header value (`TLXC_COMPACT_PUBLISHED_BASE`).
pub const COMPACT_PUBLISHED_BASE: u16 = 4096;
/// `Compact48` cache-line block size in bytes (`sizeof(tlx_compact_line)`).
pub const COMPACT_LINE_SIZE: usize = 64;
/// Byte offset of `Line::lo` within `Line` (`offsetof(tlx_compact_line, lo)`).
pub const COMPACT_LINE_LO_OFFSET: usize = 24;

/// Signed bit-shift operation in a [`WordPerm`] (`tlx_shift_op` in `tlx_abi.h`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShiftOp {
    pub src_mask: u64,
    pub shift: i8,
    pub _pad: [u8; 7],
}

/// 8-bit byte-gather LUT operation in a [`WordPerm`] (`tlx_byte_lut_op` in `tlx_abi.h`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ByteLutOp {
    pub lut_idx: u32,
    pub src_shift: u8,
    pub mask: u8,
    pub dst_shift: u8,
    pub _pad: u8,
}

/// Wide (`> 8`-bit) atom lookup operation in a [`WordPerm`] (`tlx_wide_atom_op` in `tlx_abi.h`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WideAtomOp {
    pub mask: u64,
    pub data_offset: u32,
    pub data_len: u32,
    pub src_shift: u8,
    pub dst_shift: u8,
    pub _pad: [u8; 6],
}

/// Straight-line permutation kernel for one 64-bit word (`tlx_word_perm` in `tlx_abi.h`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WordPerm {
    pub fixed_mask: u64,
    pub shifts_off: u32,
    pub lut8s_off: u32,
    pub wide_off: u32,
    pub shifts_len: u8,
    pub lut8s_len: u8,
    pub wide_len: u8,
    pub _pad: u8,
}

impl WordPerm {
    pub const IDENTITY: Self =
        Self { fixed_mask: u64::MAX, shifts_off: 0, lut8s_off: 0, wide_off: 0, shifts_len: 0, lut8s_len: 0, wide_len: 0, _pad: 0 };
}

const _: () = {
    assert!(PROBE_NONE == 0 && PROBE_RAW64 == 1 && PROBE_COMPACT48 == 2);
    assert!(PROBE_CAP > 0 && PROBE_CAP <= 28, "PROBE_CAP must stay strictly below Compact::d_inline_max (min 29)");
    assert!(COMPACT_SLOTS_PER_LINE == 10);
    assert!(COMPACT_PUBLISHED_BASE == 4096);
    assert!(COMPACT_LINE_SIZE == 64);
    assert!(COMPACT_LINE_LO_OFFSET == 24);

    assert!(size_of::<ShiftOp>() == 16 && align_of::<ShiftOp>() == 8);
    assert!(offset_of!(ShiftOp, src_mask) == 0);
    assert!(offset_of!(ShiftOp, shift) == 8);

    assert!(size_of::<ByteLutOp>() == 8 && align_of::<ByteLutOp>() == 4);
    assert!(offset_of!(ByteLutOp, lut_idx) == 0);
    assert!(offset_of!(ByteLutOp, src_shift) == 4);
    assert!(offset_of!(ByteLutOp, mask) == 5);
    assert!(offset_of!(ByteLutOp, dst_shift) == 6);

    assert!(size_of::<WideAtomOp>() == 24 && align_of::<WideAtomOp>() == 8);
    assert!(offset_of!(WideAtomOp, mask) == 0);
    assert!(offset_of!(WideAtomOp, data_offset) == 8);
    assert!(offset_of!(WideAtomOp, data_len) == 12);
    assert!(offset_of!(WideAtomOp, src_shift) == 16);
    assert!(offset_of!(WideAtomOp, dst_shift) == 17);

    assert!(size_of::<WordPerm>() == 24 && align_of::<WordPerm>() == 8);
    assert!(offset_of!(WordPerm, fixed_mask) == 0);
    assert!(offset_of!(WordPerm, shifts_off) == 8);
    assert!(offset_of!(WordPerm, lut8s_off) == 12);
    assert!(offset_of!(WordPerm, wide_off) == 16);
    assert!(offset_of!(WordPerm, shifts_len) == 20);
    assert!(offset_of!(WordPerm, lut8s_len) == 21);
    assert!(offset_of!(WordPerm, wide_len) == 22);
};
