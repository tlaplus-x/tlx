//! Out-of-line helpers called by JIT code (the counterparts of the C
//! `runtime.h` functions that are not inlined). All take and return `i64`
//! (pointers and sizes included) so that one signature shape fits all;
//! status results are 1 = ok, 0 = runtime error.
//!
//! Generated-call contract: sizes are nonnegative, arithmetic fits usize/i64,
//! and every span is contained in one allocation and at most isize::MAX bytes.
//! u64 pointers are non-null and 8-byte aligned even for empty spans. Inputs
//! are initialized encodings matching the verified IR; the owning generated
//! frame/statics stay live throughout the call. No Rust borrow escapes it.
//! Mutable spans are exclusive; overlapping sorted-set inputs are copied
//! before borrowing output. Iterator storage is aligned for SubsetsIter and
//! disjoint from all buffers. Expected evaluation failures return 0; verified
//! shapes, capacities and plans must prevent bounds/arithmetic panics, since
//! these extern C helpers cannot unwind through generated frames.

use tlx_value::arith;

use crate::exec::encops;
use crate::ir::SetOp;

/// # Safety
/// p spans n initialized, aligned u64s in one allocation, live and immutable
/// for the returned lifetime; the module contract applies even when n is 0.
unsafe fn words<'a>(p: i64, n: usize) -> &'a [u64] {
    // SAFETY: the caller establishes the readable span and borrow lifetime.
    unsafe { std::slice::from_raw_parts(p as *const u64, n) }
}

/// # Safety
/// p is non-null and u64-aligned even for n == 0, and spans n initialized
/// words in one live allocation (at most isize::MAX bytes). The caller has
/// exclusive access for the returned lifetime, with no overlapping input
/// references. Uninitialized output slots must be written before calling.
unsafe fn words_mut<'a>(p: i64, n: usize) -> &'a mut [u64] {
    // SAFETY: the caller establishes the initialized, exclusive span above;
    // all helper callers keep the borrow within the generated function call.
    unsafe { std::slice::from_raw_parts_mut(p as *mut u64, n) }
}

/// # Safety
/// As words_mut, but the exclusive output allocation may be uninitialized.
/// Existing contents are discarded; no live input may overlap this span.
#[inline]
unsafe fn output_words<'a>(p: i64, n: usize) -> &'a mut [u64] {
    // SAFETY: raw writes accept uninitialized storage; the caller supplies
    // the full exclusive span. Initialize before creating any Rust reference.
    unsafe { (p as *mut u64).write_bytes(0, n) };
    // SAFETY: all n words are now initialized, with the same exclusive lifetime.
    unsafe { words_mut(p, n) }
}

pub extern "C" fn memmove(dst: i64, src: i64, bytes: i64) -> i64 {
    if bytes > 0 {
        // SAFETY: both byte spans are live for bytes bytes; copy permits
        // overlap. Generated code supplies nonnegative, representable sizes.
        unsafe { std::ptr::copy(src as *const u8, dst as *mut u8, bytes as usize) };
    }
    0
}

pub extern "C" fn memzero(dst: i64, bytes: i64) -> i64 {
    if bytes > 0 {
        // SAFETY: dst exclusively owns bytes writable bytes; raw writes do
        // not require initialized contents and retain no pointer or reference.
        unsafe { std::ptr::write_bytes(dst as *mut u8, 0, bytes as usize) };
    }
    0
}

/// 1 if the `n` words at `a` and `b` are equal.
pub extern "C" fn eq_words(a: i64, b: i64, n: i64) -> i64 {
    // SAFETY: both inputs span n initialized immutable words for this call.
    unsafe { (words(a, n as usize) == words(b, n as usize)) as i64 }
}

/// Compute `tlx_native::fp_words` on the `n` state words at `s` (used by JIT
/// `emit_slab` when `words > 8` to keep Cranelift compile times flat on wide
/// states).
pub extern "C" fn fp_words(s: i64, n: i64) -> i64 {
    // SAFETY: `s` spans `n` initialized, 8-byte aligned state words in the
    // current JIT frame (see module contract).
    let slice = unsafe { words(s, n as usize) };
    tlx_native::fp_words(slice) as i64
}

/// A result through `r`: 1 = ok, 0 = runtime error.
fn out(v: tlx_value::Result<i64>, r: i64) -> i64 {
    let Ok(v) = v else { return 0 };
    // SAFETY: r is an aligned exclusive one-word result slot in the current
    // generated frame. A raw write initializes it without forming a reference.
    unsafe { *(r as *mut i64) = v };
    1
}

/// `tlx_divn` (`arith::div_naturals`); result through `r`.
pub extern "C" fn divn(a: i64, b: i64, r: i64) -> i64 {
    out(arith::div_naturals(a, b), r)
}

/// `tlx_pow` (`arith::pow`); result through `r`.
pub extern "C" fn pow(a: i64, b: i64, r: i64) -> i64 {
    out(arith::pow(a, b), r)
}

/// `tlx_gcd` (`arith::gcd`); result through `r`.
pub extern "C" fn gcd(a: i64, b: i64, r: i64) -> i64 {
    out(arith::gcd(a, b), r)
}

/// Whether the `n`-word ranges at `a` and `b` overlap.
fn overlap(a: i64, an: usize, b: i64, bn: usize) -> bool {
    a < b + 8 * bn as i64 && b < a + 8 * an as i64
}

/// The sorted-array set at `s` (elements of `n` words), up to its last
/// element.
///
/// # Safety
/// s has a readable header and 1 + header * n initialized words, all in
/// one live allocation. That computed span satisfies words' size contract.
unsafe fn sorted_set<'a>(s: i64, n: usize) -> &'a [u64] {
    // SAFETY: the caller supplies the header and the complete initialized
    // element span it describes; the verified shape bounds the multiplication.
    unsafe { words(s, 1 + words(s, 1)[0] as usize * n) }
}

/// `tlx_sorted_member(s, x, n)`.
pub extern "C" fn sorted_member(s: i64, x: i64, n: i64) -> i64 {
    let n = n as usize;
    // SAFETY: s is an initialized sorted set and x spans its n-word element
    // encoding; both immutable borrows end before returning to generated code.
    let (s, x) = unsafe { (sorted_set(s, n), words(x, n)) };
    encops::sorted_member(s, x, n) as i64
}

/// `tlx_sorted_insert(out, words, s, x, n, max_card)`.
pub extern "C" fn sorted_insert(out: i64, nwords: i64, s: i64, x: i64, n: i64, max_card: i64) -> i64 {
    let (nw, n) = (nwords as usize, n as usize);
    // (Copied only if `out` overlaps an input: this runs once per
    // successor.)
    let copy;
    // SAFETY: s spans nw initialized words and x spans n. If out overlaps
    // either, copy both inputs so no input reference aliases the output borrow.
    let (src, x) = unsafe {
        if overlap(out, nw, s, nw) || overlap(out, nw, x, n) {
            copy = (words(s, nw).to_vec(), words(x, n).to_vec());
            (&copy.0[..], &copy.1[..])
        } else {
            (words(s, nw), words(x, n))
        }
    };
    // SAFETY: out spans nw writable words; any overlapping inputs were copied
    // above. Initialize the fresh slot before borrowing it for the safe helper.
    let o = unsafe { output_words(out, nw) };
    encops::sorted_insert(o, src, x, n, max_card as u64) as i64
}

/// `tlx_sorted_add(s, x, n, max_card)`: insert in place (`s` has room for
/// `max_card` elements).
pub extern "C" fn sorted_add(s: i64, x: i64, n: i64, max_card: i64) -> i64 {
    let n = n as usize;
    // SAFETY: s has an initialized one-word header, read before mutable access.
    let len = unsafe { words(s, 1)[0] } as usize;
    // The generated set buffer has room for one more element below max_card.
    let cap = 1 + (len + 1).min(max_card.max(0) as usize).max(len) * n;
    let mut local = [0u64; 16];
    let heap;
    // (Copied: `x` may point into `s`.)
    let x: &[u64] = if n <= local.len() {
        // SAFETY: x spans n initialized words, copied before s is mutably
        // borrowed, including when the input points inside the set storage.
        local[..n].copy_from_slice(unsafe { words(x, n) });
        &local[..n]
    } else {
        // SAFETY: the same initialized x span is copied into owned storage.
        heap = unsafe { words(x, n) }.to_vec();
        &heap
    };
    let live = 1 + len * n;
    // SAFETY: s owns cap writable words; its header and len elements are
    // already initialized. Initialize only the newly exposed tail, after
    // copying the possibly overlapping x input, before forming the full slice.
    unsafe { (s as *mut u64).add(live).write_bytes(0, cap - live) };
    // SAFETY: the complete cap-word span is now initialized and exclusive;
    // x references only the local copy, not this mutable slice.
    let sw = unsafe { words_mut(s, cap) };
    encops::sorted_add(sw, x, n, max_card as u64) as i64
}

/// `tlx_sorted_op(op, out, words, a, b, n, max_card)`: union (0),
/// intersection (1), difference (2) of sorted-array sets.
pub extern "C" fn sorted_op(op: i64, out: i64, nwords: i64, a: i64, b: i64, n: i64, max_card: i64) -> i64 {
    let (nw, n) = (nwords as usize, n as usize);
    let op = match op {
        0 => SetOp::Union,
        1 => SetOp::Inter,
        _ => SetOp::Diff,
    };
    let copy;
    // SAFETY: a/b contain initialized headers and their complete element
    // spans. Copy both if output overlaps either before making a mutable slice.
    let (av, bv) = unsafe {
        let (av, bv) = (sorted_set(a, n), sorted_set(b, n));
        if overlap(out, nw, a, av.len()) || overlap(out, nw, b, bv.len()) {
            copy = (av.to_vec(), bv.to_vec());
            (&copy.0[..], &copy.1[..])
        } else {
            (av, bv)
        }
    };
    // SAFETY: out spans nw exclusive writable words; retained inputs are
    // disjoint (or owned copies). Initialize before borrowing the output.
    let o = unsafe { output_words(out, nw) };
    encops::sorted_op(op, av, bv, n, max_card as u64, o) as i64
}

/// A sorted map at `m` (entries of `kw + rw` words), up to its last entry.
///
/// # Safety
/// `m` has a readable header and `1 + header * (kw + rw)` initialized words
/// in one live allocation.
unsafe fn sorted_map<'a>(m: i64, kw: usize, rw: usize) -> &'a [u64] {
    // SAFETY: the caller supplies the header and complete initialized entry
    // span it describes; verified shapes bound the multiplication.
    unsafe { words(m, 1 + words(m, 1)[0] as usize * (kw + rw)) }
}

/// `tlx_smap_find(m, key, kw, rw)`: entry index or `-1`.
pub extern "C" fn sorted_map_find(m: i64, key: i64, kw: i64, rw: i64) -> i64 {
    let (kw, rw) = (kw as usize, rw as usize);
    // SAFETY: m is an initialized sorted map and key spans kw initialized words.
    let (m, key) = unsafe { (sorted_map(m, kw, rw), words(key, kw)) };
    encops::sorted_map_find(m, key, kw, rw).map_or(-1, |i| i as i64)
}

/// `tlx_smap_insert(out, nwords, m, key, val, kw, rw, max_card, overwrite)`.
#[allow(clippy::too_many_arguments)]
pub extern "C" fn sorted_map_insert(
    out: i64,
    nwords: i64,
    m: i64,
    key: i64,
    val: i64,
    kw: i64,
    rw: i64,
    max_card: i64,
    overwrite: i64,
) -> i64 {
    let (nw, kw, rw) = (nwords as usize, kw as usize, rw as usize);
    let copy;
    // SAFETY: m spans its initialized entries, key spans kw words, and val spans
    // rw words (empty slice when rw == 0). Copy all inputs if out overlaps any.
    let (src, k, v) = unsafe {
        let mv = sorted_map(m, kw, rw);
        let kv = words(key, kw);
        let vv = if rw == 0 { &[] } else { words(val, rw) };
        if overlap(out, nw, m, mv.len()) || overlap(out, nw, key, kw) || (rw > 0 && overlap(out, nw, val, rw)) {
            copy = (mv.to_vec(), kv.to_vec(), vv.to_vec());
            (&copy.0[..], &copy.1[..], &copy.2[..])
        } else {
            (mv, kv, vv)
        }
    };
    // SAFETY: out spans nw exclusive writable words; overlapping inputs were
    // copied above. Initialize before creating the mutable output slice.
    let o = unsafe { output_words(out, nw) };
    encops::sorted_map_insert(o, src, k, v, kw, rw, max_card as u64, overwrite != 0) as i64
}

/// `tlx_smap_del(out, nwords, m, key, kw, rw)`.
pub extern "C" fn sorted_map_del(out: i64, nwords: i64, m: i64, key: i64, kw: i64, rw: i64) -> i64 {
    let (nw, kw, rw) = (nwords as usize, kw as usize, rw as usize);
    let copy;
    // SAFETY: m spans its initialized entries and key spans kw initialized words.
    // Copy both inputs if out overlaps either before borrowing out mutably.
    let (src, k) = unsafe {
        let mv = sorted_map(m, kw, rw);
        let kv = words(key, kw);
        if overlap(out, nw, m, mv.len()) || overlap(out, nw, key, kw) {
            copy = (mv.to_vec(), kv.to_vec());
            (&copy.0[..], &copy.1[..])
        } else {
            (mv, kv)
        }
    };
    // SAFETY: out spans nw exclusive writable words; overlapping inputs were
    // copied above. Initialize before creating the mutable output slice.
    let o = unsafe { output_words(out, nw) };
    encops::sorted_map_del(o, src, k, kw, rw);
    0
}

/// `tlx_smap_add(m, key, val, kw, rw, max_card)`: insert or overwrite in place.
pub extern "C" fn sorted_map_add(m: i64, key: i64, val: i64, kw: i64, rw: i64, max_card: i64) -> i64 {
    let (kw, rw) = (kw as usize, rw as usize);
    let ew = kw + rw;
    // SAFETY: m has an initialized one-word header, read before mutable access.
    let len = unsafe { words(m, 1)[0] } as usize;
    let cap = 1 + (len + 1).min(max_card.max(0) as usize).max(len) * ew;
    let mut klocal = [0u64; 16];
    let kheap;
    let k: &[u64] = if kw <= klocal.len() {
        // SAFETY: key spans kw initialized words, copied before borrowing m mutably.
        klocal[..kw].copy_from_slice(unsafe { words(key, kw) });
        &klocal[..kw]
    } else {
        // SAFETY: same initialized key span copied into owned storage.
        kheap = unsafe { words(key, kw) }.to_vec();
        &kheap
    };
    let mut vlocal = [0u64; 16];
    let vheap;
    let v: &[u64] = if rw == 0 {
        &[]
    } else if rw <= vlocal.len() {
        // SAFETY: val spans rw initialized words, copied before borrowing m mutably.
        vlocal[..rw].copy_from_slice(unsafe { words(val, rw) });
        &vlocal[..rw]
    } else {
        // SAFETY: same initialized val span copied into owned storage.
        vheap = unsafe { words(val, rw) }.to_vec();
        &vheap
    };
    let live = 1 + len * ew;
    // SAFETY: m owns cap writable words; initialize only the newly exposed tail
    // after copying possibly overlapping key/val inputs.
    unsafe { (m as *mut u64).add(live).write_bytes(0, cap - live) };
    // SAFETY: the complete cap-word span is now initialized and exclusive;
    // k and v reference only local/owned copies.
    let mw = unsafe { words_mut(m, cap) };
    encops::sorted_map_add(mw, k, v, kw, rw, max_card as u64) as i64
}

/// `tlx_smap_merge(out, nwords, a, b, kw, rw, max_card)`: left-biased `a @@ b`.
pub extern "C" fn sorted_map_merge(out: i64, nwords: i64, a: i64, b: i64, kw: i64, rw: i64, max_card: i64) -> i64 {
    let (nw, kw, rw) = (nwords as usize, kw as usize, rw as usize);
    let copy;
    // SAFETY: a and b contain initialized sorted maps; copy both if out overlaps either.
    let (av, bv) = unsafe {
        let (av, bv) = (sorted_map(a, kw, rw), sorted_map(b, kw, rw));
        if overlap(out, nw, a, av.len()) || overlap(out, nw, b, bv.len()) {
            copy = (av.to_vec(), bv.to_vec());
            (&copy.0[..], &copy.1[..])
        } else {
            (av, bv)
        }
    };
    // SAFETY: out spans nw exclusive writable words; retained inputs are disjoint.
    let o = unsafe { output_words(out, nw) };
    encops::sorted_map_merge(o, av, bv, kw, rw, max_card as u64) as i64
}

/// `tlx_smap_dom(out, out_words, m, kw, rw)`: extract keys into a sorted-array set.
pub extern "C" fn sorted_map_dom(out: i64, out_words: i64, m: i64, kw: i64, rw: i64) -> i64 {
    let (ow, kw, rw) = (out_words as usize, kw as usize, rw as usize);
    let copy;
    // SAFETY: m is an initialized sorted map; copy if out overlaps m.
    let mv = unsafe {
        let mv = sorted_map(m, kw, rw);
        if overlap(out, ow, m, mv.len()) {
            copy = mv.to_vec();
            &copy[..]
        } else {
            mv
        }
    };
    // SAFETY: out spans ow exclusive writable words, disjoint from mv.
    let o = unsafe { output_words(out, ow) };
    encops::sorted_map_dom(o, mv, kw, rw);
    1
}

/// Iterator over the subsets of a bitset (by size, then lexicographically
/// by rank: TLC's `SUBSET` order), as the C `Subsets` loop.
#[repr(C)]
pub struct SubsetsIter {
    ranks: [u32; 64],
    idx: [u32; 64],
    n: u32,
    k: u32,
    max: u32,
    /// 0: before the first subset of size k; 1: inside.
    started: u32,
}

pub const SUBSETS_ITER_BYTES: u32 = std::mem::size_of::<SubsetsIter>() as u32;

/// Start iterating over the subsets of the `nwords`-word bitset `s`, bounded
/// to the sizes in `min_card..=max_card` (0 if it has more than 24 elements,
/// or if `cap > 0` and the combination count over `min_card..=max_card` exceeds
/// `cap`: runtime error, as in C).
pub extern "C" fn subsets_init(it: i64, s: i64, nwords: i64, min_card: i64, max_card: i64, cap: i64) -> i64 {
    let it = it as *mut SubsetsIter;
    // SAFETY: generated code supplies an aligned, exclusively writable
    // SubsetsIter-sized stack slot, disjoint from s. It starts uninitialized:
    // write every field before creating a reference (not just n/k/started).
    unsafe { it.write(SubsetsIter { ranks: [0; 64], idx: [0; 64], n: 0, k: 0, max: 0, started: 0 }) };
    // SAFETY: the full slot was initialized above and remains exclusively
    // borrowed for this call; no pointer escapes the generated stack frame.
    let it = unsafe { &mut *it };
    // SAFETY: s spans nwords initialized immutable bitset words, disjoint
    // from the iterator slot initialized above.
    for (w, &word) in unsafe { words(s, nwords as usize) }.iter().enumerate() {
        let mut b = word;
        while b != 0 {
            if it.n == 24 {
                return 0;
            }
            it.ranks[it.n as usize] = w as u32 * 64 + b.trailing_zeros();
            it.n += 1;
            b &= b - 1;
        }
    }
    it.k = min_card.max(0) as u32;
    it.max = u32::try_from(max_card).unwrap_or(u32::MAX);
    it.started = 0;
    if cap > 0 && tlx_native::mixed::subset_range_exceeds_cap(it.n, it.k, it.max, cap as usize) {
        return 0;
    }
    1
}

/// Write the next subset into `out` (`nwords` words); 0 when done.
pub extern "C" fn subsets_next(it: i64, out: i64, nwords: i64) -> i64 {
    // SAFETY: it is the aligned exclusive slot fully initialized by a
    // successful subsets_init call with the same nwords; it does not alias out.
    let it = unsafe { &mut *(it as *mut SubsetsIter) };
    loop {
        if it.k > it.n || it.k > it.max {
            return 0;
        }
        let k = it.k as usize;
        if it.started == 0 {
            for j in 0..k {
                it.idx[j] = j as u32;
            }
            it.started = 1;
            break;
        }
        if encops::next_combination(&mut it.idx[..k], it.n) {
            break;
        }
        it.k += 1;
        it.started = 0;
    }
    // SAFETY: out spans nwords exclusive writable words, disjoint from it.
    // Initialize before creating a slice; the retained ranks fit this bitset.
    let o = unsafe { output_words(out, nwords as usize) };
    for j in 0..it.k as usize {
        let r = it.ranks[it.idx[j] as usize];
        o[(r / 64) as usize] |= 1u64 << (r % 64);
    }
    1
}

/// Sort indices of encoded elements using the same plan as generated C.
/// # Safety
/// p is a validated complete order plan, s is its initialized set encoding,
/// and out has exclusive room for the set cardinality, disjoint from p/s.
pub(super) unsafe extern "C" fn order_indices(p: i64, s: i64, out: i64) -> i64 {
    // SAFETY: the verified plan has its four initialized header words.
    let head = unsafe { words(p, 4) };
    // SAFETY: the plan header span was validated against its backing array.
    let plan = unsafe { words(p, head[2] as usize) };
    // SAFETY: s contains the initialized set-cardinality header.
    let n = unsafe { words(s, 1) }[0] as usize;
    // SAFETY: the verified encoding contains n elements of header[1] words.
    let set = unsafe { words(s, 1 + n * head[1] as usize) };
    // SAFETY: the generated frame owns n output slots disjoint from inputs.
    // MaybeUninit permits fresh storage; sorting initializes before reading.
    let out = unsafe { std::slice::from_raw_parts_mut(out as *mut std::mem::MaybeUninit<u64>, n) };
    crate::encoded_order::indices_uninit(plan, set, out);
    0
}

/// Sort indices of strided encoded elements (e.g., sorted-map keys at stride
/// `key_words + range_words`) using the same plan as generated C.
/// # Safety
/// `p` is a validated complete order plan, `data` has header `n` followed by
/// `n * stride` initialized words (`stride >= p[1]`), and `out` has exclusive
/// room for `n` indices, disjoint from `p`/`data`.
pub(super) unsafe extern "C" fn order_strided_indices(p: i64, data: i64, stride: i64, out: i64) -> i64 {
    // SAFETY: the verified plan has its four initialized header words.
    let head = unsafe { words(p, 4) };
    // SAFETY: the plan header span was validated against its backing array.
    let plan = unsafe { words(p, head[2] as usize) };
    // SAFETY: data contains the initialized cardinality header.
    let n = unsafe { words(data, 1) }[0] as usize;
    let stride = stride as usize;
    // SAFETY: verified encoding contains n strided entries of `stride` words.
    let buf = unsafe { words(data, 1 + n * stride) };
    // SAFETY: the generated frame owns n output slots disjoint from inputs.
    let out = unsafe { std::slice::from_raw_parts_mut(out as *mut std::mem::MaybeUninit<u64>, n) };
    crate::encoded_order::indices_strided_uninit(plan, buf, stride, out);
    0
}

/// # Safety
/// keys spans universe initialized rank keys, s spans nw initialized bitset
/// words with zero padding past universe, and out has exclusive room for
/// universe indices, disjoint from both inputs. The module contract applies.
pub(super) unsafe extern "C" fn order_bit_indices(keys: i64, s: i64, nw: i64, out: i64, universe: i64) -> i64 {
    // SAFETY: verified IR provides the immutable universe-sized key array.
    let keys = unsafe { words(keys, universe as usize) };
    // SAFETY: the input bitset has nw initialized words and zero padding.
    let set = unsafe { words(s, nw as usize) };
    // SAFETY: the generated frame owns universe output slots, disjoint from
    // keys/set. MaybeUninit permits fresh storage; only the written prefix
    // will be read, so neither a preliminary bit count nor clearing is needed.
    let out = unsafe { std::slice::from_raw_parts_mut(out as *mut std::mem::MaybeUninit<u64>, universe as usize) };
    crate::encoded_order::bit_indices_uninit(keys, set, out) as i64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn divn_matches_arith_div_naturals_on_32bit_boundaries() {
        let vals = [i32::MIN as i64, i32::MIN as i64 + 1, -7, -2, -1, 0, 1, 2, 7, i32::MAX as i64];
        for &a in &vals {
            for &b in &vals {
                let mut out_val = 0x5555_5555i64;
                let rc = divn(a, b, std::ptr::addr_of_mut!(out_val) as i64);
                match arith::div_naturals(a, b) {
                    Ok(expected) => {
                        assert_eq!(rc, 1, "divn({a}, {b}) should succeed");
                        assert_eq!(out_val, expected, "divn({a}, {b})");
                    }
                    Err(_) => {
                        assert_eq!(rc, 0, "divn({a}, {b}) should fail");
                        assert_eq!(out_val, 0x5555_5555i64, "divn({a}, {b}) should not write on error");
                    }
                }
            }
        }
    }

    #[test]
    fn subsets_init_initializes_the_entire_slot() {
        // Poison an initialized slot so a partial initializer fails
        // deterministically, without reading uninitialized memory in the test.
        let mut slot =
            SubsetsIter { ranks: [u32::MAX; 64], idx: [u32::MAX; 64], n: u32::MAX, k: u32::MAX, max: u32::MAX, started: u32::MAX };
        let empty = [0u64];
        assert_eq!(subsets_init(std::ptr::addr_of_mut!(slot) as i64, empty.as_ptr() as i64, 1, 0, i64::MAX, 0), 1);
        assert_eq!(slot.ranks, [0; 64]);
        assert_eq!(slot.idx, [0; 64]);
        assert_eq!((slot.n, slot.k, slot.max, slot.started), (0, 0, u32::MAX, 0));
        let mut out = [u64::MAX];
        assert_eq!(subsets_next(std::ptr::addr_of_mut!(slot) as i64, out.as_mut_ptr() as i64, 1), 1);
        assert_eq!(out, [0]);
        assert_eq!(subsets_next(std::ptr::addr_of_mut!(slot) as i64, out.as_mut_ptr() as i64, 1), 0);
    }

    #[test]
    fn outputs_initialize_fresh_slots_and_preserve_overlapping_inputs() {
        use std::mem::MaybeUninit;
        let mut output = MaybeUninit::<[u64; 5]>::uninit();
        let s = [2, 1, 3, 0, 0];
        let x = [2u64];
        assert_eq!(sorted_insert(output.as_mut_ptr() as i64, 5, s.as_ptr() as i64, x.as_ptr() as i64, 1, 4), 1);
        // SAFETY: successful sorted_insert initialized the entire result span.
        assert_eq!(unsafe { output.assume_init() }, [3, 1, 2, 3, 0]);
        let mut aliased = s;
        let p = aliased.as_mut_ptr() as i64;
        assert_eq!(sorted_insert(p, 5, p, x.as_ptr() as i64, 1, 4), 1);
        assert_eq!(aliased, [3, 1, 2, 3, 0]);

        let b = [2u64, 2, 3, 0, 0];
        for (op, expected) in [(0, [3, 1, 2, 3, 0]), (1, [1, 3, 0, 0, 0]), (2, [1, 1, 0, 0, 0])] {
            let mut output = MaybeUninit::<[u64; 5]>::uninit();
            assert_eq!(sorted_op(op, output.as_mut_ptr() as i64, 5, s.as_ptr() as i64, b.as_ptr() as i64, 1, 4), 1);
            // SAFETY: successful sorted_op initialized all five result words.
            assert_eq!(unsafe { output.assume_init() }, expected);
            let mut aliased = s;
            let p = aliased.as_mut_ptr() as i64;
            assert_eq!(sorted_op(op, p, 5, p, b.as_ptr() as i64, 1, 4), 1);
            assert_eq!(aliased, expected);
        }

        let mut growing = [MaybeUninit::new(2u64), MaybeUninit::new(1), MaybeUninit::new(3), MaybeUninit::uninit()];
        let gp = growing.as_mut_ptr() as i64;
        assert_eq!(sorted_add(gp, x.as_ptr() as i64, 1, 3), 1);
        // SAFETY: the header/old elements started initialized; sorted_add
        // initialized the spare slot before growing into it.
        assert_eq!(growing.map(|v| unsafe { v.assume_init() }), [3, 1, 2, 3]);
        let mut aliased = [2u64, 1, 3, 0];
        let p = aliased.as_mut_ptr() as i64;
        assert_eq!(sorted_add(p, p + 8, 1, 3), 1);
        assert_eq!(aliased, [2, 1, 3, 0]);
    }

    #[test]
    fn ordering_and_subsets_write_only_their_initialized_results() {
        use std::mem::MaybeUninit;
        let plan = [crate::encoded_order::schema::WORDS, 1, 4, 0];
        let set = [3u64, 9, 2, 5];
        let mut out = MaybeUninit::<[u64; 3]>::uninit();
        // SAFETY: valid one-word order plan/set, and exclusive fresh output
        // with room for all three indices, disjoint from both inputs.
        unsafe { order_indices(plan.as_ptr() as i64, set.as_ptr() as i64, out.as_mut_ptr() as i64) };
        // SAFETY: order_indices initialized all three cardinality slots.
        assert_eq!(unsafe { out.assume_init() }, [1, 2, 0]);
        let mut initialized = [99u64; 4];
        crate::encoded_order::indices(&plan, &set, &mut initialized);
        assert_eq!(initialized, [1, 2, 0, 99]);

        let keys = [2u64, 1, 0, 3];
        let bits = [0b0101u64];
        let mut out = [MaybeUninit::<u64>::uninit(); 4];
        // SAFETY: four rank keys, one padded bitset word and four exclusive
        // output slots; only the two present-rank results will be read.
        let n = unsafe { order_bit_indices(keys.as_ptr() as i64, bits.as_ptr() as i64, 1, out.as_mut_ptr() as i64, 4) };
        assert_eq!(n, 2);
        // SAFETY: the returned prefix has exactly two initialized results.
        assert_eq!(unsafe { [out[0].assume_init(), out[1].assume_init()] }, [2, 0]);
        let mut initialized = [99u64; 4];
        assert_eq!(crate::encoded_order::bit_indices(&keys, &bits, &mut initialized), 2);
        assert_eq!(initialized, [2, 0, 99, 99]);
        assert_eq!(crate::encoded_order::bit_indices(&keys, &[0], &mut initialized), 0);
        assert_eq!(initialized, [2, 0, 99, 99]);

        let mut it = MaybeUninit::<SubsetsIter>::uninit();
        let bitset = [0b101001u64];
        let ip = it.as_mut_ptr() as i64;
        assert_eq!(subsets_init(ip, bitset.as_ptr() as i64, 1, 0, i64::MAX, 0), 1);
        for expected in [0u64, 1, 8, 32, 9, 33, 40, 41] {
            let mut out = MaybeUninit::<u64>::uninit();
            assert_eq!(subsets_next(ip, out.as_mut_ptr() as i64, 1), 1);
            // SAFETY: successful subsets_next initializes its one-word result.
            assert_eq!(unsafe { out.assume_init() }, expected);
        }
        let mut untouched = u64::MAX;
        assert_eq!(subsets_next(ip, std::ptr::addr_of_mut!(untouched) as i64, 1), 0);
        assert_eq!(untouched, u64::MAX);

        // A lower bound starts at that size and keeps `SUBSET` order.
        let mut it = MaybeUninit::<SubsetsIter>::uninit();
        let ip = it.as_mut_ptr() as i64;
        assert_eq!(subsets_init(ip, bitset.as_ptr() as i64, 1, 2, i64::MAX, 0), 1);
        for expected in [9u64, 33, 40, 41] {
            let mut out = MaybeUninit::<u64>::uninit();
            assert_eq!(subsets_next(ip, out.as_mut_ptr() as i64, 1), 1);
            assert_eq!(unsafe { out.assume_init() }, expected);
        }
        assert_eq!(subsets_next(ip, std::ptr::addr_of_mut!(untouched) as i64, 1), 0);
        // A bound above the universe yields no subset at all.
        assert_eq!(subsets_init(ip, bitset.as_ptr() as i64, 1, 4, i64::MAX, 0), 1);
        let mut out = 0u64;
        assert_eq!(subsets_next(ip, std::ptr::addr_of_mut!(out) as i64, 1), 0);

        // An upper bound stops after that size.
        assert_eq!(subsets_init(ip, bitset.as_ptr() as i64, 1, 0, 1, 0), 1);
        for expected in [0u64, 1, 8, 32] {
            let mut out = MaybeUninit::<u64>::uninit();
            assert_eq!(subsets_next(ip, out.as_mut_ptr() as i64, 1), 1);
            assert_eq!(unsafe { out.assume_init() }, expected);
        }
        assert_eq!(subsets_next(ip, std::ptr::addr_of_mut!(out) as i64, 1), 0);

        // Batch cap (`cap > 0`) refuses > cap combinations while permitting
        // narrowed ranges and uncapped probes (`cap == 0`).
        let nine = [(1u64 << 9) - 1];
        let cap = tlx_native::mixed::INLINE_STREAM_CAP;
        assert_eq!(subsets_init(ip, nine.as_ptr() as i64, 1, 0, i64::MAX, cap), 0);
        assert_eq!(subsets_init(ip, nine.as_ptr() as i64, 1, 0, 1, cap), 1);
        assert_eq!(subsets_init(ip, nine.as_ptr() as i64, 1, 0, i64::MAX, 0), 1);
        let twenty_four = [(1u64 << 24) - 1];
        assert_eq!(subsets_init(ip, twenty_four.as_ptr() as i64, 1, 0, i64::MAX, cap), 0);
        assert_eq!(subsets_init(ip, twenty_four.as_ptr() as i64, 1, 0, 0, cap), 1);
    }

    #[test]
    fn sorted_map_helpers_handle_uninit_overlap_and_strided_order() {
        use std::mem::MaybeUninit;
        // Map with kw=1, rw=1, max_card=3 (7 words): {1 -> 10, 5 -> 50}
        let m = [2u64, 1, 10, 5, 50, 0, 0];
        let k3 = [3u64];
        let v30 = [30u64];
        let k5 = [5u64];
        let v99 = [99u64];

        assert_eq!(sorted_map_find(m.as_ptr() as i64, k5.as_ptr() as i64, 1, 1), 1);
        assert_eq!(sorted_map_find(m.as_ptr() as i64, k3.as_ptr() as i64, 1, 1), -1);

        // Fresh uninit output: insert new key, overwrite=0 vs overwrite=1, and overflow.
        let mut out = MaybeUninit::<[u64; 7]>::uninit();
        assert_eq!(
            sorted_map_insert(out.as_mut_ptr() as i64, 7, m.as_ptr() as i64, k3.as_ptr() as i64, v30.as_ptr() as i64, 1, 1, 3, 0),
            1
        );
        // SAFETY: successful sorted_map_insert initialized all 7 result words.
        let inserted = unsafe { out.assume_init() };
        assert_eq!(inserted, [3, 1, 10, 3, 30, 5, 50]);
        // Overflow when inserting 4th distinct key into max_card=3.
        let k7 = [7u64];
        assert_eq!(
            sorted_map_insert(out.as_mut_ptr() as i64, 7, inserted.as_ptr() as i64, k7.as_ptr() as i64, v30.as_ptr() as i64, 1, 1, 3, 1),
            0
        );
        // Aliased overwrite=0 keeps existing value; overwrite=1 updates it.
        let mut aliased = m;
        let ap = aliased.as_mut_ptr() as i64;
        assert_eq!(sorted_map_insert(ap, 7, ap, k5.as_ptr() as i64, v99.as_ptr() as i64, 1, 1, 3, 0), 1);
        assert_eq!(aliased, m);
        assert_eq!(sorted_map_insert(ap, 7, ap, k5.as_ptr() as i64, v99.as_ptr() as i64, 1, 1, 3, 1), 1);
        assert_eq!(aliased, [2, 1, 10, 5, 99, 0, 0]);

        // sorted_map_add with uninit spare tail and aliased key/val.
        let mut growing = [
            MaybeUninit::new(2u64),
            MaybeUninit::new(1),
            MaybeUninit::new(10),
            MaybeUninit::new(5),
            MaybeUninit::new(50),
            MaybeUninit::uninit(),
            MaybeUninit::uninit(),
        ];
        assert_eq!(sorted_map_add(growing.as_mut_ptr() as i64, k3.as_ptr() as i64, v30.as_ptr() as i64, 1, 1, 3), 1);
        // SAFETY: sorted_map_add initialized the newly exposed entry tail.
        let grown = growing.map(|w| unsafe { w.assume_init() });
        assert_eq!(grown, [3, 1, 10, 3, 30, 5, 50]);
        let mut aliased_add = [2u64, 1, 10, 5, 50, 0, 0];
        let aap = aliased_add.as_mut_ptr() as i64;
        assert_eq!(sorted_map_add(aap, aap + 8, aap + 32, 1, 1, 3), 1);
        assert_eq!(aliased_add, [2, 1, 50, 5, 50, 0, 0]);

        // sorted_map_merge (left-biased) + overflow + overlap.
        let b = [2u64, 3, 30, 5, 99, 0, 0];
        let mut merged = MaybeUninit::<[u64; 7]>::uninit();
        assert_eq!(sorted_map_merge(merged.as_mut_ptr() as i64, 7, m.as_ptr() as i64, b.as_ptr() as i64, 1, 1, 3), 1);
        // SAFETY: successful sorted_map_merge initialized all 7 result words.
        assert_eq!(unsafe { merged.assume_init() }, [3, 1, 10, 3, 30, 5, 50]);
        let mut aliased_m = m;
        let mp = aliased_m.as_mut_ptr() as i64;
        assert_eq!(sorted_map_merge(mp, 7, mp, b.as_ptr() as i64, 1, 1, 3), 1);
        assert_eq!(aliased_m, [3, 1, 10, 3, 30, 5, 50]);

        // sorted_map_dom (fresh + aliased).
        let mut dom = MaybeUninit::<[u64; 4]>::uninit();
        assert_eq!(sorted_map_dom(dom.as_mut_ptr() as i64, 4, aliased_m.as_ptr() as i64, 1, 1), 1);
        // SAFETY: sorted_map_dom initialized all 4 output words.
        assert_eq!(unsafe { dom.assume_init() }, [3, 1, 3, 5]);
        let mut aliased_dom = aliased_m;
        let dp = aliased_dom.as_mut_ptr() as i64;
        assert_eq!(sorted_map_dom(dp, 4, dp, 1, 1), 1);
        assert_eq!(&aliased_dom[..4], &[3, 1, 3, 5]);

        // order_strided_indices over unsorted keys at stride 2.
        let plan = [crate::encoded_order::schema::WORDS, 1, 4, 0];
        let strided = [3u64, 9, 100, 2, 200, 5, 300];
        let mut idx = MaybeUninit::<[u64; 3]>::uninit();
        // SAFETY: valid plan, 3 entries of stride 2, exclusive 3-slot output.
        unsafe { order_strided_indices(plan.as_ptr() as i64, strided.as_ptr() as i64, 2, idx.as_mut_ptr() as i64) };
        // SAFETY: order_strided_indices initialized all 3 indices.
        assert_eq!(unsafe { idx.assume_init() }, [1, 2, 0]);
    }
}
