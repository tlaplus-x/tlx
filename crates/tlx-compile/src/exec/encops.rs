//! Operations on encoded sets shared by the Rust executors: the closure
//! executor (`exec::fast`) calls them directly, the JIT through the thin
//! `extern "C"` wrappers of `jit::rt`. They mirror the C helpers of
//! `cgen/runtime.h` (which stay C: the generated code inlines them), and
//! the executors are cross-checked against each other (`TLX_PARANOID`,
//! `TLX_JIT_VERIFY` with the testkit's `exec_vs_native`).
//!
//! A sorted-array set (`Shape::Set` without a bitset universe) is
//! `[len, e_0, ..., e_{len-1}, 0...]`: its `len` elements of `k` words each
//! (k >= 1) in ascending order (word-wise lexicographic: the order of the
//! encodings), then zeros up to its `max_card` elements.

use std::cmp::Ordering;

use crate::ir::SetOp;

/// Element `i` of the sorted-array set `s` (elements of `k` words).
#[inline]
fn elem(s: &[u64], i: usize, k: usize) -> &[u64] {
    &s[1 + i * k..1 + (i + 1) * k]
}

/// Where `x` is in the sorted-array set `s`: `Ok(i)` if it is element
/// `i`, else `Err(i)` with `i` the number of smaller elements. A linear
/// scan, as `tlx_sorted_insert`/`tlx_sorted_add` (an insertion shifts the
/// larger elements anyway).
#[inline]
fn position(s: &[u64], x: &[u64], k: usize) -> Result<usize, usize> {
    let len = s[0] as usize;
    let mut pos = 0;
    while pos < len {
        match elem(s, pos, k).cmp(x) {
            Ordering::Equal => return Ok(pos),
            Ordering::Greater => break,
            Ordering::Less => pos += 1,
        }
    }
    Err(pos)
}

/// `x \in s` (`tlx_sorted_member`: binary search).
pub fn sorted_member(s: &[u64], x: &[u64], k: usize) -> bool {
    let (mut lo, mut hi) = (0i64, s[0] as i64 - 1);
    while lo <= hi {
        let mid = (lo + hi) >> 1;
        match elem(s, mid as usize, k).cmp(x) {
            Ordering::Equal => return true,
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid - 1,
        }
    }
    false
}

/// `s \cup {x}` into `out` (`s.len()` words, as `out`;
/// `tlx_sorted_insert`); false if it would have more than `max_card`
/// elements.
pub fn sorted_insert(out: &mut [u64], s: &[u64], x: &[u64], k: usize, max_card: u64) -> bool {
    let len = s[0] as usize;
    let pos = match position(s, x, k) {
        Ok(_) => {
            out.copy_from_slice(s);
            return true;
        }
        Err(pos) => pos,
    };
    if len as u64 + 1 > max_card {
        return false;
    }
    out.fill(0);
    out[0] = len as u64 + 1;
    out[1..1 + pos * k].copy_from_slice(&s[1..1 + pos * k]);
    out[1 + pos * k..1 + (pos + 1) * k].copy_from_slice(x);
    out[1 + (pos + 1) * k..1 + (len + 1) * k].copy_from_slice(&s[1 + pos * k..1 + len * k]);
    true
}

/// `s \cup {x}` in place (`tlx_sorted_add`; `s` has room for one more
/// element unless it has `max_card` elements); false if it would have more
/// than `max_card` elements.
pub fn sorted_add(s: &mut [u64], x: &[u64], k: usize, max_card: u64) -> bool {
    let len = s[0] as usize;
    let Err(pos) = position(s, x, k) else { return true };
    if len as u64 + 1 > max_card {
        return false;
    }
    s.copy_within(1 + pos * k..1 + len * k, 1 + (pos + 1) * k);
    s[1 + pos * k..1 + (pos + 1) * k].copy_from_slice(x);
    s[0] = len as u64 + 1;
    true
}

/// Union / intersection / difference of the sorted-array sets `a` and `b`
/// into `out` (`tlx_sorted_op`; zero-filled first); false if the result has
/// more than `max_card` elements.
pub fn sorted_op(op: SetOp, a: &[u64], b: &[u64], k: usize, max_card: u64, out: &mut [u64]) -> bool {
    let (la, lb) = (a[0] as usize, b[0] as usize);
    let (mut i, mut j, mut len) = (0, 0, 0usize);
    out.fill(0);
    while i < la || j < lb {
        let (x, fa, fb) = if i < la && j < lb {
            let (xa, xb) = (elem(a, i, k), elem(b, j, k));
            match xa.cmp(xb) {
                Ordering::Equal => (xa, true, true),
                Ordering::Less => (xa, true, false),
                Ordering::Greater => (xb, false, true),
            }
        } else if i < la {
            (elem(a, i, k), true, false)
        } else {
            (elem(b, j, k), false, true)
        };
        let keep = match op {
            SetOp::Union => true,
            SetOp::Inter => fa && fb,
            SetOp::Diff => fa && !fb,
        };
        if keep {
            if len as u64 == max_card {
                return false;
            }
            out[1 + len * k..1 + (len + 1) * k].copy_from_slice(x);
            len += 1;
        }
        i += fa as usize;
        j += fb as usize;
    }
    out[0] = len as u64;
    true
}

/// Binary search a sorted-array map (`[len, k_0, v_0, ...]`, entry width `ew = kw + rw`)
/// for `key` (`kw` words): `Ok(pos)` if present, `Err(pos)` with insertion index if absent.
#[inline]
fn map_search(m: &[u64], key: &[u64], kw: usize, ew: usize) -> Result<usize, usize> {
    let (mut lo, mut hi) = (0usize, m[0] as usize);
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        let at = 1 + mid * ew;
        match m[at..at + kw].cmp(key) {
            Ordering::Equal => return Ok(mid),
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid,
        }
    }
    Err(lo)
}

/// Entry index of `key` in sorted-array map `m` (`None` if absent; `tlx_smap_find`).
pub fn sorted_map_find(m: &[u64], key: &[u64], kw: usize, rw: usize) -> Option<usize> {
    map_search(m, key, kw, kw + rw).ok()
}

/// Insert `(key, val)` into sorted-array map `m` writing into `out` (`m.len()` words;
/// `tlx_smap_insert`). When `key` is already present, overwrites its value iff `overwrite`.
/// Returns `false` if inserting a new key would exceed `max_card`.
#[allow(clippy::too_many_arguments)]
pub fn sorted_map_insert(
    out: &mut [u64],
    m: &[u64],
    key: &[u64],
    val: &[u64],
    kw: usize,
    rw: usize,
    max_card: u64,
    overwrite: bool,
) -> bool {
    let ew = kw + rw;
    let len = m[0] as usize;
    match map_search(m, key, kw, ew) {
        Ok(pos) => {
            let copy_len = m.len().min(out.len());
            out[..copy_len].copy_from_slice(&m[..copy_len]);
            out[copy_len..].fill(0);
            if overwrite && rw > 0 {
                let off = 1 + pos * ew + kw;
                out[off..off + rw].copy_from_slice(val);
            }
            true
        }
        Err(pos) => {
            if len as u64 + 1 > max_card {
                return false;
            }
            out.fill(0);
            out[0] = len as u64 + 1;
            out[1..1 + pos * ew].copy_from_slice(&m[1..1 + pos * ew]);
            let dst = 1 + pos * ew;
            out[dst..dst + kw].copy_from_slice(key);
            if rw > 0 {
                out[dst + kw..dst + ew].copy_from_slice(val);
            }
            out[dst + ew..1 + (len + 1) * ew].copy_from_slice(&m[dst..1 + len * ew]);
            true
        }
    }
}

/// Remove `key` from sorted-array map `m` writing into `out` (`m.len()` words;
/// `tlx_smap_del`). Leaves entries unchanged when `key` is absent.
pub fn sorted_map_del(out: &mut [u64], m: &[u64], key: &[u64], kw: usize, rw: usize) {
    let ew = kw + rw;
    let len = m[0] as usize;
    match map_search(m, key, kw, ew) {
        Ok(pos) => {
            out.fill(0);
            out[0] = (len - 1) as u64;
            out[1..1 + pos * ew].copy_from_slice(&m[1..1 + pos * ew]);
            let src = 1 + (pos + 1) * ew;
            let dst = 1 + pos * ew;
            let tail = (len - pos - 1) * ew;
            out[dst..dst + tail].copy_from_slice(&m[src..src + tail]);
        }
        Err(_) => {
            let copy_len = m.len().min(out.len());
            out[..copy_len].copy_from_slice(&m[..copy_len]);
            out[copy_len..].fill(0);
        }
    }
}

/// Insert/overwrite `(key, val)` into sorted-array map `m` in place (`tlx_smap_add`).
/// Returns `false` if inserting a new key would exceed `max_card`.
pub fn sorted_map_add(m: &mut [u64], key: &[u64], val: &[u64], kw: usize, rw: usize, max_card: u64) -> bool {
    let ew = kw + rw;
    let len = m[0] as usize;
    match map_search(m, key, kw, ew) {
        Ok(pos) => {
            if rw > 0 {
                let off = 1 + pos * ew + kw;
                m[off..off + rw].copy_from_slice(val);
            }
            true
        }
        Err(pos) => {
            if len as u64 + 1 > max_card {
                return false;
            }
            let dst = 1 + pos * ew;
            m.copy_within(dst..1 + len * ew, dst + ew);
            m[dst..dst + kw].copy_from_slice(key);
            if rw > 0 {
                m[dst + kw..dst + ew].copy_from_slice(val);
            }
            m[0] = len as u64 + 1;
            true
        }
    }
}

/// Merge sorted-array maps `a @@ b` (`a` takes precedence on equal keys) into `out`
/// (zero-filled first; `tlx_smap_merge`). Returns `false` if the result exceeds `max_card`.
pub fn sorted_map_merge(out: &mut [u64], a: &[u64], b: &[u64], kw: usize, rw: usize, max_card: u64) -> bool {
    let ew = kw + rw;
    let (la, lb) = (a[0] as usize, b[0] as usize);
    let (mut i, mut j, mut len) = (0usize, 0usize, 0usize);
    out.fill(0);
    while i < la || j < lb {
        if len as u64 == max_card {
            return false;
        }
        let (entry, fa, fb) = if i < la && j < lb {
            let (oa, ob) = (1 + i * ew, 1 + j * ew);
            match a[oa..oa + kw].cmp(&b[ob..ob + kw]) {
                Ordering::Equal => (&a[oa..oa + ew], 1, 1),
                Ordering::Less => (&a[oa..oa + ew], 1, 0),
                Ordering::Greater => (&b[ob..ob + ew], 0, 1),
            }
        } else if i < la {
            let oa = 1 + i * ew;
            (&a[oa..oa + ew], 1, 0)
        } else {
            let ob = 1 + j * ew;
            (&b[ob..ob + ew], 0, 1)
        };
        let dst = 1 + len * ew;
        out[dst..dst + ew].copy_from_slice(entry);
        len += 1;
        i += fa;
        j += fb;
    }
    out[0] = len as u64;
    true
}

/// Extract the keys of sorted-array map `m` into sorted-array set `out` (`tlx_smap_dom`).
pub fn sorted_map_dom(out: &mut [u64], m: &[u64], kw: usize, rw: usize) {
    let ew = kw + rw;
    let len = m[0] as usize;
    out.fill(0);
    out[0] = len as u64;
    for i in 0..len {
        let src = 1 + i * ew;
        let dst = 1 + i * kw;
        out[dst..dst + kw].copy_from_slice(&m[src..src + kw]);
    }
}

/// Advance `idx` (a strictly increasing k-combination of `0..n`) to the
/// next one in lexicographic order; false (and `idx` unchanged) after the
/// last one.
#[inline]
pub fn next_combination(idx: &mut [u32], n: u32) -> bool {
    let k = idx.len();
    let mut i = k;
    while i > 0 && idx[i - 1] == n - k as u32 + i as u32 - 1 {
        i -= 1;
    }
    if i == 0 {
        return false;
    }
    idx[i - 1] += 1;
    for j in i..k {
        idx[j] = idx[j - 1] + 1;
    }
    true
}

/// Call `f` on the index sets of subsets of `0..n` with cardinality in
/// `min_card..=max_card`, ordered by size then lexicographically (`SUBSET`
/// order). Stops as soon as `f` returns `Ok(false)` (returning `Ok(false)`) or
/// `Err(e)`.
pub fn try_for_each_combination<E>(n: u32, min_card: u32, max_card: u32, mut f: impl FnMut(&[u32]) -> Result<bool, E>) -> Result<bool, E> {
    for k in min_card..=n.min(max_card) {
        let mut idx: Vec<u32> = (0..k).collect();
        loop {
            if !f(&idx)? {
                return Ok(false);
            }
            if !next_combination(&mut idx, n) {
                break;
            }
        }
    }
    Ok(true)
}

/// Ranks of the elements of a bitset (`u64` word array), ascending.
pub fn bit_ranks(w: &[u64]) -> impl Iterator<Item = usize> + '_ {
    w.iter().enumerate().flat_map(|(i, &word)| {
        let mut b = word;
        std::iter::from_fn(move || {
            (b != 0).then(|| {
                let r = i * 64 + b.trailing_zeros() as usize;
                b &= b - 1;
                r
            })
        })
    })
}

/// Whether rank `r` is in the bitset (false outside the universe).
pub fn bit_test(w: &[u64], r: i64) -> bool {
    r >= 0 && (r as usize) < w.len() * 64 && (w[r as usize / 64] >> (r % 64)) & 1 == 1
}

/// Add rank `r` (checked by the caller to be inside the universe).
pub fn bit_set(w: &mut [u64], r: usize) {
    w[r / 64] |= 1 << (r % 64);
}

/// Remove rank `r` (checked by the caller to be inside the universe).
pub fn bit_clear(w: &mut [u64], r: usize) {
    w[r / 64] &= !(1 << (r % 64));
}

#[cfg(test)]
#[path = "encops_tests.rs"]
mod tests;
