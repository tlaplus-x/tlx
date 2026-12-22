//! Fallible stable sorting over `Copy` slices with caller-supplied scratch.

use std::cmp::Ordering;

/// Slice length at or below which [`try_stable_sort_by`] uses insertion sort
/// without touching `scratch`.
pub const INSERTION_CUTOFF: usize = 16;

/// Operand order passed to the comparator during the merge step of
/// [`try_stable_sort_by`].
///
/// Both orders produce the same stable ascending result for antisymmetric
/// comparators, while letting callers with fallible comparators preserve which
/// element is passed as the left-hand operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MergeOrder {
    /// Call `cmp(left, right)` and keep `left` unless `Ordering::Greater`.
    LeftFirst,
    /// Call `cmp(right, left)` and take `right` only on `Ordering::Less`.
    RightFirst,
}

/// Fallible stable sort: insertion sort for small slices (`<= 16`), bottom-up
/// merge sort using `scratch` for larger slices.
///
/// `scratch` is left untouched for slices of length `<= 16`, and grown (never
/// shrunk) to at least `slice.len()` for larger slices so repeated callers can
/// reuse one buffer.
pub fn try_stable_sort_by<T: Copy, E>(
    slice: &mut [T],
    cmp: &mut impl FnMut(T, T) -> Result<Ordering, E>,
    merge_order: MergeOrder,
    scratch: &mut Vec<T>,
) -> Result<(), E> {
    let n = slice.len();
    if n <= 1 {
        return Ok(());
    }
    if n <= INSERTION_CUTOFF {
        for i in 1..n {
            let key = slice[i];
            let mut j = i;
            while j > 0 && cmp(key, slice[j - 1])? == Ordering::Less {
                slice[j] = slice[j - 1];
                j -= 1;
            }
            slice[j] = key;
        }
        return Ok(());
    }
    if scratch.len() < n {
        scratch.resize(n, slice[0]);
    }
    let mut width = 1usize;
    while width < n {
        let mut lo = 0usize;
        while lo < n {
            let mid = (lo + width).min(n);
            let hi = (lo + 2 * width).min(n);
            let (mut i, mut j, mut out) = (lo, mid, lo);
            while i < mid && j < hi {
                let take_left = match merge_order {
                    MergeOrder::LeftFirst => cmp(slice[i], slice[j])? != Ordering::Greater,
                    MergeOrder::RightFirst => cmp(slice[j], slice[i])? != Ordering::Less,
                };
                if take_left {
                    scratch[out] = slice[i];
                    i += 1;
                } else {
                    scratch[out] = slice[j];
                    j += 1;
                }
                out += 1;
            }
            if i < mid {
                scratch[out..hi].copy_from_slice(&slice[i..mid]);
            } else if j < hi {
                scratch[out..hi].copy_from_slice(&slice[j..hi]);
            }
            slice[lo..hi].copy_from_slice(&scratch[lo..hi]);
            lo = hi;
        }
        width *= 2;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stable_across_insertion_and_merge_cutoffs() {
        for merge_order in [MergeOrder::LeftFirst, MergeOrder::RightFirst] {
            let mut scratch = Vec::new();
            for n in [0usize, 1, 2, 7, INSERTION_CUTOFF, INSERTION_CUTOFF + 1, 33, 64] {
                let mut items: Vec<(u32, usize)> = (0..n).map(|idx| (((idx * 7 + 3) % 5) as u32, idx)).collect();
                let mut expected = items.clone();
                expected.sort_by_key(|&(k, _)| k);
                try_stable_sort_by(&mut items, &mut |a, b| Ok::<_, ()>(a.0.cmp(&b.0)), merge_order, &mut scratch).unwrap();
                assert_eq!(items, expected, "n={n} order={merge_order:?}");
                if n <= INSERTION_CUTOFF {
                    assert_eq!(scratch.capacity(), 0, "small sort must not allocate scratch (n={n})");
                } else {
                    assert!(scratch.len() >= n);
                }
            }
        }
    }

    #[test]
    fn preserves_comparator_operand_order_and_propagates_errors() {
        // Insertion path (n <= 16): always compares (key, predecessor) for both merge orders.
        for merge_order in [MergeOrder::LeftFirst, MergeOrder::RightFirst] {
            let mut data = [3u32, 1, 2];
            let mut calls = Vec::new();
            try_stable_sort_by(
                &mut data,
                &mut |a, b| {
                    calls.push((a, b));
                    Ok::<_, ()>(a.cmp(&b))
                },
                merge_order,
                &mut Vec::new(),
            )
            .unwrap();
            assert_eq!(data, [1, 2, 3]);
            assert_eq!(calls, vec![(1, 3), (2, 3), (2, 1)]);

            let mut fail_data = [3u32, 1, 2];
            let err = try_stable_sort_by(
                &mut fail_data,
                &mut |a, b| if (a, b) == (2, 3) { Err("boom") } else { Ok(a.cmp(&b)) },
                merge_order,
                &mut Vec::new(),
            );
            assert_eq!(err, Err("boom"));
        }

        // Merge path (n > 16): LeftFirst passes (left, right), RightFirst passes (right, left).
        let base: Vec<u32> = (0..(INSERTION_CUTOFF as u32 + 4)).rev().collect();

        let mut left_calls = Vec::new();
        let mut a = base.clone();
        try_stable_sort_by(
            &mut a,
            &mut |x, y| {
                left_calls.push((x, y));
                Ok::<_, ()>(x.cmp(&y))
            },
            MergeOrder::LeftFirst,
            &mut Vec::new(),
        )
        .unwrap();
        assert_eq!(left_calls[0], (base[0], base[1]));

        let mut right_calls = Vec::new();
        let mut b = base.clone();
        try_stable_sort_by(
            &mut b,
            &mut |x, y| {
                right_calls.push((x, y));
                Ok::<_, ()>(x.cmp(&y))
            },
            MergeOrder::RightFirst,
            &mut Vec::new(),
        )
        .unwrap();
        assert_eq!(right_calls[0], (base[1], base[0]));

        // Fallible merge stops on first error with the requested operand order.
        let mut c = base.clone();
        let err_l = try_stable_sort_by(
            &mut c,
            &mut |x, y| if (x, y) == (base[0], base[1]) { Err((x, y)) } else { Ok(x.cmp(&y)) },
            MergeOrder::LeftFirst,
            &mut Vec::new(),
        );
        assert_eq!(err_l, Err((base[0], base[1])));

        let mut d = base.clone();
        let err_r = try_stable_sort_by(
            &mut d,
            &mut |x, y| if (x, y) == (base[1], base[0]) { Err((x, y)) } else { Ok(x.cmp(&y)) },
            MergeOrder::RightFirst,
            &mut Vec::new(),
        );
        assert_eq!(err_r, Err((base[1], base[0])));
    }

    #[test]
    fn reuses_caller_scratch_buffer() {
        let mut scratch = Vec::with_capacity(64);
        let ptr = scratch.as_ptr();
        let cap = scratch.capacity();
        for n in [INSERTION_CUTOFF + 1, 32, 48] {
            let mut data: Vec<u16> = (0..n as u16).rev().collect();
            try_stable_sort_by(&mut data, &mut |a, b| Ok::<_, ()>(a.cmp(&b)), MergeOrder::RightFirst, &mut scratch).unwrap();
            assert_eq!(scratch.as_ptr(), ptr);
            assert_eq!(scratch.capacity(), cap);
        }
    }
}
