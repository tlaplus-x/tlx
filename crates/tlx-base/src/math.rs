//! Bounded integer combinatorics shared across evaluator and compiler passes.

/// `base^exp` when it fits in `usize` and is `<= cap`, else `None`.
pub fn checked_pow_bounded(base: usize, exp: usize, cap: usize) -> Option<usize> {
    if exp == 0 {
        return (1 <= cap).then_some(1);
    }
    if base <= 1 {
        return (base <= cap).then_some(base);
    }
    let mut acc = 1usize;
    for _ in 0..exp {
        acc = acc.checked_mul(base)?;
        if acc > cap {
            return None;
        }
    }
    Some(acc)
}

/// Binomial coefficient `C(n, k)` when it fits in `usize` and is `<= cap`, else `None`.
pub fn binomial_bounded(n: usize, k: usize, cap: usize) -> Option<usize> {
    if k > n {
        return Some(0);
    }
    let r = k.min(n - k);
    let mut acc: u128 = 1;
    if acc > cap as u128 {
        return None;
    }
    for i in 1..=r {
        acc = acc.checked_mul((n - r + i) as u128)? / (i as u128);
        if acc > cap as u128 {
            return None;
        }
    }
    usize::try_from(acc).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_pow_and_binomial_boundaries() {
        assert_eq!(checked_pow_bounded(0, 0, 0), None);
        assert_eq!(checked_pow_bounded(0, 0, 1), Some(1));
        assert_eq!(checked_pow_bounded(0, 5, 0), Some(0));
        assert_eq!(checked_pow_bounded(1, 100, 0), None);
        assert_eq!(checked_pow_bounded(1, 100, 1), Some(1));
        assert_eq!(checked_pow_bounded(2, 12, 4096), Some(4096));
        assert_eq!(checked_pow_bounded(2, 13, 4096), None);
        assert_eq!(checked_pow_bounded(usize::MAX, 2, usize::MAX), None);

        assert_eq!(binomial_bounded(5, 6, 0), Some(0));
        assert_eq!(binomial_bounded(5, 0, 0), None);
        assert_eq!(binomial_bounded(5, 0, 1), Some(1));
        assert_eq!(binomial_bounded(5, 5, 1), Some(1));
        assert_eq!(binomial_bounded(12, 6, 924), Some(924));
        assert_eq!(binomial_bounded(12, 6, 923), None);
        assert_eq!(binomial_bounded(128, 127, 128), Some(128));
        assert_eq!(binomial_bounded(4096, 4095, 4096), Some(4096));
        assert_eq!(binomial_bounded(100, 50, 4096), None);
    }
}
