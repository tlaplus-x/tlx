//! Hardware cache-line prefetch hints for `FpSet` probing.

/// Issue an L1 read-prefetch hint for the cache line containing `ptr`.
///
/// Architectural prefetch instructions (`prefetcht0` on x86_64, `prfm
/// pldl1keep` on aarch64) are pure performance hints: they neither modify
/// architectural state nor fault, even on unmapped addresses. Callers still
/// pass an in-bounds pointer into a live `Table`'s backing `MappedBuf`.
#[inline(always)]
pub(super) fn prefetch_line(ptr: *const u8) {
    #[cfg(all(target_arch = "x86_64", not(miri)))]
    // SAFETY: `_mm_prefetch` (`prefetcht0`) is a read-only architectural cache
    // hint with no memory writes or faulting behavior, and callers pass an
    // in-bounds pointer into the live `Table`'s `MappedBuf`.
    unsafe {
        core::arch::x86_64::_mm_prefetch(ptr.cast::<i8>(), core::arch::x86_64::_MM_HINT_T0);
    }
    #[cfg(all(target_arch = "aarch64", not(miri)))]
    // SAFETY: `prfm pldl1keep, [p]` is a read-only architectural cache hint
    // that preserves flags, does not access the stack, and never faults;
    // callers pass an in-bounds pointer into the live `Table`'s `MappedBuf`.
    unsafe {
        std::arch::asm!(
            "prfm pldl1keep, [{p}]",
            p = in(reg) ptr,
            options(nostack, preserves_flags, readonly),
        );
    }
    #[cfg(any(miri, not(any(target_arch = "x86_64", target_arch = "aarch64"))))]
    {
        let _ = ptr;
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::Arc;
    use std::thread;

    use super::super::table::{Table, COMPACT48_MIN_SLOTS};
    use super::super::{FpConfig, FpSet};

    fn mix(x: u64) -> u64 {
        let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[test]
    fn prefetch_raw64_boundaries_and_concurrent_insert() {
        let set = Arc::new(FpSet::with_config(FpConfig::fixed(2048)));
        for fp in [0u64, 1, 2, u64::MAX - 1, u64::MAX] {
            set.prefetch(fp);
            // `FpSet` remaps `fp == 0` to `1`, so `1` is already present after `0`.
            assert_eq!(set.try_insert(fp).unwrap(), fp != 1);
            set.prefetch(fp);
            assert!(set.contains(fp));
        }

        let n = if cfg!(miri) { 128u64 } else { 800u64 };
        let done = Arc::new(AtomicBool::new(false));
        let reader_set = Arc::clone(&set);
        let reader_done = Arc::clone(&done);
        let prefetcher = thread::spawn(move || {
            let mut i = 0u64;
            while !reader_done.load(Ordering::Acquire) {
                reader_set.prefetch(mix(i));
                i = i.wrapping_add(1);
                if i.is_multiple_of(64) {
                    thread::yield_now();
                }
            }
        });
        for i in 0..n {
            let fp = mix(i + 100);
            set.prefetch(fp);
            let _ = set.try_insert(fp).unwrap();
        }
        done.store(true, Ordering::Release);
        prefetcher.join().unwrap();
        for i in 0..n {
            assert!(set.contains(mix(i + 100)));
        }
    }

    #[test]
    fn prefetch_table_during_concurrent_rehash_range_raw64() {
        let src = Arc::new(Table::new(1024, 0, usize::MAX));
        let dst = Arc::new(Table::new(2048, 0, usize::MAX));
        let n = if cfg!(miri) { 128u64 } else { 600u64 };
        for i in 1..=n {
            src.place(mix(i));
        }
        let done = Arc::new(AtomicBool::new(false));
        let p_src = Arc::clone(&src);
        let p_dst = Arc::clone(&dst);
        let p_done = Arc::clone(&done);
        let prefetcher = thread::spawn(move || {
            let mut i = 0u64;
            while !p_done.load(Ordering::Acquire) {
                let fp = mix(i);
                p_src.prefetch(fp);
                p_dst.prefetch(fp);
                i = i.wrapping_add(1);
                if i.is_multiple_of(32) {
                    thread::yield_now();
                }
            }
        });
        src.rehash_range(0, src.slot_len(), &dst);
        done.store(true, Ordering::Release);
        prefetcher.join().unwrap();
        for i in 1..=n {
            assert!(dst.contains(mix(i)));
        }
    }

    #[cfg_attr(miri, ignore)]
    #[test]
    fn prefetch_compact48_small_multi_chunk_and_concurrent_rehash() {
        // Smallest Compact48 table (`2^21` slots, ~12.8 MiB) and multi-chunk
        // destination (`2^22` slots, ~25.6 MiB).
        let src = Arc::new(Table::new(COMPACT48_MIN_SLOTS, 0, usize::MAX));
        let dst = Arc::new(Table::new(COMPACT48_MIN_SLOTS * 2, 0, usize::MAX));
        for fp in [1u64, 2, u64::MAX - 1, u64::MAX] {
            src.prefetch(fp);
            src.place(fp);
            assert!(src.contains(fp));
        }
        for i in 1..=4096u64 {
            let fp = mix(i);
            src.prefetch(fp);
            src.place(fp);
        }

        let done = Arc::new(AtomicBool::new(false));
        let p_src = Arc::clone(&src);
        let p_dst = Arc::clone(&dst);
        let p_done = Arc::clone(&done);
        let prefetcher = thread::spawn(move || {
            let mut i = 0u64;
            while !p_done.load(Ordering::Acquire) {
                let fp = if i.is_multiple_of(4) { [1u64, u64::MAX, 0, 1u64 << 63][(i as usize / 4) & 3] } else { mix(i) };
                p_src.prefetch(fp);
                p_dst.prefetch(fp);
                i = i.wrapping_add(1);
            }
        });
        let len = src.slot_len();
        src.rehash_range(0, len / 2, &dst);
        src.rehash_range(len / 2, len, &dst);
        done.store(true, Ordering::Release);
        prefetcher.join().unwrap();

        for fp in [1u64, 2, u64::MAX - 1, u64::MAX] {
            dst.prefetch(fp);
            assert!(dst.contains(fp));
        }
        for i in 1..=4096u64 {
            assert!(dst.contains(mix(i)));
        }

        // Also exercise FpSet::prefetch across Compact48 + exclusive grow.
        let set = FpSet::with_config(FpConfig::growing(COMPACT48_MIN_SLOTS * 2).with_initial(COMPACT48_MIN_SLOTS));
        for fp in [0u64, 1, u64::MAX] {
            set.prefetch(fp);
            assert_eq!(set.try_insert(fp).unwrap(), fp != 1);
        }
        // SAFETY: single-threaded test holds exclusive access to `set`.
        assert!(unsafe { set.grow_to(None, 0, COMPACT48_MIN_SLOTS * 2) });
        for fp in [0u64, 1, u64::MAX] {
            set.prefetch(fp);
            assert!(set.contains(fp));
        }
    }
}
