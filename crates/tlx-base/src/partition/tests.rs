use super::*;

struct TestLayout {
    ranges: Vec<(usize, usize)>,
    total: usize,
}

impl TestLayout {
    fn new(lens: &[usize]) -> Self {
        let mut ranges = Vec::with_capacity(lens.len());
        let mut off = 0usize;
        for &len in lens {
            ranges.push((off, len));
            off += len;
        }
        Self { ranges, total: off }
    }
}

impl FactorLayout for TestLayout {
    fn total_keys(&self) -> usize {
        self.total
    }

    fn num_factors(&self) -> usize {
        self.ranges.len()
    }

    fn factor_range(&self, g: usize) -> (usize, usize) {
        self.ranges[g]
    }
}

fn assert_invariants(fg: &TestLayout, part: &Partition) {
    let dom = part.dom();
    let tgt = part.tgt();
    let pos_of = part.pos_of();
    let blo = part.block_lo();
    let bhi = part.block_hi();
    let mut expected_unpinned = 0usize;
    for g in 0..fg.num_factors() {
        let (off, n) = fg.factor_range(g);
        let mut seen_dom = vec![false; n];
        let mut seen_tgt = vec![false; n];
        let mut lo = 0usize;
        while lo < n {
            let hi = bhi[off + lo] as usize;
            let len = hi - lo;
            assert!(hi > lo && hi <= n, "invalid block [{lo}, {hi})");
            if len > 1 {
                expected_unpinned += len;
                let start = off + lo;
                let mut cur = part.link_at(start);
                let mut seen_factors = vec![false; fg.num_factors()];
                seen_factors[g] = true;
                while cur != start {
                    let (gc, off_c) = factor_of_flat(fg, cur);
                    assert!(!seen_factors[gc], "coupled ring contains factor {gc} twice");
                    seen_factors[gc] = true;
                    let lo_c = cur - off_c;
                    assert_eq!(blo[cur] as usize, lo_c);
                    assert_eq!(bhi[cur] as usize - lo_c, len, "coupled block length mismatch");
                    cur = part.link_at(cur);
                }
            } else {
                assert_eq!(part.link_at(off + lo), off + lo, "singleton block must not be coupled");
            }
            for pos in lo..hi {
                assert_eq!(blo[off + pos] as usize, lo);
                assert_eq!(bhi[off + pos] as usize, hi);
                let k = dom[off + pos] as usize;
                let t = tgt[off + pos] as usize;
                assert!(!seen_dom[k], "duplicate dom key {k}");
                assert!(!seen_tgt[t], "duplicate tgt slot {t}");
                seen_dom[k] = true;
                seen_tgt[t] = true;
                assert_eq!(pos_of[off + k] as usize, pos);
                if pos > lo {
                    assert!(tgt[off + pos - 1] < tgt[off + pos], "tgt not sorted ascending");
                }
            }
            lo = hi;
        }
    }
    assert_eq!(part.unpinned(), expected_unpinned);
    assert_eq!(part.is_complete(), expected_unpinned == 0);
}

#[test]
fn inline_heap_transitions_for_partition_and_img_buf() {
    let small = TestLayout::new(&[4, 3]); // 7 <= INLINE_KEYS
    let exact = TestLayout::new(&[16]); // 16 == INLINE_KEYS
    let large = TestLayout::new(&[10, 10]); // 20 > INLINE_KEYS

    let mut part = Partition::default();
    part.reset(&small);
    assert!(matches!(part.buf, PartBuf::Inline { .. }));
    assert_invariants(&small, &part);

    // Inline -> Inline reuse (grows to exact INLINE_KEYS without heap).
    part.reset(&exact);
    assert!(matches!(part.buf, PartBuf::Inline { .. }));
    assert_invariants(&exact, &part);

    // Inline -> Heap transition.
    part.reset(&large);
    assert!(matches!(part.buf, PartBuf::Heap { ref buf, stride: 20, .. } if buf.len() == 20 * 6));
    assert_invariants(&large, &part);

    // Heap -> Inline transition.
    part.reset(&small);
    assert!(matches!(part.buf, PartBuf::Inline { .. }));
    assert_invariants(&small, &part);

    // ImgBuf transitions across inline/heap boundaries.
    let mut img = ImgBuf::default();
    assert!(img.is_empty());
    part.fill_img_buf(&small, &mut img);
    assert_eq!(img.as_slice(), &[0, 1, 2, 3, 0, 1, 2]);
    part.reset(&large);
    part.fill_img_buf(&large, &mut img);
    assert_eq!(img.len(), 20);
    assert_eq!(&img.as_slice()[..10], &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
    assert_eq!(&img.as_slice()[10..], &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
    part.reset(&small);
    part.fill_img_buf(&small, &mut img);
    assert_eq!(img.as_slice(), &[0, 1, 2, 3, 0, 1, 2]);
}

#[test]
fn pin_to_slot_and_pin_smallest_keep_targets_sorted() {
    let fg = TestLayout::new(&[4, 2]);
    let mut part = Partition::default();
    part.reset(&fg);
    assert!(!part.is_pinned(&fg, 0, 2));
    assert_eq!(part.pinned_target(&fg, 0, 2), None);

    // Pin key 2 to target slot at pos 2 (target value 2).
    part.pin_to_slot(&fg, 0, 2, 2);
    assert_invariants(&fg, &part);
    assert!(part.is_pinned(&fg, 0, 2));
    assert_eq!(part.pinned_target(&fg, 0, 2), Some(2));
    // Remaining block [1, 4) holds target slots [0, 1, 3] sorted ascending.
    assert_eq!(&part.tgt()[1..4], &[0, 1, 3]);
    assert!(part.contains_identity(&fg));

    // Pin key 3 to smallest remaining target slot (target 0) -> no longer contains identity.
    part.pin_smallest(&fg, 0, 3);
    assert_invariants(&fg, &part);
    assert_eq!(part.pinned_target(&fg, 0, 3), Some(0));
    assert!(!part.contains_identity(&fg));

    // Pinning an already-pinned key is a no-op.
    let unpinned_before = part.unpinned();
    part.pin_smallest(&fg, 0, 3);
    assert_eq!(part.unpinned(), unpinned_before);

    // Pinning one key of a 2-element block pins both and updates unpinned by 2.
    part.pin_to_slot(&fg, 1, 1, 0);
    assert_invariants(&fg, &part);
    assert_eq!(part.pinned_target(&fg, 1, 1), Some(0));
    assert_eq!(part.pinned_target(&fg, 1, 0), Some(1));
}

#[test]
fn split_by_pred_splits_multi_blocks_and_tracks_unpinned() {
    let fg = TestLayout::new(&[6]);
    let mut part = Partition::default();
    let mut scratch = Vec::new();
    part.reset(&fg);

    // Split into even {0, 2, 4} and odd {1, 3, 5}.
    part.split_by_pred(&fg, 0, |k| k % 2 == 0, &mut scratch);
    assert_invariants(&fg, &part);
    assert_eq!(&part.dom()[0..3], &[0, 2, 4]);
    assert_eq!(&part.dom()[3..6], &[1, 3, 5]);
    assert_eq!(part.unpinned(), 6);
    assert!(!part.contains_identity(&fg)); // key 4 sits in target set {0, 1, 2}

    // Split again by `k < 3`: {0, 2} | {4} | {1} | {3, 5}.
    part.split_by_pred(&fg, 0, |k| k < 3, &mut scratch);
    assert_invariants(&fg, &part);
    assert_eq!(part.unpinned(), 4);
    assert!(part.is_pinned(&fg, 0, 4));
    assert!(part.is_pinned(&fg, 0, 1));
}

#[test]
fn bulk_place_first_handles_inline_and_heap_remainders() {
    // Inline remainder (rem <= INLINE_KEYS).
    let fg_small = TestLayout::new(&[5]);
    let mut part = Partition::default();
    part.reset(&fg_small);
    part.bulk_place_first(&fg_small, 0, 0, &[4, 1]);
    assert_invariants(&fg_small, &part);
    assert_eq!(&part.dom()[0..2], &[4, 1]);
    assert_eq!(&part.dom()[2..5], &[0, 2, 3]);
    assert_eq!(part.unpinned(), 5);

    // Placing the entire block is a no-op.
    part.bulk_place_first(&fg_small, 0, 0, &[4, 1]);
    assert_invariants(&fg_small, &part);

    // Heap remainder (rem > INLINE_KEYS): 20 keys, place 2 -> rem = 18 > 16.
    let fg_large = TestLayout::new(&[20]);
    part.reset(&fg_large);
    part.bulk_place_first(&fg_large, 0, 0, &[19, 0]);
    assert_invariants(&fg_large, &part);
    assert_eq!(&part.dom()[0..2], &[19, 0]);
    assert_eq!(part.block_hi()[0], 2);
    assert_eq!(part.block_lo()[2], 2);
    assert_eq!(part.block_hi()[2], 20);
    assert_eq!(part.unpinned(), 20);
}

#[test]
fn try_refine_by_cmp_stability_and_error_propagation() {
    // Insertion-sort path (n = 6 <= 16) + error propagation.
    let fg6 = TestLayout::new(&[6]);
    let mut part = Partition::default();
    let mut scratch = Vec::new();
    part.reset(&fg6);
    let err = part.try_refine_by_cmp(
        &fg6,
        0,
        |_| true,
        |a, b| {
            if a == 3 || b == 3 {
                Err("incomparable")
            } else {
                Ok((a % 2).cmp(&(b % 2)))
            }
        },
        &mut scratch,
    );
    assert_eq!(err, Err("incomparable"));

    // Merge-sort path (n = 20 > 16): group by `k % 4`, preserving original
    // ascending key order within every tied sub-block (stability check).
    let fg20 = TestLayout::new(&[20]);
    part.reset(&fg20);
    part.refine_by_cmp(&fg20, 0, |_| true, |a, b| (a % 4).cmp(&(b % 4)), &mut scratch);
    assert_invariants(&fg20, &part);
    for bucket in 0..4usize {
        let lo = bucket * 5;
        let hi = lo + 5;
        let expected: Vec<u16> = (0..20u16).filter(|&k| k as usize % 4 == bucket).collect();
        assert_eq!(&part.dom()[lo..hi], &expected[..]);
        assert_eq!(part.block_lo()[lo] as usize, lo);
        assert_eq!(part.block_hi()[lo] as usize, hi);
    }

    // Error propagation on the merge-sort path (n = 20 > 16).
    part.reset(&fg20);
    let err = part.try_refine_by_cmp(&fg20, 0, |_| true, |a, b| if a == 17 || b == 17 { Err(42u32) } else { Ok(a.cmp(&b)) }, &mut scratch);
    assert_eq!(err, Err(42));
}

#[test]
fn contains_identity_and_canonicalize_unpinned_blocks() {
    let fg = TestLayout::new(&[4, 3]);
    let mut part = Partition::default();
    part.reset(&fg);
    assert!(part.contains_identity(&fg));

    // Pin key 0 -> target 0 (still contains identity), then scramble unpinned block [1, 4).
    part.pin_to_slot(&fg, 0, 0, 0);
    part.bulk_place_first(&fg, 0, 1, &[3, 2]);
    assert_invariants(&fg, &part);
    // Block [1, 3) has dom {3, 2} and tgt {1, 2} -> key 3 not in {1, 2}.
    assert!(!part.contains_identity(&fg));

    // Canonicalizing sorts dom ascending inside each unpinned block.
    part.canonicalize_unpinned_blocks(&fg);
    assert_invariants(&fg, &part);
    assert_eq!(&part.dom()[1..3], &[2, 3]);

    // Verify fill_img_vec / fill_img_buf / fill_img_slice agree.
    let mut img_vec = Vec::new();
    let mut img_buf = ImgBuf::default();
    let mut img_arr = [0u16; 7];
    part.fill_img_vec(&fg, &mut img_vec);
    part.fill_img_buf(&fg, &mut img_buf);
    part.fill_img_slice(&fg, &mut img_arr);
    assert_eq!(img_vec.as_slice(), img_buf.as_slice());
    assert_eq!(img_vec.as_slice(), &img_arr[..]);
    // Factor 0: 0->0, 2->1, 3->2, 1->3; factor 1: identity 0->0, 1->1, 2->2.
    assert_eq!(img_vec, vec![0, 3, 1, 2, 0, 1, 2]);
}

#[test]
fn active_block_swaps_and_completions() {
    let fg = TestLayout::new(&[3, 2]);
    let mut part = Partition::default();
    part.reset(&fg);

    // Only factor 0 has active atoms; factor 1 must not be swapped.
    let active = [(0, 0), (0, 2)];
    let mut seen_swaps = Vec::new();
    let all_ok = part.all_active_block_swaps(&fg, &active, |img| {
        seen_swaps.push(img.to_vec());
        true
    });
    assert!(all_ok);
    // Adjacent swaps of [0, 1, 2] are (0,1) and (1,2), with factor 1 fixed.
    assert_eq!(seen_swaps, vec![vec![1, 0, 2, 0, 1], vec![0, 2, 1, 0, 1]]);

    // Short-circuit on false.
    let mut calls = 0usize;
    let ok = part.all_active_block_swaps(&fg, &active, |_| {
        calls += 1;
        false
    });
    assert!(!ok);
    assert_eq!(calls, 1);

    // Active completions over 2 keys in S_3: 3 * 2 = 6 leaves, factor 1 untouched.
    let mut leaves = Vec::new();
    part.for_each_active_completion(&fg, &active, |leaf| {
        assert_invariants(&fg, &leaf);
        assert!(leaf.is_pinned(&fg, 0, 0));
        assert!(leaf.is_pinned(&fg, 0, 2));
        assert!(!leaf.is_pinned(&fg, 1, 0));
        let mut img = Vec::new();
        leaf.fill_img_vec(&fg, &mut img);
        leaves.push(img);
    });
    assert_eq!(leaves.len(), 6);
}

#[test]
fn refine_paired_splits_matching_multisets_and_rejects_mismatches() {
    let fg = TestLayout::new(&[4, 2]);
    let mut part = Partition::default();
    part.reset(&fg);

    // Uniform coloring is a no-op.
    assert_eq!(part.refine_paired(&fg, 0, |_| 0u8, |_| 0u8), RefineOutcome::Unchanged);
    assert_invariants(&fg, &part);

    // Matching multisets: dom {0, 2} -> 0, {1, 3} -> 1; tgt {1, 3} -> 0, {0, 2} -> 1.
    let out = part.refine_paired(&fg, 0, |k| k % 2, |t| (t + 1) % 2);
    assert_eq!(out, RefineOutcome::Refined);
    assert_invariants(&fg, &part);
    assert_eq!(&part.dom()[0..2], &[0, 2]);
    assert_eq!(&part.tgt()[0..2], &[1, 3]);
    assert_eq!(&part.dom()[2..4], &[1, 3]);
    assert_eq!(&part.tgt()[2..4], &[0, 2]);
    assert_eq!(part.unpinned(), 6);

    // Refining down to singletons updates unpinned accurately.
    let out = part.refine_paired(&fg, 0, |k| if k == 2 { 0u8 } else { 1 }, |t| if t == 3 { 0u8 } else { 1 });
    assert_eq!(out, RefineOutcome::Refined);
    assert_invariants(&fg, &part);
    assert_eq!(part.pinned_target(&fg, 0, 2), Some(3));
    assert_eq!(part.pinned_target(&fg, 0, 0), Some(1));
    assert_eq!(part.unpinned(), 4);

    // Mismatched multiset returns Incompatible.
    let bad = part.refine_paired(&fg, 1, |k| k, |_| 0);
    assert_eq!(bad, RefineOutcome::Incompatible);
}

#[test]
fn factor_is_discrete_tracks_per_factor_singletons() {
    let fg = TestLayout::new(&[3, 2, 1]);
    let mut part = Partition::default();
    part.reset(&fg);
    assert!(!part.factor_is_discrete(&fg, 0));
    assert!(!part.factor_is_discrete(&fg, 1));
    assert!(part.factor_is_discrete(&fg, 2));

    // Pin one element of S_3: still has a size-2 block.
    part.pin_smallest(&fg, 0, 1);
    assert!(!part.factor_is_discrete(&fg, 0));
    assert!(!part.factor_is_discrete(&fg, 1));

    // Pin one element of S_2: factor 1 becomes discrete while factor 0 is not.
    part.pin_smallest(&fg, 1, 0);
    assert!(!part.factor_is_discrete(&fg, 0));
    assert!(part.factor_is_discrete(&fg, 1));
    assert!(!part.is_complete());

    // Pin another element of S_3: all factors discrete and partition complete.
    part.pin_smallest(&fg, 0, 2);
    assert!(part.factor_is_discrete(&fg, 0));
    assert!(part.factor_is_discrete(&fg, 1));
    assert!(part.is_complete());
}

#[test]
fn block_and_factor_pin_unpin_and_swaps_preserve_invariants() {
    let fg = TestLayout::new(&[4, 2]);
    let mut part = Partition::default();
    part.reset(&fg);
    // Split factor 0 into [0, 2) and [2, 4).
    let mut scratch = Vec::new();
    part.split_by_pred(&fg, 0, |k| k < 2, &mut scratch);
    assert_invariants(&fg, &part);
    assert_eq!(part.unpinned(), 6);

    // `all_factor_block_swaps` visits one swap per size-2 block of factor 0 (2 swaps total)
    // and leaves factor 1 as identity.
    let mut swaps = Vec::new();
    assert!(part.all_factor_block_swaps(&fg, 0, |img| {
        swaps.push(img.to_vec());
        true
    }));
    assert_eq!(swaps, vec![vec![1, 0, 2, 3, 0, 1], vec![0, 1, 3, 2, 0, 1]]);

    // Merge non-contiguous singletons {0 -> 0, 2 -> 3} sharing class 0 while leaving {1 -> 1, 3 -> 2} intact.
    let mut mpart = Partition::default();
    mpart.reset(&fg);
    mpart.pin_to_slot(&fg, 0, 0, 0);
    mpart.pin_to_slot(&fg, 0, 1, 1);
    mpart.pin_to_slot(&fg, 0, 3, 2);
    // Remaining singleton is 2 -> 3.
    assert_invariants(&fg, &mpart);
    assert!(mpart.factor_is_discrete(&fg, 0));
    assert_eq!(mpart.unpinned(), 2);
    mpart.merge_factor_classes(&fg, 0, &[0, 1, 0, 2]);
    assert_invariants(&fg, &mpart);
    assert!(!mpart.factor_is_discrete(&fg, 0));
    assert_eq!(mpart.unpinned(), 4);
    assert_eq!(mpart.pinned_target(&fg, 0, 1), Some(1));
    assert_eq!(mpart.pinned_target(&fg, 0, 3), Some(2));
    assert_eq!(mpart.pinned_target(&fg, 0, 0), None);
    assert_eq!(mpart.pinned_target(&fg, 0, 2), None);
    let p0 = mpart.pos_of()[0] as usize;
    let lo0 = mpart.block_lo()[p0] as usize;
    let hi0 = mpart.block_hi()[p0] as usize;
    assert_eq!(&mpart.dom()[lo0..hi0], &[0, 2]);
    assert_eq!(&mpart.tgt()[lo0..hi0], &[0, 3]);

    // Pin all of factor 0 on a clone, refine factor 1, then restore factor 0 from `part`.
    let mut tmp = part.clone();
    tmp.pin_factor_rings_current(&fg, 0);
    assert_invariants(&fg, &tmp);
    assert!(tmp.factor_is_discrete(&fg, 0));
    assert_eq!(tmp.unpinned(), 2);
    tmp.pin_smallest(&fg, 1, 1);
    assert!(tmp.is_complete());
    tmp.copy_factor_rings_from(&fg, 0, &part);
    assert_invariants(&fg, &tmp);
    assert!(!tmp.factor_is_discrete(&fg, 0));
    assert!(tmp.factor_is_discrete(&fg, 1));
    assert_eq!(tmp.unpinned(), 4);
    assert_eq!(tmp.pinned_target(&fg, 1, 1), Some(0));
}

#[test]
fn packed_complete_img_u64_round_trips_up_to_inline_keys() {
    // 16-key multi-factor boundary (`S_7 x S_7 x S_2`).
    let fg = TestLayout::new(&[7, 7, 2]);
    let mut part = Partition::default();
    part.reset(&fg);
    for g in 0..fg.num_factors() {
        part.pin_factor_rings_current(&fg, g);
    }
    assert!(part.is_complete());
    let id_packed = pack_identity_img_u64(&fg);
    assert_eq!(part.pack_complete_img_u64(&fg), id_packed);

    // Non-identity complete partition across all 3 factors.
    part.reset(&fg);
    part.pin_to_slot(&fg, 0, 6, 0);
    part.pin_to_slot(&fg, 0, 0, 6);
    part.pin_factor_rings_current(&fg, 0);
    part.pin_to_slot(&fg, 1, 3, 0);
    part.pin_factor_rings_current(&fg, 1);
    part.pin_to_slot(&fg, 2, 1, 0);
    assert!(part.is_complete());
    assert!(!part.contains_identity(&fg));

    let packed = part.pack_complete_img_u64(&fg);
    assert_ne!(packed, id_packed);

    let mut expected = ImgBuf::default();
    let mut unpacked = ImgBuf::default();
    part.fill_img_buf(&fg, &mut expected);
    unpack_img_u64(packed, fg.total_keys(), &mut unpacked);
    assert_eq!(unpacked.as_slice(), expected.as_slice());

    let rebuilt = Partition::from_packed_img_u64(&fg, packed);
    assert_invariants(&fg, &rebuilt);
    assert!(rebuilt.is_complete());
    assert_eq!(rebuilt.pack_complete_img_u64(&fg), packed);
    let mut rebuilt_img = ImgBuf::default();
    rebuilt.fill_img_buf(&fg, &mut rebuilt_img);
    assert_eq!(rebuilt_img.as_slice(), expected.as_slice());
}

#[test]
fn coupled_blocks_preserve_invariants_across_all_ops() {
    // 3-factor layout: couple factor 0 <-> factor 1 <-> factor 2 in lockstep.
    let fg = TestLayout::new(&[4, 4, 4]);
    let mut part = Partition::default();
    part.reset(&fg);
    // Pair 0->2, 1->0, 2->3, 3->1 between f0 and f1, and 0->3, 1->2, 2->1, 3->0 between f0 and f2.
    part.couple_blocks(&fg, 0, 0, 1, 0, &[2, 0, 3, 1]);
    part.couple_blocks(&fg, 0, 0, 2, 0, &[3, 2, 1, 0]);
    assert_invariants(&fg, &part);
    assert!(part.factor_has_couples(&fg, 0));
    assert!(part.factor_has_couples(&fg, 1));
    assert!(part.factor_has_couples(&fg, 2));
    assert!(!part.contains_identity(&fg));

    // Identity-aligned coupling DOES contain identity.
    let mut id_part = Partition::default();
    id_part.reset(&fg);
    id_part.couple_blocks(&fg, 0, 0, 1, 0, &[0, 1, 2, 3]);
    assert_invariants(&fg, &id_part);
    assert!(id_part.contains_identity(&fg));

    // Pinning key 1 in factor 0 (index 1 -> paired with f1=0 and f2=2) pins all 3 to target 0.
    let mut p1 = part.clone();
    p1.pin_smallest(&fg, 0, 1);
    assert_invariants(&fg, &p1);
    assert_eq!(p1.pinned_target(&fg, 0, 1), Some(0));
    assert_eq!(p1.pinned_target(&fg, 1, 0), Some(0));
    assert_eq!(p1.pinned_target(&fg, 2, 2), Some(0));
    assert_eq!(p1.unpinned(), 9);

    // Pinning key 3 in factor 1 (paired with f0=2 and f2=1) pins all 3 to target 1.
    p1.pin_smallest(&fg, 1, 3);
    assert_invariants(&fg, &p1);
    assert_eq!(p1.pinned_target(&fg, 0, 2), Some(1));
    assert_eq!(p1.pinned_target(&fg, 1, 3), Some(1));
    assert_eq!(p1.pinned_target(&fg, 2, 1), Some(1));
    assert_eq!(p1.unpinned(), 6);

    // Splitting factor 0 by even keys splits all 3 factors in lockstep into [0..2) and [2..4).
    let mut p2 = part.clone();
    let mut scratch = Vec::new();
    p2.split_by_pred(&fg, 0, |k| k % 2 == 0, &mut scratch);
    assert_invariants(&fg, &p2);
    assert_eq!(&p2.dom()[0..4], &[0, 2, 1, 3]);
    assert_eq!(&p2.dom()[4..8], &[2, 3, 0, 1]);
    assert_eq!(&p2.dom()[8..12], &[3, 1, 2, 0]);
    assert_eq!(p2.unpinned(), 12);

    // `bulk_place_first` on factor 1 moves paired keys in all 3 factors.
    let mut p3 = part.clone();
    p3.bulk_place_first(&fg, 1, 0, &[1, 2]);
    assert_invariants(&fg, &p3);
    assert_eq!(&p3.dom()[0..2], &[3, 0]);
    assert_eq!(&p3.dom()[4..6], &[1, 2]);
    assert_eq!(&p3.dom()[8..10], &[0, 3]);

    // `refine_by_cmp` on factor 0 splits all 3 factors in lockstep.
    let mut p4 = part.clone();
    p4.refine_by_cmp(&fg, 0, |_| true, |a, b| (a % 2).cmp(&(b % 2)), &mut scratch);
    assert_invariants(&fg, &p4);
    assert_eq!(&p4.dom()[0..4], &[0, 2, 1, 3]);
    assert_eq!(&p4.dom()[4..8], &[2, 3, 0, 1]);
    assert_eq!(&p4.dom()[8..12], &[3, 1, 2, 0]);

    // `canonicalize_unpinned_blocks` preserves the coupled pairing.
    p3.canonicalize_unpinned_blocks(&fg);
    assert_invariants(&fg, &p3);
    // Block [0..2) had f0={3,0} -> sorted to {0,3}, so f1={2,1}, f2={3,0}.
    assert_eq!(&p3.dom()[0..2], &[0, 3]);
    assert_eq!(&p3.dom()[4..6], &[2, 1]);
    assert_eq!(&p3.dom()[8..10], &[3, 0]);

    // `all_active_block_swaps` swaps all 3 factors in lockstep even when only factor 1 is active.
    let mut swaps = Vec::new();
    assert!(p2.all_active_block_swaps(&fg, &[(1, 2)], |img| {
        swaps.push(img.to_vec());
        true
    }));
    // Only block [0..2) contains (1, 2): swaps f0=(0,2), f1=(2,3), f2=(3,1).
    assert_eq!(swaps, vec![vec![2, 1, 0, 3, 0, 1, 3, 2, 0, 3, 2, 1]]);
}

#[test]
fn partial_coupling_block_level_ring_queries_and_ring_pin_restore() {
    // 2 tasks coupled to 2 of 4 workers, leaving workers {2, 3} uncoupled, plus independent factor 2.
    let fg = TestLayout::new(&[2, 4, 2]);
    let mut part = Partition::default();
    part.reset(&fg);
    part.bulk_place_first(&fg, 1, 0, &[0, 1]);
    part.couple_blocks(&fg, 0, 0, 1, 0, &[0, 1]);
    assert_invariants(&fg, &part);

    // Block-level queries distinguish coupled worker keys {0, 1} from uncoupled {2, 3}.
    assert!(part.key_block_in_ring(&fg, 0, 0, 0));
    assert!(part.key_block_in_ring(&fg, 0, 1, 0));
    assert!(part.key_block_in_ring(&fg, 0, 1, 1));
    assert!(!part.key_block_in_ring(&fg, 0, 1, 2));
    assert!(!part.key_block_in_ring(&fg, 0, 1, 3));
    assert!(part.key_block_coupled_to_factor(&fg, 1, 0, 0));
    assert!(!part.key_block_coupled_to_factor(&fg, 1, 2, 0));
    assert!(!part.key_block_coupled_to_factor(&fg, 1, 3, 0));
    assert!(!part.key_block_coupled_to_factor(&fg, 2, 0, 0));

    assert!(part.factors_share_coupled_ring(&fg, &[0, 1]));
    assert!(part.factors_share_coupled_ring(&fg, &[0, 1, 2]));
    assert!(!part.factors_share_coupled_ring(&fg, &[0, 2]));
    assert!(!part.factors_share_coupled_ring(&fg, &[1, 2]));

    // `pin_factor_rings_current` pins factor 0 AND coupled Worker[0..2), leaving Worker[2..4) and factor 2 free.
    let mut tmp = part.clone();
    tmp.pin_factor_rings_current(&fg, 0);
    assert_invariants(&fg, &tmp);
    assert!(tmp.factor_is_discrete(&fg, 0));
    assert!(tmp.is_pinned(&fg, 1, 0) && tmp.is_pinned(&fg, 1, 1));
    assert!(!tmp.is_pinned(&fg, 1, 2) && !tmp.is_pinned(&fg, 1, 3));
    assert!(!tmp.factor_is_discrete(&fg, 2));
    assert_eq!(tmp.unpinned(), 4);

    // Refine uncoupled Worker[2..4) (w3 -> 2) and factor 2 (k1 -> 0), then restore factor 0's rings.
    tmp.pin_smallest(&fg, 1, 3);
    tmp.pin_smallest(&fg, 2, 1);
    assert!(tmp.is_complete());
    let packed = tmp.pack_complete_img_u64(&fg);
    tmp.copy_factor_rings_from(&fg, 0, &part);
    assert_invariants(&fg, &tmp);
    assert_eq!(tmp.unpinned(), 4);
    assert!(tmp.factor_has_couples(&fg, 0));
    assert_eq!(tmp.pinned_target(&fg, 1, 3), Some(2));
    assert_eq!(tmp.pinned_target(&fg, 2, 1), Some(0));

    // `pin_non_ring_keys_from_packed_u64` reproduces the exact same state from `part` + `packed`.
    let mut from_packed = part.clone();
    from_packed.pin_non_ring_keys_from_packed_u64(&fg, 0, packed);
    assert_invariants(&fg, &from_packed);
    assert_eq!(from_packed.unpinned(), 4);
    assert!(from_packed.factor_has_couples(&fg, 0));
    assert_eq!(from_packed.pinned_target(&fg, 1, 3), Some(2));
    assert_eq!(from_packed.pinned_target(&fg, 2, 1), Some(0));
}

#[test]
fn for_each_non_identity_factor_img_preserves_mixed_radix_order() {
    // Factor 0 (len 2) advances fastest, factor 1 (len 3) advances slower -> 2! * 3! - 1 = 11 images.
    let fg = TestLayout::new(&[2, 3]);
    let mut visited = Vec::new();
    for_each_non_identity_factor_img(&fg, |img| visited.push(img.to_vec()));
    assert_eq!(
        visited,
        vec![
            vec![1, 0, 0, 1, 2],
            vec![0, 1, 0, 2, 1],
            vec![1, 0, 0, 2, 1],
            vec![0, 1, 1, 0, 2],
            vec![1, 0, 1, 0, 2],
            vec![0, 1, 1, 2, 0],
            vec![1, 0, 1, 2, 0],
            vec![0, 1, 2, 0, 1],
            vec![1, 0, 2, 0, 1],
            vec![0, 1, 2, 1, 0],
            vec![1, 0, 2, 1, 0],
        ]
    );

    // Empty and all-singleton factor layouts visit 0 non-identity images.
    let mut empty_count = 0usize;
    for_each_non_identity_factor_img(&TestLayout::new(&[]), |_| empty_count += 1);
    for_each_non_identity_factor_img(&TestLayout::new(&[1, 1]), |_| empty_count += 1);
    assert_eq!(empty_count, 0);
}
