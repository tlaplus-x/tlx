use super::super::tracelog::{log_ref, LogRef};
use super::store::Words3;
use super::*;

#[test]
fn recovered_positions_follow_their_entries_not_the_order_read() {
    // A level read from a checkpoint in worker order, its BFS positions
    // recorded: the same positions as the level queued in BFS order.
    let read = [(log_ref(1, 5), 2), (log_ref(0, 7), 0), (log_ref(1, 4), 3), (log_ref(0, 9), 1)];
    let placed = Positions::of_places(&read).expect("valid positions");
    let mut bfs = read;
    bfs.sort_by_key(|&(_, p)| p);
    let refs: Vec<LogRef> = bfs.iter().map(|&(r, _)| r).collect();
    let sorted = Positions::of_seq(&refs);
    for (r, p) in read {
        assert_eq!((placed.pos(r), sorted.pos(r)), (p, p));
    }
    assert_eq!(placed.len, 4);
}

#[test]
fn recovered_positions_must_cover_the_level_once() {
    let twice = [(log_ref(0, 1), 0), (log_ref(0, 2), 0)];
    assert_eq!(Positions::of_places(&twice).err(), Some("a position twice"));
    let past = [(log_ref(0, 1), 0), (log_ref(0, 2), 2)];
    assert_eq!(Positions::of_places(&past).err(), Some("a position past the level"));
    assert_eq!(Positions::of_places(&[]).map(|p| p.len).ok(), Some(0));
}

#[test]
fn cleared_candidates_keep_capacity_until_pressure_reclaims_it() {
    let codec = Words3;
    let mut local = OrderLocal::new(Some(&codec), 1 << 20);
    for i in 0..5000 {
        let at = local.store.push(vec![i, i * 2, i * 3], i, Meta { parent: 0, depth: 1, action: 0 }, None).expect("in-memory push");
        local.cands.push((i, 0), at, i, false);
    }
    let full_cands_cap = local.cands.keys.capacity();
    let full_store_cap = local.store.cur_capacity();
    assert!(full_cands_cap >= 5000);
    assert!(full_store_cap > 0);
    local.cands.clear();
    local.store.clear();
    assert_eq!(local.cands.keys.capacity(), full_cands_cap);
    assert_eq!(local.store.cur_capacity(), full_store_cap);
    local.cands.shrink_to_fit();
    local.store.shrink();
    assert_eq!(local.cands.keys.capacity(), 0);
    assert_eq!(local.store.cur_capacity(), 0);
}

/// A class's bit is set by `mark` and stays set; another class's bit is
/// clear unless it shares the word and bit; the filter is sized from
/// the level's states within its bounds.
#[test]
fn new_classes_filter() {
    let f = NewClasses::new(1000);
    assert_eq!(f.words.len(), 256);
    let (a, b) = (0x1234_5678_9abc_def0u64, 0x0fed_cba9_8765_4321u64);
    assert!(!f.may_hold(a) && !f.may_hold(b));
    f.mark(a);
    f.mark(a);
    assert!(f.may_hold(a) && !f.may_hold(b));
    assert_eq!(NewClasses::new(0).words.len(), 1 << 6);
    assert_eq!(NewClasses::new(u64::MAX).words.len(), 1 << 22);
}

#[test]
fn compacted_metadata_representations() {
    // 1. Order::best packs values into 8 B u64 instead of 16 B (u64, u64).
    let order = Order::new(2);
    {
        let s = shard(1);
        let mut best = order.best[s].lock();
        for i in 0..1024u64 {
            let fp = (1u64 << 32) | i;
            let key = (i, i % 17);
            best.insert_new(fp, key, pack_key(key));
        }
        assert!(best.overflow.is_none(), "in-range keys must not allocate overflow map");
        assert!(std::mem::size_of::<u64>() < std::mem::size_of::<Key>());
    }

    // 2. OrderLocal CandBuf uses 20 B/cand (8 + 4 + 8) with no overflow map.
    let mut cands = CandBuf::default();
    let n = 4096usize;
    for i in 0..n as u64 {
        cands.push((i, 3), i as u32, i, false);
    }
    assert!(!cands.has_overflow());
    assert_eq!(cands.keys.capacity(), n);
    assert_eq!(cands.ats.capacity(), n);
    assert_eq!(cands.fps.capacity(), n);

    // 3. Narrow Table (8 B/state), Counts (4 B/parent), and Ranks (4 B/cand).
    let refs: Vec<LogRef> = (0..n).map(|i| log_ref(0, i)).collect();
    let positions = Positions::of_seq(&refs);
    assert!(positions.is_narrow(), "in-range positions must stay narrow");

    let counts = Counts::zeros(n as u64);
    assert!(!counts.has_overflow());

    let ranks = Ranks::new(n);
    assert!(!ranks.is_wide());
}

#[test]
fn packed_key_overflow_boundary_and_mixed_ordering() {
    // Exact inline/overflow boundaries.
    assert_ne!(pack_key((0, 0)), OVERFLOW_KEY);
    assert_eq!(unpack_fast(pack_key((0, 0))), (0, 0));
    assert_ne!(pack_key((0, IDX_LIMIT - 1)), OVERFLOW_KEY);
    assert_eq!(unpack_fast(pack_key((0, IDX_LIMIT - 1))), (0, IDX_LIMIT - 1));
    assert_eq!(pack_key((0, IDX_LIMIT)), OVERFLOW_KEY);
    assert_ne!(pack_key((POS_LIMIT - 1, IDX_LIMIT - 1)), OVERFLOW_KEY);
    assert_eq!(unpack_fast(pack_key((POS_LIMIT - 1, IDX_LIMIT - 1))), (POS_LIMIT - 1, IDX_LIMIT - 1));
    assert_eq!(pack_key((POS_LIMIT, 0)), OVERFLOW_KEY);

    let big_idx = IDX_LIMIT + 3;
    let huge_idx = (u32::MAX as u64) + 17;

    // Mixed comparisons in BestShard in both arrival orders.
    let offer = |shard: &mut BestShard, fp: u64, key: Key| -> bool {
        let p = pack_key(key);
        match shard.update_if_less(fp, key, p) {
            Some(less) => less,
            None => {
                shard.insert_new(fp, key, p);
                true
            }
        }
    };

    let mut s = BestShard::default();

    // (5, (1 << 24) + 3) < (6, 0): overflow beats existing fast-path.
    assert!(offer(&mut s, 10, (6, 0)));
    assert!(offer(&mut s, 10, (5, big_idx)));
    assert_eq!(s.get_key(10), Some((5, big_idx)));
    assert_eq!(s.get_packed(10), Some(OVERFLOW_KEY));

    // (6, 0) does NOT beat existing overflow (5, (1 << 24) + 3).
    assert!(offer(&mut s, 11, (5, big_idx)));
    assert!(!offer(&mut s, 11, (6, 0)));
    assert_eq!(s.get_key(11), Some((5, big_idx)));

    // (4, 9) < (5, 1 << 24): fast-path replaces overflow AND clears stale cold entry.
    assert!(offer(&mut s, 12, (5, IDX_LIMIT)));
    assert!(s.overflow.as_ref().is_some_and(|ov| ov.contains_key(&12)));
    assert!(offer(&mut s, 12, (4, 9)));
    assert_eq!(s.get_key(12), Some((4, 9)));
    assert_eq!(s.get_packed(12), Some(pack_key((4, 9))));
    assert!(s.overflow.as_ref().is_none_or(|ov| !ov.contains_key(&12)));

    // (5, 1 << 24) does NOT beat existing fast-path (4, 9).
    assert!(offer(&mut s, 13, (4, 9)));
    assert!(!offer(&mut s, 13, (5, IDX_LIMIT)));
    assert_eq!(s.get_key(13), Some((4, 9)));

    // Same parent: fast-path (5, 9) beats overflow (5, 1 << 24) and removes stale entry.
    assert!(offer(&mut s, 14, (5, IDX_LIMIT)));
    assert!(offer(&mut s, 14, (5, 9)));
    assert_eq!(s.get_key(14), Some((5, 9)));
    assert!(s.overflow.as_ref().is_none_or(|ov| !ov.contains_key(&14)));

    // Overflow vs overflow with idx > u32::MAX (no u32 truncation).
    assert!(offer(&mut s, 15, (5, huge_idx + 10)));
    assert!(offer(&mut s, 15, (5, huge_idx)));
    assert!(!offer(&mut s, 15, (5, huge_idx + 1)));
    assert_eq!(s.get_key(15), Some((5, huge_idx)));

    // pos overflow boundary: ((1 << 40) - 2, IDX_LIMIT - 1) < ((1 << 40) - 1, 0).
    assert!(offer(&mut s, 16, (POS_LIMIT, 0)));
    assert!(offer(&mut s, 16, (POS_LIMIT - 1, IDX_LIMIT - 1)));
    assert_eq!(s.get_key(16), Some((POS_LIMIT - 1, IDX_LIMIT - 1)));
    assert!(s.overflow.as_ref().is_none_or(|ov| !ov.contains_key(&16)));
}

#[test]
fn cand_buf_overflow_retain_and_sort_order() {
    let order = Order::new(2);
    let mut cands = CandBuf::default();
    let big_idx = IDX_LIMIT + 3;
    let huge_idx = (u32::MAX as u64) + 5;

    let insert_best = |fp: u64, key: Key| {
        let s = shard(fp);
        let mut best = order.best[s].lock();
        let p = pack_key(key);
        if best.update_if_less(fp, key, p).is_none() {
            best.insert_new(fp, key, p);
        }
    };

    // Offer losing + winning candidates across inline and overflow keys.
    let entries: &[(u64, Key, bool)] = &[
        (100, (6, 0), false),         // loses to (5, big_idx)
        (100, (5, big_idx), true),    // wins
        (101, (5, IDX_LIMIT), false), // loses to (4, 9)
        (101, (4, 9), true),          // wins
        (102, (5, huge_idx), true),   // wins (idx > u32::MAX)
        (103, (6, 0), true),          // wins (fast-path > (5, huge_idx))
        (104, (5, 2), true),          // wins (same parent as overflowed keys)
        (105, (POS_LIMIT, 1), true),  // wins (pos overflow)
    ];
    for (at, &(fp, key, _)) in entries.iter().enumerate() {
        insert_best(fp, key);
        cands.push(key, at as u32, fp, false);
    }

    cands.retain_best(&order);
    let expected_kept: Vec<Key> = entries.iter().filter(|e| e.2).map(|e| e.1).collect();
    assert_eq!(cands.len(), expected_kept.len());
    for (i, &k) in expected_kept.iter().enumerate() {
        assert_eq!(cands.key_at(i), k);
        assert_eq!(cands.pos_at(i), k.0);
    }

    // Sorting by key_at produces exact total order across mixed inline/overflow keys.
    let mut by_key: Vec<u32> = (0..cands.len() as u32).collect();
    assert!(cands.has_overflow());
    by_key.sort_unstable_by_key(|&i| cands.key_at(i as usize));
    let sorted: Vec<Key> = by_key.iter().map(|&i| cands.key_at(i as usize)).collect();
    assert_eq!(sorted, vec![(4, 9), (5, 2), (5, big_idx), (5, huge_idx), (6, 0), (POS_LIMIT, 1)]);

    // End-to-end rank_and_count_kept -> Counts::prefix_sums -> Positions::pos
    // on mixed inline/overflow keys (including idx >= 1 << 24 and idx > u32::MAX).
    let mut mixed = CandBuf::default();
    let mixed_keys = [(6, 0), (5, huge_idx), (4, 9), (5, big_idx), (5, 2)];
    for (i, &k) in mixed_keys.iter().enumerate() {
        mixed.push(k, i as u32, 200 + i as u64, false);
    }
    let counts = Counts::zeros(7);
    let mut outdegree = OutdegreeHist::new();
    // Parents 4, 5, 6 are initially recorded with outdegree 0 during expansion.
    for _ in 0..3 {
        outdegree.add(0);
    }
    let (ranks, wide_table) = rank_and_count_kept(&mixed, &counts, &mut outdegree);
    assert!(!wide_table);
    assert_eq!(counts.get(4), 1);
    assert_eq!(counts.get(5), 3);
    assert_eq!(counts.get(6), 1);
    let summary = outdegree.summary();
    assert_eq!((summary.min, summary.max), (1, 3));
    let mut table_entries = TableEntries::with_capacity(mixed.len(), wide_table);
    for i in 0..mixed.len() {
        table_entries.push(mixed.pos_at(i), ranks.get(i));
    }
    let (first, len) = counts.prefix_sums();
    assert_eq!(len, 5);
    let table = Arc::new(Table::new(0, table_entries));
    let positions = Positions::from_parts(vec![Some(table)], first, len);
    // Expected BFS positions matching sorted order:
    // (4, 9) -> 0, (5, 2) -> 1, (5, big_idx) -> 2, (5, huge_idx) -> 3, (6, 0) -> 4
    assert_eq!(positions.pos(log_ref(0, 2)), 0);
    assert_eq!(positions.pos(log_ref(0, 4)), 1);
    assert_eq!(positions.pos(log_ref(0, 3)), 2);
    assert_eq!(positions.pos(log_ref(0, 1)), 3);
    assert_eq!(positions.pos(log_ref(0, 0)), 4);
}

#[test]
fn wide_table_ranks_and_counts_fallback() {
    // 1. Ranks widens cleanly when a rank reaches u32::MAX or above.
    let mut ranks = Ranks::new(3);
    assert!(!ranks.is_wide());
    ranks.set(0, 7);
    ranks.set(1, u32::MAX as u64);
    assert_eq!(ranks.get(0), 7);
    assert_eq!(ranks.get(1), u32::MAX as u64);
    assert!(!ranks.is_wide());
    ranks.set(2, (u32::MAX as u64) + 1);
    assert_eq!(ranks.get(0), 7);
    assert_eq!(ranks.get(1), u32::MAX as u64);
    assert_eq!(ranks.get(2), (u32::MAX as u64) + 1);
    assert!(ranks.is_wide());

    // 2. TableEntries widens dynamically on push/set and serves Positions::pos.
    let wide_rank = (u32::MAX as u64) + 99;
    let mut entries = TableEntries::with_capacity(4, false);
    assert!(!entries.is_wide());
    entries.push(0, 5);
    entries.push(1, wide_rank);
    assert!(entries.is_wide());
    assert_eq!(entries.get(0), (0, 5));
    assert_eq!(entries.get(1), (1, wide_rank));

    let table = Arc::new(Table::new(10, entries));
    let positions = Positions::from_parts(vec![Some(table)], Box::new([0, 100]), 2);
    assert_eq!(positions.pos(log_ref(0, 10)), 5);
    assert_eq!(positions.pos(log_ref(0, 11)), 100 + wide_rank);

    // TableEntries::set also widens cleanly when parent_pos > u32::MAX.
    let mut z = TableEntries::zeroed(2, false);
    assert!(!z.is_wide());
    z.set(1, (u32::MAX as u64) + 1, 42);
    assert!(z.is_wide());
    assert_eq!(z.get(0), (0, 0));
    assert_eq!(z.get(1), ((u32::MAX as u64) + 1, 42));

    // 3. Counts handles u32::MAX - 1 inline and >= u32::MAX via overflow map.
    let counts = Counts::zeros(4);
    counts.store(0, 3);
    counts.store(1, (u32::MAX - 1) as u64);
    assert!(!counts.has_overflow());
    counts.store(2, u32::MAX as u64);
    counts.store(3, (u32::MAX as u64) + 42);
    assert!(counts.has_overflow());

    assert_eq!(counts.get(0), 3);
    assert_eq!(counts.get(1), (u32::MAX - 1) as u64);
    assert_eq!(counts.get(2), u32::MAX as u64);
    assert_eq!(counts.get(3), (u32::MAX as u64) + 42);

    let (first, len) = counts.prefix_sums();
    let expected_first = [0u64, 3, 3 + (u32::MAX - 1) as u64, 3 + (u32::MAX - 1) as u64 + u32::MAX as u64];
    let expected_len = expected_first[3] + (u32::MAX as u64) + 42;
    assert_eq!(&*first, &expected_first);
    assert_eq!(len, expected_len);
}

/// Deterministic verification that releasing `NewClasses`, worker `Positions`
/// (+ `Order::current` when non-resumable) after expansion and releasing
/// `Order::best` shards after candidate filtering drops previous-level
/// metadata before `resolve_kept` allocates next-level tables, in both normal
/// and `order.shrink()` pressure modes.
#[test]
fn early_release_drops_metadata_before_resolve() {
    let (parents, classes): (usize, u64) = if cfg!(miri) { (66, 128) } else { (2050, 4096) };
    for shrinking in [false, true] {
        for release_current in [true, false] {
            let order = Order::new(2);
            if shrinking {
                order.shrink();
            }
            let parent_refs: Vec<LogRef> = (0..parents).map(|i| log_ref(i % 2, i / 2)).collect();
            order.start(Arc::new(Positions::of_seq(&parent_refs)));

            let mut locals = [OrderLocal::<Vec<u64>>::new(None, 0), OrderLocal::<Vec<u64>>::new(None, 0)];
            for loc in &mut locals {
                loc.positions = Some(order.current());
                loc.counts = Some(order.counts.lock().clone().expect("counts"));
                loc.new = Some(order.new.lock().clone().expect("new"));
            }

            // Populate distinct classes with 3 competing offers each from
            // different parents (so workers genuinely race on classes while each
            // parent belongs exclusively to one worker, as in BFS).
            for c in 0..classes {
                let fp = c.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x55AA_55AA;
                let s = shard(fp);
                // Offer 3 decreasing keys across parents/workers so all 3 get
                // buffered before only the smallest key wins.
                for rev in [2u64, 1, 0] {
                    let parent_pos = c / 2 + rev;
                    let key = (parent_pos, c % 2);
                    let packed = pack_key(key);
                    let mut best = order.best[s].lock();
                    let won = match best.update_if_less(fp, key, packed) {
                        Some(less) => less,
                        None => {
                            best.insert_new(fp, key, packed);
                            true
                        }
                    };
                    drop(best);
                    assert!(won);
                    let w = (parent_pos % 2) as usize;
                    let at = locals[w]
                        .store
                        .push(vec![c, rev, 0], fp, Meta { parent: parent_refs[parent_pos as usize], depth: 2, action: 0 }, None)
                        .expect("in-memory push");
                    locals[w].cands.push(key, at, fp, parent_pos == 0);
                }
            }

            assert!(order.best.iter().any(|b| !b.lock().is_empty_and_unallocated()));
            let cands_cap_before: usize = locals.iter().map(|l| l.cands.keys.capacity()).sum();
            assert!(cands_cap_before >= (classes as usize) * 3);

            // Step 1: post-expansion release (workers drop positions/new, leader
            // calls release_after_expand).
            for loc in &mut locals {
                loc.positions = None;
                loc.new = None;
            }
            order.release_after_expand(release_current);
            assert!(order.new.lock().is_none(), "NewClasses must drop right after expand");
            if release_current {
                assert!(order.current.lock().is_none(), "non-resumable parent Positions must drop right after expand");
            } else {
                // Only NewClasses released; Order::current remains readable for layout-miss resume.
                assert_eq!(order.current().pos(parent_refs[42]), 42);
            }

            // Step 2: filter_candidates + clear_best (before resolve_kept allocates).
            for loc in &mut locals {
                loc.cands.retain_best(&order);
                if order.shrinking() {
                    loc.cands.shrink_to_fit();
                }
            }
            let cands_cap_after: usize = locals.iter().map(|l| l.cands.keys.capacity()).sum();
            if shrinking {
                assert!(cands_cap_after < cands_cap_before, "shrink mode must reclaim losing candidate capacity before resolve_kept");
            } else {
                assert_eq!(cands_cap_after, cands_cap_before, "normal mode keeps CandBuf capacity across levels");
            }
            order.clear_best();
            // Idempotent second call.
            order.clear_best();
            assert!(order.best.iter().all(|b| b.lock().is_empty_and_unallocated()));

            // Step 3: resolve_kept allocations (by_key + Ranks + TableEntries) run
            // while Order::best and NewClasses are already released.
            let mut outdegrees = [OutdegreeHist::new(), OutdegreeHist::new()];
            for p in 0..parents {
                outdegrees[p % 2].add(0);
            }
            let mut held_tables = Vec::new();
            let mut kept_total = 0usize;
            for (w, loc) in locals.iter_mut().enumerate() {
                let counts = loc.counts.take().expect("counts");
                let (ranks, wide) = rank_and_count_kept(&loc.cands, &counts, &mut outdegrees[w]);
                let mut entries = TableEntries::with_capacity(loc.cands.len(), wide);
                for i in 0..loc.cands.len() {
                    entries.push(loc.cands.pos_at(i), ranks.get(i));
                }
                kept_total += loc.cands.len();
                drop(ranks);
                drop(counts);
                let table = Arc::new(Table::new(0, entries));
                held_tables.push((w, table));
            }
            assert_eq!(kept_total, classes as usize);
            for (w, table) in held_tables {
                order.next.lock()[w] = Some(table);
            }

            // Step 4: advance installs the next level cleanly and drops old current/counts.
            order.advance();
            assert_eq!(order.current().len, classes);
        }
    }
}

#[test]
fn cand_buf_inv_checked_tracks_retain_best_and_clear() {
    let order = Order::new(2);
    let insert_best = |fp: u64, key: Key| {
        let s = shard(fp);
        let mut best = order.best[s].lock();
        let p = pack_key(key);
        if best.update_if_less(fp, key, p).is_none() {
            best.insert_new(fp, key, p);
        }
    };

    let mut cands = CandBuf::default();
    // Mix of checked (pos == 0) and unchecked (pos > 0), winning and losing.
    let entries: &[(u64, Key, bool, bool)] = &[
        (10, (0, 1), true, true),   // checked, wins -> kept idx 0
        (11, (2, 1), false, false), // unchecked, loses to (1, 1)
        (12, (0, 2), true, true),   // checked, wins -> kept idx 1
        (13, (1, 1), false, true),  // unchecked, wins -> kept idx 2
        (14, (3, 1), false, false), // unchecked, loses to (0, 3)
        (14, (0, 3), true, true),   // checked, wins -> kept idx 3
    ];
    insert_best(11, (1, 1));
    for (at, &(fp, key, checked, _)) in entries.iter().enumerate() {
        insert_best(fp, key);
        cands.push(key, at as u32, fp, checked);
    }

    cands.retain_best(&order);
    let expected: Vec<(Key, bool)> = entries.iter().filter(|e| e.3).map(|e| (e.1, e.2)).collect();
    assert_eq!(cands.len(), expected.len());
    let mut cur = 0usize;
    for (i, &(key, want_checked)) in expected.iter().enumerate() {
        assert_eq!(cands.key_at(i), key);
        assert_eq!(cands.take_inv_checked(i, &mut cur), want_checked, "kept idx {i}");
    }
    assert_eq!(cur, cands.inv_checked.len());

    cands.clear();
    assert!(cands.inv_checked.is_empty());
    cands.shrink_to_fit();
    assert_eq!(cands.inv_checked.capacity(), 0);
}

#[test]
fn order_level_failure_precedence_and_level_reset() {
    let order = Order::new(2);
    assert!(!order.has_level_failure());
    assert_eq!(order.min_fail_pos(), u64::MAX);
    assert_eq!(order.level_fail_bound(), None);

    // Later key does not replace earlier key; earlier key replaces later key.
    order.record_level_failure((2, 1), FailPhase::Expand, (Outcome::Deadlock, 20));
    assert!(order.has_level_failure());
    assert_eq!(order.min_fail_pos(), 2);
    assert_eq!(order.level_fail_bound(), Some(((2, 1), FailPhase::Expand)));

    order.record_level_failure((3, 0), FailPhase::Invariant, (Outcome::InvariantViolated("Late".into()), 30));
    assert_eq!(order.level_fail_bound(), Some(((2, 1), FailPhase::Expand)));

    // At identical (pos, idx), FailPhase::Invariant strictly beats FailPhase::Expand.
    order.record_level_failure((1, 2), FailPhase::Expand, (Outcome::ActionPropertyViolated("Act".into()), 12));
    assert_eq!(order.min_fail_pos(), 1);
    assert_eq!(order.level_fail_bound(), Some(((1, 2), FailPhase::Expand)));
    order.record_level_failure((1, 2), FailPhase::Invariant, (Outcome::InvariantViolated("Inv".into()), 11));
    assert_eq!(order.level_fail_bound(), Some(((1, 2), FailPhase::Invariant)));

    let taken = order.take_level_failure().expect("recorded failure");
    assert_eq!(taken, (Outcome::InvariantViolated("Inv".into()), 11));
    assert!(!order.has_level_failure());
    assert_eq!(order.take_level_failure(), None);

    // start() and advance() reset any leftover level failure cleanly.
    order.record_level_failure((4, 1), FailPhase::Expand, (Outcome::Deadlock, 40));
    order.start(Arc::new(Positions::of_seq(&[log_ref(0, 0)])));
    assert!(!order.has_level_failure());
    order.record_level_failure((1, 1), FailPhase::Expand, (Outcome::Deadlock, 10));
    order.advance();
    assert!(!order.has_level_failure());
    assert_eq!(order.min_fail_pos(), u64::MAX);
}
