use super::*;

/// States of `W` words: (i, i / 3, ...).
struct Words(usize);

impl StateCodec<Vec<u64>> for Words {
    fn words(&self) -> usize {
        self.0
    }
    fn encode(&self, s: &Vec<u64>, out: &mut [u64]) -> u64 {
        out.copy_from_slice(s);
        s.iter().fold(7, |h, w| h.wrapping_mul(31).wrapping_add(*w))
    }
    fn decode(&self, w: &[u64], depth: u32, fp: u64) -> Vec<u64> {
        assert_eq!(self.encode(&w.to_vec(), &mut vec![0; w.len()]), fp);
        let mut v = w.to_vec();
        v.push(depth as u64);
        v
    }
}

fn state(w: usize, i: u64) -> Vec<u64> {
    (0..w as u64).map(|k| if k == 0 { i } else { i / (k + 2) }).collect()
}

fn configs() -> Vec<Config> {
    let mut v = Vec::new();
    for kinds in [BlockKinds::Raw, BlockKinds::Xor, BlockKinds::Auto] {
        for seg_bytes in [64, 300, 4096, 1 << 20] {
            v.push(Config { seg_bytes, kinds });
        }
    }
    v
}

/// Write `n` states per depth for `depths`, install, read back: the
/// same states, in order, with segment boundaries anywhere.
#[test]
fn write_install_read_in_order() {
    for cfg in configs() {
        for w in [1, 5, 40] {
            let codec = Words(w);
            for encoded in [false, true] {
                let q: Queue<'_, Vec<u64>> = Queue::new(encoded.then_some(StateFormat::Words(&codec)), cfg, 1);
                let mut wr = q.writer();
                let mut want = Vec::new();
                let mut i = 0;
                for depth in [3, 4] {
                    for _ in 0..700 {
                        let s = state(w, i);
                        want.push((s.clone(), 1000 + i, depth));
                        q.push(&mut wr, Task { state: s, log: 1000 + i, depth }, 0);
                        i += 1;
                    }
                }
                assert_eq!(wr.len(), 1400);
                q.submit(0, &mut wr);
                q.install();
                assert_eq!(q.unclaimed(), 1400);
                let mut prev = q.scratch();
                let mut got = Vec::new();
                while let Some(mut r) = q.claim(0, &mut prev).unwrap() {
                    assert!(r.left() <= BLOCK);
                    while let Some(t) = q.read(&mut r, &mut prev, &mut None).unwrap() {
                        let mut s = t.state;
                        // (Decoded states end with their depth.)
                        if s.len() > w {
                            assert_eq!(s.pop(), Some(t.depth as u64));
                        }
                        got.push((s, t.log, t.depth));
                    }
                }
                assert_eq!(got, want, "{cfg:?} w={w} encoded={encoded}");
                assert_eq!(q.unclaimed(), 0);
                drop(prev);
                q.mem().clear_pool();
                assert_eq!(q.mem().pooled_len(), 0);
            }
        }
    }
}

/// Several workers claim blocks of a level concurrently: every state is
/// read exactly once and the queue's memory is released (nothing here
/// depends on how the threads interleave).
#[test]
fn concurrent_claims() {
    for cfg in configs() {
        let codec = Words(3);
        for encoded in [false, true] {
            let q: Queue<'_, Vec<u64>> = Queue::new(encoded.then_some(StateFormat::Words(&codec)), cfg, 8);
            let workers = 8;
            let per = 5000;
            std::thread::scope(|sc| {
                for me in 0..workers {
                    let q = &q;
                    sc.spawn(move || {
                        let mut wr = q.writer();
                        for k in 0..per {
                            let i = (me * per + k) as u64;
                            q.push(&mut wr, Task { state: state(3, i), log: i, depth: 1 }, 0);
                        }
                        q.submit(me, &mut wr);
                    });
                }
            });
            q.install();
            let total = (workers * per) as u64;
            assert_eq!(q.unclaimed(), total);
            let seen: Vec<AtomicU64> = (0..total).map(|_| AtomicU64::new(0)).collect();
            std::thread::scope(|sc| {
                for me in 0..workers {
                    let (seen, q) = (&seen, &q);
                    sc.spawn(move || {
                        let mut prev = q.scratch();
                        while let Some(mut r) = q.claim(me, &mut prev).unwrap() {
                            while let Some(t) = q.read(&mut r, &mut prev, &mut None).unwrap() {
                                assert_eq!(&t.state[..3], &state(3, t.log)[..]);
                                seen[t.log as usize].fetch_add(1, Ordering::Relaxed);
                            }
                        }
                    });
                }
            });
            assert!(seen.iter().all(|c| c.load(Ordering::Relaxed) == 1), "{cfg:?} encoded={encoded}");
            q.mem().clear_pool();
            assert_eq!(q.mem().pooled_len(), 0);
        }
    }
}

/// With several lists, claims take only part of a block when few states
/// are left (guided self-scheduling), down to single states. One thread
/// claims everything, so the sizes are fixed by the queue, not by
/// scheduling; every state is still read exactly once, in list order.
#[test]
fn claims_take_parts_of_blocks() {
    for cfg in configs() {
        let codec = Words(3);
        for encoded in [false, true] {
            if encoded && cfg.kinds != BlockKinds::Raw {
                continue; // (Not every encoded block can be split.)
            }
            let lists = 8;
            let per = 5000;
            let q: Queue<'_, Vec<u64>> = Queue::new(encoded.then_some(StateFormat::Words(&codec)), cfg, lists);
            for me in 0..lists {
                let mut wr = q.writer();
                for k in 0..per {
                    let i = (me * per + k) as u64;
                    q.push(&mut wr, Task { state: state(3, i), log: i, depth: 1 }, 0);
                }
                q.submit(me, &mut wr);
            }
            q.install();
            let total = (lists * per) as u64;
            assert_eq!(q.unclaimed(), total);
            let mut seen = vec![0u32; total as usize];
            let mut smallest = BLOCK;
            let mut prev = q.scratch();
            while let Some(mut r) = q.claim(0, &mut prev).unwrap() {
                smallest = smallest.min(r.left());
                while let Some(t) = q.read(&mut r, &mut prev, &mut None).unwrap() {
                    assert_eq!(&t.state[..3], &state(3, t.log)[..]);
                    seen[t.log as usize] += 1;
                }
            }
            assert!(seen.iter().all(|&c| c == 1), "{cfg:?} encoded={encoded}");
            assert_eq!(smallest, 1, "claims of parts of blocks: {cfg:?} encoded={encoded}");
            assert_eq!(q.unclaimed(), 0);
            drop(prev);
            q.mem().clear_pool();
            assert_eq!(q.mem().pooled_len(), 0);
        }
    }
}

/// Unclaimed blocks of the current level stay ahead of the next level's.
#[test]
fn install_keeps_unclaimed() {
    let q: Queue<'_, u32> = Queue::new(None, Config::default(), 1);
    let mut wr = q.writer();
    for i in 0..600 {
        q.push(&mut wr, Task { state: i, log: i as u64, depth: 1 }, 0);
    }
    q.submit(0, &mut wr);
    q.install();
    let mut prev = q.scratch();
    let mut r = q.claim(0, &mut prev).unwrap().unwrap();
    assert_eq!(q.read(&mut r, &mut prev, &mut None).unwrap().unwrap().state, 0);
    for i in 600..610 {
        q.push(&mut wr, Task { state: i, log: i as u64, depth: 2 }, 0);
    }
    q.submit(1, &mut wr);
    q.install();
    assert_eq!(q.unclaimed(), 600 - 256 + 10);
    let mut got = Vec::new();
    while let Some(mut r) = q.claim(0, &mut prev).unwrap() {
        while let Some(t) = q.read(&mut r, &mut prev, &mut None).unwrap() {
            got.push(t.state);
        }
    }
    assert_eq!(got, (256..610).collect::<Vec<_>>());
}

/// `BlockKinds::Auto`: objects by default, XOR blocks under `squeeze(true)`,
/// and objects again under `squeeze(false)`; the order is kept throughout.
#[test]
fn auto_switches_kinds_in_order() {
    let codec = Words(4);
    let q: Queue<'_, Vec<u64>> = Queue::new(Some(StateFormat::Words(&codec)), Config::default(), 1);
    let kinds = |q: &Queue<'_, Vec<u64>>| -> Vec<bool> {
        let lists = q.level.read();
        lists[0].blocks.iter().map(|b| matches!(b.lock().as_ref(), Some(Block::Encoded { kind: block::Kind::Xor, .. }))).collect()
    };
    let mut wr = q.writer();
    let mut prev = q.scratch();
    let mut i = 0;
    for round in 0..2 {
        for squeezed in [false, true, false] {
            q.squeeze(squeezed);
            for _ in 0..BLOCK {
                q.push(&mut wr, Task { state: state(4, i), log: i, depth: 1 }, 0);
                i += 1;
            }
        }
        q.submit(0, &mut wr);
        q.install();
        assert_eq!(kinds(&q), [false, true, false], "round {round}");
        let mut got = Vec::new();
        while let Some(mut r) = q.claim(0, &mut prev).unwrap() {
            while let Some(t) = q.read(&mut r, &mut prev, &mut None).unwrap() {
                got.push(t.log);
            }
        }
        assert_eq!(got, (i - 3 * BLOCK as u64..i).collect::<Vec<_>>());
    }
}

/// XOR blocks are much smaller than raw ones for sibling-like states.
#[test]
fn xor_blocks_compress() {
    let codec = Words(20);
    let size = |kinds| {
        let q: Queue<'_, Vec<u64>> = Queue::new(Some(StateFormat::Words(&codec)), Config { kinds, ..Config::default() }, 1);
        let mut wr = q.writer();
        for i in 0..10_000 {
            q.push(&mut wr, Task { state: state(20, i), log: i, depth: 1 }, 0);
        }
        q.submit(0, &mut wr);
        q.install();
        let lists = q.level.read();
        lists[0].segs.iter().map(|(_, s)| s.upgrade().expect("live segment").get().unwrap().data.len()).sum::<usize>()
    };
    let (raw, xor) = (size(BlockKinds::Raw), size(BlockKinds::Xor));
    assert!(raw >= 10_000 * codec::raw_size(20), "{raw}");
    assert!(xor * 4 < raw, "raw {raw} xor {xor}");
}

/// Keep the parent owned while tlx creates and removes its spill directory.
fn spill_at(name: &str, f: impl FnOnce(&mut crate::io::SpillConfig)) -> (tlx_testkit::TempDir, Spill) {
    let scratch = tlx_testkit::TempDir::new(name);
    let mut cfg =
        crate::io::SpillConfig { mode: crate::io::SpillMode::Always, dir: Some(scratch.child_path("spill")), ..Default::default() };
    f(&mut cfg);
    (scratch, Spill::new(cfg))
}

/// Read the current level with one worker, pushing a new state for
/// each state read while `more` (as a search does): the logs read.
fn read_level(q: &Queue<'_, Vec<u64>>, wr: &mut Writer<Vec<u64>>, prev: &mut XorPrev, next: &mut u64, more: bool) -> Vec<u64> {
    let mut got = Vec::new();
    while let Some(mut r) = q.claim(0, prev).unwrap() {
        while let Some(t) = q.read(&mut r, prev, &mut None).unwrap() {
            assert_eq!(&t.state[..5], &state(5, t.log)[..]);
            got.push(t.log);
            if more {
                q.push(wr, Task { state: state(5, *next), log: *next, depth: t.depth + 1 }, 0);
                *next += 1;
                if (*next).is_multiple_of(300) {
                    q.spill_writer(wr);
                }
            }
        }
    }
    got
}

/// One worker, the next level written (and spilled) while the current
/// one is read back: the exact FIFO order; nothing left in memory or on
/// disk at the end.
#[test]
fn spilled_levels_read_back_in_order() {
    for kinds in [BlockKinds::Raw, BlockKinds::Xor] {
        for seg_bytes in [300, 4096] {
            let codec = Words(5);
            let (_scratch, sp) = spill_at("order", |_| {});
            let q: Queue<'_, Vec<u64>> =
                Queue::new(Some(StateFormat::Words(&codec)), Config { seg_bytes, kinds }, 1).with_spill(&sp, "queue");
            assert!(q.spill_on(true));
            let mut wr = q.writer();
            let mut prev = q.scratch();
            let mut next = 0;
            for _ in 0..3000 {
                q.push(&mut wr, Task { state: state(5, next), log: next, depth: 1 }, 0);
                next += 1;
            }
            let mut got = Vec::new();
            for level in 0..4 {
                q.submit(0, &mut wr);
                q.install();
                got.extend(read_level(&q, &mut wr, &mut prev, &mut next, level < 3));
            }
            assert_eq!(got, (0..12_000).collect::<Vec<_>>(), "{kinds:?} {seg_bytes}");
            let c = sp.counters();
            // (Not the first segments of a level: read first.)
            assert!(q.spilled_segments() > 2 && c.read > 0, "{kinds:?} {seg_bytes}: {c:?}");
            q.mem().clear_pool();
            assert_eq!(q.mem().pooled_len(), 0);
            assert_eq!(c.used, 0, "disk space given back");
            assert!(sp.error().is_none());
            drop(q);
            // IO threads own their store references until they finish each
            // request, even after publishing its result. Wait for both
            // barriers before checking spill-directory cleanup.
            sp.wait_for_writes();
            sp.wait_for_reads();
            assert!(sp.dir().is_none());
        }
    }
}

/// Eight workers claim a level while its tail goes to disk and is read
/// ahead: every state is read exactly once.
#[test]
fn concurrent_claims_of_spilled_segments() {
    for kinds in [BlockKinds::Raw, BlockKinds::Xor] {
        let codec = Words(3);
        let (_scratch, sp) = spill_at("claims", |_| {});
        let workers = 8;
        let q: Queue<'_, Vec<u64>> =
            Queue::new(Some(StateFormat::Words(&codec)), Config { seg_bytes: 1000, kinds }, workers).with_spill(&sp, "queue");
        let per = 5000;
        std::thread::scope(|sc| {
            for me in 0..workers {
                let q = &q;
                sc.spawn(move || {
                    let mut wr = q.writer();
                    for k in 0..per {
                        let i = (me * per + k) as u64;
                        q.push(&mut wr, Task { state: state(3, i), log: i, depth: 1 }, 0);
                    }
                    q.submit(me, &mut wr);
                });
            }
        });
        q.install();
        q.spill_on(true);
        q.spill_tail();
        let total = (workers * per) as u64;
        let seen: Vec<AtomicU64> = (0..total).map(|_| AtomicU64::new(0)).collect();
        let done = AtomicBool::new(false);
        std::thread::scope(|sc| {
            let (seen, q, done) = (&seen, &q, &done);
            // (The budget monitor's part.)
            sc.spawn(move || {
                while !done.load(Ordering::Relaxed) {
                    q.spill_tail();
                    std::thread::yield_now();
                }
            });
            let hs: Vec<_> = (0..workers)
                .map(|me| {
                    sc.spawn(move || {
                        let mut prev = q.scratch();
                        while let Some(mut r) = q.claim(me, &mut prev).unwrap() {
                            while let Some(t) = q.read(&mut r, &mut prev, &mut None).unwrap() {
                                assert_eq!(&t.state[..3], &state(3, t.log)[..]);
                                seen[t.log as usize].fetch_add(1, Ordering::Relaxed);
                            }
                        }
                    })
                })
                .collect();
            for h in hs {
                h.join().unwrap();
            }
            done.store(true, Ordering::Relaxed);
        });
        assert!(seen.iter().all(|c| c.load(Ordering::Relaxed) == 1), "{kinds:?}");
        assert!(q.spilled_segments() > 0 && sp.counters().read > 0, "{kinds:?}");
        q.mem().clear_pool();
        assert_eq!(q.mem().pooled_len(), 0);
        assert!(sp.error().is_none());
    }
}

/// Writes that fail keep the segments in memory: the level reads the
/// same; the error is recorded (the search stops with it).
#[test]
fn failed_writes_keep_segments() {
    let codec = Words(5);
    let (_scratch, sp) = spill_at("fail", |c| c.fail_after = Some(2000));
    let q: Queue<'_, Vec<u64>> =
        Queue::new(Some(StateFormat::Words(&codec)), Config { seg_bytes: 600, kinds: BlockKinds::Xor }, 1).with_spill(&sp, "queue");
    q.spill_on(true);
    let mut wr = q.writer();
    let mut prev = q.scratch();
    let mut next = 0;
    for _ in 0..2000 {
        q.push(&mut wr, Task { state: state(5, next), log: next, depth: 1 }, 0);
        next += 1;
    }
    q.submit(0, &mut wr);
    q.install();
    assert_eq!(read_level(&q, &mut wr, &mut prev, &mut next, false), (0..2000).collect::<Vec<_>>());
    assert!(sp.error().is_some_and(|e| e.0.contains("injected write error")), "{:?}", sp.error());
}

/// A corrupt spilled segment: claiming its first block fails (the block
/// stays unclaimed, and so do the following ones), with the checksum
/// error.
#[test]
fn corrupt_segment_fails_its_claim() {
    use std::os::unix::fs::FileExt;
    let codec = Words(5);
    let (_scratch, sp) = spill_at("corrupt", |_| {});
    let q: Queue<'_, Vec<u64>> =
        Queue::new(Some(StateFormat::Words(&codec)), Config { seg_bytes: 8192, kinds: BlockKinds::Xor }, 1).with_spill(&sp, "queue");
    q.spill_on(true);
    let mut wr = q.writer();
    for i in 0..20_000 {
        q.push(&mut wr, Task { state: state(5, i), log: i, depth: 1 }, 0);
    }
    q.submit(0, &mut wr);
    assert!(q.spilled_segments() > 0);
    while sp.counters().blocks < q.spilled_segments() {
        std::thread::yield_now();
    }
    let file = std::fs::read_dir(sp.dir().unwrap())
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| p.extension().is_some_and(|e| e == "spill"))
        .unwrap();
    std::fs::OpenOptions::new().write(true).open(file).unwrap().write_all_at(&[0xA5; 64], 100).unwrap();
    q.install();
    let mut prev = q.scratch();
    let mut read = 0;
    let e = loop {
        match q.claim(0, &mut prev) {
            Ok(Some(mut r)) => {
                while q.read(&mut r, &mut prev, &mut None).unwrap().is_some() {
                    read += 1;
                }
            }
            Ok(None) => panic!("no error"),
            Err(e) => break e,
        }
    };
    assert!(e.0.contains("corrupt"), "{e}");
    assert!(read > 0);
    assert_eq!(q.unclaimed(), 20_000 - read);
    assert!(q.claim(0, &mut prev).is_err());
    assert!(sp.error().is_some());
}

/// Pending asynchronous spill writes are tracked by `Spill::pending_writes()`,
/// and failed writes preserve their buffers in memory so `Pending::settle`
/// recovers all states intact.
#[test]
fn pending_and_failed_writes_track_in_flight_and_preserve_data() {
    // 1. Slow async writes keep `pending_writes()` > 0 until settled.
    let codec = Words(64);
    let (_scratch1, sp_slow) = spill_at("pending-inflight", |c| {
        c.write_delay = Some(std::time::Duration::from_millis(25));
    });
    let q_slow: Queue<'_, Vec<u64>> =
        Queue::new(Some(StateFormat::Words(&codec)), Config { seg_bytes: 4096, kinds: BlockKinds::Raw }, 1).with_spill(&sp_slow, "queue");
    q_slow.spill_on(true);
    let mut wr = q_slow.writer();
    let mut prev = q_slow.scratch();
    // Push enough states to fill > window (8) + several pending segments.
    for i in 0..160u64 {
        q_slow.push(&mut wr, Task { state: state(64, i), log: i, depth: 1 }, 0);
    }
    q_slow.spill_writer(&mut wr);
    assert!(q_slow.spilled_segments() >= 4, "expected multiple pending spilled segments, got {}", q_slow.spilled_segments());
    assert!(sp_slow.pending_writes() > 0, "expected in-flight async writes before wait_for_writes");
    assert!(sp_slow.counters().peak_pending > 0);
    sp_slow.wait_for_writes();
    assert_eq!(sp_slow.pending_writes(), 0, "all async writes must settle after wait_for_writes");
    q_slow.submit(0, &mut wr);
    q_slow.install();
    let mut next = 160;
    assert_eq!(read_level(&q_slow, &mut wr, &mut prev, &mut next, false), (0..160).collect::<Vec<_>>());
    q_slow.mem().clear_pool();
    assert_eq!(q_slow.mem().pooled_len(), 0);

    // 2. Failed async writes decrement `pending_writes()` and preserve all 200
    //    states intact in memory via `Pending::settle::<Vec<u8>>()`.
    let (_scratch2, sp_fail) = spill_at("failed-preserve", |c| {
        c.fail_after = Some(0);
    });
    let q_fail: Queue<'_, Vec<u64>> =
        Queue::new(Some(StateFormat::Words(&codec)), Config { seg_bytes: 4096, kinds: BlockKinds::Raw }, 1).with_spill(&sp_fail, "queue");
    q_fail.spill_on(true);
    let mut wr = q_fail.writer();
    for i in 0..200u64 {
        q_fail.push(&mut wr, Task { state: state(64, i), log: i, depth: 1 }, 0);
    }
    q_fail.submit(0, &mut wr);
    sp_fail.wait_for_writes();
    assert!(sp_fail.error().is_some(), "expected injected write failure");
    assert_eq!(sp_fail.pending_writes(), 0);
    assert!(sp_fail.counters().peak_pending > 0);
    q_fail.install();
    let mut next = 200;
    assert_eq!(read_level(&q_fail, &mut wr, &mut prev, &mut next, false), (0..200).collect::<Vec<_>>());
    q_fail.mem().clear_pool();
    assert_eq!(q_fail.mem().pooled_len(), 0);
}

/// Draining non-page-aligned queue segments (e.g. 4,088-byte raw segments)
/// across many levels must coalesce adjacent deleted fragments and reclaim dead
/// boundary/tail pages so the queue can reuse its `-maxdisk` quota indefinitely.
#[test]
fn drained_non_aligned_queue_levels_reclaim_quota() {
    use std::os::unix::fs::MetadataExt;
    let codec = Words(5);
    let limit = 256 << 10;
    let (_scratch, sp) = spill_at("drained-levels", |c| c.maxdisk = Some(limit));
    let q = Queue::new(Some(StateFormat::Words(&codec)), Config { seg_bytes: 4096, kinds: BlockKinds::Raw }, 1).with_spill(&sp, "queue");
    q.spill_on(true);
    let mut wr = q.writer();
    let mut prev = q.scratch();
    for level in 0..32 {
        for i in 0..1000 {
            q.push(&mut wr, Task { state: state(5, i), log: i, depth: level }, 0);
        }
        q.submit(0, &mut wr);
        sp.wait_for_writes();
        let store = q.store().unwrap();
        if let Some(e) = sp.error() {
            let f = std::fs::File::open(store.path()).unwrap();
            f.sync_all().unwrap();
            panic!(
                "level {level}, logical {}, peak {}, physical {}, quota {limit}: {e}",
                store.bytes(),
                sp.counters().peak,
                f.metadata().unwrap().blocks() * 512
            );
        }
        q.install();
        let got = read_level(&q, &mut wr, &mut prev, &mut 0, false);
        assert_eq!(got, (0..1000).collect::<Vec<_>>());
        assert_eq!(store.bytes(), 0);
    }
}

/// Overlapping constant-width BFS levels (generating level N+1 while claiming
/// level N) must rotate backing stores so sparse length and metadata
/// reservations never exhaust `-maxdisk` across many levels.
#[test]
fn overlapping_levels_reuse_quota_across_rotations() {
    use std::os::unix::fs::MetadataExt;
    const WIDTH: u64 = 3000;
    let codec = Words(5);
    let (_scratch, sp) = spill_at("overlapping-levels", |c| c.maxdisk = Some(256 << 10));
    let q = Queue::new(Some(StateFormat::Words(&codec)), Config { seg_bytes: 4096, kinds: BlockKinds::Raw }, 1).with_spill(&sp, "queue");
    q.spill_on(true);
    let mut wr = q.writer();
    let mut prev = q.scratch();
    let mut next = WIDTH;
    for i in 0..WIDTH {
        q.push(&mut wr, Task { state: state(5, i), log: i, depth: 1 }, 0);
    }
    for level in 0..192 {
        q.submit(0, &mut wr);
        sp.wait_for_writes();
        if let Some(e) = sp.error() {
            let store = q.store().unwrap();
            let f = std::fs::File::open(store.path()).unwrap();
            f.sync_all().unwrap();
            panic!(
                "level {level}, file len {}, allocated {}, live {}, peak {}: {e}",
                f.metadata().unwrap().len(),
                f.metadata().unwrap().blocks() * 512,
                store.bytes(),
                sp.counters().peak
            );
        }
        q.install();
        let got = read_level(&q, &mut wr, &mut prev, &mut next, level < 191);
        assert_eq!(got, (level * WIDTH..(level + 1) * WIDTH).collect::<Vec<_>>());
    }
    drop(q);
    sp.wait_for_writes();
    sp.wait_for_reads();
    assert_eq!(sp.counters().used, 0);
    assert!(sp.error().is_none());
    assert!(sp.dir().is_none());
}

/// Variable-length byte-serialized test state for `StateFormat::Bytes` unit tests.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ByteState {
    id: u64,
    payload: Vec<u8>,
    unserializable: bool,
}

struct ByteCodec {
    fail_read_id: Option<u64>,
}

impl ByteCodec {
    fn fp(id: u64) -> u64 {
        id.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xB17E
    }
}

impl crate::model::Persist<ByteState> for ByteCodec {
    fn write_state(&self, s: &ByteState, out: &mut Vec<u8>) -> Result<(), String> {
        if s.unserializable {
            // Write partial garbage before failing to prove Writer discards partial writes.
            out.extend_from_slice(&[0xFF, 0xFE]);
            return Err(format!("lazy state {} cannot be serialized", s.id));
        }
        out.extend_from_slice(&s.id.to_le_bytes());
        out.extend_from_slice(&s.payload);
        Ok(())
    }

    fn read_state(&self, b: &[u8], _depth: u32, fp: u64) -> Result<ByteState, String> {
        if b.len() < 8 {
            return Err("truncated byte state".into());
        }
        let id = u64::from_le_bytes(b[..8].try_into().unwrap());
        if self.fail_read_id == Some(id) {
            return Err(format!("injected read_state failure on state {id}"));
        }
        if Self::fp(id) != fp {
            return Err(format!("fingerprint mismatch for state {id}"));
        }
        Ok(ByteState { id, payload: b[8..].to_vec(), unserializable: false })
    }
}

/// `BlockKinds::Auto` with `StateFormat::Bytes`: keeps `Block::Objects` by
/// default, switches to `Kind::Bytes` under `squeeze(true)`, and returns to
/// `Block::Objects` under `squeeze(false)` while preserving exact FIFO order.
#[test]
fn bytes_auto_switches_kinds_in_order() {
    let codec = ByteCodec { fail_read_id: None };
    let q: Queue<'_, ByteState> = Queue::new(Some(StateFormat::Bytes(&codec)), Config::default(), 1);
    let kinds = |q: &Queue<'_, ByteState>| -> Vec<bool> {
        let lists = q.level.read();
        lists[0].blocks.iter().map(|b| matches!(b.lock().as_ref(), Some(Block::Encoded { kind: block::Kind::Bytes, .. }))).collect()
    };
    let mut wr = q.writer();
    let mut prev = q.scratch();
    let mut i = 0u64;
    for round in 0..2 {
        for squeezed in [false, true, false] {
            q.squeeze(squeezed);
            for _ in 0..BLOCK {
                let s = ByteState { id: i, payload: vec![(i & 0xFF) as u8; (i % 17) as usize], unserializable: false };
                q.push(&mut wr, Task { state: s, log: i, depth: 1 }, ByteCodec::fp(i));
                i += 1;
            }
        }
        q.submit(0, &mut wr);
        q.install();
        assert_eq!(kinds(&q), [false, true, false], "round {round}");
        let mut got = Vec::new();
        while let Some(mut r) = q.claim(0, &mut prev).unwrap() {
            while let Some(t) = q.read(&mut r, &mut prev, &mut None).unwrap() {
                assert_eq!(t.state.id, t.log);
                assert_eq!(t.state.payload.len(), (t.log % 17) as usize);
                got.push(t.log);
            }
        }
        assert_eq!(got, (i - 3 * BLOCK as u64..i).collect::<Vec<_>>());
    }
}

/// Interleaved unserializable states fall back cleanly to `Block::Objects` and
/// immediately resume `Kind::Bytes` encoding on subsequent serializable states,
/// preserving exact FIFO order across `Encoded -> Objects -> Encoded`
/// transitions and coalescing consecutive fallbacks.
#[cfg_attr(miri, ignore)]
#[test]
fn bytes_fallback_preserves_fifo_and_resumes_encoding() {
    let codec = ByteCodec { fail_read_id: None };
    let (_scratch, sp) = spill_at("bytes-fallback", |_| {});
    let q: Queue<'_, ByteState> =
        Queue::new(Some(StateFormat::Bytes(&codec)), Config { seg_bytes: 256, kinds: BlockKinds::Xor }, 1).with_spill(&sp, "queue");
    assert!(q.spill_on(true));
    let mut wr = q.writer();
    let total = 400u64;
    let is_unserializable = |i: u64| i == 5 || (20..25).contains(&i) || i == 100 || i == 255 || i == 256 || i == 399;
    for i in 0..total {
        let s = ByteState { id: i, payload: vec![(i % 251) as u8; 16], unserializable: is_unserializable(i) };
        q.push(&mut wr, Task { state: s, log: i, depth: 1 }, ByteCodec::fp(i));
    }
    q.submit(0, &mut wr);
    q.install();
    {
        let lists = q.level.read();
        let mut saw_encoded = 0usize;
        let mut saw_objects = 0usize;
        for b in &lists[0].blocks {
            match b.lock().as_ref() {
                Some(Block::Encoded { kind: block::Kind::Bytes, .. }) => saw_encoded += 1,
                Some(Block::Objects { .. }) => saw_objects += 1,
                other => panic!("unexpected block: {:?}", other.map(|x| x.len())),
            }
        }
        assert!(saw_encoded >= 4, "encoding must resume after fallbacks: encoded={saw_encoded}");
        // 5 isolated/grouped fallback runs: {5}, {20..25}, {100}, {255, 256}, {399}.
        assert_eq!(saw_objects, 5, "consecutive fallbacks should coalesce into one Objects block");
    }
    let mut prev = q.scratch();
    let mut got = Vec::new();
    while let Some(mut r) = q.claim(0, &mut prev).unwrap() {
        while let Some(t) = q.read(&mut r, &mut prev, &mut None).unwrap() {
            assert_eq!(t.state.id, t.log);
            assert_eq!(t.state.unserializable, is_unserializable(t.log));
            got.push(t.log);
        }
    }
    assert_eq!(got, (0..total).collect::<Vec<_>>());
    assert!(q.spilled_segments() > 0 && sp.counters().read > 0);
    assert!(sp.error().is_none());
}

/// Oversized single states (`serialized_len > seg_bytes`) get standalone
/// spillable segments, read back cleanly in exact FIFO order, and never
/// pollute `Mem`'s normal-segment buffer pool.
#[cfg_attr(miri, ignore)]
#[test]
fn bytes_oversized_state_uses_standalone_segment_and_spills() {
    let codec = ByteCodec { fail_read_id: None };
    let (_scratch, sp) = spill_at("bytes-oversized", |_| {});
    let seg_bytes = 256;
    let q: Queue<'_, ByteState> =
        Queue::new(Some(StateFormat::Bytes(&codec)), Config { seg_bytes, kinds: BlockKinds::Xor }, 1).with_spill(&sp, "queue");
    assert!(q.spill_on(true));
    let mut wr = q.writer();
    let total = 40u64;
    for i in 0..total {
        let len = if i % 4 == 0 { 1024 } else { 32 };
        let s = ByteState { id: i, payload: vec![(i % 251) as u8; len], unserializable: false };
        q.push(&mut wr, Task { state: s, log: i, depth: 1 }, ByteCodec::fp(i));
    }
    q.submit(0, &mut wr);
    q.install();
    let mut prev = q.scratch();
    let mut got = Vec::new();
    while let Some(mut r) = q.claim(0, &mut prev).unwrap() {
        while let Some(t) = q.read(&mut r, &mut prev, &mut None).unwrap() {
            let want_len = if t.log % 4 == 0 { 1024 } else { 32 };
            assert_eq!(t.state.id, t.log);
            assert_eq!(t.state.payload, vec![(t.log % 251) as u8; want_len]);
            got.push(t.log);
        }
    }
    assert_eq!(got, (0..total).collect::<Vec<_>>());
    assert!(q.spilled_segments() > 0 && sp.counters().read > 0);
    assert_eq!(q.mem().clear_pool() % seg_bytes, 0, "oversized buffers must not enter Mem pool");
    assert!(sp.error().is_none());
}

/// A `Persist::read_state` error surfaces cleanly through `Queue::read`
/// without panicking or losing the unread state count.
#[test]
fn bytes_read_state_error_preserves_left_count() {
    let codec = ByteCodec { fail_read_id: Some(7) };
    let q: Queue<'_, ByteState> = Queue::new(Some(StateFormat::Bytes(&codec)), Config { seg_bytes: 4096, kinds: BlockKinds::Xor }, 1);
    let mut wr = q.writer();
    for i in 0..16u64 {
        let s = ByteState { id: i, payload: vec![1, 2, 3], unserializable: false };
        q.push(&mut wr, Task { state: s, log: i, depth: 2 }, ByteCodec::fp(i));
    }
    q.submit(0, &mut wr);
    q.install();
    let mut prev = q.scratch();
    let mut r = q.claim(0, &mut prev).unwrap().unwrap();
    for i in 0..7u64 {
        let t = q.read(&mut r, &mut prev, &mut None).unwrap().unwrap();
        assert_eq!(t.state.id, i);
    }
    assert_eq!(r.left(), 9);
    let Err(err) = q.read(&mut r, &mut prev, &mut None) else {
        panic!("expected read_state error");
    };
    assert!(err.0.contains("injected read_state failure on state 7"), "{err}");
    assert_eq!(r.left(), 9, "failed read must not decrement unread count");
}
