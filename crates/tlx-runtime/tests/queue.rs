//! The level queues (`tlx_runtime::queue`) in searches: encoded states
//! (raw and XOR-varint blocks, tiny segments) and objects give the same
//! results, the same BFS order with one worker, and the same live queue
//! sizes as a FIFO; also with their segments (and the archive's) on disk.

use std::collections::HashSet;
use std::sync::{Arc, Mutex};
use tlx_testkit::report::{project, ComparisonPolicy, Counts, Projection, TracePolicy};
use tlx_testkit::TempDir;

use tlx_runtime::io::{Spill, SpillConfig, SpillMode};
use tlx_runtime::queue::{BlockKinds, Config};
use tlx_runtime::{
    explore, explore_from, explore_resumable, live, AfterCommit, AtomBits, Caps, CheckpointConfig, Checkpointed, Checkpointer, Effects,
    FpConfig, Model, ModelError, Options, Outcome, Persist, Recovery, Report, Start, StateCodec, StateFormat,
};

/// Levels of varying widths (wide bulges, narrow stretches) with shortcuts;
/// states `(level, index)`. Records the expansion order and the live queue
/// size at each expansion.
struct Bulges {
    layers: u32,
    bad: Option<(u32, u32)>,
    /// Expansion fails when generating one of these (as a layout miss).
    traps: Vec<(u32, u32)>,
    /// Store states encoded (in `WORDS` words).
    coded: bool,
    /// Record the liveness behavior graph (atoms: see `AtomBits`).
    live: bool,
    /// Evaluating the action atoms of a step to one of these fails (as a
    /// layout miss: it interrupts the search).
    atom_traps: Vec<(u32, u32)>,
    inv: Vec<String>,
    acts: Vec<String>,
    log: Mutex<Vec<((u32, u32), u64)>>,
}

const WORDS: usize = 3;

impl Bulges {
    fn new(layers: u32, bad: Option<(u32, u32)>, coded: bool) -> Bulges {
        Bulges {
            layers,
            bad,
            traps: Vec::new(),
            coded,
            live: false,
            atom_traps: Vec::new(),
            inv: vec!["NotBad".into()],
            acts: vec!["Step".into(), "Jump".into()],
            log: Mutex::new(Vec::new()),
        }
    }

    fn width(l: u32) -> u32 {
        match l % 40 {
            10..=13 => 900 + 37 * (l % 5),
            20 => 300,
            _ if l.is_multiple_of(7) => 3,
            _ => 1,
        }
    }
}

impl Model for Bulges {
    type State = (u32, u32);
    tlx_runtime::model_without_checks!();
    fn init_states(&self, out: &mut dyn FnMut((u32, u32))) -> Result<(), ModelError> {
        out((0, 0));
        out((0, 1));
        Ok(())
    }
    fn successors(&self, s: &(u32, u32), out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<(), ModelError> {
        self.log.lock().unwrap().push((*s, live::current().map_or(u64::MAX, |l| l.queue)));
        let (l, i) = *s;
        if l + 1 >= self.layers {
            return Ok(());
        }
        let (w, w1) = (Bulges::width(l), Bulges::width(l + 1));
        let mut succ = Vec::new();
        if w1 >= w {
            succ.extend((i * w1 / w..(i + 1) * w1 / w).map(|j| (l + 1, j)));
        } else {
            succ.push((l + 1, i % w1));
        }
        succ.push((l + 1, (i * 7 + 3) % w1));
        if i % 5 == 0 && l + 2 < self.layers {
            succ.push((l + 2, (i * 13) % Bulges::width(l + 2)));
        }
        for t in succ {
            if self.traps.contains(&t) {
                return Err(ModelError::new("trapped"));
            }
            if !out(t, (t.0 == l + 2) as u32) {
                return Ok(());
            }
        }
        Ok(())
    }
    fn fingerprint(&self, s: &(u32, u32)) -> u64 {
        ((s.0 as u64) << 32 | s.1 as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x5678
    }
    fn check_invariants(&self, s: &(u32, u32)) -> Result<Option<usize>, ModelError> {
        Ok(if Some(*s) == self.bad { Some(0) } else { None })
    }
    fn invariant_names(&self) -> &[String] {
        &self.inv
    }
    fn action_names(&self) -> &[String] {
        &self.acts
    }
    fn render(&self, s: &(u32, u32)) -> String {
        format!("/\\ l = {}\n/\\ i = {}", s.0, s.1)
    }
    fn caps(&self) -> Caps<'_, (u32, u32)> {
        Caps {
            format: self.coded.then_some(StateFormat::Words(self)),
            live_atoms: self.live.then_some(self as _),
            record_live_graph: self.live,
            effects: Some(self),
            checkpoint: None,
            gc: None,
        }
    }
}

impl Effects for Bulges {
    fn interrupts(&self, e: &ModelError) -> bool {
        // (As a layout miss of the compiled tier, while recording.)
        self.live && e.message == "trapped"
    }
}

/// State atom 0: an even index; action atom 0: a shortcut (two levels).
impl AtomBits<(u32, u32)> for Bulges {
    fn state(&self, s: &(u32, u32), out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        let jump = out.iter().any(|b| b[0] & 1 == 1);
        Ok(vec![u64::from(s.1.is_multiple_of(2)) | u64::from(jump) << 1])
    }
    fn action(&self, s: &(u32, u32), t: &(u32, u32)) -> Result<Vec<u64>, ModelError> {
        if self.atom_traps.contains(t) {
            return Err(ModelError::new("trapped"));
        }
        Ok(vec![u64::from(t.0 == s.0 + 2)])
    }
}

impl StateCodec<(u32, u32)> for Bulges {
    fn words(&self) -> usize {
        WORDS
    }
    fn encode(&self, s: &(u32, u32), out: &mut [u64]) -> u64 {
        out.copy_from_slice(&[s.0 as u64, s.1 as u64, (s.0 as u64) << 40 | 0xff]);
        self.fingerprint(s)
    }
    fn decode(&self, w: &[u64], depth: u32, fp: u64) -> (u32, u32) {
        let s = (w[0] as u32, w[1] as u32);
        assert_eq!(w[2], (s.0 as u64) << 40 | 0xff);
        assert_eq!(self.fingerprint(&s), fp);
        // (Initial states are at depth 1; shortcuts make depth <= level + 1.)
        assert!(depth >= 1 && depth <= s.0 + 1, "depth {depth} of {s:?}");
        s
    }
}

const EXACT: ComparisonPolicy =
    ComparisonPolicy { left: Counts::Always, trace: TracePolicy::States, ..ComparisonPolicy::COUNTS_AND_LENGTH };
const PARALLEL: ComparisonPolicy =
    ComparisonPolicy { counts: Counts::OnSuccess, left: Counts::Ignore, trace: TracePolicy::States, ..ComparisonPolicy::COUNTS_AND_LENGTH };

fn summary(r: &Report<(u32, u32)>, policy: ComparisonPolicy) -> Projection<(u32, u32)> {
    project(r, policy)
}

fn configs() -> Vec<Config> {
    vec![
        Config::default(),
        Config { kinds: BlockKinds::Raw, seg_bytes: 64 },
        Config { kinds: BlockKinds::Xor, seg_bytes: 64 },
        Config { kinds: BlockKinds::Xor, seg_bytes: 1000 },
        Config { kinds: BlockKinds::Objects, ..Config::default() },
        Config { kinds: BlockKinds::Auto, seg_bytes: 4096 },
    ]
}

/// With one worker the expansion order is the exact BFS (FIFO) order, the
/// live queue size that of a FIFO, whatever the storage.
#[test]
fn one_worker_fifo_order() {
    for bad in [None, Some((61, 5))] {
        let reference = Bulges::new(130, bad, false);
        let want = summary(&explore(&reference, &Options { workers: 1, check_deadlock: false, ..Default::default() }), EXACT);
        let order = std::mem::take(&mut *reference.log.lock().unwrap());
        // The FIFO order: by level of discovery, then discovery order; the
        // queue holds the states discovered and not yet expanded.
        let mut seen: HashSet<(u32, u32)> = [(0, 0), (0, 1)].into();
        let mut fifo: Vec<(u32, u32)> = vec![(0, 0), (0, 1)];
        for (k, (s, queue)) in order.iter().enumerate() {
            assert_eq!(fifo[k], *s);
            assert_eq!(*queue, (fifo.len() - k - 1) as u64, "queue at {s:?}");
            let mut succ = Vec::new();
            reference
                .successors(s, &mut |t, _| {
                    succ.push(t);
                    true
                })
                .unwrap();
            fifo.extend(succ.into_iter().filter(|t| seen.insert(*t)));
        }
        for cfg in configs() {
            let m = Bulges::new(130, bad, true);
            let r = explore(&m, &Options { workers: 1, check_deadlock: false, queue: cfg, ..Default::default() });
            assert_eq!(summary(&r, EXACT), want, "{cfg:?}");
            assert_eq!(*m.log.lock().unwrap(), order, "{cfg:?}");
        }
    }
}

/// Several workers: the same depth, counts and shortest traces as one.
#[test]
fn workers_match_bfs() {
    for (layers, bad) in [(200, None), (200, Some((131, 400))), (90, Some((52, 2)))] {
        let want = explore(&Bulges::new(layers, bad, false), &Options { workers: 1, check_deadlock: false, ..Default::default() });
        for cfg in configs() {
            for coded in [false, true] {
                for workers in [2, 3, 8] {
                    let m = Bulges::new(layers, bad, coded);
                    let opts = Options {
                        workers,
                        check_deadlock: false,
                        safepoint_every: if workers == 3 { 7 } else { 0 },
                        queue: cfg,
                        ..Default::default()
                    };
                    let r = explore(&m, &opts);
                    assert_eq!(
                        summary(&r, ComparisonPolicy { trace: TracePolicy::LengthAndLast, ..PARALLEL }),
                        summary(&want, ComparisonPolicy { trace: TracePolicy::LengthAndLast, ..PARALLEL }),
                        "{cfg:?} coded {coded} {workers} workers"
                    );
                }
            }
        }
    }
}

/// A search stopped by an error resumes from its resume point (retained
/// states come from the blocks) as if uninterrupted.
#[test]
fn resumed_search_with_blocks() {
    for cfg in configs() {
        for workers in [1, 4] {
            let opts = Options { workers, check_deadlock: false, queue: cfg, ..Default::default() };
            let want = summary(&explore(&Bulges::new(160, None, false), &opts), EXACT);
            let mut from = None;
            for trap in [(3, 0), (12, 500), (91, 2)] {
                let mut tm = Bulges::new(160, None, true);
                tm.traps = vec![trap];
                let (r, c) = explore_resumable(&tm, &opts, from.take(), true);
                assert!(matches!(&r.outcome, Outcome::Error(e) if e.message == "trapped"), "{trap:?}");
                from = Some(c.expect("resume point"));
            }
            let m = Bulges::new(160, None, true);
            let (r, c) = explore_resumable(&m, &opts, from, false);
            assert!(c.is_none());
            assert_eq!(summary(&r, EXACT), want, "{cfg:?} {workers} workers");
        }
    }
}

/// Resuming from the archive (docs/scale.md §6): stopped anywhere in wide
/// levels whose blocks are partly objects, partly compressed (moved to the
/// archive whole), and re-encoded (`transcode`) before resuming, the search
/// ends as if uninterrupted: same counts, and with one worker the same
/// counterexample (the trace logs are continued). The archive holds the
/// states compressed.
#[test]
fn resumed_search_from_archive() {
    let mixed = Config { kinds: BlockKinds::Auto, seg_bytes: 4096 };
    for cfg in [mixed, Config { kinds: BlockKinds::Xor, ..Config::default() }, Config::default()] {
        for workers in [1, 4] {
            for bad in [None, Some((61, 5))] {
                let opts = Options { workers, check_deadlock: false, queue: cfg, ..Default::default() };
                let want = explore(&Bulges::new(130, bad, false), &opts);
                let mut from = None;
                for trap in [(10, 7), (11, 900), (12, 0), (13, 950), (13, 951), (20, 299), (51, 930)] {
                    let mut tm = Bulges::new(130, bad, true);
                    tm.traps = vec![trap];
                    let (r, c) = explore_resumable(&tm, &opts, from.take(), true);
                    if !matches!(&r.outcome, Outcome::Error(e) if e.message == "trapped") {
                        // (The trap's level was already expanded.)
                        continue;
                    }
                    let c = c.expect("resume point");
                    assert_eq!(c.words(), WORDS);
                    let n = c.len();
                    let mut sampled = 0;
                    assert!(c.sample(100, |w, d| {
                        sampled += 1;
                        w.len() == WORDS && d >= 1
                    }));
                    assert_eq!(sampled, n.min(100));
                    // Re-encode (the same encoding, through the words).
                    let c = c
                        .transcode(3, WORDS, |w, _, out| {
                            out.copy_from_slice(w);
                            Ok::<_, ()>(tm.fingerprint(&(w[0] as u32, w[1] as u32)))
                        })
                        .unwrap();
                    assert_eq!(c.len(), n);
                    from = Some(c);
                }
                let m = Bulges::new(130, bad, true);
                let (r, c) = explore_resumable(&m, &opts, from, false);
                assert!(c.is_none());
                if workers == 1 {
                    assert_eq!(summary(&r, EXACT), summary(&want, EXACT), "{cfg:?} bad {bad:?}");
                } else {
                    assert_eq!(
                        summary(&r, ComparisonPolicy { trace: TracePolicy::Length, ..PARALLEL }),
                        summary(&want, ComparisonPolicy { trace: TracePolicy::Length, ..PARALLEL }),
                        "{cfg:?} {workers} workers bad {bad:?}"
                    );
                }
            }
        }
    }
}

/// Without disk, the archive is dropped under `-maxmem` pressure: no resume point then.
#[test]
fn archive_over_its_limit() {
    let queue = Config { seg_bytes: 4096, ..Config::default() };
    let opts = Options {
        workers: 2,
        check_deadlock: false,
        queue,
        spill: Spill::new(SpillConfig { mode: SpillMode::Off, ..Default::default() }),
        ..Default::default()
    };
    let mut tm = Bulges::new(130, None, true);
    tm.traps = vec![(51, 930)];
    let (r, c) = explore_resumable(&tm, &opts, None, true);
    assert!(matches!(&r.outcome, Outcome::Error(e) if e.message == "trapped"));
    assert!(c.is_some());
    let tight = Options { maxmem: 1, fp: FpConfig::fixed_mib(32), ..opts };
    let (r, c) = explore_resumable(&tm, &tight, None, true);
    assert!(matches!(&r.outcome, Outcome::Error(e) if e.message == "trapped"));
    assert!(c.is_none());
}

/// Hitting `-maxmem` pressure spills the archive, preserving a late resume point.
#[test]
fn archive_limit_spills_instead_of_losing_resume() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-queue-spill", "archive-limit");
    for workers in [1, 4] {
        let sp = spill(&scratch, "archive-limit", SpillMode::Auto, |_| {});
        let opts = Options {
            workers,
            check_deadlock: false,
            maxmem: 1,
            fp: FpConfig::fixed_mib(32),
            spill: sp.clone(),
            queue: Config { seg_bytes: 4096, ..Config::default() },
            ..Default::default()
        };
        let mut tm = Bulges::new(130, None, true);
        tm.traps = vec![(51, 930)];
        let (r, c) = explore_resumable(&tm, &opts, None, true);
        assert!(matches!(&r.outcome, Outcome::Error(e) if e.message == "trapped"));
        let c = c.expect("pressure must preserve the resume archive on disk");
        // Writes are asynchronous, so wait before checking their counters (a
        // retained archive can still be pending).
        sp.wait_for_writes();
        assert!(sp.counters().written > 0);
        let plain = Bulges::new(130, None, true);
        let want = explore(&plain, &Options { workers, check_deadlock: false, ..Default::default() });
        let (got, _) = explore_resumable(&plain, &opts, Some(c), false);
        assert_eq!(summary(&got, if workers == 1 { EXACT } else { PARALLEL }), summary(&want, if workers == 1 { EXACT } else { PARALLEL }));
        // Resuming drops archive segments, but the writer may still own their
        // stores. Drain its requests before checking errors and cleanup.
        sp.wait_for_writes();
        assert!(sp.error().is_none());
        assert!(sp.dir().is_none());
    }
}

use tlx_testkit::toy::canon;

/// A resumed search records the behavior graph too (the levels
/// before its resume point are expanded again after the search), the same
/// as an uninterrupted search's; an atom error that interrupts the search
/// (a layout miss) stops it, and it resumes.
#[test]
fn resumed_search_records_the_behavior_graph() {
    let live = |coded: bool| Bulges { live: true, ..Bulges::new(130, None, coded) };
    for cfg in
        [Config::default(), Config { kinds: BlockKinds::Objects, ..Config::default() }, Config { kinds: BlockKinds::Auto, seg_bytes: 4096 }]
    {
        for workers in [1, 4] {
            let opts = Options { workers, check_deadlock: false, queue: cfg, ..Default::default() };
            let want = explore(&live(true), &opts);
            assert_eq!(want.outcome, Outcome::Ok);
            let want_graph = canon(want.live_graph.as_ref().and_then(|g| g.as_ref().ok()).expect("recorded graph"));
            let mut from = None;
            let mut stops = 0;
            for (trap, in_atom) in [((3, 0), false), ((12, 500), true), ((20, 299), false), ((51, 930), true)] {
                let mut tm = live(true);
                if in_atom {
                    tm.atom_traps = vec![trap];
                } else {
                    tm.traps = vec![trap];
                }
                let (r, c) = explore_resumable(&tm, &opts, from.take(), true);
                assert!(matches!(&r.outcome, Outcome::Error(e) if e.message == "trapped"), "{trap:?} {:?}", r.outcome);
                assert!(r.live_graph.is_none());
                from = Some(c.expect("resume point"));
                stops += 1;
            }
            assert_eq!(stops, 4);
            let (r, c) = explore_resumable(&live(true), &opts, from, false);
            assert!(c.is_none());
            assert_eq!((r.stats.distinct, r.stats.generated), (want.stats.distinct, want.stats.generated));
            let got = canon(r.live_graph.as_ref().and_then(|g| g.as_ref().ok()).expect("recorded graph of the resumed search"));
            assert_eq!(got.initial, want_graph.initial, "{cfg:?} {workers} workers: initial states");
            assert!(got == want_graph, "{cfg:?} {workers} workers: graphs differ");
        }
    }
}

/// A spill directory of its own for a test, inside the test's scratch
/// `TempDir`.
fn spill(scratch: &TempDir, name: &str, mode: SpillMode, f: impl FnOnce(&mut SpillConfig)) -> Spill {
    let dir = scratch.path().join(name);
    let mut cfg = SpillConfig { mode, dir: Some(dir), ..Default::default() };
    f(&mut cfg);
    Spill::new(cfg)
}

/// Queue parameters for spilling: segments small enough that the wide
/// levels have more than the read-ahead window (whose segments stay in
/// memory).
fn spill_configs() -> Vec<Config> {
    vec![
        Config { kinds: BlockKinds::Xor, seg_bytes: 600 },
        Config { kinds: BlockKinds::Raw, seg_bytes: 1000 },
        Config { kinds: BlockKinds::Auto, seg_bytes: 1000 },
    ]
}

/// The queue's segments on disk (`-spill always`), read back ahead of
/// the claims: with one worker the same expansion order (FIFO), counts,
/// live queue sizes and trace; with several the same depth, counts and
/// shortest traces.
#[test]
fn spilled_queue_gives_the_same_search() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-queue-spill", "same");
    for bad in [None, Some((61, 5))] {
        let reference = Bulges::new(130, bad, false);
        let want = explore(&reference, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        let order = std::mem::take(&mut *reference.log.lock().unwrap());
        for cfg in spill_configs() {
            for workers in [1, 3, 8] {
                let m = Bulges::new(130, bad, true);
                let sp = spill(&scratch, "same", SpillMode::Always, |_| {});
                let r = explore(&m, &Options { workers, check_deadlock: false, queue: cfg, spill: sp.clone(), ..Default::default() });
                if workers == 1 {
                    assert_eq!(summary(&r, EXACT), summary(&want, EXACT), "{cfg:?}");
                    assert_eq!(*m.log.lock().unwrap(), order, "{cfg:?}");
                } else {
                    let want = explore(&reference, &Options { workers: 1, check_deadlock: false, ..Default::default() });
                    assert_eq!(
                        summary(&r, ComparisonPolicy { trace: TracePolicy::LengthAndLast, ..PARALLEL }),
                        summary(&want, ComparisonPolicy { trace: TracePolicy::LengthAndLast, ..PARALLEL }),
                        "{cfg:?} {workers} workers"
                    );
                }
                // Queue destruction can leave asynchronous requests holding
                // their stores. Wait for release before asserting disk cleanup.
                sp.wait_for_writes();
                sp.wait_for_reads();
                let c = sp.counters();
                assert!(c.read > 0 && sp.error().is_none(), "{cfg:?} {workers} workers: {c:?}");
                assert_eq!(c.used, 0, "{cfg:?} {workers} workers: the disk space given back");
                assert!(sp.dir().is_none());
            }
        }
    }
}

/// A budget far below what the process uses: the stages up to the queue's
/// spilling apply at once; the search is the same.
#[test]
fn tiny_budget_spills_the_queue() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-queue-spill", "tiny");
    let reference = Bulges::new(130, None, false);
    let want = explore(&reference, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    for workers in [1, 8] {
        let m = Bulges::new(130, None, true);
        let sp = spill(&scratch, "tiny", SpillMode::Auto, |_| {});
        let queue = Config { seg_bytes: 600, ..Config::default() };
        let opts = Options {
            workers,
            check_deadlock: false,
            queue,
            spill: sp.clone(),
            maxmem: 1 << 20,
            fp: FpConfig::fixed_mib(32),
            ..Default::default()
        };
        let r = explore(&m, &opts);
        assert_eq!(
            summary(&r, ComparisonPolicy { trace: TracePolicy::Ignore, ..PARALLEL }),
            summary(&want, ComparisonPolicy { trace: TracePolicy::Ignore, ..PARALLEL }),
            "{workers} workers"
        );
        // (Neither a trace nor liveness: only the queue reads back.)
        let c = sp.counters();
        assert!(c.read > 0 && sp.error().is_none(), "{workers} workers: {c:?}");
    }
}

/// IO errors while spilling the queue stop the search with `Outcome::Io`:
/// a failing write, the disk quota.
#[test]
fn queue_spill_errors_stop_the_search() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-queue-spill", "errors");
    for workers in [1, 8] {
        let queue = Config { seg_bytes: 4096, ..Config::default() };
        let sp = spill(&scratch, "fail", SpillMode::Always, |c| c.fail_after = Some(64 << 10));
        let r = explore(
            &Bulges::new(200, None, true),
            &Options { workers, check_deadlock: false, queue, spill: sp.clone(), ..Default::default() },
        );
        match &r.outcome {
            Outcome::Io(msg) => assert!(msg.contains("injected write error"), "{msg}"),
            o => panic!("{o:?}"),
        }
        let sp = spill(&scratch, "quota", SpillMode::Always, |c| c.maxdisk = Some(48 << 10));
        let r = explore(
            &Bulges::new(200, None, true),
            &Options { workers, check_deadlock: false, queue, spill: sp.clone(), ..Default::default() },
        );
        match &r.outcome {
            Outcome::Io(msg) => assert!(msg.contains("-maxdisk"), "{msg}"),
            o => panic!("{o:?}"),
        }
        assert!(sp.counters().peak <= 48 << 10);
    }
}

/// The archive's segments on disk (`-spill always`, as under memory
/// pressure instead of dropping the archive): the search resumes from it
/// (re-encoded, written to disk again) as if uninterrupted.
#[test]
fn resumed_search_from_spilled_archive() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-queue-spill", "archive");
    for cfg in [Config { kinds: BlockKinds::Xor, seg_bytes: 4096 }, Config { kinds: BlockKinds::Auto, seg_bytes: 4096 }] {
        for workers in [1, 4] {
            for bad in [None, Some((61, 5))] {
                let opts = Options { workers, check_deadlock: false, queue: cfg, ..Default::default() };
                let want = explore(&Bulges::new(130, bad, false), &opts);
                let sp = spill(&scratch, "archive", SpillMode::Always, |_| {});
                let opts = Options { spill: sp.clone(), ..opts };
                let mut from = None;
                let mut resumed = 0;
                for trap in [(10, 7), (12, 0), (13, 951), (20, 299), (51, 930)] {
                    let mut tm = Bulges::new(130, bad, true);
                    tm.traps = vec![trap];
                    let (r, c) = explore_resumable(&tm, &opts, from.take(), true);
                    if !matches!(&r.outcome, Outcome::Error(e) if e.message == "trapped") {
                        continue;
                    }
                    let c = c.expect("resume point");
                    let n = c.len();
                    assert!(c.sample(100, |w, d| w.len() == WORDS && d >= 1));
                    let c = c
                        .transcode(3, WORDS, |w, _, out| {
                            out.copy_from_slice(w);
                            Ok::<_, ()>(tm.fingerprint(&(w[0] as u32, w[1] as u32)))
                        })
                        .unwrap();
                    assert_eq!(c.len(), n);
                    from = Some(c);
                    resumed += 1;
                }
                assert!(resumed >= 3);
                let m = Bulges::new(130, bad, true);
                let (r, c) = explore_resumable(&m, &opts, from, false);
                assert!(c.is_none());
                if workers == 1 {
                    assert_eq!(summary(&r, EXACT), summary(&want, EXACT), "{cfg:?} bad {bad:?}");
                } else {
                    assert_eq!(
                        summary(&r, ComparisonPolicy { trace: TracePolicy::Length, ..PARALLEL }),
                        summary(&want, ComparisonPolicy { trace: TracePolicy::Length, ..PARALLEL }),
                        "{cfg:?} {workers} workers bad {bad:?}"
                    );
                }
                assert!(sp.error().is_none());
                drop(r);
                sp.wait_for_writes();
                sp.wait_for_reads();
                assert!(sp.counters().written > 0);
                assert!(sp.dir().is_none(), "the spill files are gone with the search");
            }
        }
    }
}

/// A resumed search records the behavior graph from a spilled archive too.
#[test]
fn spilled_archive_records_the_behavior_graph() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-queue-spill", "live");
    let live = |coded: bool| Bulges { live: true, ..Bulges::new(130, None, coded) };
    let queue = Config { kinds: BlockKinds::Auto, seg_bytes: 4096 };
    for workers in [1, 4] {
        let opts = Options { workers, check_deadlock: false, queue, ..Default::default() };
        let want = explore(&live(true), &opts);
        let want_graph = canon(want.live_graph.as_ref().and_then(|g| g.as_ref().ok()).expect("recorded graph"));
        let sp = spill(&scratch, "live", SpillMode::Always, |_| {});
        let opts = Options { spill: sp.clone(), ..opts };
        let mut from = None;
        for trap in [(12, 500), (51, 930)] {
            let mut tm = live(true);
            tm.traps = vec![trap];
            let (r, c) = explore_resumable(&tm, &opts, from.take(), true);
            assert!(matches!(&r.outcome, Outcome::Error(e) if e.message == "trapped"), "{trap:?} {:?}", r.outcome);
            from = Some(c.expect("resume point"));
        }
        let (r, _) = explore_resumable(&live(true), &opts, from, false);
        assert_eq!((r.stats.distinct, r.stats.generated), (want.stats.distinct, want.stats.generated));
        let got = canon(r.live_graph.as_ref().and_then(|g| g.as_ref().ok()).expect("recorded graph of the resumed search"));
        assert!(got == want_graph, "{workers} workers: graphs differ");
        assert!(sp.error().is_none());
    }
}

/// `Bulges` configured with `StateFormat::Bytes` (`Persist`) for testing
/// byte-serialized frontier queue squeezing, spilling, fallbacks, oversized
/// states, and checkpointing/recovery.
struct BytesBulges {
    inner: Bulges,
    /// Optional predicate selecting states whose `Persist::write_state` fails
    /// (simulating unserializable lazy values).
    fail_write: Option<fn(&(u32, u32)) -> bool>,
    /// Extra payload bytes padded onto serialized states (for testing oversized
    /// single records exceeding `seg_bytes`).
    pad_bytes: fn(&(u32, u32)) -> usize,
}

impl BytesBulges {
    fn new(layers: u32, bad: Option<(u32, u32)>) -> Self {
        Self { inner: Bulges::new(layers, bad, false), fail_write: None, pad_bytes: |_| 0 }
    }
}

impl Model for BytesBulges {
    type State = (u32, u32);
    tlx_runtime::model_without_checks!();
    fn init_states(&self, out: &mut dyn FnMut((u32, u32))) -> Result<(), ModelError> {
        self.inner.init_states(out)
    }
    fn successors(&self, s: &(u32, u32), out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<(), ModelError> {
        self.inner.successors(s, out)
    }
    fn fingerprint(&self, s: &(u32, u32)) -> u64 {
        self.inner.fingerprint(s)
    }
    fn check_invariants(&self, s: &(u32, u32)) -> Result<Option<usize>, ModelError> {
        self.inner.check_invariants(s)
    }
    fn invariant_names(&self) -> &[String] {
        self.inner.invariant_names()
    }
    fn action_names(&self) -> &[String] {
        self.inner.action_names()
    }
    fn render(&self, s: &(u32, u32)) -> String {
        self.inner.render(s)
    }
    fn caps(&self) -> Caps<'_, (u32, u32)> {
        Caps { format: Some(StateFormat::Bytes(self)), checkpoint: Some(self), ..Default::default() }
    }
}

impl Checkpointed for BytesBulges {}

impl Persist<(u32, u32)> for BytesBulges {
    fn write_state(&self, s: &(u32, u32), out: &mut Vec<u8>) -> Result<(), String> {
        if self.fail_write.is_some_and(|f| f(s)) {
            out.extend_from_slice(&[0xDE, 0xAD]);
            return Err(format!("unserializable lazy value at {s:?}"));
        }
        out.extend_from_slice(&s.0.to_le_bytes());
        out.extend_from_slice(&s.1.to_le_bytes());
        let pad = (self.pad_bytes)(s);
        let tag = ((s.0 ^ s.1) & 0xFF) as u8;
        out.resize(out.len() + pad, tag);
        Ok(())
    }

    fn read_state(&self, b: &[u8], depth: u32, fp: u64) -> Result<(u32, u32), String> {
        if b.len() < 8 {
            return Err("truncated serialized state".into());
        }
        let s = (u32::from_le_bytes(b[..4].try_into().unwrap()), u32::from_le_bytes(b[4..8].try_into().unwrap()));
        let want_pad = (self.pad_bytes)(&s);
        if b.len() != 8 + want_pad {
            return Err(format!("unexpected payload length {} for {s:?}", b.len()));
        }
        let tag = ((s.0 ^ s.1) & 0xFF) as u8;
        if b[8..].iter().any(|&byte| byte != tag) {
            return Err(format!("corrupt payload bytes for {s:?}"));
        }
        if self.fingerprint(&s) != fp {
            return Err(format!("fingerprint mismatch for {s:?}"));
        }
        if depth < 1 || depth > s.0 + 1 {
            return Err(format!("invalid depth {depth} for {s:?}"));
        }
        Ok(s)
    }
}

/// `StateFormat::Bytes` squeezing and disk spilling (`-spill always` and tight
/// `-maxmem` pressure) match unsqueezed `Block::Objects` exactly: exact FIFO
/// order and live queue sizes at 1 worker, and identical counts/depths/traces
/// at 4 workers (exercising `Staged` block stealing at narrow level tails).
#[test]
fn bytes_queue_squeeze_and_spill_matches_objects() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-queue-bytes", "spill");
    for bad in [None, Some((61, 5))] {
        let reference = Bulges::new(130, bad, false);
        let want = explore(&reference, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        let order = std::mem::take(&mut *reference.inner_log());
        for (label, mode, maxmem, cfg) in [
            ("always-auto", SpillMode::Always, usize::MAX, Config { kinds: BlockKinds::Auto, seg_bytes: 600 }),
            ("always-xor", SpillMode::Always, usize::MAX, Config { kinds: BlockKinds::Xor, seg_bytes: 600 }),
            ("always-raw", SpillMode::Always, usize::MAX, Config { kinds: BlockKinds::Raw, seg_bytes: 600 }),
            ("pressure-auto", SpillMode::Auto, 1 << 20, Config { kinds: BlockKinds::Auto, seg_bytes: 600 }),
        ] {
            for workers in [1, 4] {
                let m = BytesBulges::new(130, bad);
                let sp = spill(&scratch, &format!("{label}-{workers}"), mode, |_| {});
                let opts = Options {
                    workers,
                    check_deadlock: false,
                    queue: cfg,
                    spill: sp.clone(),
                    maxmem,
                    fp: if maxmem < usize::MAX { FpConfig::fixed_mib(32) } else { FpConfig::default() },
                    ..Default::default()
                };
                let r = explore(&m, &opts);
                if workers == 1 {
                    assert_eq!(summary(&r, EXACT), summary(&want, EXACT), "{label} bad={bad:?}");
                    assert_eq!(*m.inner.log.lock().unwrap(), order, "{label} bad={bad:?}: FIFO order");
                } else {
                    assert_eq!(
                        summary(&r, ComparisonPolicy { trace: TracePolicy::LengthAndLast, ..PARALLEL }),
                        summary(&want, ComparisonPolicy { trace: TracePolicy::LengthAndLast, ..PARALLEL }),
                        "{label} {workers}w bad={bad:?}"
                    );
                }
                sp.wait_for_writes();
                sp.wait_for_reads();
                let c = sp.counters();
                assert!(c.written > 0 && c.read > 0, "{label} {workers}w bad={bad:?}: expected queue spill {c:?}");
                assert_eq!(c.used, 0, "{label} {workers}w: disk space reclaimed");
                assert!(sp.error().is_none());
                assert!(sp.dir().is_none());
            }
        }
    }
}

impl Bulges {
    fn inner_log(&self) -> std::sync::MutexGuard<'_, Vec<((u32, u32), u64)>> {
        self.log.lock().unwrap()
    }
}

/// Interleaved `Persist::write_state` failures fall back cleanly to
/// `Block::Objects` and resume `Kind::Bytes` encoding without losing or
/// duplicating states or altering FIFO order across `Encoded -> Objects ->
/// Encoded` transitions.
#[test]
fn bytes_queue_fallback_interleaved_preserves_fifo() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-queue-bytes", "fallback");
    let reference = Bulges::new(130, None, false);
    let want = explore(&reference, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    let order = std::mem::take(&mut *reference.inner_log());
    // Mix isolated single unserializable states and consecutive runs.
    let fail_pred: fn(&(u32, u32)) -> bool = |&(l, i)| i % 19 == 0 || (l % 11 == 0 && (5..=9).contains(&i));
    for (label, mode, maxmem) in [("always", SpillMode::Always, usize::MAX), ("pressure", SpillMode::Auto, 1 << 20)] {
        for workers in [1, 4] {
            let mut m = BytesBulges::new(130, None);
            m.fail_write = Some(fail_pred);
            let sp = spill(&scratch, &format!("{label}-{workers}"), mode, |_| {});
            let opts = Options {
                workers,
                check_deadlock: false,
                queue: Config { kinds: BlockKinds::Auto, seg_bytes: 512 },
                spill: sp.clone(),
                maxmem,
                fp: if maxmem < usize::MAX { FpConfig::fixed_mib(32) } else { FpConfig::default() },
                ..Default::default()
            };
            let r = explore(&m, &opts);
            if workers == 1 {
                assert_eq!(summary(&r, EXACT), summary(&want, EXACT), "{label}");
                assert_eq!(*m.inner.log.lock().unwrap(), order, "{label}: FIFO order");
            } else {
                assert_eq!(summary(&r, PARALLEL), summary(&want, PARALLEL), "{label} {workers}w");
            }
            sp.wait_for_writes();
            sp.wait_for_reads();
            let c = sp.counters();
            assert!(c.written > 0 && c.read > 0, "{label} {workers}w: expected spills {c:?}");
            assert_eq!(c.used, 0);
            assert!(sp.error().is_none());
            assert!(sp.dir().is_none());
        }
    }
}

/// Oversized single states (`serialized_len > seg_bytes`, e.g. `1024`-byte
/// states under `seg_bytes = 256`) allocate standalone spillable segments,
/// spill to disk, and read back intact in exact FIFO order without panicking.
#[test]
fn bytes_queue_oversized_states_spill_and_read_back() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-queue-bytes", "oversized");
    let reference = Bulges::new(60, None, false);
    let want = explore(&reference, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    let order = std::mem::take(&mut *reference.inner_log());
    let pad: fn(&(u32, u32)) -> usize = |&(_, i)| if i % 3 == 0 { 1024 } else { 32 };
    for (label, mode, maxmem) in [("always", SpillMode::Always, usize::MAX), ("pressure", SpillMode::Auto, 1 << 20)] {
        for workers in [1, 4] {
            let mut m = BytesBulges::new(60, None);
            m.pad_bytes = pad;
            let sp = spill(&scratch, &format!("{label}-{workers}"), mode, |_| {});
            let opts = Options {
                workers,
                check_deadlock: false,
                queue: Config { kinds: BlockKinds::Auto, seg_bytes: 256 },
                spill: sp.clone(),
                maxmem,
                fp: if maxmem < usize::MAX { FpConfig::fixed_mib(32) } else { FpConfig::default() },
                ..Default::default()
            };
            let r = explore(&m, &opts);
            if workers == 1 {
                assert_eq!(summary(&r, EXACT), summary(&want, EXACT), "{label}");
                assert_eq!(*m.inner.log.lock().unwrap(), order, "{label}: FIFO order");
            } else {
                assert_eq!(summary(&r, PARALLEL), summary(&want, PARALLEL), "{label} {workers}w");
            }
            sp.wait_for_writes();
            sp.wait_for_reads();
            let c = sp.counters();
            assert!(c.written > 0 && c.read > 0, "{label} {workers}w: expected spills {c:?}");
            assert_eq!(c.used, 0);
            assert!(sp.error().is_none());
            assert!(sp.dir().is_none());
        }
    }
}

/// Checkpoint creation and recovery while `Frontier` holds `Kind::Bytes`
/// encoded blocks (both in-memory and spilled on disk) produce exact
/// uninterrupted results and FIFO order.
#[test]
fn bytes_queue_checkpoint_and_recover_encoded_and_spilled() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-queue-bytes", "checkpoint");
    let reference = Bulges::new(90, Some((61, 5)), false);
    let want = explore(&reference, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    let want_order: Vec<(u32, u32)> = reference.inner_log().iter().map(|(s, _)| *s).collect();
    for (label, mode, maxmem, kinds) in [
        ("in-memory", SpillMode::Off, usize::MAX, BlockKinds::Xor),
        ("spilled-always", SpillMode::Always, usize::MAX, BlockKinds::Auto),
        ("spilled-pressure", SpillMode::Auto, 1 << 20, BlockKinds::Auto),
    ] {
        for workers in [1, 4] {
            let dir = scratch.child_path(&format!("meta-{label}-{workers}"));
            let ck = Checkpointer::new(CheckpointConfig {
                every_states: Some(400),
                after: AfterCommit::Stop(1),
                identity: vec![("run".into(), label.into())],
                ..Default::default()
            });
            let s1 = Spill::new(SpillConfig { mode, dir: Some(dir.clone()), ..Default::default() });
            let o1 = Options {
                workers,
                check_deadlock: false,
                queue: Config { kinds, seg_bytes: 256 },
                spill: s1.clone(),
                maxmem,
                fp: if maxmem < usize::MAX { FpConfig::fixed_mib(32) } else { FpConfig::default() },
                checkpoint: Some(Arc::clone(&ck)),
                ..Default::default()
            };
            let m1 = BytesBulges::new(90, Some((61, 5)));
            explore(&m1, &o1);
            s1.wait_for_writes();
            s1.wait_for_reads();
            assert_eq!(ck.count(), 1, "{label} {workers}w: expected checkpoint");
            if mode != SpillMode::Off {
                assert!(s1.counters().written > 0, "{label} {workers}w: expected spilled bytes before checkpoint");
            }

            let rec = Recovery::open(&dir).expect("open checkpoint");
            let s2 = Spill::new(SpillConfig { mode, dir: Some(dir.clone()), reused: true, ..Default::default() });
            let o2 = Options {
                workers,
                check_deadlock: false,
                queue: Config { kinds, seg_bytes: 256 },
                spill: s2.clone(),
                maxmem,
                fp: if maxmem < usize::MAX { FpConfig::fixed_mib(32) } else { FpConfig::default() },
                checkpoint: Some(Checkpointer::new(CheckpointConfig::default())),
                ..Default::default()
            };
            let m2 = BytesBulges::new(90, Some((61, 5)));
            let r = explore_from(&m2, &o2, Start::Recover(&rec), false).0;
            s2.wait_for_writes();
            s2.wait_for_reads();
            if workers == 1 {
                assert_eq!(summary(&r, EXACT), summary(&want, EXACT), "{label}");
                let mut combined: Vec<(u32, u32)> = m1.inner.log.lock().unwrap().iter().map(|(s, _)| *s).collect();
                combined.extend(m2.inner.log.lock().unwrap().iter().map(|(s, _)| *s));
                assert_eq!(combined, want_order, "{label}: combined 1w order matches uninterrupted FIFO");
            } else {
                assert_eq!(
                    summary(&r, ComparisonPolicy { trace: TracePolicy::LengthAndLast, ..PARALLEL }),
                    summary(&want, ComparisonPolicy { trace: TracePolicy::LengthAndLast, ..PARALLEL }),
                    "{label} {workers}w"
                );
            }
            assert!(s2.error().is_none());
        }
    }
}
