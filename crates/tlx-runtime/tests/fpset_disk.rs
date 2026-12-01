//! The fingerprint set's disk tier in searches (docs/scale.md §4.2):
//! a set of small tables rotating to disk gives the results of the
//! in-memory set with any number of workers (the same traces with one), also
//! under memory pressure, when resuming, and with the representatives of a
//! coarse fingerprint; IO errors stop the search with `Outcome::Io`.

use tlx_testkit::report::{project, ComparisonPolicy, Projection};
use tlx_testkit::TempDir;

use tlx_runtime::io::{Spill, SpillConfig, SpillMode};
use tlx_runtime::{explore, explore_resumable, FpConfig, Model, ModelError, Options, Outcome, Report};

type S = (u32, u32, u32);

/// Three counters below `n`: increments, and a jump back that finds old
/// states again (duplicates from far earlier levels). `bad` violates the
/// invariant; checking `trap` fails (an evaluation error).
struct Mesh {
    n: u32,
    bad: Option<S>,
    trap: Option<S>,
    inv: Vec<String>,
    acts: Vec<String>,
}

impl Mesh {
    fn new(n: u32) -> Mesh {
        Mesh { n, bad: None, trap: None, inv: vec!["Inv".into()], acts: vec!["A".into(), "B".into(), "C".into(), "Back".into()] }
    }
}

impl Model for Mesh {
    type State = S;
    tlx_runtime::model_without_checks!();
    fn init_states(&self, out: &mut dyn FnMut(S)) -> Result<(), ModelError> {
        out((0, 0, 0));
        out((1, 0, 0));
        Ok(())
    }
    fn successors(&self, s: &S, out: &mut dyn FnMut(S, u32) -> bool) -> Result<(), ModelError> {
        let (a, b, c) = *s;
        let n = self.n;
        if a + 1 < n && !out((a + 1, b, c), 0) {
            return Ok(());
        }
        if b + 1 < n && !out((a, b + 1, c), 1) {
            return Ok(());
        }
        if c + 1 < n && !out((a, b, c + 1), 2) {
            return Ok(());
        }
        out((a / 2, b, c / 3), 3);
        Ok(())
    }
    fn fingerprint(&self, s: &S) -> u64 {
        let x = (s.0 as u64) << 40 | (s.1 as u64) << 20 | s.2 as u64;
        let x = (x ^ (x >> 31)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        x ^ (x >> 29)
    }
    fn check_invariants(&self, s: &S) -> Result<Option<usize>, ModelError> {
        if Some(*s) == self.trap {
            return Err(ModelError::new("trapped"));
        }
        Ok((Some(*s) == self.bad).then_some(0))
    }
    fn invariant_names(&self) -> &[String] {
        &self.inv
    }
    fn action_names(&self) -> &[String] {
        &self.acts
    }
    fn render(&self, s: &S) -> String {
        format!("/\\ a = {}\n/\\ b = {}\n/\\ c = {}", s.0, s.1, s.2)
    }
}

/// A fresh spill directory inside the test's scratch `TempDir`.
fn spill(scratch: &TempDir, name: &str, mode: SpillMode, maxdisk: Option<u64>, fail_after: Option<u64>) -> Spill {
    Spill::new(SpillConfig { mode, dir: Some(scratch.path().join(name)), maxdisk, fail_after, ..Default::default() })
}

/// The disk tier from the start, with the smallest tables (1024 slots: a
/// rotation every 768 new states).
fn forced(scratch: &TempDir, workers: usize, name: &str) -> Options {
    Options {
        workers,
        check_deadlock: false,
        fp: FpConfig::default().with_disk_slots(1024),
        spill: spill(scratch, name, SpillMode::Always, None, None),
        ..Default::default()
    }
}

fn memory(scratch: &TempDir, workers: usize) -> Options {
    Options { workers, check_deadlock: false, spill: spill(scratch, "mem", SpillMode::Off, None, None), ..Default::default() }
}

/// The process-wide number of fingerprint-set rotations to disk.
fn disk_rotations() -> u64 {
    tlx_runtime::stats::enable(8);
    match tlx_runtime::stats::metric("fpset rotations to disk") {
        Some(tlx_runtime::stats::Metric::Count(n)) => n,
        _ => 0,
    }
}

/// What must not depend on where the fingerprints are.
fn summary(r: &Report<S>) -> Projection<S> {
    project(r, ComparisonPolicy::COUNTS_AND_LENGTH)
}

/// The results of the in-memory set, with 1, 3 and 8 workers; with one
/// worker the same counts at an early stop and the same trace.
#[test]
fn rotating_to_disk_gives_the_same_results() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-fpset-disk", "rotating");
    let m = Mesh::new(24);
    let want = summary(&explore(&m, &memory(&scratch, 1)));
    assert_eq!(want.outcome, Outcome::Ok);
    assert!(want.counts.as_ref().unwrap().distinct > 10_000, "{want:?}");
    for workers in [1, 3, 8] {
        let rotations = disk_rotations();
        let o = forced(&scratch, workers, "same");
        let r = explore(&m, &o);
        assert_eq!(summary(&r), want, "{workers} workers");
        // (Everything written was given back, once the IO threads have
        // dropped the stores of the requests they finished.)
        o.spill.wait_for_writes();
        o.spill.wait_for_reads();
        assert_eq!(o.spill.counters().used, 0);
        // (It did go to disk: how often depends on when the workers reach
        // the safepoints that rotate, so only that it happened.)
        // Background merges may still be pending when exploration ends.
        assert!(disk_rotations() > rotations + 1, "{workers} workers");
    }
    // A violation deep in the search: the counts at the stop, the trace.
    let bad = Mesh { bad: Some((20, 17, 23)), ..Mesh::new(24) };
    let r1 = explore(&bad, &memory(&scratch, 1));
    assert_eq!(r1.outcome, Outcome::InvariantViolated("Inv".into()));
    let r = explore(&bad, &forced(&scratch, 1, "violation"));
    assert_eq!(summary(&r), summary(&r1));
    assert_eq!(r.trace.iter().map(|t| t.state).collect::<Vec<_>>(), r1.trace.iter().map(|t| t.state).collect::<Vec<_>>());
    for workers in [3, 8] {
        let r = explore(&bad, &forced(&scratch, workers, "violation"));
        // Parallel failures compare verdict and shortest length, without counts or exact states.
        assert_eq!(r.outcome, r1.outcome, "{workers} workers");
        assert_eq!(r.trace.len(), r1.trace.len(), "{workers} workers");
    }
}

/// A small memory budget makes the set rotate (stage 5 of memory
/// pressure); the results do not change. With `-spill off` the same budget
/// fills the set.
#[test]
fn memory_pressure_rotates_to_disk() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-fpset-disk", "pressure");
    let m = Mesh::new(40);
    let want = summary(&explore(&m, &memory(&scratch, 1)));
    for workers in [1, 4] {
        let o = Options {
            maxmem: 1 << 20,
            fp: FpConfig::growing(1 << 20).with_initial(1024),
            spill: spill(&scratch, "budget", SpillMode::Auto, None, None),
            ..memory(&scratch, workers)
        };
        let rotations = disk_rotations();
        assert_eq!(summary(&explore(&m, &o)), want, "{workers} workers");
        assert!(disk_rotations() > rotations, "{workers} workers");
        let off = Options { spill: spill(&scratch, "budget-off", SpillMode::Off, None, None), ..o };
        assert!(matches!(explore(&m, &off).outcome, Outcome::FpSetFull { .. }), "{workers} workers");
    }
}

/// Resuming from a resume point (a layout miss) into a set that rotates to
/// disk: the results of the search that did not stop.
#[test]
fn resuming_into_the_disk_tier() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-fpset-disk", "resuming");
    let m = Mesh::new(24);
    let want = summary(&explore(&m, &memory(&scratch, 1)));
    for workers in [1, 4] {
        let trapped = Mesh { trap: Some((10, 12, 9)), ..Mesh::new(24) };
        let (r, c) = explore_resumable(&trapped, &forced(&scratch, workers, "trap"), None, Some(usize::MAX));
        assert!(matches!(&r.outcome, Outcome::Error(e) if e.message == "trapped"), "{:?}", r.outcome);
        let from = c.expect("resume point").try_map(2, Ok::<_, ()>).unwrap();
        let (r, c) = explore_resumable(&m, &forced(&scratch, workers, "resumed"), Some(from), None);
        assert!(c.is_none());
        assert_eq!(summary(&r), want, "{workers} workers");
    }
}

/// IO errors while rotating (an injected write error, `-maxdisk`) stop the
/// search with `Outcome::Io`.
#[test]
fn io_errors_stop_the_search() {
    let scratch = tlx_testkit::toy::spill_dir("tlx-fpset-disk", "io-errors");
    let m = Mesh::new(24);
    for workers in [1, 4] {
        let base = forced(&scratch, workers, &format!("base-{workers}"));
        let o = Options { spill: spill(&scratch, &format!("fail-{workers}"), SpillMode::Always, None, Some(64 << 10)), ..base };
        let r = explore(&m, &o);
        let Outcome::Io(msg) = &r.outcome else { panic!("{:?} with {workers} workers", r.outcome) };
        assert!(msg.contains("injected write error"), "{msg}");
        assert!(r.trace.is_empty());
        let base = forced(&scratch, workers, &format!("base-{workers}"));
        let o = Options { spill: spill(&scratch, &format!("maxdisk-{workers}"), SpillMode::Always, Some(48 << 10), None), ..base };
        let r = explore(&m, &o);
        let Outcome::Io(msg) = &r.outcome else { panic!("{:?} with {workers} workers", r.outcome) };
        assert!(msg.contains("-maxdisk"), "{msg}");
    }
}

/// Bounded-width parallel levels (`DAG_WIDTH` states per BFS level) over
/// `0..total`: keeps the frontier tiny (`< 1 MiB`) so `-maxmem 512M` tests
/// `FpSet` as the dominant resident structure.
struct BoundedWidthDag {
    total: u64,
    acts: Vec<String>,
}

const DAG_WIDTH: u64 = 32_768;

impl tlx_runtime::StateCodec<u64> for BoundedWidthDag {
    fn words(&self) -> usize {
        1
    }
    fn encode(&self, s: &u64, out: &mut [u64]) -> u64 {
        out[0] = *s;
        self.fingerprint(s)
    }
    fn decode(&self, w: &[u64], _depth: u32, _fp: u64) -> u64 {
        w[0]
    }
}

impl Model for BoundedWidthDag {
    type State = u64;
    tlx_runtime::model_without_checks!();
    fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
        for s in 0..DAG_WIDTH.min(self.total) {
            out(s);
        }
        Ok(())
    }
    fn successors(&self, &s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
        let next = s + DAG_WIDTH;
        if next < self.total {
            out(next, 0);
        }
        Ok(())
    }
    fn fingerprint(&self, &s: &u64) -> u64 {
        let x = (s ^ (s >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        x ^ (x >> 31)
    }
    fn check_invariants(&self, _: &u64) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn invariant_names(&self) -> &[String] {
        &[]
    }
    fn action_names(&self) -> &[String] {
        &self.acts
    }
    fn render(&self, s: &u64) -> String {
        format!("x = {s}")
    }
    fn caps(&self) -> tlx_runtime::Caps<'_, u64> {
        tlx_runtime::Caps { format: Some(tlx_runtime::StateFormat::Words(self)), ..Default::default() }
    }
}

/// Under `-maxmem 512M`, baseline (`old + new <= room` with 8 B/slot) stopped
/// growing at `2^25` slots (`256 MiB`) and rotated to disk at `25,165,824`
/// distinct states (`0.75 * 2^25`). With chunked page reclamation and
/// `6.4 B/slot` quotiented cache lines, `FpSet` holds >= 1.8x more distinct
/// states (`46,000,000` > `1.82 * 25,165,824`) purely in RAM with 0 rotations.
#[test]
fn maxmem_512m_holds_over_1_8x_baseline_states_purely_in_ram() {
    if tlx_runtime::mem::physical_bytes() < (2 << 30) {
        return;
    }
    // `MemBudget` samples process-wide `/proc/self/statm` RSS; run in an
    // isolated child process when invoked inside the parallel integration
    // suite so sibling tests' allocations are not charged against `-maxmem`.
    if !std::env::args().any(|a| a == "--exact") {
        let exe = std::env::current_exe().expect("test binary path");
        let st = std::process::Command::new(exe)
            .args(["--exact", "fpset_disk::maxmem_512m_holds_over_1_8x_baseline_states_purely_in_ram", "--nocapture"])
            .status()
            .expect("spawn isolated budget child");
        assert!(st.success(), "isolated -maxmem 512M child failed: {st}");
        return;
    }
    const BASELINE_512M_MAX_IN_RAM: u64 = (1u64 << 25) * 3 / 4; // 25,165,824
    let target = 46_006_272u64; // 1404 * 32768 = 1.828x baseline
    assert!(target as f64 >= 1.8 * BASELINE_512M_MAX_IN_RAM as f64);

    let scratch = tlx_testkit::TempDir::new("cap-512m");
    let dir = scratch.child_path("meta");
    let sp = Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir), ..Default::default() });
    let m = BoundedWidthDag { total: target, acts: vec!["Step".into()] };
    let budget = 512 << 20;
    let o = Options {
        workers: 4,
        check_deadlock: false,
        maxmem: budget,
        fp: FpConfig::growing_within(budget),
        spill: sp.clone(),
        ..Default::default()
    };
    let before_rot = disk_rotations();
    let r = explore(&m, &o);
    sp.wait_for_writes();
    sp.wait_for_reads();
    let after_rot = disk_rotations();
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!(r.stats.distinct, target);
    assert_eq!(after_rot - before_rot, 0, "expected 0 FpSet disk rotations at {target} states under -maxmem 512M");

    // Also verify configured 1 GiB slot capacity (`>= 1.9x` of baseline's
    // `50,331,648` high-water mark at `2^26` 8-byte slots).
    let cfg_1g = FpConfig::growing_within(1 << 30);
    let high_1g = (cfg_1g.limit as u64) * 3 / 4;
    let baseline_1g = (1u64 << 26) * 3 / 4; // 50,331,648
    assert!(high_1g as f64 >= 1.9 * baseline_1g as f64, "1G high-water {high_1g} should be >= 1.9x baseline {baseline_1g}");
}
