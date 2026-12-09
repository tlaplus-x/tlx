//! Unit and multi-worker stress tests for `FpProbeView` / `FpProbe` read-only
//! duplicate pre-filtering across `Raw64`, `Compact48`, `SP_GROW` doublings,
//! disk-spill rotations, and `fp == 0` sentinel remapping.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;

use tlx_runtime::fpset::raw_probe::{encode_fp, PROBE_CAP, PROBE_COMPACT48, PROBE_RAW64};
use tlx_runtime::fpset::{FpProbe, FpSet, MIN_SLOTS};
use tlx_runtime::io::{Spill, SpillConfig, SpillMode};
use tlx_runtime::{explore, FpConfig, Model, ModelError, Options, Outcome, SuccessorEvent};
use tlx_testkit::TempDir;

fn mix(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Find `count` distinct non-zero fingerprints mapping to the same fastrange home
/// slot `0` in a table of `n` home slots (`fp * n < 2^64`).
fn home_zero_fps(n: usize, count: usize) -> Vec<u64> {
    let bound = u64::MAX / (n as u64);
    assert!(bound >= (count as u64) + 2, "home-0 bucket too narrow for {count} keys");
    (1..=count as u64).collect()
}

#[test]
fn raw64_probe_view_sentinel_displacements_and_concurrent_reads() {
    let n = MIN_SLOTS;
    let set = Arc::new(FpSet::with_config(FpConfig::fixed(n)));
    let view = set.probe_view().expect("unspilled Raw64 must expose FpProbeView");
    assert_eq!(view.raw_parts().mode, PROBE_RAW64);
    assert_eq!(encode_fp(0), 1);

    // `fp == 0` is remapped to `1`: absent before insert, present after insert.
    assert!(!view.contains_fast(0));
    assert!(!view.contains_fast(1));
    assert!(set.try_insert(0).unwrap());
    assert!(view.contains_fast(0));
    assert!(view.contains_fast(1));

    // Fill home-0 cluster past `PROBE_CAP` (`0 -> 1` already occupies slot 0).
    let cluster = home_zero_fps(n, PROBE_CAP + 3);
    for &fp in &cluster[1..] {
        assert!(set.try_insert(fp).unwrap());
    }
    for (d, &fp) in cluster.iter().enumerate() {
        if d < PROBE_CAP {
            assert!(view.contains_fast(fp), "Raw64 displacement {d} < PROBE_CAP must hit");
        } else {
            assert!(!view.contains_fast(fp), "Raw64 displacement {d} >= PROBE_CAP must fall through conservatively");
            assert!(set.contains(fp), "authoritative FpSet::contains must still find displacement {d}");
        }
    }

    // Concurrent writers + read-only `contains_fast` probes must observe zero false positives.
    let done = Arc::new(AtomicBool::new(false));
    let reader_set = Arc::clone(&set);
    let reader_done = Arc::clone(&done);
    let reader = thread::spawn(move || {
        let v = reader_set.probe_view().expect("unspilled");
        let mut i = 0u64;
        while !reader_done.load(Ordering::Acquire) {
            let never = mix(0xDEAD_0000 + i);
            assert!(!v.contains_fast(never), "uninserted fp must never hit");
            let _ = v.contains_fast(mix(i % 256 + 1000));
            i = i.wrapping_add(1);
        }
    });
    for i in 0..256u64 {
        let fp = mix(i + 1000);
        let _ = set.try_insert(fp).unwrap();
    }
    done.store(true, Ordering::Release);
    reader.join().unwrap();
    let mut fast_hits = 0usize;
    for i in 0..256u64 {
        let fp = mix(i + 1000);
        assert!(set.contains(fp), "authoritative FpSet must contain inserted key {i}");
        if view.contains_fast(fp) {
            fast_hits += 1;
        }
    }
    assert!(fast_hits >= 240, "almost all low-load Raw64 keys must hit contains_fast (got {fast_hits}/256)");
}

#[test]
fn compact48_probe_view_sentinel_displacements_and_spill_transition() {
    let n = 1usize << 21; // Compact48 threshold (`COMPACT48_MIN_SLOTS`)
    let scratch = TempDir::new("tlx-fpset-probe");
    let spill = Spill::new(SpillConfig { mode: SpillMode::Always, dir: Some(scratch.path().join("spill")), ..Default::default() });
    let set = Arc::new(FpSet::with_config(FpConfig::growing(n).with_initial(n)).with_disk(spill));
    let view = set.probe_view().expect("unspilled Compact48 must expose FpProbeView");
    assert_eq!(view.raw_parts().mode, PROBE_COMPACT48);

    // `fp == 0` sentinel remap + extreme boundary values.
    assert!(!view.contains_fast(0));
    assert!(set.try_insert(0).unwrap());
    assert!(view.contains_fast(0));
    assert!(view.contains_fast(1));
    for fp in [2u64, 1u64 << 63, u64::MAX - 1, u64::MAX] {
        assert!(!view.contains_fast(fp));
        assert!(set.try_insert(fp).unwrap());
        assert!(view.contains_fast(fp));
    }

    // Fill home-0 cluster beyond `PROBE_CAP` (slot 0 = 1, slot 1 = 2 already inserted).
    let cluster = home_zero_fps(n, PROBE_CAP + 4);
    for &fp in &cluster[2..] {
        assert!(set.try_insert(fp).unwrap());
    }
    for (d, &fp) in cluster.iter().enumerate() {
        if d < PROBE_CAP {
            assert!(view.contains_fast(fp), "Compact48 displacement {d} < PROBE_CAP must hit");
        } else {
            assert!(!view.contains_fast(fp), "Compact48 displacement {d} >= PROBE_CAP must fall through");
            assert!(set.contains(fp));
        }
    }

    // Concurrent inserts and read-only Compact48 probes.
    let done = Arc::new(AtomicBool::new(false));
    let reader_set = Arc::clone(&set);
    let reader_done = Arc::clone(&done);
    let reader = thread::spawn(move || {
        let v = reader_set.probe_view().expect("unspilled");
        let mut i = 0u64;
        while !reader_done.load(Ordering::Acquire) {
            assert!(!v.contains_fast(mix(0xBEEF_0000 + i)));
            let _ = v.contains_fast(mix(i % 1024 + 5000));
            i = i.wrapping_add(1);
        }
    });
    for i in 0..1024u64 {
        let _ = set.try_insert(mix(i + 5000)).unwrap();
    }
    done.store(true, Ordering::Release);
    reader.join().unwrap();
    for i in 0..1024u64 {
        assert!(view.contains_fast(mix(i + 5000)));
    }

    // After rotating to disk, `probe_view()` must return `None` (`!self.spilling()` gate).
    // SAFETY: single-threaded test holds exclusive access to `set` after `reader.join()`; `view` is no longer used.
    unsafe { set.rotate(None, 0, MIN_SLOTS, true) }.expect("rotate to disk");
    assert!(set.spilling());
    assert!(set.probe_view().is_none(), "spilled FpSet must disable FpProbeView");
}

/// High-duplicate-fanout state graph whose `successors_pipelined_dedup`
/// pre-filters duplicates through `FpProbe::view()` (and drops the view before
/// calling `out`), exercising mid-BFS `SP_GROW` doublings and disk rotations.
struct DedupMesh {
    n: u32,
    use_dedup: bool,
    filtered_hits: Arc<AtomicU64>,
    inv: Vec<String>,
    acts: Vec<String>,
}

impl DedupMesh {
    fn new(n: u32, use_dedup: bool) -> Self {
        Self {
            n,
            use_dedup,
            filtered_hits: Arc::new(AtomicU64::new(0)),
            inv: vec!["Inv".into()],
            acts: vec!["StepA".into(), "StepB".into(), "Back".into()],
        }
    }

    fn emit_for_action(&self, &(a, b): &(u32, u32), act: u32, mut f: impl FnMut((u32, u32))) {
        let n = self.n;
        match act {
            0 => {
                f(((a + 1) % n, b));
                f((a, (b + 1) % n));
                f((a, b)); // self-loop duplicate
            }
            1 => {
                f(((a + 2) % n, b));
                f((a, (b + 2) % n));
                f((a / 2, b / 2)); // back-edge duplicate
            }
            _ => {
                f((0, 0)); // back-edge to initial state
                f((a, b)); // self-loop duplicate
            }
        }
    }
}

impl Model for DedupMesh {
    type State = (u32, u32);
    tlx_runtime::model_without_checks!();

    fn can_pipeline_successors(&self) -> bool {
        self.use_dedup
    }

    fn init_states(&self, out: &mut dyn FnMut(Self::State)) -> Result<(), ModelError> {
        out((0, 0));
        Ok(())
    }

    fn successors(&self, s: &Self::State, out: &mut dyn FnMut(Self::State, u32) -> bool) -> Result<(), ModelError> {
        for act in 0..3u32 {
            let mut keep = true;
            self.emit_for_action(s, act, |t| {
                if keep {
                    keep = out(t, act);
                }
            });
            if !keep {
                break;
            }
        }
        Ok(())
    }

    fn successors_pipelined_dedup(
        &self,
        s: &Self::State,
        drain_actions: bool,
        probe: Option<FpProbe<'_>>,
        out: &mut dyn FnMut(SuccessorEvent<Self::State>) -> bool,
    ) -> Result<(), ModelError> {
        let mut batch: Vec<(Self::State, u32, u64)> = Vec::new();
        for act in 0..3u32 {
            batch.clear();
            let mut pending = 0u64;
            {
                let view = probe.and_then(|p| p.view());
                self.emit_for_action(s, act, |t| {
                    let fp = self.fingerprint(&t);
                    if view.as_ref().is_some_and(|v| v.contains_fast(fp)) {
                        pending += 1;
                    } else {
                        batch.push((t, act, pending));
                        pending = 0;
                    }
                });
                // `view` drops strictly before invoking `out` (which may park at `SP_GROW`).
            }
            let mut act_filtered = pending;
            for &(t, a, filt) in &batch {
                act_filtered += filt;
                if filt > 0 && !out(SuccessorEvent::Filtered { count: filt, action: a }) {
                    return Ok(());
                }
                if !out(SuccessorEvent::Emit(t, a)) {
                    return Ok(());
                }
            }
            if pending > 0 && !out(SuccessorEvent::Filtered { count: pending, action: act }) {
                return Ok(());
            }
            if act_filtered > 0 {
                self.filtered_hits.fetch_add(act_filtered, Ordering::Relaxed);
            }
            if drain_actions && act < 2 && !out(SuccessorEvent::Flush) {
                return Ok(());
            }
        }
        Ok(())
    }

    fn fingerprint(&self, &(a, b): &Self::State) -> u64 {
        mix(((a as u64) << 32) | b as u64)
    }

    fn check_invariants(&self, _s: &Self::State) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }

    fn invariant_names(&self) -> &[String] {
        &self.inv
    }

    fn action_names(&self) -> &[String] {
        &self.acts
    }

    fn render(&self, &(a, b): &Self::State) -> String {
        format!("/\\ a = {a}\n/\\ b = {b}")
    }
}

#[test]
fn multi_worker_dedup_sp_grow_and_disk_spill_stress() {
    // 80 x 80 = 6,400 distinct states, 51,200 generated transitions (~87.5% duplicates):
    // starting at MIN_SLOTS (1,024) forces 4+ SP_GROW table doublings mid-BFS!
    let base = DedupMesh::new(80, false);
    let baseline = explore(&base, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    assert_eq!(baseline.outcome, Outcome::Ok);
    assert_eq!(baseline.stats.distinct, 6_400);
    assert_eq!(baseline.stats.generated, 1 + 6_400 * 8);

    for workers in [1usize, 4, 16] {
        // (1) Repeated SP_GROW doublings mid-BFS.
        let m_grow = DedupMesh::new(80, true);
        let opts_grow =
            Options { workers, check_deadlock: true, fp: FpConfig::growing(1 << 16).with_initial(MIN_SLOTS), ..Default::default() };
        let r = explore(&m_grow, &opts_grow);
        assert_eq!(r.outcome, Outcome::Ok, "SP_GROW {workers}w must not false-deadlock or fail");
        assert_eq!(r.stats.distinct, baseline.stats.distinct, "SP_GROW {workers}w distinct");
        assert_eq!(r.stats.generated, baseline.stats.generated, "SP_GROW {workers}w generated");
        assert_eq!(r.stats.depth, baseline.stats.depth, "SP_GROW {workers}w depth");
        assert!(m_grow.filtered_hits.load(Ordering::Relaxed) > 20_000, "SP_GROW {workers}w must filter duplicates in-kernel");

        // (2) Repeated disk-spill rotations mid-BFS (`probe_view()` transitions Some -> None).
        let scratch = TempDir::new(&format!("tlx-dedup-spill-{workers}w"));
        let m_spill = DedupMesh::new(80, true);
        let opts_spill = Options {
            workers,
            check_deadlock: true,
            fp: FpConfig::default().with_disk_slots(MIN_SLOTS),
            spill: Spill::new(SpillConfig { mode: SpillMode::Always, dir: Some(scratch.path().join("s")), ..Default::default() }),
            ..Default::default()
        };
        let rs = explore(&m_spill, &opts_spill);
        assert_eq!(rs.outcome, Outcome::Ok, "spill {workers}w");
        assert_eq!(rs.stats.distinct, baseline.stats.distinct, "spill {workers}w distinct");
        assert_eq!(rs.stats.generated, baseline.stats.generated, "spill {workers}w generated");
        assert_eq!(rs.stats.depth, baseline.stats.depth, "spill {workers}w depth");
    }
}
