use super::staging::{StratumStaging, OUTDEGREE_MEM_CAP};
use super::*;
use crate::explore::frontier::Frontier;
use crate::explore::{explore, run, Options, Start};
use crate::io::{Spill, SpillConfig, SpillMode};
use crate::model::{Caps, Persist};
use crate::queue::{Block, BlockKinds, StateCodec};

struct WordPairCodec;
impl StateCodec<(u32, u32)> for WordPairCodec {
    fn words(&self) -> usize {
        2
    }
    fn encode(&self, s: &(u32, u32), out: &mut [u64]) -> u64 {
        out[0] = s.0 as u64;
        out[1] = s.1 as u64;
        ((s.0 as u64) << 32 | s.1 as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }
    fn decode(&self, w: &[u64], _depth: u32, _fp: u64) -> (u32, u32) {
        (w[0] as u32, w[1] as u32)
    }
}

struct BytePairPersist;
impl Persist<(u32, u32)> for BytePairPersist {
    fn write_state(&self, s: &(u32, u32), out: &mut Vec<u8>) -> Result<(), String> {
        out.extend_from_slice(&s.0.to_le_bytes());
        out.extend_from_slice(&s.1.to_le_bytes());
        Ok(())
    }
    fn read_state(&self, b: &[u8], _depth: u32, _fp: u64) -> Result<(u32, u32), String> {
        Ok((u32::from_le_bytes(b[0..4].try_into().unwrap()), u32::from_le_bytes(b[4..8].try_into().unwrap())))
    }
}

fn inspect_frontier_objects<S>(fr: &Frontier<'_, S>) -> (usize, usize) {
    let mut blocks = 0usize;
    let mut cap = 0usize;
    for l in 0..fr.queued_lists() {
        fr.for_each_queued_in(l, |b| -> Result<(), ()> {
            if let Block::Objects { tasks } = b {
                blocks += 1;
                cap += tasks.capacity();
            }
            Ok(())
        })
        .unwrap();
    }
    (blocks, cap)
}

/// Round 1 Finding 3 & Round 2 Finding 3:
/// - Under default `BlockKinds::Auto`, staging encodes Words/Bytes from the
///   outset so blocks accumulated BEFORE pressure arrives spill immediately on
///   `spill_existing`.
/// - Sparse object blocks across 1,500 distinct depths stay compact through
///   staging, actual `Frontier` installation (`install_stratum`), AND
///   subsequent frontier levels (both unencoded and default `BlockKinds::Auto`
///   before compression starts), preserving each task's individual depth.
#[test]
fn pressure_after_staging_spills_accumulated_blocks_and_compacts_objects() {
    let dir = tlx_testkit::TempDir::new("sweepline-staging-pressure");
    let spill = Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path("spill")), ..Default::default() });
    let cfg = Config { seg_bytes: 4096, kinds: BlockKinds::Auto };

    // 1. Words and Bytes formats: stage 1,500 states across depths 1..=1500
    // BEFORE enabling spilling, then trigger pressure and verify spilling.
    for format in [StateFormat::Words(&WordPairCodec), StateFormat::Bytes(&BytePairPersist)] {
        let staging = StratumStaging::new(Some(format), cfg, &spill, false);
        for d in 1..=1500u32 {
            let s = (10u32, d);
            let fp = ((s.0 as u64) << 32 | s.1 as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            staging.push_succ_batch(0, 10, vec![(Task { state: s, log: d as u64, depth: d }, fp)]);
        }
        assert_eq!(staging.spilled_segments(), 0, "no spilling before pressure");
        assert!(staging.spill_on(true));
        staging.spill_existing(0);
        assert!(staging.spilled_segments() > 0, "previously staged blocks must spill once pressure arrives");

        let (p, bucket) = staging.pop_next().expect("stratum 10 present");
        assert_eq!(p, 10);
        let mut prev = staging.queue.scratch();
        let mut spare = None;
        let mut read_back = Vec::new();
        for blk in bucket.succ_blocks {
            let mut r = staging.queue.reader(blk, &mut prev);
            r.load().unwrap();
            while let Some(t) = staging.queue.read(&mut r, &mut prev, &mut spare).unwrap() {
                read_back.push((t.state, t.log, t.depth));
            }
        }
        assert_eq!(read_back.len(), 1500);
        for (idx, (s, l, d)) in read_back.into_iter().enumerate() {
            let want = (idx + 1) as u32;
            assert_eq!((s, l, d), ((10, want), want as u64, want));
        }
    }

    // 2. Mixed-depth object compaction through staging, actual Frontier
    // installation, AND a subsequent level (both unencoded and default Auto
    // before compression starts).
    for format in [None, Some(StateFormat::Words(&WordPairCodec))] {
        let fr = Frontier::new(1, format, cfg, &spill).with_mixed_depth_objects();
        let mut w = fr.stratum_writer();
        for d in 1..=1500u32 {
            let s = (50u32, d);
            let fp = ((s.0 as u64) << 32 | s.1 as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            fr.push_stratum(&mut w, Task { state: s, log: d as u64, depth: d }, fp);
        }
        fr.install_stratum(&mut w);
        let (inst_blocks, inst_cap) = inspect_frontier_objects(&fr);
        assert!(inst_blocks <= 6, "1,500 mixed-depth tasks must pack into <= 6 frontier blocks, got {inst_blocks}");
        assert!(inst_cap <= 2048, "installed frontier capacity must stay compact, got {inst_cap}");

        // Expand into a subsequent level with mixed depths (d + 1) and verify
        // the next level stays equally compact and preserves exact depths.
        let mut local = fr.local(0, false);
        let mut seen_depths = Vec::with_capacity(1500);
        while let Some(t) = local.pop() {
            seen_depths.push(t.depth);
            let next_s = (50u32, t.state.1 + 10_000);
            local.push_new(Task { state: next_s, log: t.log, depth: t.depth + 1 }, t.log);
        }
        assert_eq!(seen_depths.len(), 1500);
        for (idx, d) in seen_depths.into_iter().enumerate() {
            assert_eq!(d, (idx + 1) as u32);
        }
        local.submit();
        fr.install();
        let (next_blocks, next_cap) = inspect_frontier_objects(&fr);
        assert!(next_blocks <= 6, "subsequent mixed-depth level must pack into <= 6 blocks, got {next_blocks}");
        assert!(next_cap <= 2048, "subsequent mixed-depth level capacity must stay compact, got {next_cap}");
    }
}

/// Round 1 Finding 1 & Finding 2 direct internal assertions:
/// - Multi-stratum Init peak occupancy is recorded accurately.
/// - Repeated cross-stratum fan-in beyond `STAGED_FILTER_SLOTS` commits
///   exactly one `TraceLog` entry per distinct state (zero duplicate log bloat).
#[test]
fn fan_in_commits_exact_trace_log_and_init_peak_is_recorded() {
    struct FanInModel {
        parents: u32,
        targets: u32,
        acts: Vec<String>,
    }
    impl ProgressMeasure<(u32, u32)> for FanInModel {
        fn progress(&self, s: &(u32, u32)) -> Result<u32, ModelError> {
            Ok(s.0)
        }
    }
    impl Model for FanInModel {
        type State = (u32, u32);
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut((u32, u32))) -> Result<(), ModelError> {
            out((0, 0));
            Ok(())
        }
        fn successors(&self, s: &(u32, u32), out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<(), ModelError> {
            if s.0 == 0 {
                if s.1 + 1 < self.parents && !out((0, s.1 + 1), 0) {
                    return Ok(());
                }
                for t in 0..self.targets {
                    if !out((1, t), 1) {
                        return Ok(());
                    }
                }
            }
            Ok(())
        }
        fn fingerprint(&self, s: &(u32, u32)) -> u64 {
            let v = ((s.0 as u64) << 32) | (s.1 as u64);
            let x = v.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0xBF58_476D_1CE4_E5B9);
            (x ^ (x >> 30)).wrapping_mul(0x94D0_49BB_1331_11EB) ^ 0xCAFE
        }
        fn check_invariants(&self, _s: &(u32, u32)) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &self.acts
        }
        fn render(&self, s: &(u32, u32)) -> String {
            format!("{s:?}")
        }
        fn caps(&self) -> Caps<'_, (u32, u32)> {
            Caps::default()
        }
        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<(u32, u32)>> {
            Some(self)
        }
    }

    let m = FanInModel { parents: 8, targets: 5_000, acts: vec!["Next".into(), "Fan".into()] };
    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
    let mut r = run::prepare(&m, &opts, &Start::Init, false, None, std::time::Instant::now());
    let mut seed = r.shared.frontier.local(0, r.archiving);
    let (init_logs, init_err) = run::init(&r.shared, &mut seed, &mut r.stats, Start::Init).unwrap();
    assert!(init_err.is_none());
    let outs = run::workers(&r, seed, init_logs);
    let log_entries: usize = outs.iter().map(|o| o.shard.log.len()).sum();
    assert_eq!(r.shared.total_distinct(), 5_008);
    assert_eq!(log_entries, 5_008, "duplicate cross-stratum fan-in must not inflate TraceLog");

    struct TwoInitStrata;
    impl ProgressMeasure<(u32, u32)> for TwoInitStrata {
        fn progress(&self, s: &(u32, u32)) -> Result<u32, ModelError> {
            Ok(s.0)
        }
    }
    impl Model for TwoInitStrata {
        type State = (u32, u32);
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut((u32, u32))) -> Result<(), ModelError> {
            for p in 0..2u32 {
                for i in 0..600u32 {
                    out((p, i));
                }
            }
            Ok(())
        }
        fn successors(&self, s: &(u32, u32), out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<(), ModelError> {
            out(*s, 0);
            Ok(())
        }
        fn fingerprint(&self, s: &(u32, u32)) -> u64 {
            ((s.0 as u64) << 32 | s.1 as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xABCD
        }
        fn check_invariants(&self, _s: &(u32, u32)) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, s: &(u32, u32)) -> String {
            format!("{s:?}")
        }
        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<(u32, u32)>> {
            Some(self)
        }
    }
    let tight = Options { workers: 1, check_deadlock: false, fp: crate::FpConfig::fixed(1024), ..Default::default() };
    let mut r2 = run::prepare(&TwoInitStrata, &tight, &Start::Init, false, None, std::time::Instant::now());
    let mut seed2 = r2.shared.frontier.local(0, r2.archiving);
    let (init_logs2, init_err2) = run::init(&r2.shared, &mut seed2, &mut r2.stats, Start::Init).unwrap();
    assert!(init_err2.is_none());
    let sl2 = r2.shared.sweepline.as_ref().unwrap();
    assert_eq!(sl2.peak_stratum_distinct(&r2.shared.seen), 600, "peak must record initial stratum occupancy");
    let _ = run::workers(&r2, seed2, init_logs2);
    let rep = explore(&TwoInitStrata, &tight);
    assert_eq!(rep.outcome, Outcome::Ok);
    assert_eq!(rep.stats.init_distinct, 1200);
    assert_eq!(rep.stats.distinct, 1200);
}

/// Round 2 Finding 1: 40,000 parents across earlier strata targeting a common
/// distant terminal stratum exceed `OUTDEGREE_MEM_CAP`, spilling `PendingOutdegree`
/// losslessly to disk while keeping resident entries strictly `<= OUTDEGREE_MEM_CAP`
/// and reproducing the exact non-sweepline outdegree histogram.
#[test]
fn many_parents_common_distant_target_bounds_outdegree_ram_and_matches_exact_hist() {
    struct DistantTargetModel {
        strata: u32,
        per_stratum: u32,
        with_pm: bool,
    }
    impl ProgressMeasure<(u32, u32)> for DistantTargetModel {
        fn progress(&self, s: &(u32, u32)) -> Result<u32, ModelError> {
            Ok(s.0)
        }
    }
    impl Model for DistantTargetModel {
        type State = (u32, u32);
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut((u32, u32))) -> Result<(), ModelError> {
            for p in 0..self.strata {
                for i in 0..self.per_stratum {
                    out((p, i));
                }
            }
            Ok(())
        }
        fn successors(&self, s: &(u32, u32), out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<(), ModelError> {
            if s.0 < self.strata {
                // Every parent emits an edge to a common distant terminal stratum 10:
                // even `i` maps to unique target `(10, s.0 * per_stratum + i)`,
                // odd `i` shares 5,000 targets (> 4,096 filter slots) so both
                // unique and duplicate fan-in parents enter `PendingOutdegree`.
                let target = if s.1.is_multiple_of(2) { (10, s.0 * self.per_stratum + s.1) } else { (10, 1_000_000 + (s.1 % 5_000)) };
                let _ = out(target, 0);
            }
            Ok(())
        }
        fn fingerprint(&self, s: &(u32, u32)) -> u64 {
            let v = ((s.0 as u64) << 32) | (s.1 as u64);
            let x = v.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0xBF58_476D_1CE4_E5B9);
            (x ^ (x >> 30)).wrapping_mul(0x94D0_49BB_1331_11EB) ^ 0xBEEF
        }
        fn check_invariants(&self, _s: &(u32, u32)) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, s: &(u32, u32)) -> String {
            format!("{s:?}")
        }
        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<(u32, u32)>> {
            self.with_pm.then_some(self)
        }
    }

    let dir = tlx_testkit::TempDir::new("sweepline-outdeg-spill");
    let spill = Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path("spill")), ..Default::default() });
    // 4 strata x 12,000 parents = 48,000 parents (> OUTDEGREE_MEM_CAP = 32,768)
    // all targeting distant stratum 10 (both unique and >4,096-slot fan-in).
    let m_sl = DistantTargetModel { strata: 4, per_stratum: 12_000, with_pm: true };
    let m_ref = DistantTargetModel { strata: 4, per_stratum: 12_000, with_pm: false };
    let opts = Options { workers: 1, check_deadlock: false, spill: spill.clone(), ..Default::default() };

    let mut r = run::prepare(&m_sl, &opts, &Start::Init, false, None, std::time::Instant::now());
    let mut seed = r.shared.frontier.local(0, r.archiving);
    let (init_logs, init_err) = run::init(&r.shared, &mut seed, &mut r.stats, Start::Init).unwrap();
    assert!(init_err.is_none());
    let outs = run::workers(&r, seed, init_logs);
    {
        let sl = r.shared.sweepline.as_ref().unwrap();
        let od = sl.outdegree.lock();
        assert!(od.did_spill(), "48,000 distant parents must spill PendingOutdegree to disk");
        assert!(od.peak_resident() <= OUTDEGREE_MEM_CAP, "resident parents exceeded cap: {}", od.peak_resident());
        assert!(od.spilled_records() >= OUTDEGREE_MEM_CAP as u64);
    }
    let (rep_sl, _) = crate::explore::finish::finalize(r, outs, false);
    let rep_ref = explore(&m_ref, &Options { workers: 1, check_deadlock: false, ..Default::default() });

    assert_eq!(rep_sl.outcome, Outcome::Ok);
    assert_eq!(rep_sl.stats.distinct, rep_ref.stats.distinct);
    assert_eq!(rep_sl.stats.outdegree.min, rep_ref.stats.outdegree.min);
    assert_eq!(rep_sl.stats.outdegree.max, rep_ref.stats.outdegree.max);
    assert_eq!(rep_sl.stats.outdegree.p95, rep_ref.stats.outdegree.p95);
    assert_eq!(rep_sl.stats.outdegree.mean, rep_ref.stats.outdegree.mean);

    // Also verify exact outdegree parity at 4 workers under tight `maxmem` pressure.
    let spill_4w = Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path("spill-4w")), ..Default::default() });
    let opts_4w = Options { workers: 4, check_deadlock: false, maxmem: 1 << 20, spill: spill_4w, ..Default::default() };
    let rep_4w = explore(&m_sl, &opts_4w);
    assert_eq!(rep_4w.outcome, Outcome::Ok);
    assert_eq!(rep_4w.stats.distinct, rep_ref.stats.distinct);
    assert_eq!(rep_4w.stats.outdegree.min, rep_ref.stats.outdegree.min);
    assert_eq!(rep_4w.stats.outdegree.max, rep_ref.stats.outdegree.max);
    assert_eq!(rep_4w.stats.outdegree.p95, rep_ref.stats.outdegree.p95);
    assert_eq!(rep_4w.stats.outdegree.mean, rep_ref.stats.outdegree.mean);
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct WideInitState {
    stratum: u32,
    node: u32,
    pad: [u64; 32],
}

impl WideInitState {
    fn new(stratum: u32, node: u32) -> Self {
        let mut pad = [0u64; 32];
        for (i, slot) in pad.iter_mut().enumerate() {
            *slot = ((stratum as u64) << 40) ^ ((node as u64) << 8) ^ (i as u64 * 0x9E37_79B9);
        }
        Self { stratum, node, pad }
    }
}

struct WideInitCodec;
impl StateCodec<WideInitState> for WideInitCodec {
    fn words(&self) -> usize {
        34
    }
    fn encode(&self, s: &WideInitState, out: &mut [u64]) -> u64 {
        out[0] = s.stratum as u64;
        out[1] = s.node as u64;
        out[2..34].copy_from_slice(&s.pad);
        ((s.stratum as u64) << 32 | s.node as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234
    }
    fn decode(&self, w: &[u64], _depth: u32, _fp: u64) -> WideInitState {
        let mut pad = [0u64; 32];
        pad.copy_from_slice(&w[2..34]);
        WideInitState { stratum: w[0] as u32, node: w[1] as u32, pad }
    }
}

/// Round 2 Finding 2: wide multi-stratum Init deduplicates each higher stratum
/// while streaming sealed output segments directly through `StorePool` (never
/// rematerializing the whole stratum in RAM) and runs periodic `init_relieve`.
#[test]
fn wide_multi_stratum_init_streams_dedup_without_rematerializing_stratum() {
    struct WideInitModel {
        strata: u32,
        per_stratum: u32,
    }
    impl ProgressMeasure<WideInitState> for WideInitModel {
        fn progress(&self, s: &WideInitState) -> Result<u32, ModelError> {
            Ok(s.stratum)
        }
    }
    impl Model for WideInitModel {
        type State = WideInitState;
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(WideInitState)) -> Result<(), ModelError> {
            for p in 0..self.strata {
                for i in 0..self.per_stratum {
                    out(WideInitState::new(p, i));
                }
                // Emit duplicates well past the 4,096-slot filter to exercise dedup.
                for i in 0..500u32 {
                    out(WideInitState::new(p, i));
                }
            }
            Ok(())
        }
        fn successors(&self, _s: &WideInitState, _out: &mut dyn FnMut(WideInitState, u32) -> bool) -> Result<(), ModelError> {
            Ok(())
        }
        fn fingerprint(&self, s: &WideInitState) -> u64 {
            ((s.stratum as u64) << 32 | s.node as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234
        }
        fn check_invariants(&self, _s: &WideInitState) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, s: &WideInitState) -> String {
            format!("({}, {})", s.stratum, s.node)
        }
        fn caps(&self) -> Caps<'_, WideInitState> {
            static CODEC: WideInitCodec = WideInitCodec;
            Caps { format: Some(StateFormat::Words(&CODEC)), ..Caps::default() }
        }
        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<WideInitState>> {
            Some(self)
        }
    }

    let dir = tlx_testkit::TempDir::new("sweepline-wide-init");
    let spill = Spill::new(SpillConfig { mode: SpillMode::Always, dir: Some(dir.child_path("spill")), ..Default::default() });
    let m = WideInitModel { strata: 2, per_stratum: 2_500 };
    let opts = Options {
        workers: 1,
        check_deadlock: false,
        queue: Config { seg_bytes: 8192, ..Default::default() },
        spill: spill.clone(),
        ..Default::default()
    };
    let mut r = run::prepare(&m, &opts, &Start::Init, false, None, std::time::Instant::now());
    let mut seed = r.shared.frontier.local(0, r.archiving);
    let (init_logs, init_err) = run::init(&r.shared, &mut seed, &mut r.stats, Start::Init).unwrap();
    assert!(init_err.is_none());
    {
        let sl = r.shared.sweepline.as_ref().unwrap();
        assert!(
            sl.staging.spilled_segments() > 50,
            "higher Init stratum must stream sealed dedup segments to disk, got {} spilled",
            sl.staging.spilled_segments()
        );
        assert_eq!(
            sl.staging.resident_encoded_segments(),
            0,
            "deduplicated higher Init stratum must leave 0 encoded segments pinned in RAM under spilling"
        );
        assert_eq!(sl.peak_stratum_distinct(&r.shared.seen), 2_500);
    }
    let outs = run::workers(&r, seed, init_logs);
    let (rep, _) = crate::explore::finish::finalize(r, outs, false);
    assert_eq!(rep.outcome, Outcome::Ok);
    assert_eq!(rep.stats.init_distinct, 5_000);
    assert_eq!(rep.stats.distinct, 5_000);

    // Also exercise `SpillMode::Auto` with a memory budget (1 MiB) strictly
    // smaller than the wide multi-stratum Init (~10.9 MiB raw across 2 strata
    // x 20,000 states > INIT_TICK = 16,384 per stratum) so periodic
    // `init_relieve` drives spilling during `admit_init`, higher-stratum dedup,
    // and minimum-stratum loading.
    let spill_auto = Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path("spill-auto")), ..Default::default() });
    let m_big = WideInitModel { strata: 2, per_stratum: 20_000 };
    let opts_budget = Options {
        workers: 1,
        check_deadlock: false,
        maxmem: 1 << 20,
        queue: Config { seg_bytes: 8192, ..Default::default() },
        spill: spill_auto,
        ..Default::default()
    };
    let mut r_b = run::prepare(&m_big, &opts_budget, &Start::Init, false, None, std::time::Instant::now());
    let mut seed_b = r_b.shared.frontier.local(0, r_b.archiving);
    let (init_logs_b, init_err_b) = run::init(&r_b.shared, &mut seed_b, &mut r_b.stats, Start::Init).unwrap();
    assert!(init_err_b.is_none());
    {
        let sl_b = r_b.shared.sweepline.as_ref().unwrap();
        assert!(sl_b.staging.spilled_segments() > 0, "budget pressure during wide multi-stratum Init must trigger staging spill");
        assert!(
            sl_b.staging.resident_encoded_segments() <= 4,
            "streaming Init dedup must bound resident encoded segments under maxmem, got {}",
            sl_b.staging.resident_encoded_segments()
        );
    }
    let outs_b = run::workers(&r_b, seed_b, init_logs_b);
    let (rep_b, _) = crate::explore::finish::finalize(r_b, outs_b, false);
    assert_eq!(rep_b.outcome, Outcome::Ok);
    assert_eq!(rep_b.stats.init_distinct, 40_000);
    assert_eq!(rep_b.stats.distinct, 40_000);
}

/// Round 2 Finding 4: a 1,200-step chain (`> 1024` soft `RLIMIT_NOFILE`)
/// spilling segments on every step to a long-lived final stratum creates > 1,100
/// distinct generational `BlockStore` files while keeping open file descriptors
/// strictly bounded (`<= 32`).
#[test]
fn long_lived_far_bucket_bounds_open_store_fds() {
    struct LongChainFarBucket {
        steps: u32,
        fan: u32,
    }
    impl ProgressMeasure<WideInitState> for LongChainFarBucket {
        fn progress(&self, s: &WideInitState) -> Result<u32, ModelError> {
            Ok(s.stratum)
        }
    }
    impl Model for LongChainFarBucket {
        type State = WideInitState;
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(WideInitState)) -> Result<(), ModelError> {
            out(WideInitState::new(0, 0));
            Ok(())
        }
        fn successors(&self, s: &WideInitState, out: &mut dyn FnMut(WideInitState, u32) -> bool) -> Result<(), ModelError> {
            if s.stratum < self.steps {
                if !out(WideInitState::new(s.stratum + 1, 0), 0) {
                    return Ok(());
                }
                // Emit `fan` wide states to the final stratum `steps`, ensuring
                // each step seals and spills at least one segment into a fresh
                // `far` generation pinned until stratum `steps` drains.
                for k in 0..self.fan {
                    if !out(WideInitState::new(self.steps, s.stratum * self.fan + k + 1), 1) {
                        return Ok(());
                    }
                }
            }
            Ok(())
        }
        fn fingerprint(&self, s: &WideInitState) -> u64 {
            ((s.stratum as u64) << 32 | s.node as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x5678
        }
        fn check_invariants(&self, _s: &WideInitState) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, s: &WideInitState) -> String {
            format!("({}, {})", s.stratum, s.node)
        }
        fn caps(&self) -> Caps<'_, WideInitState> {
            static CODEC: WideInitCodec = WideInitCodec;
            Caps { format: Some(StateFormat::Words(&CODEC)), ..Caps::default() }
        }
        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<WideInitState>> {
            Some(self)
        }
    }

    let dir = tlx_testkit::TempDir::new("sweepline-fd-bound");
    let spill = Spill::new(SpillConfig { mode: SpillMode::Always, dir: Some(dir.child_path("spill")), ..Default::default() });
    // 1,200 steps x 4 wide states (~1.1 KiB) with `seg_bytes = 512` forces
    // > 1,200 distinct generational spill files live simultaneously on the far bucket.
    let m = LongChainFarBucket { steps: 1_200, fan: 4 };
    let opts = Options {
        workers: 1,
        check_deadlock: false,
        queue: Config { seg_bytes: 512, ..Default::default() },
        spill: spill.clone(),
        ..Default::default()
    };
    let rep = explore(&m, &opts);
    assert_eq!(rep.outcome, Outcome::Ok);
    // Stratum 0..1200 each have node 0 (1,201 states) + 1,200 * 4 far nodes.
    assert_eq!(rep.stats.distinct, 1_201 + 1_200 * 4);
    assert!(spill.stores_created() > 1_100, "test must create > 1,100 generational spill stores, created {}", spill.stores_created());
    assert!(
        spill.peak_open_store_fds() <= 32,
        "open BlockStore FDs must stay bounded independently of generation count, peak was {}",
        spill.peak_open_store_fds()
    );
    assert_eq!(spill.open_store_fds(), 0, "all spill store FDs must close on cleanup");
}

/// Round 3 [P0]: draining a large future stratum under tight `-maxmem`
/// pressure triggers `insert_exclusive -> grow_seen -> spill_frontier ->
/// spill_outdegree`. Releasing `self.outdegree` around `insert_exclusive`
/// prevents self-deadlock at both 1 and 4 workers.
#[test]
fn stratum_drain_under_memory_pressure_does_not_deadlock() {
    struct WideFanOutModel {
        targets: u32,
    }
    impl ProgressMeasure<(u32, u32)> for WideFanOutModel {
        fn progress(&self, s: &(u32, u32)) -> Result<u32, ModelError> {
            Ok(s.0)
        }
    }
    impl Model for WideFanOutModel {
        type State = (u32, u32);
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut((u32, u32))) -> Result<(), ModelError> {
            out((0, 0));
            Ok(())
        }
        fn successors(&self, s: &(u32, u32), out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<(), ModelError> {
            if s.0 == 0 {
                for t in 0..self.targets {
                    if !out((1, t), 0) {
                        return Ok(());
                    }
                }
            }
            Ok(())
        }
        fn fingerprint(&self, s: &(u32, u32)) -> u64 {
            let v = ((s.0 as u64) << 32) | (s.1 as u64);
            let x = v.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0xBF58_476D_1CE4_E5B9);
            (x ^ (x >> 30)).wrapping_mul(0x94D0_49BB_1331_11EB) ^ 0xDEAD
        }
        fn check_invariants(&self, _s: &(u32, u32)) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, s: &(u32, u32)) -> String {
            format!("{s:?}")
        }
        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<(u32, u32)>> {
            Some(self)
        }
    }

    let dir = tlx_testkit::TempDir::new("sweepline-drain-pressure");
    let m = WideFanOutModel { targets: 110_000 };
    for workers in [1, 4] {
        let spill =
            Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path(&format!("spill-{workers}"))), ..Default::default() });
        let opts = Options { workers, check_deadlock: false, maxmem: 1 << 20, spill, ..Default::default() };
        let rep = explore(&m, &opts);
        assert_eq!(rep.outcome, Outcome::Ok, "workers={workers}");
        assert_eq!(rep.stats.distinct, 110_001, "workers={workers}");
        assert_eq!(rep.stats.outdegree.max, 31, "workers={workers}");
    }
}

/// Round 3 [P1] #2: under `SpillMode::Off`, reaching `OUTDEGREE_MEM_CAP`
/// (32,768 pending parents) preserves exact deferred parent credits in memory
/// instead of prematurely committing partial zeros.
#[test]
fn spill_off_at_outdegree_cap_preserves_exact_credits() {
    struct CapParentsModel {
        parents: u32,
        with_pm: bool,
    }
    impl ProgressMeasure<(u32, u32)> for CapParentsModel {
        fn progress(&self, s: &(u32, u32)) -> Result<u32, ModelError> {
            Ok(s.0)
        }
    }
    impl Model for CapParentsModel {
        type State = (u32, u32);
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut((u32, u32))) -> Result<(), ModelError> {
            for i in 0..self.parents {
                out((0, i));
            }
            Ok(())
        }
        fn successors(&self, s: &(u32, u32), out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<(), ModelError> {
            if s.0 == 0 {
                let _ = out((1, s.1), 0);
            } else {
                let _ = out(*s, 0);
            }
            Ok(())
        }
        fn fingerprint(&self, s: &(u32, u32)) -> u64 {
            let v = ((s.0 as u64) << 32) | (s.1 as u64);
            let x = v.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0xBF58_476D_1CE4_E5B9);
            (x ^ (x >> 30)).wrapping_mul(0x94D0_49BB_1331_11EB) ^ 0xFACE
        }
        fn check_invariants(&self, _s: &(u32, u32)) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, s: &(u32, u32)) -> String {
            format!("{s:?}")
        }
        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<(u32, u32)>> {
            self.with_pm.then_some(self)
        }
    }

    let n = OUTDEGREE_MEM_CAP as u32;
    let m_sl = CapParentsModel { parents: n, with_pm: true };
    let m_ref = CapParentsModel { parents: n, with_pm: false };
    let spill_off = || Spill::new(SpillConfig { mode: SpillMode::Off, ..Default::default() });
    let rep_ref = explore(&m_ref, &Options { workers: 1, check_deadlock: false, spill: spill_off(), ..Default::default() });
    for workers in [1, 4] {
        let opts = Options { workers, check_deadlock: false, spill: spill_off(), ..Default::default() };
        let rep = explore(&m_sl, &opts);
        assert_eq!(rep.outcome, Outcome::Ok, "workers={workers}");
        assert_eq!(rep.stats.distinct, 2 * n as u64, "workers={workers}");
        assert_eq!(rep.stats.outdegree.min, rep_ref.stats.outdegree.min, "workers={workers}");
        assert_eq!(rep.stats.outdegree.max, 1, "SpillMode::Off must preserve exact max outdegree=1, workers={workers}");
        assert_eq!(rep.stats.outdegree.p95, 1, "SpillMode::Off must preserve exact p95 outdegree=1, workers={workers}");
        assert_eq!(rep.stats.outdegree.mean, rep_ref.stats.outdegree.mean, "workers={workers}");
    }
}

/// Round 3 [P1] #3: external K-way sort-merge reconciliation in `PendingOutdegree`
/// keeps resident entries `<= OUTDEGREE_MEM_CAP`, merge heap `O(log N)`, live
/// run metadata `O(log N)` (zero `BlockRef` indexes), and open FDs `<= 32`
/// through `finish()` even with 100,000 spilled parents (> 3x cap in one merge).
#[test]
fn pending_outdegree_kway_merge_bounds_memory_through_finish() {
    let dir = tlx_testkit::TempDir::new("sweepline-outdeg-kway");
    let spill = Spill::new(SpillConfig { mode: SpillMode::Auto, dir: Some(dir.child_path("spill")), ..Default::default() });
    let mut od = super::staging::PendingOutdegree::new(&spill);

    let total_parents = 100_000u64;
    let mut expected = OutdegreeHist::new();
    // Register 100,000 parents in batches (exceeding OUTDEGREE_MEM_CAP = 32,768
    // multiple times) with intra_admitted = (p % 3) and exact pending = (p % 4) + 1.
    let mut batch = Vec::with_capacity(1024);
    for p in 1..=total_parents {
        let intra = (p % 3) as u32;
        let pending = (p % 4 + 1) as u32;
        batch.push((p, intra, pending));
        if batch.len() == 1024 {
            od.register_batch(std::mem::take(&mut batch));
        }
    }
    if !batch.is_empty() {
        od.register_batch(batch);
    }

    // Resolve out-of-order: each parent `p` gets `(p % 4)` admitted children
    // plus one duplicate discard (`false`).
    let mut resolved = Vec::with_capacity(1024);
    for p in (1..=total_parents).rev() {
        let extra = p % 4;
        for _ in 0..extra {
            resolved.push((p, true));
        }
        resolved.push((p, false));
        expected.add((p % 3) + extra);
        if resolved.len() >= 1024 {
            od.resolve_batch(&mut resolved);
        }
    }
    if !resolved.is_empty() {
        od.resolve_batch(&mut resolved);
    }

    let got = od.finish();
    assert!(od.did_spill(), "100,000 parents must spill sorted runs to disk");
    assert!(od.peak_resident() <= OUTDEGREE_MEM_CAP, "resident entries exceeded cap: {}", od.peak_resident());
    assert!(od.peak_merge_heap() <= 32, "K-way merge heap must stay O(log N), got {}", od.peak_merge_heap());
    assert!(od.peak_live_runs() <= 32, "live sorted runs must stay bounded by compaction, got {}", od.peak_live_runs());
    assert!(spill.peak_open_store_fds() <= 32, "open FDs must stay <= 32, got {}", spill.peak_open_store_fds());
    assert_eq!(spill.open_store_fds(), 0, "all spill run FDs must close after finish()");

    let got_sum = got.summary();
    let exp_sum = expected.summary();
    assert_eq!((got_sum.min, got_sum.max, got_sum.mean, got_sum.p95), (exp_sum.min, exp_sum.max, exp_sum.mean, exp_sum.p95));
}

#[test]
fn future_stratum_violation_counts_violating_distinct_state() {
    struct ChainViolation {
        with_measure: bool,
        limit: u32,
        invs: Vec<String>,
        acts: Vec<String>,
    }
    impl ProgressMeasure<u32> for ChainViolation {
        fn progress(&self, s: &u32) -> Result<u32, ModelError> {
            Ok(*s)
        }
    }
    impl Model for ChainViolation {
        type State = u32;
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
            out(0);
            Ok(())
        }
        fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
            if *s <= self.limit {
                out(*s + 1, 0);
            }
            Ok(())
        }
        fn fingerprint(&self, s: &u32) -> u64 {
            (*s as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xBEEF
        }
        fn check_invariants(&self, s: &u32) -> Result<Option<usize>, ModelError> {
            Ok((*s >= self.limit).then_some(0))
        }
        fn invariant_names(&self) -> &[String] {
            &self.invs
        }
        fn action_names(&self) -> &[String] {
            &self.acts
        }
        fn render(&self, s: &u32) -> String {
            format!("x = {s}")
        }
        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<u32>> {
            self.with_measure.then_some(self as &dyn ProgressMeasure<u32>)
        }
    }

    let invs = vec!["Inv".into()];
    let acts = vec!["Step".into()];
    let bfs_m = ChainViolation { with_measure: false, limit: 5, invs: invs.clone(), acts: acts.clone() };
    let sl_m = ChainViolation { with_measure: true, limit: 5, invs, acts };
    for workers in [1, 4] {
        let opts = Options { workers, check_deadlock: false, ..Default::default() };
        let bfs = explore(&bfs_m, &opts);
        let sl = explore(&sl_m, &opts);
        assert_eq!(sl.outcome, Outcome::InvariantViolated("Inv".into()), "workers={workers}");
        assert_eq!(sl.outcome, bfs.outcome, "workers={workers}");
        assert_eq!(sl.stats.distinct, 6, "workers={workers}");
        assert_eq!(sl.stats.distinct, bfs.stats.distinct, "workers={workers}");
        assert_eq!(sl.stats.depth, bfs.stats.depth, "workers={workers}");
        assert_eq!(sl.stats.generated, bfs.stats.generated, "workers={workers}");
        assert_eq!(sl.trace.len(), bfs.trace.len(), "workers={workers}");
    }
}
