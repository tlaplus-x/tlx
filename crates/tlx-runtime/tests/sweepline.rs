//! Integration tests for zero-regress sweep-line frontier stratification,
//! stratum-evictable `FpSet`, counterexample trace reconstruction across
//! evicted strata, `StoreGc` reclamation, and fail-closed regress detection.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use parking_lot::Mutex;
use tlx_runtime::io::{Spill, SpillConfig, SpillMode};
use tlx_runtime::{
    explore, Caps, FpConfig, GcResult, Model, ModelError, Options, Outcome, Persist, ProgressMeasure, StateCodec, StateFormat, StoreGc,
    TraceStep,
};

/// State `(stratum, node)` for synthetic stratified graphs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct SState {
    stratum: u32,
    node: u32,
}

fn hash_state(s: &SState) -> u64 {
    let v = ((s.stratum as u64) << 32) | (s.node as u64);
    let x = v.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0xBF58_476D_1CE4_E5B9);
    (x ^ (x >> 30)).wrapping_mul(0x94D0_49BB_1331_11EB) ^ 0x1234_5678
}

/// Format mode for testing `StateFormat::Words`, `StateFormat::Bytes`, and unencoded models.
#[derive(Clone, Copy, Debug)]
enum FormatKind {
    Unencoded,
    Words,
    Bytes,
}

struct SStateCodec;

impl StateCodec<SState> for SStateCodec {
    fn words(&self) -> usize {
        2
    }

    fn encode(&self, s: &SState, out: &mut [u64]) -> u64 {
        out[0] = s.stratum as u64;
        out[1] = s.node as u64;
        hash_state(s)
    }

    fn decode(&self, w: &[u64], _depth: u32, _fp: u64) -> SState {
        SState { stratum: w[0] as u32, node: w[1] as u32 }
    }
}

struct SStatePersist;

impl Persist<SState> for SStatePersist {
    fn write_state(&self, s: &SState, out: &mut Vec<u8>) -> Result<(), String> {
        out.extend_from_slice(&s.stratum.to_le_bytes());
        out.extend_from_slice(&s.node.to_le_bytes());
        Ok(())
    }

    fn read_state(&self, b: &[u8], _depth: u32, _fp: u64) -> Result<SState, String> {
        if b.len() != 8 {
            return Err(format!("bad SState bytes len {}", b.len()));
        }
        let stratum = u32::from_le_bytes(b[0..4].try_into().unwrap());
        let node = u32::from_le_bytes(b[4..8].try_into().unwrap());
        Ok(SState { stratum, node })
    }
}

/// Configurable synthetic multi-stratum model exercising:
/// - cyclic intra-stratum components + stuttering self-loops,
/// - diamond cross-stratum fan-in (`0 -> 3`, `1 -> 3`, `2 -> 3`, plus `p -> p + 1`),
/// - constrained (rejected) states (`node >= width`),
/// - multi-stratum initial states,
/// - optional invariant, action-property, deadlock, and regress fault injection,
/// - selectable `StateFormat` (`Unencoded`, `Words`, `Bytes`) and `can_pipeline`.
struct StratifiedModel {
    strata: u32,
    width: u32,
    init: Vec<SState>,
    use_progress: bool,
    format: FormatKind,
    can_pipeline: bool,
    /// Optional invariant violation at `(stratum, node)`.
    bad_inv: Option<SState>,
    /// Optional action property violation on transition `(from, to)`.
    bad_action: Option<(SState, SState)>,
    /// Optional deadlock state (emits zero successors).
    deadlock_at: Option<SState>,
    /// Optional regress edge `(from, to)` where `to.stratum < from.stratum`.
    regress_edge: Option<(SState, SState)>,
    /// Whether to emit a constraint-rejected regress successor (`node == width`)
    /// which must NOT trigger a regress error because it is not admitted.
    rejected_regress: bool,
    /// Emit diamond skip edges (`0 -> 3`, `1 -> 3`, `p -> p + 2`).
    diamonds: bool,
    inv_names: Vec<String>,
    aprop_names: Vec<String>,
    act_names: Vec<String>,
}

impl StratifiedModel {
    fn base(strata: u32, width: u32, use_progress: bool) -> Self {
        Self {
            strata,
            width,
            init: vec![SState { stratum: 0, node: 0 }],
            use_progress,
            format: FormatKind::Unencoded,
            can_pipeline: false,
            bad_inv: None,
            bad_action: None,
            deadlock_at: None,
            regress_edge: None,
            rejected_regress: false,
            diamonds: true,
            inv_names: vec!["Safe".into()],
            aprop_names: vec!["GoodStep".into()],
            act_names: vec!["Cycle".into(), "Stutter".into(), "Advance".into(), "Jump".into()],
        }
    }
}

impl ProgressMeasure<SState> for StratifiedModel {
    fn progress(&self, s: &SState) -> Result<u32, ModelError> {
        Ok(s.stratum)
    }
}

impl Model for StratifiedModel {
    type State = SState;

    fn init_states(&self, out: &mut dyn FnMut(SState)) -> Result<(), ModelError> {
        for &s in &self.init {
            out(s);
        }
        Ok(())
    }

    fn successors(&self, s: &SState, out: &mut dyn FnMut(SState, u32) -> bool) -> Result<(), ModelError> {
        if self.deadlock_at == Some(*s) {
            return Ok(());
        }
        if let Some((from, to)) = self.regress_edge {
            if *s == from && !out(to, 3) {
                return Ok(());
            }
        }
        if self.rejected_regress && s.stratum > 0 && s.node == 0 {
            // Constraint-rejected state (`node == self.width`) with lower stratum.
            if !out(SState { stratum: s.stratum - 1, node: self.width }, 3) {
                return Ok(());
            }
        }
        // Intra-stratum cycle: node -> (node + 1) % width
        let next_node = (s.node + 1) % self.width;
        if !out(SState { stratum: s.stratum, node: next_node }, 0) {
            return Ok(());
        }
        // Intra-stratum stuttering self-loop
        if !out(*s, 1) {
            return Ok(());
        }
        // Constraint-rejected intra-stratum state (`node == self.width`)
        if s.node == 0 && !out(SState { stratum: s.stratum, node: self.width }, 0) {
            return Ok(());
        }
        // Forward cross-stratum edge: stratum -> stratum + 1
        if s.stratum + 1 < self.strata {
            let target = SState { stratum: s.stratum + 1, node: s.node % 3 };
            if !out(target, 2) {
                return Ok(());
            }
            // Constraint-rejected forward cross-stratum state
            if s.node == 0 && !out(SState { stratum: s.stratum + 1, node: self.width }, 2) {
                return Ok(());
            }
        }
        // Diamond fan-in edges: stratum 0 -> 3 and stratum 1 -> 3 (and general p -> p + 2)
        if self.diamonds {
            if (s.stratum == 0 || s.stratum == 1) && self.strata > 3 && s.node < 4 && !out(SState { stratum: 3, node: s.node % 2 }, 3) {
                return Ok(());
            }
            if s.stratum + 2 < self.strata && s.node.is_multiple_of(5) && !out(SState { stratum: s.stratum + 2, node: 0 }, 3) {
                return Ok(());
            }
        }
        Ok(())
    }

    fn can_pipeline_successors(&self) -> bool {
        self.can_pipeline
    }

    fn fingerprint(&self, s: &SState) -> u64 {
        hash_state(s)
    }

    fn coarse_fingerprint(&self) -> bool {
        false
    }

    fn check_invariants(&self, s: &SState) -> Result<Option<usize>, ModelError> {
        Ok(if self.bad_inv == Some(*s) { Some(0) } else { None })
    }

    fn check_init_property(&self, _s: &SState) -> Result<Option<String>, ModelError> {
        Ok(None)
    }

    fn constraint(&self, s: &SState) -> Result<bool, ModelError> {
        Ok(s.node < self.width)
    }

    fn action_constraint(&self, _s: &SState, _t: &SState) -> Result<bool, ModelError> {
        Ok(true)
    }

    fn check_transition(&self, s: &SState, t: &SState) -> Result<Option<usize>, ModelError> {
        Ok(if self.bad_action == Some((*s, *t)) { Some(0) } else { None })
    }

    fn action_property_names(&self) -> &[String] {
        if self.bad_action.is_some() {
            &self.aprop_names
        } else {
            &[]
        }
    }

    fn extra_generated(&self) -> u64 {
        0
    }

    fn stop_requested(&self) -> bool {
        false
    }

    fn caps(&self) -> Caps<'_, SState> {
        static CODEC: SStateCodec = SStateCodec;
        static PERSIST: SStatePersist = SStatePersist;
        let format = match self.format {
            FormatKind::Unencoded => None,
            FormatKind::Words => Some(StateFormat::Words(&CODEC)),
            FormatKind::Bytes => Some(StateFormat::Bytes(&PERSIST)),
        };
        Caps { format, ..Caps::default() }
    }

    fn progress_measure(&self) -> Option<&dyn ProgressMeasure<SState>> {
        self.use_progress.then_some(self as &dyn ProgressMeasure<SState>)
    }

    fn invariant_names(&self) -> &[String] {
        &self.inv_names
    }

    fn action_names(&self) -> &[String] {
        &self.act_names
    }

    fn render(&self, s: &SState) -> String {
        format!("/\\ stratum = {}\n/\\ node = {}", s.stratum, s.node)
    }
}

/// Verify that `trace` starts at a valid initial state, takes valid concrete
/// transitions of `model`, and ends at `expected_last`.
fn assert_valid_trace(model: &StratifiedModel, trace: &[TraceStep<SState>], expected_last: SState) {
    assert!(!trace.is_empty(), "expected non-empty counterexample trace");
    assert_eq!(trace[0].action, None, "initial step must have action None");
    assert!(model.init.contains(&trace[0].state), "trace[0] = {:?} is not an initial state", trace[0].state);
    assert_eq!(trace.last().unwrap().state, expected_last, "trace must end at offending state");
    for pair in trace.windows(2) {
        let from = pair[0].state;
        let to = pair[1].state;
        let act = pair[1].action.expect("non-initial trace step must carry an action");
        let mut found = false;
        model
            .successors(&from, &mut |succ, a| {
                if succ == to && a == act {
                    found = true;
                    return false;
                }
                true
            })
            .unwrap();
        assert!(found, "invalid concrete trace edge {:?} --({})--> {:?}", from, act, to);
    }
}

/// Test 1: Exactness & multi-worker parity (1w vs 4w), multi-stratum Init,
/// diamond cross-stratum fan-in (`0 -> 3`, `1 -> 3`), stuttering loops,
/// constrained states, pipelined mode, AND hard proof that live `FpSet`
/// occupancy never exceeds `max_p |S_{Ψ = p}|`.
#[test]
fn exactness_multi_worker_parity_and_bounded_fpset_occupancy() {
    // 1a. Multi-stratum DAG + intra-stratum cycles + stuttering + diamonds +
    // constrained states + multi-stratum Init (including overlap between Init
    // at stratum 2 and transitions 0 -> 2 / 1 -> 2).
    for can_pipeline in [false, true] {
        let mut bfs_model = StratifiedModel::base(6, 25, false);
        bfs_model.init = vec![SState { stratum: 0, node: 0 }, SState { stratum: 2, node: 0 }, SState { stratum: 2, node: 7 }];
        bfs_model.can_pipeline = can_pipeline;
        bfs_model.rejected_regress = true;

        let bfs = explore(&bfs_model, &Options { workers: 1, check_deadlock: true, ..Default::default() });
        assert_eq!(bfs.outcome, Outcome::Ok);
        assert_eq!(bfs.stats.distinct, 6 * 25);

        let mut sl_model = StratifiedModel::base(6, 25, true);
        sl_model.init = bfs_model.init.clone();
        sl_model.can_pipeline = can_pipeline;
        sl_model.rejected_regress = true;

        for workers in [1, 4] {
            let sl = explore(&sl_model, &Options { workers, check_deadlock: true, ..Default::default() });
            assert_eq!(sl.outcome, bfs.outcome, "workers={workers}, pipeline={can_pipeline}");
            assert_eq!(sl.stats.distinct, bfs.stats.distinct, "workers={workers}, pipeline={can_pipeline}");
            assert_eq!(sl.stats.generated, bfs.stats.generated, "workers={workers}, pipeline={can_pipeline}");
            assert_eq!(sl.stats.left, 0, "workers={workers}, pipeline={can_pipeline}");
        }
    }

    // 1b. Hard black-box proof that `FpSet` live occupancy never exceeds
    // `max_p |S_{Ψ = p}|`:
    // 12 strata * 200 distinct states/stratum = 2,400 total distinct states,
    // while `FpConfig::fixed(1024)` has hard capacity 921 (< 2,400, > 200).
    let tight_fp = FpConfig::fixed(1024);
    let bfs_large = StratifiedModel::base(12, 200, false);
    let bfs_res = explore(&bfs_large, &Options { workers: 1, check_deadlock: false, fp: tight_fp, ..Default::default() });
    assert!(
        matches!(bfs_res.outcome, Outcome::FpSetFull { .. }),
        "standard BFS must overflow fixed 1024-slot FpSet, got {:?}",
        bfs_res.outcome
    );

    let sl_large = StratifiedModel::base(12, 200, true);
    for workers in [1, 4] {
        let sl_res = explore(&sl_large, &Options { workers, check_deadlock: false, fp: tight_fp, ..Default::default() });
        assert_eq!(sl_res.outcome, Outcome::Ok, "sweep-line must fit within single-stratum FpSet (workers={workers})");
        assert_eq!(sl_res.stats.distinct, 12 * 200, "exact total distinct across all evicted strata (workers={workers})");
        assert_eq!(sl_res.stats.left, 0);
    }
}

/// Test 2: Counterexample trace reconstruction (`CEX`) across evicted strata
/// (`p = 5` after `0..=4` have been evicted from a tight `FpSet`), covering
/// invariant violations (cross-stratum and intra-stratum), action-property
/// violations, and deadlocks across `StateFormat::Words`, `StateFormat::Bytes`,
/// and unencoded models — both in memory and under `SpillMode::Always`.
#[test]
fn counterexample_trace_across_evicted_strata_all_formats() {
    // 6 strata * 220 states = 1,320 total; strata 0..=4 alone have 1,100 > 921
    // capacity of `FpConfig::fixed(1024)`, proving strata 0..=4 are evicted
    // before stratum 5 is explored.
    let tight_fp = FpConfig::fixed(1024);
    let dir = tlx_testkit::TempDir::new("sweepline-cex");

    for format in [FormatKind::Unencoded, FormatKind::Words, FormatKind::Bytes] {
        for spill_always in [false, true] {
            let spill = if spill_always {
                Spill::new(SpillConfig { mode: SpillMode::Always, dir: Some(dir.child_path("spill")), ..Default::default() })
            } else {
                Spill::default()
            };
            for workers in [1, 4] {
                let opts = Options { workers, check_deadlock: true, fp: tight_fp, spill: spill.clone(), ..Default::default() };

                // 2a. Intra-stratum invariant violation at stratum 5 (`node = 15`,
                // reachable only after entering stratum 5 and stepping inside it).
                let mut m_inv = StratifiedModel::base(6, 220, true);
                m_inv.format = format;
                m_inv.bad_inv = Some(SState { stratum: 5, node: 15 });
                let r_inv = explore(&m_inv, &opts);
                assert_eq!(
                    r_inv.outcome,
                    Outcome::InvariantViolated("Safe".into()),
                    "format={format:?} spill={spill_always} workers={workers}"
                );
                assert_valid_trace(&m_inv, &r_inv.trace, SState { stratum: 5, node: 15 });

                // 2b. Cross-stratum invariant violation on edge `4 -> 5`.
                let mut m_cross = StratifiedModel::base(6, 220, true);
                m_cross.format = format;
                m_cross.bad_inv = Some(SState { stratum: 5, node: 0 });
                let r_cross = explore(&m_cross, &opts);
                assert_eq!(
                    r_cross.outcome,
                    Outcome::InvariantViolated("Safe".into()),
                    "format={format:?} spill={spill_always} workers={workers}"
                );
                assert_valid_trace(&m_cross, &r_cross.trace, SState { stratum: 5, node: 0 });

                // 2c. Action-property violation inside stratum 5.
                let from = SState { stratum: 5, node: 10 };
                let to = SState { stratum: 5, node: 11 };
                let mut m_act = StratifiedModel::base(6, 220, true);
                m_act.format = format;
                m_act.bad_action = Some((from, to));
                let r_act = explore(&m_act, &opts);
                assert_eq!(
                    r_act.outcome,
                    Outcome::ActionPropertyViolated("GoodStep".into()),
                    "format={format:?} spill={spill_always} workers={workers}"
                );
                assert_valid_trace(&m_act, &r_act.trace, to);
                assert_eq!(r_act.trace[r_act.trace.len() - 2].state, from);

                // 2d. Deadlock at stratum 5.
                let dl = SState { stratum: 5, node: 20 };
                let mut m_dl = StratifiedModel::base(6, 220, true);
                m_dl.format = format;
                m_dl.deadlock_at = Some(dl);
                let r_dl = explore(&m_dl, &opts);
                assert_eq!(r_dl.outcome, Outcome::Deadlock, "format={format:?} spill={spill_always} workers={workers}");
                assert_valid_trace(&m_dl, &r_dl.trace, dl);
            }
        }
    }
}

/// Test 3: `StoreGc` reclamation between strata — handles allocated solely in
/// strata `0..=k` are collected once stratum `k + 1` begins, while handles in
/// strata `>= k + 1` stay live and uncorrupted (tested on both `1w` and `4w`,
/// and both unencoded objects and `StateFormat::Words`).
#[test]
fn store_gc_reclaims_evicted_strata_handles() {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct GcState {
        stratum: u32,
        node: u32,
        handle: u64,
    }

    struct MockStore {
        /// Map from live handle ID -> stratum where the handle was allocated.
        live: Mutex<BTreeMap<u64, u32>>,
        next_handle: AtomicUsize,
        /// Per-collection observations: sorted set of strata whose handles
        /// survived the sweep.
        snapshots: Mutex<Vec<BTreeSet<u32>>>,
        corrupted: AtomicBool,
    }

    impl MockStore {
        fn new() -> Self {
            Self {
                live: Mutex::new(BTreeMap::new()),
                next_handle: AtomicUsize::new(1),
                snapshots: Mutex::new(Vec::new()),
                corrupted: AtomicBool::new(false),
            }
        }

        fn alloc(&self, stratum: u32) -> u64 {
            let h = self.next_handle.fetch_add(1, Ordering::Relaxed) as u64;
            self.live.lock().insert(h, stratum);
            h
        }

        fn check_live(&self, h: u64, expected_stratum: u32) {
            let live = self.live.lock();
            if live.get(&h) != Some(&expected_stratum) {
                self.corrupted.store(true, Ordering::Relaxed);
            }
        }
    }

    struct GcCodec;
    impl StateCodec<GcState> for GcCodec {
        fn words(&self) -> usize {
            3
        }
        fn encode(&self, s: &GcState, out: &mut [u64]) -> u64 {
            out[0] = s.stratum as u64;
            out[1] = s.node as u64;
            out[2] = s.handle;
            hash_state(&SState { stratum: s.stratum, node: s.node })
        }
        fn decode(&self, w: &[u64], _depth: u32, _fp: u64) -> GcState {
            GcState { stratum: w[0] as u32, node: w[1] as u32, handle: w[2] }
        }
    }

    struct MockGcModel {
        strata: u32,
        width: u32,
        use_words: bool,
        store: MockStore,
        acts: Vec<String>,
    }

    impl ProgressMeasure<GcState> for MockGcModel {
        fn progress(&self, s: &GcState) -> Result<u32, ModelError> {
            Ok(s.stratum)
        }
    }

    impl StoreGc<GcState> for MockGcModel {
        fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync> {
            Box::new(())
        }
        fn needs_gc(&self) -> bool {
            false
        }
        fn mark_full(&self) {}
        fn mark_state(&self, s: &GcState, mark: &mut dyn FnMut(u64)) {
            mark(s.handle);
        }
        fn mark_words(&self, words: &[u64], mark: &mut dyn FnMut(u64)) {
            mark(words[2]);
        }
        fn collect(&self, visit_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>) -> Result<GcResult, String> {
            let mut marked = BTreeSet::new();
            visit_roots(&mut |h| {
                marked.insert(h);
            })?;
            let mut live = self.store.live.lock();
            let before = live.len();
            live.retain(|h, _| marked.contains(h));
            let after = live.len();
            let surviving_strata: BTreeSet<u32> = live.values().copied().collect();
            self.store.snapshots.lock().push(surviving_strata);
            Ok(GcResult {
                live_bytes: after * 64,
                budget: 1 << 20,
                reclaimed_bytes: (before.saturating_sub(after) * 64) as u64,
                full: false,
            })
        }
    }

    impl Model for MockGcModel {
        type State = GcState;
        tlx_runtime::model_without_checks!();

        fn init_states(&self, out: &mut dyn FnMut(GcState)) -> Result<(), ModelError> {
            let h = self.store.alloc(0);
            out(GcState { stratum: 0, node: 0, handle: h });
            Ok(())
        }

        fn successors(&self, s: &GcState, out: &mut dyn FnMut(GcState, u32) -> bool) -> Result<(), ModelError> {
            // Assert that `s`'s handle was never prematurely collected!
            self.store.check_live(s.handle, s.stratum);
            // Intra-stratum chain `0 -> 1 -> ... -> width - 1`
            if s.node + 1 < self.width {
                let h = self.store.alloc(s.stratum);
                if !out(GcState { stratum: s.stratum, node: s.node + 1, handle: h }, 0) {
                    return Ok(());
                }
            }
            // Forward step into `stratum + 1` (and skip step into `stratum + 2`)
            if s.stratum + 1 < self.strata && s.node < 3 {
                let h = self.store.alloc(s.stratum + 1);
                if !out(GcState { stratum: s.stratum + 1, node: 0, handle: h }, 1) {
                    return Ok(());
                }
            }
            if s.stratum + 2 < self.strata && s.node == 0 {
                let h = self.store.alloc(s.stratum + 2);
                if !out(GcState { stratum: s.stratum + 2, node: 0, handle: h }, 1) {
                    return Ok(());
                }
            }
            Ok(())
        }

        fn fingerprint(&self, s: &GcState) -> u64 {
            hash_state(&SState { stratum: s.stratum, node: s.node })
        }

        fn check_invariants(&self, s: &GcState) -> Result<Option<usize>, ModelError> {
            self.store.check_live(s.handle, s.stratum);
            Ok(None)
        }

        fn invariant_names(&self) -> &[String] {
            &[]
        }

        fn action_names(&self) -> &[String] {
            &self.acts
        }

        fn render(&self, s: &GcState) -> String {
            format!("({}, {})", s.stratum, s.node)
        }

        fn caps(&self) -> Caps<'_, GcState> {
            static CODEC: GcCodec = GcCodec;
            Caps {
                format: self.use_words.then_some(StateFormat::Words(&CODEC)),
                gc: Some(self as &dyn StoreGc<GcState>),
                ..Caps::default()
            }
        }

        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<GcState>> {
            Some(self as &dyn ProgressMeasure<GcState>)
        }
    }

    for use_words in [false, true] {
        for workers in [1, 4] {
            let m = MockGcModel { strata: 6, width: 12, use_words, store: MockStore::new(), acts: vec!["Step".into(), "Next".into()] };
            let r = explore(&m, &Options { workers, check_deadlock: false, ..Default::default() });
            assert_eq!(r.outcome, Outcome::Ok, "use_words={use_words} workers={workers}");
            assert_eq!(r.stats.distinct, 6 * 12, "use_words={use_words} workers={workers}");
            assert!(!m.store.corrupted.load(Ordering::Relaxed), "live handle prematurely swept (use_words={use_words} workers={workers})");

            let snaps = m.store.snapshots.lock();
            // 6 strata -> 5 stratum transitions (`0->1`, `1->2`, `2->3`, `3->4`, `4->5`).
            assert_eq!(snaps.len(), 5, "expected one GC per stratum transition (use_words={use_words} workers={workers})");
            for (k, surviving) in snaps.iter().enumerate() {
                let next_stratum = (k + 1) as u32;
                assert!(
                    surviving.contains(&next_stratum),
                    "transition to stratum {next_stratum} must keep stratum {next_stratum} rooted: {surviving:?}"
                );
                for evicted in 0..=k as u32 {
                    assert!(
                        !surviving.contains(&evicted),
                        "transition to stratum {next_stratum} must have collected all handles from evicted stratum {evicted}: {surviving:?}"
                    );
                }
            }
        }
    }
}

/// Test 4: Negative soundness test — a buggy `ProgressMeasure` with a `5 -> 4`
/// regress edge fails closed with the expected `ModelError` and concrete trace
/// on both `1w` and `4w`.
#[test]
fn regress_edge_fails_closed() {
    let from = SState { stratum: 5, node: 3 };
    let to = SState { stratum: 4, node: 1 };
    let mut m = StratifiedModel::base(6, 10, true);
    m.regress_edge = Some((from, to));

    for workers in [1, 4] {
        let r = explore(&m, &Options { workers, check_deadlock: false, ..Default::default() });
        match &r.outcome {
            Outcome::Error(e) => {
                assert!(
                    e.message.contains("sweep-line progress measure regressed from 5 to 4"),
                    "unexpected error message (workers={workers}): {}",
                    e.message
                );
            }
            other => panic!("expected regress ModelError on workers={workers}, got {other:?}"),
        }
        assert_valid_trace(&m, &r.trace, to);
        assert_eq!(r.trace[r.trace.len() - 2].state, from);
    }
}

/// Test 5: Disk-rotated `FpSet` inside a stratum clears cleanly on stratum
/// transition under `-spill always` (`CODE-22`: uses `tlx_testkit::TempDir`).
#[test]
fn disk_rotated_fpset_evicts_cleanly_between_strata() {
    let dir = tlx_testkit::TempDir::new("sweepline-fpset-disk");
    let spill = Spill::new(SpillConfig { mode: SpillMode::Always, dir: Some(dir.child_path("spill")), ..Default::default() });
    // Force early disk rotation inside each stratum (`disk_slots = 1024`,
    // stratum width = 1200 > 921 hard limit of a single 1024-slot table).
    let fp = FpConfig::default().with_disk_slots(1024);
    let mut m = StratifiedModel::base(4, 1200, true);
    m.format = FormatKind::Words;
    m.diamonds = false;

    for workers in [1, 4] {
        let r = explore(&m, &Options { workers, check_deadlock: false, fp, spill: spill.clone(), ..Default::default() });
        assert_eq!(r.outcome, Outcome::Ok, "workers={workers}");
        assert_eq!(r.stats.distinct, 4 * 1200, "workers={workers}");
        assert_eq!(r.stats.left, 0);
    }
}

/// Test 6: Multi-stratum initial state invariant violation reports `in_init`
/// cleanly with exact counts, and incompatible modes (`-continue`, `-coverage`)
/// bypass sweep-line transparently.
#[test]
fn init_violation_and_incompatible_mode_bypass() {
    let mut m_init_bad = StratifiedModel::base(4, 5, true);
    m_init_bad.init = vec![SState { stratum: 0, node: 0 }, SState { stratum: 2, node: 1 }];
    m_init_bad.bad_inv = Some(SState { stratum: 2, node: 1 });
    let r = explore(&m_init_bad, &Options { workers: 2, check_deadlock: false, ..Default::default() });
    assert!(r.in_init);
    assert_eq!(r.outcome, Outcome::InvariantViolated("Safe".into()));
    assert_eq!(r.stats.init_distinct, 2);
    assert_eq!(r.stats.distinct, 2);
    assert_eq!(r.stats.left, 2);
    assert_eq!(r.trace.len(), 1);
    assert_eq!(r.trace[0].state, SState { stratum: 2, node: 1 });

    // `-continue` and `-coverage` bypass sweep-line and still complete accurately.
    let m_ok = StratifiedModel::base(4, 8, true);
    for opts in [
        Options { workers: 2, check_deadlock: false, continue_on_violation: true, ..Default::default() },
        Options { workers: 2, check_deadlock: false, coverage: true, ..Default::default() },
    ] {
        let r = explore(&m_ok, &opts);
        assert_eq!(r.outcome, Outcome::Ok);
        assert_eq!(r.stats.distinct, 4 * 8);
    }
}

/// Test 7 (Round 1 P1 #1): Multi-stratum `Init` with 2 strata of 600 distinct
/// initial states each (plus duplicates) and only self-loops fits inside
/// `FpConfig::fixed(1024)` (921-entry limit) on both 1 and 4 workers, while
/// standard BFS overflows `FpSetFull` during Init.
#[test]
fn multi_stratum_init_fits_single_stratum_fpset() {
    let mut init = Vec::with_capacity(1220);
    for p in 0..2u32 {
        for node in 0..600u32 {
            init.push(SState { stratum: p, node });
        }
        // Inject duplicate initial states in both strata.
        for node in 0..10u32 {
            init.push(SState { stratum: p, node });
        }
    }
    let tight_fp = FpConfig::fixed(1024);

    struct SelfLoopInitModel {
        init: Vec<SState>,
        use_progress: bool,
        acts: Vec<String>,
    }
    impl ProgressMeasure<SState> for SelfLoopInitModel {
        fn progress(&self, s: &SState) -> Result<u32, ModelError> {
            Ok(s.stratum)
        }
    }
    impl Model for SelfLoopInitModel {
        type State = SState;
        tlx_runtime::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(SState)) -> Result<(), ModelError> {
            for &s in &self.init {
                out(s);
            }
            Ok(())
        }
        fn successors(&self, s: &SState, out: &mut dyn FnMut(SState, u32) -> bool) -> Result<(), ModelError> {
            out(*s, 0);
            Ok(())
        }
        fn fingerprint(&self, s: &SState) -> u64 {
            hash_state(s)
        }
        fn check_invariants(&self, _s: &SState) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &self.acts
        }
        fn render(&self, s: &SState) -> String {
            format!("({}, {})", s.stratum, s.node)
        }
        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<SState>> {
            self.use_progress.then_some(self as &dyn ProgressMeasure<SState>)
        }
    }

    let bfs_m = SelfLoopInitModel { init: init.clone(), use_progress: false, acts: vec!["Stutter".into()] };
    let bfs_r = explore(&bfs_m, &Options { workers: 1, check_deadlock: true, fp: tight_fp, ..Default::default() });
    assert!(matches!(bfs_r.outcome, Outcome::FpSetFull { .. }), "BFS must hit FpSetFull on 1,200 init states, got {:?}", bfs_r.outcome);

    let sl_m = SelfLoopInitModel { init, use_progress: true, acts: vec!["Stutter".into()] };
    for workers in [1, 4] {
        let sl_r = explore(&sl_m, &Options { workers, check_deadlock: true, fp: tight_fp, ..Default::default() });
        assert_eq!(sl_r.outcome, Outcome::Ok, "workers={workers}");
        assert_eq!(sl_r.stats.init_generated, 1220, "workers={workers}");
        assert_eq!(sl_r.stats.init_distinct, 1200, "workers={workers}");
        assert_eq!(sl_r.stats.distinct, 1200, "workers={workers}");
        assert_eq!(sl_r.stats.left, 0, "workers={workers}");
    }
}

/// Test 8 (Round 1 P1 #2): Repeated cross-stratum fan-in beyond the 4,096-slot
/// local filter capacity preserves exact `outdegree`, `distinct`, and concrete
/// counterexample traces without inflating discovery credits.
#[test]
fn repeated_fan_in_beyond_filter_preserves_outdegree_and_trace() {
    struct FanInGraph {
        parents: u32,
        targets: u32,
        use_progress: bool,
        deadlock_target: Option<u32>,
        acts: Vec<String>,
    }
    impl ProgressMeasure<SState> for FanInGraph {
        fn progress(&self, s: &SState) -> Result<u32, ModelError> {
            Ok(s.stratum)
        }
    }
    impl Model for FanInGraph {
        type State = SState;
        tlx_runtime::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(SState)) -> Result<(), ModelError> {
            out(SState { stratum: 0, node: 0 });
            Ok(())
        }
        fn successors(&self, s: &SState, out: &mut dyn FnMut(SState, u32) -> bool) -> Result<(), ModelError> {
            if s.stratum == 0 {
                if s.node + 1 < self.parents && !out(SState { stratum: 0, node: s.node + 1 }, 0) {
                    return Ok(());
                }
                for t in 0..self.targets {
                    if !out(SState { stratum: 1, node: t }, 1) {
                        return Ok(());
                    }
                }
            } else if self.deadlock_target != Some(s.node) {
                out(*s, 0);
            }
            Ok(())
        }
        fn fingerprint(&self, s: &SState) -> u64 {
            hash_state(s)
        }
        fn check_invariants(&self, _s: &SState) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &self.acts
        }
        fn render(&self, s: &SState) -> String {
            format!("({}, {})", s.stratum, s.node)
        }
        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<SState>> {
            self.use_progress.then_some(self as &dyn ProgressMeasure<SState>)
        }
    }

    // 16 parents * 5,000 shared targets (> 4,096 local filter slots): only the
    // first parent discovers the 5,000 targets; all remaining parents discover
    // at most 1 intra-stratum state (0 for the last parent).
    let bfs_m =
        FanInGraph { parents: 16, targets: 5_000, use_progress: false, deadlock_target: None, acts: vec!["Step".into(), "Fan".into()] };
    let bfs_r = explore(&bfs_m, &Options { workers: 1, check_deadlock: true, ..Default::default() });
    assert_eq!(bfs_r.outcome, Outcome::Ok);
    assert_eq!(bfs_r.stats.distinct, 5_016);

    let sl_m =
        FanInGraph { parents: 16, targets: 5_000, use_progress: true, deadlock_target: None, acts: vec!["Step".into(), "Fan".into()] };
    for workers in [1, 4] {
        let sl_r = explore(&sl_m, &Options { workers, check_deadlock: true, ..Default::default() });
        assert_eq!(sl_r.outcome, Outcome::Ok, "workers={workers}");
        assert_eq!(sl_r.stats.distinct, bfs_r.stats.distinct, "workers={workers}");
        assert_eq!(sl_r.stats.outdegree, bfs_r.stats.outdegree, "outdegree must not inflate on duplicate fan-in (workers={workers})");
    }

    // Deadlock on target `(1, 4999)` reconstructs a valid concrete trace from `(0, 0)`.
    let dl_m = FanInGraph {
        parents: 16,
        targets: 5_000,
        use_progress: true,
        deadlock_target: Some(4_999),
        acts: vec!["Step".into(), "Fan".into()],
    };
    for workers in [1, 4] {
        let dl_r = explore(&dl_m, &Options { workers, check_deadlock: true, ..Default::default() });
        assert_eq!(dl_r.outcome, Outcome::Deadlock, "workers={workers}");
        assert!(dl_r.trace.len() >= 2, "expected concrete trace to (1, 4999)");
        assert_eq!(dl_r.trace[0].state, SState { stratum: 0, node: 0 });
        assert_eq!(dl_r.trace.last().unwrap().state, SState { stratum: 1, node: 4_999 });
        for pair in dl_r.trace.windows(2) {
            let mut found = false;
            dl_m.successors(&pair[0].state, &mut |succ, a| {
                if succ == pair[1].state && Some(a) == pair[1].action {
                    found = true;
                    return false;
                }
                true
            })
            .unwrap();
            assert!(found, "invalid fan-in trace edge {:?} -> {:?}", pair[0], pair[1]);
        }
    }
}

/// Test 9 (Round 1 P1 #4): Overlapping cross-stratum jumps (`p -> p+1` and
/// `p -> p+2`) with `no_punch = true` and a tight `-maxdisk` budget smaller
/// than cumulative writes succeed because staging rotates spill stores in
/// bounded generations and unlinks drained files promptly.
#[test]
fn overlapping_strata_no_punch_bounded_disk_budget() {
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct WideState {
        stratum: u32,
        node: u32,
        payload: [u64; 32],
    }

    impl WideState {
        fn new(stratum: u32, node: u32) -> Self {
            let mut payload = [0u64; 32];
            for (i, slot) in payload.iter_mut().enumerate() {
                *slot = ((stratum as u64) << 40) ^ ((node as u64) << 16) ^ ((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
            }
            Self { stratum, node, payload }
        }
    }

    struct WideCodec;
    impl StateCodec<WideState> for WideCodec {
        fn words(&self) -> usize {
            34
        }
        fn encode(&self, s: &WideState, out: &mut [u64]) -> u64 {
            out[0] = s.stratum as u64;
            out[1] = s.node as u64;
            out[2..34].copy_from_slice(&s.payload);
            hash_state(&SState { stratum: s.stratum, node: s.node })
        }
        fn decode(&self, w: &[u64], _depth: u32, _fp: u64) -> WideState {
            let mut payload = [0u64; 32];
            payload.copy_from_slice(&w[2..34]);
            WideState { stratum: w[0] as u32, node: w[1] as u32, payload }
        }
    }

    struct OverlapModel {
        strata: u32,
        width: u32,
        far_target: Option<u32>,
        acts: Vec<String>,
    }
    impl ProgressMeasure<WideState> for OverlapModel {
        fn progress(&self, s: &WideState) -> Result<u32, ModelError> {
            Ok(s.stratum)
        }
    }
    impl Model for OverlapModel {
        type State = WideState;
        tlx_runtime::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(WideState)) -> Result<(), ModelError> {
            out(WideState::new(0, 0));
            Ok(())
        }
        fn successors(&self, s: &WideState, out: &mut dyn FnMut(WideState, u32) -> bool) -> Result<(), ModelError> {
            // Fill the stratum via chain `0 -> 1 -> ... -> width - 1`.
            if s.stratum < self.strata && s.node + 1 < self.width && !out(WideState::new(s.stratum, s.node + 1), 0) {
                return Ok(());
            }
            if let Some(far) = self.far_target {
                if s.stratum < far {
                    if s.stratum + 1 < far && !out(WideState::new(s.stratum + 1, s.node), 1) {
                        return Ok(());
                    }
                    // Long-lived far jump pinned across all intermediate strata.
                    let _ = out(WideState::new(far, s.stratum * self.width + s.node + 1), 2);
                }
            } else {
                // Overlapping forward jumps to BOTH `p + 1` and `p + 2` for every node.
                if s.stratum + 1 < self.strata && !out(WideState::new(s.stratum + 1, s.node), 1) {
                    return Ok(());
                }
                if s.stratum + 2 < self.strata && !out(WideState::new(s.stratum + 2, s.node), 2) {
                    return Ok(());
                }
            }
            Ok(())
        }
        fn fingerprint(&self, s: &WideState) -> u64 {
            hash_state(&SState { stratum: s.stratum, node: s.node })
        }
        fn check_invariants(&self, _s: &WideState) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &self.acts
        }
        fn render(&self, s: &WideState) -> String {
            format!("({}, {})", s.stratum, s.node)
        }
        fn caps(&self) -> Caps<'_, WideState> {
            static CODEC: WideCodec = WideCodec;
            Caps { format: Some(StateFormat::Words(&CODEC)), ..Caps::default() }
        }
        fn progress_measure(&self) -> Option<&dyn ProgressMeasure<WideState>> {
            Some(self)
        }
    }

    // 30 strata * 160 wide states (~44 KiB raw/stratum, two overlapping jumps
    // per stratum -> ~1.5 MiB cumulative writes), with `no_punch: true` and a
    // `maxdisk` of 768 KiB (well below cumulative writes, comfortable for the
    // 2-stratum live window + trace log).
    let dir = tlx_testkit::TempDir::new("sweepline-no-punch");
    let m = OverlapModel { strata: 30, width: 160, far_target: None, acts: vec!["Intra".into(), "Near".into(), "Far".into()] };
    let maxdisk = 768 << 10;
    for workers in [1, 4] {
        let spill = Spill::new(SpillConfig {
            mode: SpillMode::Always,
            dir: Some(dir.child_path(&format!("spill-{workers}"))),
            maxdisk: Some(maxdisk),
            no_punch: true,
            ..Default::default()
        });
        let opts = Options {
            workers,
            check_deadlock: false,
            queue: tlx_runtime::queue::Config { seg_bytes: 8192, ..Default::default() },
            spill: spill.clone(),
            ..Default::default()
        };
        let r = explore(&m, &opts);
        assert_eq!(r.outcome, Outcome::Ok, "workers={workers}");
        assert_eq!(r.stats.distinct, 30 * 160, "workers={workers}");
        let written = spill.counters().written;
        assert!(
            written > maxdisk,
            "test must exercise store rotation beyond maxdisk ({written} written <= {maxdisk} maxdisk, workers={workers})"
        );
    }

    // Long-lived far bucket across 1,100 steps (> 1,024 soft RLIMIT_NOFILE)
    // emitting distinct wide jumps to final stratum 1,100 at every step with
    // `SpillMode::Always` and `no_punch: true`, proving bounded open FDs.
    let m_far = OverlapModel { strata: 1_100, width: 4, far_target: Some(1_100), acts: vec!["Intra".into(), "Near".into(), "Far".into()] };
    for workers in [1, 4] {
        let spill = Spill::new(SpillConfig {
            mode: SpillMode::Always,
            dir: Some(dir.child_path(&format!("far-{workers}"))),
            no_punch: true,
            ..Default::default()
        });
        let opts = Options {
            workers,
            check_deadlock: false,
            queue: tlx_runtime::queue::Config { seg_bytes: 512, ..Default::default() },
            spill: spill.clone(),
            ..Default::default()
        };
        let r = explore(&m_far, &opts);
        assert_eq!(r.outcome, Outcome::Ok, "long-lived far bucket workers={workers}");
        assert_eq!(r.stats.distinct, 1_100 * 4 + 1_100 * 4, "workers={workers}");
        assert!(spill.counters().written > 0, "far bucket must spill segments, workers={workers}");
    }
}
