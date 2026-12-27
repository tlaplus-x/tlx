//! Liveness checking after the search (`tlx_runtime::liveness`) on a toy
//! model, on the graph recorded during the search and TLC's way (as under
//! VIEW or SYMMETRY); and `admits`, the successor "in the model".

use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};
use std::sync::Mutex;

use tlx_live::{Fairness, Ltl};
use tlx_runtime::io::{Spill, SpillConfig, SpillMode};
use tlx_runtime::liveness::{self, LiveInput, LiveResult, SearchAtoms};
use tlx_runtime::mem::RssGuard;
use tlx_runtime::{admits, explore, AtomBits, Caps, ErrorKind, GcResult, Model, ModelError, Options, Outcome, StoreGc};

struct TrackingAlloc;

thread_local! {
    static THREAD_ALLOC_BYTES: Cell<Option<usize>> = const { Cell::new(None) };
}

static WATCH_LOCK: Mutex<()> = Mutex::new(());
static WATCH_TGT: AtomicUsize = AtomicUsize::new(0);
static WATCH_FPS: AtomicUsize = AtomicUsize::new(0);
static FREED_TGT: AtomicBool = AtomicBool::new(false);
static FREED_FPS: AtomicBool = AtomicBool::new(false);

#[global_allocator]
static ALLOC: TrackingAlloc = TrackingAlloc;

fn count_alloc(bytes: usize) {
    let _ = THREAD_ALLOC_BYTES.try_with(|n| {
        if let Some(cur) = n.get() {
            n.set(Some(cur.saturating_add(bytes)));
        }
    });
}

// SAFETY: all operations delegate directly to `std::alloc::System` with the
// caller's original pointer and layout arguments.
unsafe impl std::alloc::GlobalAlloc for TrackingAlloc {
    unsafe fn alloc(&self, layout: std::alloc::Layout) -> *mut u8 {
        count_alloc(layout.size());
        // SAFETY: the caller supplied a valid allocation layout.
        unsafe { std::alloc::System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: std::alloc::Layout) {
        let addr = ptr as usize;
        if addr != 0 {
            if addr == WATCH_TGT.load(Ordering::Relaxed) {
                FREED_TGT.store(true, Ordering::Release);
            }
            if addr == WATCH_FPS.load(Ordering::Relaxed) {
                FREED_FPS.store(true, Ordering::Release);
            }
        }
        // SAFETY: the caller supplied a live allocation with this layout.
        unsafe { std::alloc::System.dealloc(ptr, layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: std::alloc::Layout) -> *mut u8 {
        count_alloc(layout.size());
        // SAFETY: the caller supplied a valid allocation layout.
        unsafe { std::alloc::System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: std::alloc::Layout, new_size: usize) -> *mut u8 {
        count_alloc(new_size);
        // SAFETY: the caller supplied a live allocation and a valid new size.
        unsafe { std::alloc::System.realloc(ptr, layout, new_size) }
    }
}

fn measure_thread_alloc_bytes<T>(f: impl FnOnce() -> T) -> (T, usize) {
    THREAD_ALLOC_BYTES.with(|n| n.set(Some(0)));
    let res = f();
    let bytes = THREAD_ALLOC_BYTES.with(|n| n.replace(None).unwrap_or(0));
    (res, bytes)
}

/// A ring `0..n`: the step `x -> x + 1 (mod n)`, action 0.
struct Ring {
    n: u32,
    inv: Vec<String>,
    acts: Vec<String>,
}

impl Ring {
    fn new(n: u32) -> Ring {
        Ring { n, inv: Vec::new(), acts: vec!["Next".into()] }
    }
}

impl Model for Ring {
    type State = u32;
    tlx_runtime::model_without_checks!();
    fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }
    fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
        out((s + 1) % self.n, 0);
        Ok(())
    }
    fn fingerprint(&self, s: &u32) -> u64 {
        (*s as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }
    fn check_invariants(&self, _s: &u32) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn invariant_names(&self) -> &[String] {
        &self.inv
    }
    fn action_names(&self) -> &[String] {
        &self.acts
    }
    fn render(&self, s: &u32) -> String {
        format!("/\\ x = {s}")
    }
    fn caps(&self) -> Caps<'_, u32> {
        Caps { format: None, live_atoms: Some(self), record_live_graph: true, effects: None, checkpoint: None, gc: None }
    }
}

/// State atom 0: `x = 0`; 1: some step changes `x` (ENABLED, from the
/// steps); action atom 0: the step changes `x`.
impl AtomBits<u32> for Ring {
    fn state(&self, s: &u32, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        let enabled = out.iter().any(|b| b[0] & 1 == 1);
        Ok(vec![u64::from(*s == 0) | u64::from(enabled) << 1])
    }
    fn action(&self, s: &u32, t: &u32) -> Result<Vec<u64>, ModelError> {
        Ok(vec![u64::from(s != t)])
    }
}

/// `[]<>(x = 0)`, named P.
fn infinitely_often_zero() -> Vec<(String, Ltl)> {
    vec![("P".to_string(), Ltl::Always(Box::new(Ltl::Eventually(Box::new(Ltl::State(0))))))]
}

/// Check `props` on the ring of 3 under `fairness`, on the recorded graph
/// or TLC's way (`concrete`).
fn check(props: &[(String, Ltl)], fairness: Vec<Fairness>, concrete: bool) -> LiveResult<u32> {
    let m = Ring::new(3);
    let alone: Vec<Ltl> = props.iter().map(|(_, f)| f.clone()).collect();
    let input = LiveInput { props, alone: &alone, fairness, concrete };
    let r = explore(&m, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(r.outcome, Outcome::Ok);
    let recorded = (!concrete).then(|| r.live_graph.expect("a recorded graph"));
    liveness::check(&m, &input, &m, 2, usize::MAX, recorded, RssGuard::new(usize::MAX, 0), None)
}

#[test]
fn without_fairness_a_stuttering_counterexample() {
    for concrete in [false, true] {
        let LiveResult::Violated(v) = check(&infinitely_often_zero(), Vec::new(), concrete) else {
            panic!("a violation (concrete: {concrete})")
        };
        assert_eq!(v.names, ["P"], "concrete: {concrete}");
        assert_eq!(v.prop, 0);
        // From the initial state 0 to 1, where the behavior stutters.
        let states = &v.lasso.states;
        assert!(v.lasso.stuttering(), "concrete: {concrete}");
        assert_eq!(states[0], (0, None));
        assert!(states[1..].iter().all(|&(s, a)| s != 0 && a == Some(0)), "concrete: {concrete}");
    }
}

#[test]
fn weak_fairness_of_the_step_rules_out_stuttering() {
    for concrete in [false, true] {
        let wf = vec![Fairness { strong: false, enabled: 1, taken: 0 }];
        assert!(matches!(check(&infinitely_often_zero(), wf, concrete), LiveResult::Holds), "concrete: {concrete}");
    }
}

#[test]
fn a_property_that_holds_is_not_named() {
    // `<>(x = 0)` holds at once; P is violated as above: only P is named.
    let props = vec![("Q".to_string(), Ltl::Eventually(Box::new(Ltl::State(0)))), infinitely_often_zero().remove(0)];
    for concrete in [false, true] {
        let LiveResult::Violated(v) = check(&props, Vec::new(), concrete) else { panic!("a violation (concrete: {concrete})") };
        assert_eq!(v.names, ["P"], "concrete: {concrete}");
        assert_eq!(v.prop, 1);
    }
}

#[test]
fn schedule_checks_deduplicates_across_properties() {
    let props = [infinitely_often_zero().remove(0), ("P2".to_string(), Ltl::Eventually(Box::new(Ltl::State(0))))];
    let checks = tlx_live::schedule_checks(props.iter().map(|(_, f)| f), &[]).unwrap();
    assert_eq!(checks.check_state, vec![tlx_live::CheckExpr::Not(Box::new(tlx_live::CheckExpr::State(0)))]);
    assert_eq!(checks.tableau, tlx_live::StateCheckTrie::from_particles([[(0, false)]]));
}

/// A model whose CONSTRAINT and ACTION_CONSTRAINT fail or hold as told,
/// counting how often the ACTION_CONSTRAINT is evaluated.
struct Constrained {
    constraint: Result<bool, ()>,
    action: Result<bool, ()>,
    actions_evaluated: AtomicU32,
    names: Vec<String>,
}

impl Model for Constrained {
    type State = u32;
    fn init_states(&self, _out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
        Ok(())
    }
    fn successors(&self, _s: &u32, _out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
        Ok(())
    }
    fn fingerprint(&self, s: &u32) -> u64 {
        *s as u64
    }
    fn coarse_fingerprint(&self) -> bool {
        false
    }
    fn check_invariants(&self, _s: &u32) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn check_init_property(&self, _s: &u32) -> Result<Option<String>, ModelError> {
        Ok(None)
    }
    fn constraint(&self, _s: &u32) -> Result<bool, ModelError> {
        self.constraint.map_err(|()| ModelError::new("constraint"))
    }
    fn action_constraint(&self, _s: &u32, _t: &u32) -> Result<bool, ModelError> {
        self.actions_evaluated.fetch_add(1, Ordering::Relaxed);
        self.action.map_err(|()| ModelError::new("action constraint"))
    }
    fn check_transition(&self, _s: &u32, _t: &u32) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn action_property_names(&self) -> &[String] {
        &self.names
    }
    fn extra_generated(&self) -> u64 {
        0
    }
    fn stop_requested(&self) -> bool {
        false
    }
    fn invariant_names(&self) -> &[String] {
        &self.names
    }
    fn action_names(&self) -> &[String] {
        &self.names
    }
    fn render(&self, s: &u32) -> String {
        s.to_string()
    }
}

#[test]
fn admits_is_constraint_then_action_constraint() {
    let m = |constraint, action| Constrained { constraint, action, actions_evaluated: AtomicU32::new(0), names: Vec::new() };
    let r = |m: &Constrained| admits(m, &0, &1).map_err(|e| e.message);
    let both = m(Ok(true), Ok(true));
    assert_eq!(r(&both), Ok(true));
    let action_false = m(Ok(true), Ok(false));
    assert_eq!(r(&action_false), Ok(false));
    let action_err = m(Ok(true), Err(()));
    assert_eq!(r(&action_err), Err("action constraint".to_string()));
    // The ACTION_CONSTRAINT only if the CONSTRAINT holds.
    let out = m(Ok(false), Err(()));
    assert_eq!(r(&out), Ok(false));
    assert_eq!(out.actions_evaluated.load(Ordering::Relaxed), 0);
    let err = m(Err(()), Ok(true));
    assert_eq!(r(&err), Err("constraint".to_string()));
    assert_eq!(err.actions_evaluated.load(Ordering::Relaxed), 0);
}

struct WideRing {
    n: u32,
    words: usize,
    replaying: AtomicBool,
    saw_tgt_freed: AtomicBool,
    saw_fps_freed: AtomicBool,
    inv: Vec<String>,
    acts: Vec<String>,
}

impl Model for WideRing {
    type State = u32;
    tlx_runtime::model_without_checks!();
    fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
        if self.replaying.load(Ordering::Relaxed) {
            self.saw_tgt_freed.store(FREED_TGT.load(Ordering::Acquire), Ordering::Relaxed);
            self.saw_fps_freed.store(FREED_FPS.load(Ordering::Acquire), Ordering::Relaxed);
        }
        out(0);
        Ok(())
    }
    fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
        out((s + 1) % self.n, 0);
        Ok(())
    }
    fn fingerprint(&self, s: &u32) -> u64 {
        (*s as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }
    fn check_invariants(&self, _s: &u32) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn invariant_names(&self) -> &[String] {
        &self.inv
    }
    fn action_names(&self) -> &[String] {
        &self.acts
    }
    fn render(&self, s: &u32) -> String {
        format!("/\\ x = {s}")
    }
    fn caps(&self) -> Caps<'_, u32> {
        Caps { format: None, live_atoms: Some(self), record_live_graph: true, effects: None, checkpoint: None, gc: None }
    }
}

impl AtomBits<u32> for WideRing {
    fn state(&self, _s: &u32, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        let enabled = out.iter().any(|b| b[0] & 1 == 1);
        let mut v = vec![0x5555_AAAA_5555_AAAAu64; self.words];
        v[0] = u64::from(enabled) << 1;
        v[self.words - 1] = 0;
        Ok(v)
    }
    fn action(&self, s: &u32, t: &u32) -> Result<Vec<u64>, ModelError> {
        let mut v = vec![0xAAAA_5555_AAAA_5555u64; self.words];
        v[0] = u64::from(s != t);
        Ok(v)
    }
}

#[test]
fn long_lasso_keeps_pattern_ids_without_cloning_multiword_patterns() {
    // 20,000-state fair cycle with shared 8 KiB state and action patterns:
    // cloning both patterns per lasso step and again in `violated_names` would
    // allocate ~640 MiB, whereas indexing the interned dictionaries by pattern
    // id keeps total heap allocations during liveness checking small regardless
    // of OS page-return or allocator caching behavior.
    let m = WideRing {
        n: 20_000,
        words: 1_024,
        replaying: AtomicBool::new(false),
        saw_tgt_freed: AtomicBool::new(false),
        saw_fps_freed: AtomicBool::new(false),
        inv: Vec::new(),
        acts: vec!["Next".into()],
    };
    let last_bit = (m.words * 64 - 1) as u32;
    let props = vec![("NeverLast".to_string(), Ltl::Always(Box::new(Ltl::Eventually(Box::new(Ltl::State(last_bit))))))];
    let alone: Vec<Ltl> = props.iter().map(|(_, f)| f.clone()).collect();
    let wf = vec![Fairness { strong: false, enabled: 1, taken: 0 }];
    let input = LiveInput { props: &props, alone: &alone, fairness: wf, concrete: false };

    let r = explore(&m, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(r.outcome, Outcome::Ok);
    let recorded = r.live_graph.expect("recorded graph");
    let g_ref = recorded.as_ref().expect("built");
    assert_eq!(g_ref.state_pats.len(), 1);
    assert_eq!(g_ref.action_pats.len(), 2);

    let (res, alloc_bytes) =
        measure_thread_alloc_bytes(|| liveness::check(&m, &input, &m, 1, usize::MAX, Some(recorded), RssGuard::new(usize::MAX, 0), None));
    let LiveResult::Violated(v) = res else { panic!("expected fair-cycle violation") };
    assert_eq!(v.names, ["NeverLast"]);
    assert_eq!(v.lasso.states.len(), m.n as usize);
    assert!(alloc_bytes < 32 << 20, "multiword patterns cloned during replay/naming: allocated {alloc_bytes} bytes");
}

#[test]
fn csr_topology_is_released_before_replay() {
    let _guard = WATCH_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    struct ClearWatch;
    impl Drop for ClearWatch {
        fn drop(&mut self) {
            WATCH_TGT.store(0, Ordering::Relaxed);
            WATCH_FPS.store(0, Ordering::Relaxed);
        }
    }
    let _clear = ClearWatch;

    let m = WideRing {
        n: 3,
        words: 1,
        replaying: AtomicBool::new(false),
        saw_tgt_freed: AtomicBool::new(false),
        saw_fps_freed: AtomicBool::new(false),
        inv: Vec::new(),
        acts: vec!["Next".into()],
    };
    let props = infinitely_often_zero();
    let alone: Vec<Ltl> = props.iter().map(|(_, f)| f.clone()).collect();
    let input = LiveInput { props: &props, alone: &alone, fairness: Vec::new(), concrete: false };

    let r = explore(&m, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(r.outcome, Outcome::Ok);
    let g = r.live_graph.expect("recorded graph").expect("built");
    assert!(!g.tgt.is_empty() && !g.fps.is_empty());

    FREED_TGT.store(false, Ordering::Relaxed);
    FREED_FPS.store(false, Ordering::Relaxed);
    WATCH_TGT.store(g.tgt.as_ptr() as usize, Ordering::Relaxed);
    WATCH_FPS.store(g.fps.as_slice().expect("in-memory fps").as_ptr() as usize, Ordering::Relaxed);

    m.replaying.store(true, Ordering::Relaxed);
    let res = liveness::check(&m, &input, &m, 1, usize::MAX, Some(Ok(g)), RssGuard::new(usize::MAX, 0), None);
    assert!(matches!(res, LiveResult::Violated(_)));
    assert!(m.saw_tgt_freed.load(Ordering::Relaxed), "CSR `tgt` buffer was still allocated at replay entry");
    assert!(m.saw_fps_freed.load(Ordering::Relaxed), "fingerprint vector `fps` was still allocated at replay entry");
}

/// The ring of `n` states recorded, checked with `spill` and `guard`: the
/// result and the number of fingerprints of the graph.
fn check_with(n: u32, props: &[(String, Ltl)], fairness: Vec<Fairness>, spill: &Spill, guard: RssGuard) -> (LiveResult<u32>, u64) {
    let m = Ring::new(n);
    let alone: Vec<Ltl> = props.iter().map(|(_, f)| f.clone()).collect();
    let input = LiveInput { props, alone: &alone, fairness, concrete: false };
    let r = explore(&m, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(r.outcome, Outcome::Ok);
    let g = r.live_graph.expect("recorded graph").expect("built");
    let nodes = g.fps.len() as u64;
    (liveness::check(&m, &input, &m, 1, usize::MAX, Some(Ok(g)), guard, Some(spill)), nodes)
}

/// A spill directory in a fresh temporary directory, with `cfg`.
fn spilled(scratch: &tlx_testkit::TempDir, mode: SpillMode, cfg: impl FnOnce(&mut SpillConfig)) -> (std::path::PathBuf, Spill) {
    let dir = scratch.child_path("spill");
    let mut c = SpillConfig { mode, dir: Some(dir.clone()), ..Default::default() };
    cfg(&mut c);
    (dir, Spill::new(c))
}

/// `-spill always`: the fingerprints of the recorded graph are written out
/// before the product search, read back only for the counterexample's lasso,
/// and the directory goes with the check; the lasso is the one found
/// without spilling.
#[test]
fn spill_always_writes_and_reads_only_the_lassos_fingerprints() {
    let scratch = tlx_testkit::TempDir::new("liveness-fps");
    let props = infinitely_often_zero();
    // (Auto on a graph the product fits in: nothing is written.)
    let (plain_dir, plain_spill) = spilled(&scratch, SpillMode::Auto, |_| {});
    let (plain, reference_nodes) = check_with(6, &props, Vec::new(), &plain_spill, RssGuard::new(usize::MAX, 0));
    assert_eq!(plain_spill.counters().written, 0, "Auto wrote to disk without pressure");
    assert!(plain_spill.dir().is_none() && !plain_dir.exists());

    let (dir, spill) = spilled(&scratch, SpillMode::Always, |_| {});
    let (got, nodes) = check_with(6, &props, Vec::new(), &spill, RssGuard::new(usize::MAX, 0));
    assert_eq!(nodes, reference_nodes);
    let (LiveResult::Violated(want), LiveResult::Violated(got)) = (plain, got) else { panic!("a violation both ways") };
    assert_eq!(got.names, want.names);
    assert_eq!(got.lasso.states, want.lasso.states);
    assert_eq!((got.lasso.cycle, got.lasso.close), (want.lasso.cycle, want.lasso.close));
    assert_eq!(spill.counters().written, nodes * 8, "the fingerprints were not written out");
    assert!(spill.counters().read > 0, "the lasso's fingerprints were not read back");
    assert_eq!(spill.counters().used, 0, "the spill file was not released");
    assert!(!dir.exists(), "the spill directory outlived the check");
}

/// `-spill always` with a property that holds: the fingerprints are still
/// written out, and none is read (there is no lasso to replay).
#[test]
fn spill_always_reads_no_fingerprint_when_the_properties_hold() {
    let scratch = tlx_testkit::TempDir::new("liveness-fps-holds");
    let (dir, spill) = spilled(&scratch, SpillMode::Always, |_| {});
    let fairness = vec![Fairness { strong: false, enabled: 1, taken: 0 }];
    let (got, nodes) = check_with(6, &infinitely_often_zero(), fairness, &spill, RssGuard::new(usize::MAX, 0));
    assert!(matches!(got, LiveResult::Holds), "the fair ring visits 0 forever");
    assert_eq!(spill.counters().written, nodes * 8, "the fingerprints were not written out");
    assert_eq!(spill.counters().read, 0, "fingerprints were read without a violation");
    assert!(!dir.exists(), "the spill directory outlived the check");
}

/// A disk layer that fails writing the fingerprints: the check stops with
/// the disk's error (a resource failure, not a verdict), and leaves no
/// directory.
#[test]
fn a_failed_fingerprint_spill_is_reported() {
    let scratch = tlx_testkit::TempDir::new("liveness-fps-fail");
    let (dir, spill) = spilled(&scratch, SpillMode::Always, |c| c.fail_after = Some(0));
    let (got, _) = check_with(6, &infinitely_often_zero(), Vec::new(), &spill, RssGuard::new(usize::MAX, 0));
    let LiveResult::OutOfMemory(msg) = got else { panic!("expected the disk's error") };
    assert!(msg.contains("the disk layer failed checking liveness"), "{msg}");
    assert!(msg.contains("injected write error"), "{msg}");
    assert!(!dir.exists(), "the spill directory outlived the failed check");
}

/// A guard whose live/resident memory already exceeds its `1 MiB` budget,
/// held alongside a touched 2 MiB buffer so the test does not depend on
/// baseline process RSS when run in isolation.
fn over_budget_guard() -> (Vec<u8>, RssGuard) {
    let ballast = std::hint::black_box(vec![1u8; 2 << 20]);
    let recorded = tlx_runtime::mem::rss_bytes().unwrap_or(0) + (64 << 20);
    (ballast, RssGuard::new(1 << 20, recorded))
}

/// `-spill auto` under a budget the product cannot fit: the fingerprints are
/// written out on demand (before the check fails) and read back for no lasso
/// (there is none), and the directory goes.
#[test]
fn spill_auto_writes_the_fingerprints_under_pressure() {
    let scratch = tlx_testkit::TempDir::new("liveness-fps-auto");
    let (dir, spill) = spilled(&scratch, SpillMode::Auto, |_| {});
    let (_ballast, guard) = over_budget_guard();
    let (got, nodes) = check_with(200, &infinitely_often_zero(), Vec::new(), &spill, guard);
    let LiveResult::OutOfMemory(msg) = got else { panic!("expected a memory error") };
    assert!(msg.starts_with(tlx_runtime::explore::LIVENESS_MEMORY), "{msg}");
    assert_eq!(spill.counters().written, nodes * 8, "the fingerprints were not written out on demand");
    assert_eq!(spill.counters().read, 0, "no lasso reads the fingerprints");
    assert_eq!(spill.counters().used, 0, "the spill file was not released");
    assert!(!dir.exists(), "the spill directory outlived the check");
}

/// `-spill off` under the same pressure: nothing is written, and the check
/// fails for the budget, as with no disk layer at all.
#[test]
fn spill_off_never_writes_the_fingerprints() {
    let scratch = tlx_testkit::TempDir::new("liveness-fps-off");
    let (dir, spill) = spilled(&scratch, SpillMode::Off, |_| {});
    let (_ballast, guard) = over_budget_guard();
    let (got, _) = check_with(200, &infinitely_often_zero(), Vec::new(), &spill, guard);
    assert!(matches!(got, LiveResult::OutOfMemory(_)), "expected a memory error");
    assert_eq!(spill.counters().written, 0, "-spill off wrote to disk");
    assert!(!dir.exists());
}

/// Under bounded `-maxmem` with `-spill always`, `build_graph` streams node
/// fingerprints directly into `Fps::Disk` (without first allocating a `Vec<u64>`),
/// preserves exact lasso replay, and cleans up the spill directory when done.
#[test]
fn bounded_spill_always_streams_fps_during_graph_build() {
    let scratch = tlx_testkit::TempDir::new("liveness-fps-stream");
    let (dir, spill) = spilled(&scratch, SpillMode::Always, |_| {});
    let m = Ring::new(6);
    let props = infinitely_often_zero();
    let alone: Vec<Ltl> = props.iter().map(|(_, f)| f.clone()).collect();
    let input = LiveInput { props: &props, alone: &alone, fairness: Vec::new(), concrete: false };
    let r = explore(&m, &Options { workers: 1, check_deadlock: false, maxmem: 512 << 20, spill: spill.clone(), ..Default::default() });
    assert_eq!(r.outcome, Outcome::Ok);
    let g = r.live_graph.expect("recorded graph").expect("built");
    assert!(g.fps.is_disk(), "bounded -spill always should stream fps to disk during build_graph");
    assert!(g.tgt.is_mapped(), "bounded -spill always should mmap-back tgt during build_graph");
    assert!(g.edge_pat.is_mapped(), "bounded -spill always should mmap-back edge_pat during build_graph");
    assert_eq!(g.fps.bytes(), 0, "streamed fps blocks should be settled on disk");
    assert_eq!(g.tgt.anon_bytes(), 0, "mapped tgt must charge 0 anonymous heap bytes");
    assert_eq!(g.edge_pat.anon_bytes(), 0, "mapped edge_pat must charge 0 anonymous heap bytes");
    assert_eq!(g.mapped_bytes(), g.tgt.len() * 4 + g.edge_pat.len());
    assert!(matches!(g.stutter, tlx_runtime::Stutter::Implicit { nodes: 6, .. }));
    let res = liveness::check(&m, &input, &m, 1, usize::MAX, Some(Ok(g)), RssGuard::new(512 << 20, 0), Some(&spill));
    let LiveResult::Violated(v) = res else { panic!("expected stuttering violation") };
    assert_eq!(v.names, ["P"]);
    assert!(v.lasso.stuttering());
    assert_eq!(v.lasso.states[0], (0, None));
    assert_eq!(spill.counters().used, 0);
    assert!(!dir.exists(), "spill directory must be cleaned up after check");
}

/// A dense ring `0..n` where each state `s` has `fanout` outgoing steps to
/// `(s + 1 + k) % n` (`k in 0..fanout`), giving a high edge-to-state ratio
/// without needing many states.
struct DenseRing {
    n: u32,
    fanout: u32,
    inv: Vec<String>,
    acts: Vec<String>,
}

impl DenseRing {
    fn new(n: u32, fanout: u32) -> Self {
        Self { n, fanout, inv: Vec::new(), acts: vec!["Next".into()] }
    }
}

impl Model for DenseRing {
    type State = u32;
    tlx_runtime::model_without_checks!();
    fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }
    fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
        for k in 0..self.fanout {
            if !out((s + 1 + k) % self.n, 0) {
                break;
            }
        }
        Ok(())
    }
    fn fingerprint(&self, s: &u32) -> u64 {
        (*s as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }
    fn check_invariants(&self, _s: &u32) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn invariant_names(&self) -> &[String] {
        &self.inv
    }
    fn action_names(&self) -> &[String] {
        &self.acts
    }
    fn render(&self, s: &u32) -> String {
        format!("/\\ x = {s}")
    }
    fn caps(&self) -> Caps<'_, u32> {
        Caps { format: None, live_atoms: Some(self), record_live_graph: true, effects: None, checkpoint: None, gc: None }
    }
}

impl AtomBits<u32> for DenseRing {
    fn state(&self, s: &u32, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        let enabled = out.iter().any(|b| b[0] & 1 == 1);
        Ok(vec![u64::from(*s == 0) | u64::from(enabled) << 1])
    }
    fn action(&self, s: &u32, t: &u32) -> Result<Vec<u64>, ModelError> {
        Ok(vec![u64::from(s != t)])
    }
}

/// Under `-spill auto` with a tight `-maxmem` budget (where in-memory CSR
/// construction exceeds `budget / 2` and `live_limit`), `build_graph` streams
/// `tgt` and `edge_pat` to read-only `mmap`-backed files, charges only
/// anonymous heap bytes in `LiveGraph::anon_bytes()`, succeeds where `-spill off`
/// fails with `LIVENESS_MEMORY`, and produces identical verdicts and
/// counterexample lassos to in-memory `Csr`.
#[test]
fn spill_auto_streams_and_maps_csr_under_tight_budget() {
    let scratch = tlx_testkit::TempDir::new("liveness-csr-auto");
    // 5,000 states x 200 edges = 1,000,000 explicit edges (fanout <= 255 so
    // `gedge` stays `Ids::U8`, keeping product capacity ~5.5 MiB):
    // - In-memory CSR build peak is ~5.1 MiB (fails under -maxmem 8M where
    //   live_limit guarantees base + 2 MiB, and exceeds budget / 2 = 4 MiB).
    // - Streamed CSR build peak is ~1.1 MiB (<= 2 MiB headroom) and
    //   anon_bytes is ~25 KiB (vs ~5.0 MiB in-memory).
    let m = DenseRing::new(5_000, 200);
    let props = infinitely_often_zero();
    let alone: Vec<Ltl> = props.iter().map(|(_, f)| f.clone()).collect();
    let budget = 8 << 20;

    // Reference in-memory build and violation lasso.
    let mem_r = explore(&m, &Options { workers: 2, check_deadlock: false, ..Default::default() });
    assert_eq!(mem_r.outcome, Outcome::Ok);
    let mem_g = mem_r.live_graph.expect("mem graph").expect("built");
    assert!(!mem_g.tgt.is_mapped() && !mem_g.edge_pat.is_mapped());
    let mem_anon = mem_g.anon_bytes();
    assert!(mem_anon > 4 << 20, "expected >4 MiB in-memory CSR, got {mem_anon}");
    let input_unfair = LiveInput { props: &props, alone: &alone, fairness: Vec::new(), concrete: false };
    let LiveResult::Violated(want) =
        liveness::check(&m, &input_unfair, &m, 1, usize::MAX, Some(Ok(mem_g)), RssGuard::new(usize::MAX, 0), None)
    else {
        panic!("expected stuttering violation in memory");
    };

    // Under `-spill off` and `-maxmem 8M`, the in-memory CSR exceeds the budget.
    let (_, off_spill) = spilled(&scratch, SpillMode::Off, |_| {});
    let off_r = explore(&m, &Options { workers: 2, check_deadlock: false, maxmem: budget, spill: off_spill, ..Default::default() });
    assert_eq!(off_r.outcome, Outcome::Ok);
    let off_err = off_r.live_graph.expect("recorded result").expect_err("expected -spill off to exceed tight budget");
    assert!(off_err.starts_with(tlx_runtime::explore::LIVENESS_MEMORY), "{off_err}");

    // Under `-spill auto` and the exact same `-maxmem 8M`, CSR streams to mapped
    // files, fits comfortably in memory, and reproduces the exact same verdict
    // and counterexample lasso.
    let (dir, auto_spill) = spilled(&scratch, SpillMode::Auto, |_| {});
    let auto_r =
        explore(&m, &Options { workers: 2, check_deadlock: false, maxmem: budget, spill: auto_spill.clone(), ..Default::default() });
    assert_eq!(auto_r.outcome, Outcome::Ok);
    let auto_g = auto_r.live_graph.expect("recorded graph").expect("streamed CSR should fit within budget");
    assert!(auto_g.fps.is_disk(), "auto streamed fps");
    assert!(auto_g.tgt.is_mapped(), "auto mapped tgt");
    assert!(auto_g.edge_pat.is_mapped(), "auto mapped edge_pat");
    assert_eq!(auto_g.tgt.anon_bytes(), 0);
    assert_eq!(auto_g.edge_pat.anon_bytes(), 0);
    assert_eq!(auto_g.mapped_bytes(), 1_000_000 * 5);
    assert!(auto_g.anon_bytes() < 128 << 10, "expected tiny anonymous CSR footprint, got {}", auto_g.anon_bytes());
    let recorded = auto_g.anon_bytes();
    // Use a 512 MiB guard for the in-process product check (matching
    // `bounded_spill_always_streams_fps_during_graph_build`) so concurrent
    // integration tests sharing this process cannot trip `rss_bytes()`.
    let product_budget = 512 << 20;
    let got = match liveness::check(
        &m,
        &input_unfair,
        &m,
        1,
        usize::MAX,
        Some(Ok(auto_g)),
        RssGuard::new(product_budget, recorded),
        Some(&auto_spill),
    ) {
        LiveResult::Violated(v) => v,
        LiveResult::Holds => panic!("expected stuttering violation on mapped CSR, got Holds"),
        LiveResult::Error(e) => panic!("expected stuttering violation on mapped CSR, got Error({e})"),
        LiveResult::OutOfMemory(msg) => panic!("expected stuttering violation on mapped CSR, got OutOfMemory({msg})"),
    };
    assert_eq!(got.names, want.names);
    assert_eq!(got.lasso.states, want.lasso.states);
    assert_eq!((got.lasso.cycle, got.lasso.close), (want.lasso.cycle, want.lasso.close));
    assert_eq!(auto_spill.counters().used, 0);
    assert!(!dir.exists(), "spill directory must be removed after check");
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ReplayFailAt {
    None,
    InitConstraint,
    SuccAdmits,
    SuccEmit,
}

/// Toy model with a `StoreGc` capability where state `0` branches to `1`
/// (ordinal 0) and `2` (ordinal 1), so exhausting the store during recorded
/// counterexample replay exercises both `constraint_gc` and `admits_gc`
/// (including the ordinal-shift hazard when successor 0 fails before edge 1).
struct ReplayFullModel {
    fail_at: std::sync::atomic::AtomicU8,
    marked_full: AtomicBool,
    admits_seen: AtomicU32,
    inv: Vec<String>,
    acts: Vec<String>,
}

impl ReplayFullModel {
    fn new() -> Self {
        Self {
            fail_at: std::sync::atomic::AtomicU8::new(ReplayFailAt::None as u8),
            marked_full: AtomicBool::new(false),
            admits_seen: AtomicU32::new(0),
            inv: Vec::new(),
            acts: vec!["Next".into()],
        }
    }

    fn mode(&self) -> ReplayFailAt {
        match self.fail_at.load(Ordering::Relaxed) {
            1 => ReplayFailAt::InitConstraint,
            2 => ReplayFailAt::SuccAdmits,
            3 => ReplayFailAt::SuccEmit,
            _ => ReplayFailAt::None,
        }
    }

    fn set_mode(&self, m: ReplayFailAt) {
        self.fail_at.store(m as u8, Ordering::Relaxed);
        self.marked_full.store(false, Ordering::Relaxed);
        self.admits_seen.store(0, Ordering::Relaxed);
    }

    fn store_full() -> ModelError {
        ModelError::of_kind(ErrorKind::StoreFull, "value store budget exhausted during replay")
    }
}

impl StoreGc<u32> for ReplayFullModel {
    fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync> {
        Box::new(())
    }
    fn needs_gc(&self) -> bool {
        false
    }
    fn mark_full(&self) {
        self.marked_full.store(true, Ordering::Relaxed);
    }
    fn mark_state(&self, _s: &u32, _mark: &mut dyn FnMut(u64)) {}
    fn mark_words(&self, _words: &[u64], _mark: &mut dyn FnMut(u64)) {}
    fn collect(&self, visit_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>) -> Result<GcResult, String> {
        visit_roots(&mut |_| {})?;
        Ok(GcResult::default())
    }
}

impl Model for ReplayFullModel {
    type State = u32;
    fn coarse_fingerprint(&self) -> bool {
        false
    }
    fn check_init_property(&self, _s: &u32) -> Result<Option<String>, ModelError> {
        Ok(None)
    }
    fn constraint(&self, _s: &u32) -> Result<bool, ModelError> {
        Ok(true)
    }
    fn constraint_gc(&self, s: &u32, _collect: &mut dyn FnMut(bool) -> bool) -> Result<bool, ModelError> {
        if self.mode() == ReplayFailAt::InitConstraint && *s == 0 {
            return Err(Self::store_full());
        }
        Ok(true)
    }
    fn action_constraint(&self, _s: &u32, _t: &u32) -> Result<bool, ModelError> {
        Ok(true)
    }
    fn action_constraint_gc(&self, s: &u32, t: &u32, _collect: &mut dyn FnMut(bool) -> bool) -> Result<bool, ModelError> {
        if self.mode() == ReplayFailAt::SuccAdmits && *s == 0 {
            self.admits_seen.fetch_add(1, Ordering::Relaxed);
            if *t == 1 {
                return Err(Self::store_full());
            }
        }
        Ok(true)
    }
    fn check_transition(&self, _s: &u32, _t: &u32) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn action_property_names(&self) -> &[String] {
        &self.inv
    }
    fn extra_generated(&self) -> u64 {
        0
    }
    fn stop_requested(&self) -> bool {
        false
    }
    fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }
    fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
        if self.mode() == ReplayFailAt::SuccEmit && *s == 0 {
            return Err(Self::store_full());
        }
        match *s {
            // Ordinal 0 -> state 1 (returns to 0); ordinal 1 -> state 2 (loops on 2, violating []<>(x = 0)).
            0 => {
                if out(1, 0) {
                    let _ = out(2, 0);
                }
            }
            1 => {
                let _ = out(0, 0);
            }
            _ => {
                let _ = out(2, 0);
            }
        }
        Ok(())
    }
    fn fingerprint(&self, s: &u32) -> u64 {
        (*s as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }
    fn check_invariants(&self, _s: &u32) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn invariant_names(&self) -> &[String] {
        &self.inv
    }
    fn action_names(&self) -> &[String] {
        &self.acts
    }
    fn render(&self, s: &u32) -> String {
        format!("/\\ x = {s}")
    }
    fn caps(&self) -> Caps<'_, u32> {
        Caps { format: None, live_atoms: Some(self), record_live_graph: true, effects: None, checkpoint: None, gc: Some(self) }
    }
}

impl AtomBits<u32> for ReplayFullModel {
    fn state(&self, s: &u32, _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        Ok(vec![u64::from(*s == 0)])
    }
    fn action(&self, s: &u32, t: &u32) -> Result<Vec<u64>, ModelError> {
        Ok(vec![u64::from(s != t)])
    }
}

#[test]
fn recorded_replay_propagates_store_full_errors() {
    let m = ReplayFullModel::new();
    let props = infinitely_often_zero();
    let alone: Vec<Ltl> = props.iter().map(|(_, f)| f.clone()).collect();
    let input = LiveInput { props: &props, alone: &alone, fairness: Vec::new(), concrete: false };

    let run = |mode: ReplayFailAt| -> LiveResult<u32> {
        m.set_mode(ReplayFailAt::None);
        let r = explore(&m, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(r.outcome, Outcome::Ok);
        let recorded = r.live_graph.expect("recorded graph");
        m.set_mode(mode);
        liveness::check(&m, &input, &m, 1, usize::MAX, Some(recorded), RssGuard::new(usize::MAX, 0), None)
    };

    // Baseline: counterexample replays cleanly when the store has budget.
    assert!(matches!(run(ReplayFailAt::None), LiveResult::Violated(_)));

    // Exhaustion in initial-state constraint_gc propagates StoreFull (not "cannot be replayed").
    match run(ReplayFailAt::InitConstraint) {
        LiveResult::Error(e) => assert!(e.is_store_full(), "expected StoreFull, got: {e}"),
        LiveResult::Holds => panic!("expected StoreFull on init constraint, got Holds"),
        LiveResult::Violated(_) => panic!("expected StoreFull on init constraint, got Violated"),
        LiveResult::OutOfMemory(m) => panic!("expected StoreFull on init constraint, got OutOfMemory({m})"),
    }
    assert!(m.marked_full.load(Ordering::Relaxed), "expected gc.mark_full() on init constraint StoreFull");

    // Exhaustion in successor admits_gc on ordinal 0 stops immediately without shifting ordinals.
    match run(ReplayFailAt::SuccAdmits) {
        LiveResult::Error(e) => assert!(e.is_store_full(), "expected StoreFull, got: {e}"),
        LiveResult::Holds => panic!("expected StoreFull on successor admits, got Holds"),
        LiveResult::Violated(_) => panic!("expected StoreFull on successor admits, got Violated"),
        LiveResult::OutOfMemory(m) => panic!("expected StoreFull on successor admits, got OutOfMemory({m})"),
    }
    assert!(m.marked_full.load(Ordering::Relaxed), "expected gc.mark_full() on successor admits StoreFull");
    assert_eq!(
        m.admits_seen.load(Ordering::Relaxed),
        1,
        "replay must stop at the first StoreFull successor rather than skipping and shifting ordinals"
    );

    // Exhaustion in action_successors_gc also latches mark_full and propagates StoreFull.
    match run(ReplayFailAt::SuccEmit) {
        LiveResult::Error(e) => assert!(e.is_store_full(), "expected StoreFull, got: {e}"),
        LiveResult::Holds => panic!("expected StoreFull on action_successors_gc, got Holds"),
        LiveResult::Violated(_) => panic!("expected StoreFull on action_successors_gc, got Violated"),
        LiveResult::OutOfMemory(m) => panic!("expected StoreFull on action_successors_gc, got OutOfMemory({m})"),
    }
    assert!(m.marked_full.load(Ordering::Relaxed), "expected gc.mark_full() on action_successors_gc StoreFull");
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LayoutFault {
    None,
    InitConstraint,
    StepAction,
    OrdinarySiblingError,
}

/// A toy model whose CONSTRAINT / ACTION_CONSTRAINT can inject a recoverable
/// layout miss or an ordinary evaluation error during recorded liveness replay.
/// State 0 emits state 1 twice (so an ordinary error on the first sibling
/// transition can still fall through to the valid second sibling), and state 1
/// loops on itself to yield a `[]<>(x = 0)` counterexample.
struct ReplayLayoutModel {
    with_gc: bool,
    fault: std::sync::atomic::AtomicU8,
    admit_calls: AtomicU32,
    marked_full: AtomicBool,
    acts: Vec<String>,
}

impl ReplayLayoutModel {
    fn new(with_gc: bool) -> Self {
        Self {
            with_gc,
            fault: std::sync::atomic::AtomicU8::new(LayoutFault::None as u8),
            admit_calls: AtomicU32::new(0),
            marked_full: AtomicBool::new(false),
            acts: vec!["Next".into()],
        }
    }

    fn fault(&self) -> LayoutFault {
        match self.fault.load(Ordering::Relaxed) {
            1 => LayoutFault::InitConstraint,
            2 => LayoutFault::StepAction,
            3 => LayoutFault::OrdinarySiblingError,
            _ => LayoutFault::None,
        }
    }

    fn set_fault(&self, fault: LayoutFault) {
        self.fault.store(fault as u8, Ordering::Relaxed);
        self.admit_calls.store(0, Ordering::Relaxed);
        self.marked_full.store(false, Ordering::Relaxed);
    }

    fn layout_miss() -> ModelError {
        ModelError::of_kind(ErrorKind::LayoutMiss, "layout miss during replay")
    }

    fn constraint_impl(&self, s: &u32) -> Result<bool, ModelError> {
        if *s == 0 && self.fault() == LayoutFault::InitConstraint {
            return Err(Self::layout_miss());
        }
        Ok(true)
    }

    fn action_constraint_impl(&self, s: &u32, t: &u32) -> Result<bool, ModelError> {
        let call = self.admit_calls.fetch_add(1, Ordering::Relaxed);
        if *s == 0 && *t == 1 {
            match self.fault() {
                LayoutFault::StepAction => return Err(Self::layout_miss()),
                LayoutFault::OrdinarySiblingError if call == 0 => {
                    return Err(ModelError::new("ordinary evaluation error on sibling transition"));
                }
                _ => {}
            }
        }
        Ok(true)
    }
}

impl StoreGc<u32> for ReplayLayoutModel {
    fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync> {
        Box::new(())
    }
    fn needs_gc(&self) -> bool {
        false
    }
    fn mark_full(&self) {
        self.marked_full.store(true, Ordering::Relaxed);
    }
    fn mark_state(&self, _s: &u32, _mark: &mut dyn FnMut(u64)) {}
    fn mark_words(&self, _words: &[u64], _mark: &mut dyn FnMut(u64)) {}
    fn collect(&self, visit_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>) -> Result<GcResult, String> {
        visit_roots(&mut |_| {})?;
        Ok(GcResult::default())
    }
}

impl Model for ReplayLayoutModel {
    type State = u32;
    fn coarse_fingerprint(&self) -> bool {
        false
    }
    fn check_init_property(&self, _s: &u32) -> Result<Option<String>, ModelError> {
        Ok(None)
    }
    fn constraint(&self, s: &u32) -> Result<bool, ModelError> {
        self.constraint_impl(s)
    }
    fn constraint_gc(&self, s: &u32, _collect: &mut dyn FnMut(bool) -> bool) -> Result<bool, ModelError> {
        self.constraint_impl(s)
    }
    fn action_constraint(&self, s: &u32, t: &u32) -> Result<bool, ModelError> {
        self.action_constraint_impl(s, t)
    }
    fn action_constraint_gc(&self, s: &u32, t: &u32, _collect: &mut dyn FnMut(bool) -> bool) -> Result<bool, ModelError> {
        self.action_constraint_impl(s, t)
    }
    fn check_transition(&self, _s: &u32, _t: &u32) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn action_property_names(&self) -> &[String] {
        &[]
    }
    fn extra_generated(&self) -> u64 {
        0
    }
    fn stop_requested(&self) -> bool {
        false
    }
    fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }
    fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
        if *s == 0 {
            let _ = out(1, 0);
            let _ = out(1, 0);
        } else {
            let _ = out(1, 0);
        }
        Ok(())
    }
    fn fingerprint(&self, s: &u32) -> u64 {
        (*s as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }
    fn check_invariants(&self, _s: &u32) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn invariant_names(&self) -> &[String] {
        &[]
    }
    fn action_names(&self) -> &[String] {
        &self.acts
    }
    fn render(&self, s: &u32) -> String {
        format!("/\\ x = {s}")
    }
    fn caps(&self) -> Caps<'_, u32> {
        Caps {
            format: None,
            live_atoms: Some(self),
            record_live_graph: true,
            effects: None,
            checkpoint: None,
            gc: if self.with_gc { Some(self) } else { None },
        }
    }
}

impl AtomBits<u32> for ReplayLayoutModel {
    fn state(&self, s: &u32, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        let enabled = out.iter().any(|b| b[0] & 1 == 1);
        Ok(vec![u64::from(*s == 0) | u64::from(enabled) << 1])
    }
    fn action(&self, s: &u32, t: &u32) -> Result<Vec<u64>, ModelError> {
        Ok(vec![u64::from(s != t)])
    }
}

fn run_recorded_layout_case(m: &ReplayLayoutModel, fault: LayoutFault) -> LiveResult<u32> {
    let props = infinitely_often_zero();
    let alone: Vec<Ltl> = props.iter().map(|(_, f)| f.clone()).collect();
    let input = LiveInput { props: &props, alone: &alone, fairness: Vec::new(), concrete: false };
    m.set_fault(LayoutFault::None);
    let r = explore(m, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(r.outcome, Outcome::Ok);
    let recorded = r.live_graph.expect("recorded graph");
    m.set_fault(fault);
    liveness::check(m, &input, m, 1, usize::MAX, Some(recorded), RssGuard::new(usize::MAX, 0), None)
}

#[test]
fn recorded_replay_propagates_layout_miss_and_skips_ordinary_sibling_errors() {
    for with_gc in [false, true] {
        let m = ReplayLayoutModel::new(with_gc);
        assert!(matches!(run_recorded_layout_case(&m, LayoutFault::None), LiveResult::Violated(_)), "with_gc={with_gc}");

        match run_recorded_layout_case(&m, LayoutFault::InitConstraint) {
            LiveResult::Error(e) => assert!(e.is_layout_miss(), "with_gc={with_gc}: expected LayoutMiss, got: {e}"),
            LiveResult::Holds => panic!("with_gc={with_gc}: expected LayoutMiss, got Holds"),
            LiveResult::Violated(_) => panic!("with_gc={with_gc}: expected LayoutMiss, got Violated"),
            LiveResult::OutOfMemory(msg) => panic!("with_gc={with_gc}: expected LayoutMiss, got OutOfMemory({msg})"),
        }

        match run_recorded_layout_case(&m, LayoutFault::StepAction) {
            LiveResult::Error(e) => assert!(e.is_layout_miss(), "with_gc={with_gc}: expected LayoutMiss, got: {e}"),
            LiveResult::Holds => panic!("with_gc={with_gc}: expected LayoutMiss, got Holds"),
            LiveResult::Violated(_) => panic!("with_gc={with_gc}: expected LayoutMiss, got Violated"),
            LiveResult::OutOfMemory(msg) => panic!("with_gc={with_gc}: expected LayoutMiss, got OutOfMemory({msg})"),
        }

        match run_recorded_layout_case(&m, LayoutFault::OrdinarySiblingError) {
            LiveResult::Violated(v) => assert_eq!(v.names, ["P"], "with_gc={with_gc}"),
            LiveResult::Holds => panic!("with_gc={with_gc}: expected sibling violation, got Holds"),
            LiveResult::Error(e) => panic!("with_gc={with_gc}: expected sibling violation, got Error({e})"),
            LiveResult::OutOfMemory(msg) => panic!("with_gc={with_gc}: expected sibling violation, got OutOfMemory({msg})"),
        }
    }
}

struct LiveAtomsGc {
    collects: AtomicUsize,
    marked: Mutex<Vec<u64>>,
}

impl StoreGc<u32> for LiveAtomsGc {
    fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync> {
        Box::new(())
    }
    fn needs_gc(&self) -> bool {
        false
    }
    fn mark_full(&self) {}
    fn mark_state(&self, s: &u32, mark: &mut dyn FnMut(u64)) {
        mark(*s as u64);
    }
    fn mark_words(&self, words: &[u64], mark: &mut dyn FnMut(u64)) {
        for &w in words {
            mark(w);
        }
    }
    fn collect(&self, visit_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>) -> Result<GcResult, String> {
        self.collects.fetch_add(1, Ordering::SeqCst);
        let mut marked = self.marked.lock().unwrap();
        visit_roots(&mut |h| marked.push(h))?;
        Ok(GcResult::default())
    }
}

struct LiveErrorsGcModel {
    gc: LiveAtomsGc,
    acts: Vec<String>,
}

impl Model for LiveErrorsGcModel {
    type State = u32;
    tlx_runtime::model_without_checks!();
    fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }
    fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
        out((*s + 1) % 2, 0);
        Ok(())
    }
    fn fingerprint(&self, s: &u32) -> u64 {
        (*s as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }
    fn check_invariants(&self, _s: &u32) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn invariant_names(&self) -> &[String] {
        &[]
    }
    fn action_names(&self) -> &[String] {
        &self.acts
    }
    fn render(&self, s: &u32) -> String {
        format!("/\\ x = {s}")
    }
    fn caps(&self) -> Caps<'_, u32> {
        Caps { format: None, live_atoms: Some(self), record_live_graph: true, effects: None, checkpoint: None, gc: Some(&self.gc) }
    }
}

impl AtomBits<u32> for LiveErrorsGcModel {
    fn state(&self, s: &u32, _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        Ok(vec![u64::from(*s == 0)])
    }
    fn action(&self, s: &u32, t: &u32) -> Result<Vec<u64>, ModelError> {
        Ok(vec![u64::from(s != t)])
    }
}

struct RetryAtoms {
    init_calls: AtomicUsize,
    expanded_calls: AtomicUsize,
}

impl SearchAtoms<u32> for RetryAtoms {
    fn slot_count(&self) -> Result<usize, ModelError> {
        Ok(1)
    }
    fn init_slot(&self, _slot: usize, _s: &u32, _need_bits: bool) -> Result<Vec<u64>, ModelError> {
        if self.init_calls.fetch_add(1, Ordering::SeqCst) == 0 {
            return Err(ModelError::of_kind(ErrorKind::StoreFull, "atoms init store full"));
        }
        Ok(Vec::new())
    }
    fn expand_slot(&self, _slot: usize, _s: &u32, _succ: &[u32], _need_bits: bool) -> Result<liveness::SlotExpansion, ModelError> {
        if self.expanded_calls.fetch_add(1, Ordering::SeqCst) == 0 {
            return Err(ModelError::of_kind(ErrorKind::StoreFull, "atoms expanded store full"));
        }
        Ok(liveness::SlotExpansion::default())
    }
    fn eval_state_atom(&self, _s: &u32, _atom: u32) -> Result<bool, ModelError> {
        Ok(false)
    }
    fn eval_action_atom(&self, _s: &u32, _t: &u32, _atom: u32) -> Result<bool, ModelError> {
        Ok(false)
    }
}

#[test]
fn live_errors_retries_store_full_atoms_through_gc_park() {
    let m =
        LiveErrorsGcModel { gc: LiveAtomsGc { collects: AtomicUsize::new(0), marked: Mutex::new(Vec::new()) }, acts: vec!["Next".into()] };
    let props = infinitely_often_zero();
    let alone: Vec<Ltl> = props.iter().map(|(_, f)| f.clone()).collect();
    let input = LiveInput { props: &props, alone: &alone, fairness: Vec::new(), concrete: false };
    let atoms = RetryAtoms { init_calls: AtomicUsize::new(0), expanded_calls: AtomicUsize::new(0) };
    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
    let found = liveness::find_error(&m, &input, &m, &atoms, &opts, false, &|| {});
    assert!(found.is_none(), "retried atoms complete without a liveness error");
    assert_eq!(atoms.init_calls.load(Ordering::SeqCst), 2, "init atom retried after park");
    assert!(atoms.expanded_calls.load(Ordering::SeqCst) >= 2, "expanded atom retried after park");
    assert!(m.gc.collects.load(Ordering::SeqCst) >= 2, "GC ran for both retries");
    let marked = m.gc.marked.lock().unwrap().clone();
    assert!(marked.contains(&0) && marked.contains(&1), "park rooted the state and its successors: {marked:?}");
}

/// Cyclic model `(x, level)` whose fingerprint depends only on `x`, so closing
/// the cycle `n - 1 -> 0` produces a `!is_new` back-edge at destination
/// `level = n + 1` (and a self-loop at `level = 2` when `n == 1`).
struct BackEdgeTableauModel {
    n: u32,
    has_effects: bool,
    record_live_graph: bool,
    coarse: bool,
    with_rejected: bool,
    fail_at_level: Option<u32>,
    init_probed: Mutex<Vec<(u32, u32)>>,
    tableau_probed: Mutex<Vec<(u32, u32)>>,
    acts: Vec<String>,
}

impl BackEdgeTableauModel {
    fn new(n: u32, has_effects: bool, record_live_graph: bool, coarse: bool, fail_at_level: Option<u32>) -> Self {
        Self {
            n,
            has_effects,
            record_live_graph,
            coarse,
            with_rejected: true,
            fail_at_level,
            init_probed: Mutex::new(Vec::new()),
            tableau_probed: Mutex::new(Vec::new()),
            acts: vec!["Next".into()],
        }
    }
}

impl Model for BackEdgeTableauModel {
    type State = (u32, u32);

    fn coarse_fingerprint(&self) -> bool {
        self.coarse
    }
    fn check_init_property(&self, _s: &(u32, u32)) -> Result<Option<String>, ModelError> {
        Ok(None)
    }
    fn constraint(&self, &(x, _): &(u32, u32)) -> Result<bool, ModelError> {
        Ok(x < self.n)
    }
    fn action_constraint(&self, _s: &(u32, u32), _t: &(u32, u32)) -> Result<bool, ModelError> {
        Ok(true)
    }
    fn check_transition(&self, _s: &(u32, u32), _t: &(u32, u32)) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn action_property_names(&self) -> &[String] {
        &[]
    }
    fn extra_generated(&self) -> u64 {
        0
    }
    fn stop_requested(&self) -> bool {
        false
    }
    fn init_states(&self, out: &mut dyn FnMut((u32, u32))) -> Result<(), ModelError> {
        out((0, 1));
        Ok(())
    }
    fn successors(&self, &(x, level): &(u32, u32), out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<(), ModelError> {
        if out(((x + 1) % self.n, level + 1), 0) && self.with_rejected {
            let _ = out((self.n + 99, level + 1), 0);
        }
        Ok(())
    }
    fn fingerprint(&self, &(x, _): &(u32, u32)) -> u64 {
        (x as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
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
    fn render(&self, &(x, level): &(u32, u32)) -> String {
        format!("/\\ x = {x} (* level {level} *)")
    }
    fn caps(&self) -> Caps<'_, (u32, u32)> {
        Caps { format: None, live_atoms: Some(self), record_live_graph: self.record_live_graph, effects: None, checkpoint: None, gc: None }
    }
}

impl AtomBits<(u32, u32)> for BackEdgeTableauModel {
    fn state(&self, &(x, _): &(u32, u32), _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        Ok(vec![u64::from(x == 0)])
    }
    fn action(&self, &(sx, _): &(u32, u32), &(tx, _): &(u32, u32)) -> Result<Vec<u64>, ModelError> {
        Ok(vec![u64::from(sx != tx)])
    }
    fn init_tableau(&self, &s: &(u32, u32)) -> Result<(), ModelError> {
        self.init_probed.lock().unwrap().push(s);
        Ok(())
    }
    fn tableau(&self, &t: &(u32, u32)) -> Result<(), ModelError> {
        self.tableau_probed.lock().unwrap().push(t);
        if self.fail_at_level == Some(t.1) {
            return Err(ModelError::of_kind(ErrorKind::DivisionByZero, "back-edge tableau div0"));
        }
        Ok(())
    }
    fn has_effects(&self) -> bool {
        self.has_effects
    }
}

#[test]
fn tableau_back_edge_probing_tracks_atom_effects_without_duplicating_graph() {
    let opts = |workers| Options { workers, check_deadlock: false, ..Default::default() };

    // 1. Effectful atoms (`has_effects == true`) probe `!is_new` admitted
    //    back-edges and self-loops at destination `level = s.level + 1` in both
    //    `EdgeRec` (`record_live_graph = true`) and `LiveProbe` (`false`), while
    //    never probing constraint-rejected successors and never duplicating
    //    recorded graph nodes or edges.
    for n in [1u32, 3] {
        let want_probed: Vec<(u32, u32)> = (0..n).map(|k| ((k + 1) % n, k + 2)).collect();
        for record_live_graph in [true, false] {
            let m = BackEdgeTableauModel::new(n, true, record_live_graph, false, None);
            let r = explore(&m, &opts(1));
            assert_eq!(r.outcome, Outcome::Ok, "n={n} rec={record_live_graph}");
            assert!(r.live_error.is_none(), "n={n} rec={record_live_graph}");
            assert_eq!(r.live_atoms_ok, record_live_graph, "n={n} rec={record_live_graph}");
            assert_eq!(*m.init_probed.lock().unwrap(), vec![(0, 1)]);
            assert_eq!(
                *m.tableau_probed.lock().unwrap(),
                want_probed,
                "effectful atoms must probe every admitted transition including back-edge (n={n} rec={record_live_graph})"
            );
            if record_live_graph {
                let g = r.live_graph.expect("recorded graph").expect("built");
                assert_eq!(g.fps.len(), n as usize, "no duplicate graph nodes (n={n})");
                assert_eq!(g.tgt.len(), n as usize, "no duplicate graph edges (n={n})");
            } else {
                assert!(r.live_graph.is_none());
            }

            // Failing on the back-edge at destination `level = n + 1` surfaces
            // `live_error` and clears `live_atoms_ok` (1 worker and 2 workers).
            for workers in [1usize, 2] {
                let mf = BackEdgeTableauModel::new(n, true, record_live_graph, false, Some(n + 1));
                let rf = explore(&mf, &opts(workers));
                assert_eq!(rf.outcome, Outcome::Ok, "n={n} rec={record_live_graph} w={workers}");
                assert!(!rf.live_atoms_ok, "n={n} rec={record_live_graph} w={workers}");
                assert!(rf.live_graph.is_none(), "n={n} rec={record_live_graph} w={workers}");
                let err = rf.live_error.expect("back-edge tableau error must be reported");
                assert_eq!(err.kind, ErrorKind::DivisionByZero);
                assert_eq!(err.message, "back-edge tableau div0");
                assert_eq!(*mf.tableau_probed.lock().unwrap(), want_probed);
            }
        }
    }

    // 2. Coarse-fingerprint `LiveProbe` with `has_effects == true` probes each
    //    admitted transition once without double-probing (1 and 2 workers).
    for workers in [1usize, 2] {
        let m = BackEdgeTableauModel::new(3, true, false, true, None);
        let r = explore(&m, &opts(workers));
        assert_eq!(r.outcome, Outcome::Ok, "coarse w={workers}");
        assert!(r.live_error.is_none(), "coarse w={workers}");
        assert_eq!(*m.tableau_probed.lock().unwrap(), vec![(1, 2), (2, 3), (0, 4)], "coarse w={workers}");
    }

    // 3. Pure atoms (`has_effects == false`, `!coarse_fingerprint()`) keep
    //    O(1)-per-distinct-state probing and skip `!is_new` back-edges.
    for n in [1u32, 3] {
        let want_distinct: Vec<(u32, u32)> = (1..n).map(|k| (k, k + 1)).collect();
        for record_live_graph in [true, false] {
            let m = BackEdgeTableauModel::new(n, false, record_live_graph, false, Some(n + 1));
            let r = explore(&m, &opts(1));
            assert_eq!(r.outcome, Outcome::Ok, "pure n={n} rec={record_live_graph}");
            assert!(r.live_error.is_none(), "pure atoms must not probe back-edge (n={n} rec={record_live_graph})");
            assert_eq!(r.live_atoms_ok, record_live_graph, "pure n={n} rec={record_live_graph}");
            assert_eq!(*m.init_probed.lock().unwrap(), vec![(0, 1)]);
            assert_eq!(*m.tableau_probed.lock().unwrap(), want_distinct, "pure n={n} rec={record_live_graph}");
        }
    }
}
