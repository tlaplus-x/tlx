//! Recorded quotient liveness checking and finite-orbit concrete lasso
//! unrolling (`tlx_runtime::liveness::recorded_quotient`).

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use tlx_live::Ltl;
use tlx_runtime::liveness::{self, LiveInput, LiveResult};
use tlx_runtime::mem::RssGuard;
use tlx_runtime::{explore, AtomBits, Caps, ErrorKind, GcResult, Model, ModelError, Options, Outcome, StoreGc};

macro_rules! coarse_model_without_checks {
    () => {
        fn coarse_fingerprint(&self) -> bool {
            true
        }
        fn check_init_property(&self, _s: &Self::State) -> Result<Option<String>, ModelError> {
            Ok(None)
        }
        fn constraint(&self, _s: &Self::State) -> Result<bool, ModelError> {
            Ok(true)
        }
        fn action_constraint(&self, _s: &Self::State, _t: &Self::State) -> Result<bool, ModelError> {
            Ok(true)
        }
        fn check_transition(&self, _s: &Self::State, _t: &Self::State) -> Result<Option<usize>, ModelError> {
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
    };
}

/// A concrete twist-cycle model: `n` states in a single quotient orbit
/// (`fp = 0x100`), optionally preceded by a concrete prefix state (`u32::MAX`)
/// in a distinct orbit (`fp = 0x200`).
///
/// State `k < n` transitions to `(k + 1) % n` (a `k`-twist on the single
/// quotient orbit). When `prefix` is true, initial state is `u32::MAX` -> `0`.
struct TwistModel {
    n: u32,
    prefix: bool,
    inv: Vec<String>,
    acts: Vec<String>,
}

impl TwistModel {
    fn new(n: u32, prefix: bool) -> Self {
        Self { n, prefix, inv: Vec::new(), acts: vec!["Step".into()] }
    }
}

impl Model for TwistModel {
    type State = u32;
    coarse_model_without_checks!();

    fn state_eq(&self, a: &u32, b: &u32) -> bool {
        a == b
    }

    fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
        out(if self.prefix { u32::MAX } else { 0 });
        Ok(())
    }

    fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
        if *s == u32::MAX {
            out(0, 0);
        } else {
            out((*s + 1) % self.n, 0);
        }
        Ok(())
    }

    fn fingerprint(&self, s: &u32) -> u64 {
        if *s == u32::MAX {
            0x200
        } else {
            0x100
        }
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
        format!("/\\ s = {s}")
    }

    fn caps(&self) -> Caps<'_, u32> {
        Caps { format: None, live_atoms: Some(self), record_live_graph: true, effects: None, checkpoint: None, gc: None }
    }
}

impl AtomBits<u32> for TwistModel {
    fn state(&self, _s: &u32, _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        // State atom 0 is always FALSE (violating `[]<>P`).
        Ok(vec![0])
    }

    fn action(&self, s: &u32, t: &u32) -> Result<Vec<u64>, ModelError> {
        Ok(vec![u64::from(s != t)])
    }
}

fn check_recorded<M: Model + AtomBits<M::State>>(m: &M, prop: Ltl) -> LiveResult<M::State> {
    let props = vec![("Live".to_string(), prop.clone())];
    let alone = vec![prop];
    let input = LiveInput { props: &props, alone: &alone, fairness: Vec::new(), concrete: false };
    let r = explore(m, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(r.outcome, Outcome::Ok);
    let recorded = r.live_graph.expect("recorded quotient live graph");
    liveness::check(m, &input, m, 1, usize::MAX, Some(recorded), RssGuard::new(usize::MAX, 0), None)
}

#[test]
fn twist_cycle_unrolls_to_distinct_concrete_states() {
    // `[]<>(State(0) /\ Action(0))`: requires taking the non-stuttering twist step
    // (or violating `[]<>State(0)` on the non-stuttering cycle when forced by fairness).
    // Here use `[]<>(State(0)) \/ <>[](~Action(0))` so stuttering satisfies the
    // property (`Action(0) = 0`) and ONLY the non-stuttering twist cycle violates it.
    let prop = Ltl::Or(vec![
        Ltl::Always(Box::new(Ltl::Eventually(Box::new(Ltl::State(0))))),
        Ltl::Eventually(Box::new(Ltl::Always(Box::new(Ltl::Not(Box::new(Ltl::Action(0))))))),
    ]);

    // k = 2 swap twist: 1 quotient state -> 2-state concrete cycle 0 -> 1 -> 0.
    let m2 = TwistModel::new(2, false);
    let LiveResult::Violated(v2) = check_recorded(&m2, prop.clone()) else {
        panic!("k = 2 twist cycle must violate prop");
    };
    assert_eq!(v2.names, ["Live"]);
    assert!(!v2.lasso.stuttering());
    assert_eq!(v2.lasso.cycle, 0);
    let states2: Vec<u32> = v2.lasso.states.iter().map(|(s, _)| *s).collect();
    assert_eq!(states2, vec![0, 1]);

    // k = 3 rotation twist: 1 quotient state -> 3-state concrete cycle 0 -> 1 -> 2 -> 0.
    let m3 = TwistModel::new(3, false);
    let LiveResult::Violated(v3) = check_recorded(&m3, prop.clone()) else {
        panic!("k = 3 twist cycle must violate prop");
    };
    assert_eq!(v3.names, ["Live"]);
    assert!(!v3.lasso.stuttering());
    assert_eq!(v3.lasso.cycle, 0);
    let states3: Vec<u32> = v3.lasso.states.iter().map(|(s, _)| *s).collect();
    assert_eq!(states3, vec![0, 1, 2]);

    // Non-zero prefix (`u32::MAX`) + k = 2 twist cycle: u32::MAX -> 0 -> 1 -> 0.
    let mp = TwistModel::new(2, true);
    let LiveResult::Violated(vp) = check_recorded(&mp, prop) else {
        panic!("prefixed twist cycle must violate prop");
    };
    assert_eq!(vp.names, ["Live"]);
    assert!(!vp.lasso.stuttering());
    assert_eq!(vp.lasso.cycle, 1);
    let states_p: Vec<u32> = vp.lasso.states.iter().map(|(s, _)| *s).collect();
    assert_eq!(states_p, vec![u32::MAX, 0, 1]);
}

/// Model whose single quotient orbit (`fp = 0x100`) has concrete transition
/// `0 -> 1 -> 1` (closure at `i = 1 > 0` rather than `i = 0`), plus a second
/// edge `0 -> 2` with a different action-atom pattern to test action-pattern
/// disambiguation to the same target orbit.
struct ClosureAndMultiEdgeModel {
    inv: Vec<String>,
    acts: Vec<String>,
}

impl Model for ClosureAndMultiEdgeModel {
    type State = u32;
    coarse_model_without_checks!();

    fn state_eq(&self, a: &u32, b: &u32) -> bool {
        a == b
    }

    fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }

    fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
        match *s {
            // Two successors in the SAME orbit (`fp = 0x100`) with distinct action atoms:
            // - edge to `2` has action bit 0 = 0 (first emitted!)
            // - edge to `1` has action bit 0 = 1
            0 => {
                if out(2, 0) {
                    let _ = out(1, 1);
                }
            }
            1 => {
                // Self-loop with action bit 0 = 1 -> concrete closure at `i = 1` (`0 -> 1 -> 1`).
                let _ = out(1, 1);
            }
            _ => {
                let _ = out(2, 0);
            }
        }
        Ok(())
    }

    fn fingerprint(&self, _s: &u32) -> u64 {
        0x100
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
        format!("/\\ s = {s}")
    }

    fn caps(&self) -> Caps<'_, u32> {
        Caps { format: None, live_atoms: Some(self), record_live_graph: true, effects: None, checkpoint: None, gc: None }
    }
}

impl AtomBits<u32> for ClosureAndMultiEdgeModel {
    fn state(&self, _s: &u32, _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        Ok(vec![0])
    }

    fn action(&self, _s: &u32, t: &u32) -> Result<Vec<u64>, ModelError> {
        // Action atom 0 is TRUE iff transitioning to state `1`.
        Ok(vec![u64::from(*t == 1)])
    }
}

#[test]
fn quotient_replay_disambiguates_action_bits_and_closes_at_nonzero_index() {
    let m = ClosureAndMultiEdgeModel { inv: Vec::new(), acts: vec!["Zero".into(), "One".into()] };
    // Violated ONLY by a behavior that takes the `Action(0) == 1` edge forever
    // (`0 -> 1 -> 1 -> ...`), NOT the first-emitted `0 -> 2` edge (`Action(0) == 0`).
    let prop = Ltl::Eventually(Box::new(Ltl::Always(Box::new(Ltl::Not(Box::new(Ltl::Action(0)))))));
    let LiveResult::Violated(v) = check_recorded(&m, prop) else {
        panic!("expected violation via Action(0) = 1 edge");
    };
    assert_eq!(v.names, ["Live"]);
    // Concrete path is `0 -> 1` (looping on `1`), so state `0` is prefix and state `1` is the cycle.
    let states: Vec<u32> = v.lasso.states.iter().map(|(s, _)| *s).collect();
    assert_eq!(states, vec![0, 1]);
    assert_eq!(v.lasso.cycle, 1);
    assert!(v.lasso.stuttering());
}

/// GC-backed twist model that injects `StoreFull` on the first `AtomBits::action`
/// call during quotient replay (requiring GC + `transient_fallback` retry) and
/// checks that `set_transient_fallback(false)` is restored on exit.
struct GcTwistModel {
    inner: TwistModel,
    replay_phase: AtomicBool,
    inject_once: AtomicBool,
    fallback_active: AtomicBool,
    fallback_seen_true: AtomicBool,
    gc_collects: AtomicUsize,
    marked_states: AtomicUsize,
}

impl GcTwistModel {
    fn new() -> Self {
        Self {
            inner: TwistModel::new(2, false),
            replay_phase: AtomicBool::new(false),
            inject_once: AtomicBool::new(true),
            fallback_active: AtomicBool::new(false),
            fallback_seen_true: AtomicBool::new(false),
            gc_collects: AtomicUsize::new(0),
            marked_states: AtomicUsize::new(0),
        }
    }
}

impl StoreGc<u32> for GcTwistModel {
    fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync> {
        Box::new(())
    }

    fn needs_gc(&self) -> bool {
        false
    }

    fn mark_full(&self) {}

    fn set_transient_fallback(&self, enabled: bool) {
        self.fallback_active.store(enabled, Ordering::SeqCst);
        if enabled {
            self.fallback_seen_true.store(true, Ordering::SeqCst);
        }
    }

    fn mark_state(&self, _s: &u32, _mark: &mut dyn FnMut(u64)) {
        self.marked_states.fetch_add(1, Ordering::Relaxed);
    }

    fn mark_words(&self, _words: &[u64], _mark: &mut dyn FnMut(u64)) {}

    fn collect(&self, visit_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>) -> Result<GcResult, String> {
        self.gc_collects.fetch_add(1, Ordering::Relaxed);
        visit_roots(&mut |_| {})?;
        Ok(GcResult::default())
    }
}

impl Model for GcTwistModel {
    type State = u32;
    coarse_model_without_checks!();

    fn state_eq(&self, a: &u32, b: &u32) -> bool {
        a == b
    }

    fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
        self.inner.init_states(out)
    }

    fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
        self.inner.successors(s, out)
    }

    fn fingerprint(&self, s: &u32) -> u64 {
        self.inner.fingerprint(s)
    }

    fn check_invariants(&self, s: &u32) -> Result<Option<usize>, ModelError> {
        self.inner.check_invariants(s)
    }

    fn invariant_names(&self) -> &[String] {
        self.inner.invariant_names()
    }

    fn action_names(&self) -> &[String] {
        self.inner.action_names()
    }

    fn render(&self, s: &u32) -> String {
        self.inner.render(s)
    }

    fn caps(&self) -> Caps<'_, u32> {
        Caps { format: None, live_atoms: Some(self), record_live_graph: true, effects: None, checkpoint: None, gc: Some(self) }
    }
}

impl AtomBits<u32> for GcTwistModel {
    fn state(&self, s: &u32, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        self.inner.state(s, out)
    }

    fn action(&self, s: &u32, t: &u32) -> Result<Vec<u64>, ModelError> {
        // Inject `StoreFull` during replay until `transient_fallback` is enabled,
        // exercising both GC retry stages and RAII fallback restoration.
        if self.replay_phase.load(Ordering::SeqCst)
            && !self.fallback_active.load(Ordering::SeqCst)
            && self.inject_once.load(Ordering::SeqCst)
        {
            return Err(ModelError::of_kind(ErrorKind::StoreFull, "injected store full during quotient replay"));
        }
        if self.replay_phase.load(Ordering::SeqCst) && self.fallback_active.load(Ordering::SeqCst) {
            self.inject_once.store(false, Ordering::SeqCst);
        }
        self.inner.action(s, t)
    }
}

#[test]
fn gc_backed_quotient_replay_marks_roots_retries_and_restores_fallback() {
    let m = GcTwistModel::new();
    let prop = Ltl::Or(vec![
        Ltl::Always(Box::new(Ltl::Eventually(Box::new(Ltl::State(0))))),
        Ltl::Eventually(Box::new(Ltl::Always(Box::new(Ltl::Not(Box::new(Ltl::Action(0))))))),
    ]);
    let props = vec![("Live".to_string(), prop.clone())];
    let alone = vec![prop];
    let input = LiveInput { props: &props, alone: &alone, fairness: Vec::new(), concrete: false };
    let r = explore(&m, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(r.outcome, Outcome::Ok);
    let recorded = r.live_graph.expect("recorded quotient live graph");

    m.replay_phase.store(true, Ordering::SeqCst);
    let LiveResult::Violated(v) = liveness::check(&m, &input, &m, 1, usize::MAX, Some(recorded), RssGuard::new(usize::MAX, 0), None) else {
        panic!("expected GC-backed quotient replay to recover and produce violation");
    };
    assert_eq!(v.names, ["Live"]);
    let states: Vec<u32> = v.lasso.states.iter().map(|(s, _)| *s).collect();
    assert_eq!(states, vec![0, 1]);
    assert!(m.gc_collects.load(Ordering::Relaxed) >= 2, "GC collection must run on StoreFull retry");
    assert!(m.marked_states.load(Ordering::Relaxed) > 0, "path/cur roots must be marked during GC");
    assert!(m.fallback_seen_true.load(Ordering::SeqCst), "transient fallback must engage on second retry stage");
    assert!(!m.fallback_active.load(Ordering::SeqCst), "RAII guard must restore transient_fallback(false)");
}
