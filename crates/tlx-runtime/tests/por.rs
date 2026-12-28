//! Integration tests for `TransitionPor` partial-order reduction:
//! multi-arrival BFS sleep-set intersection & delta wakeups, GSEA Open/Closed
//! BFS cycle proviso, stubborn state collapse, deadlock preservation,
//! constraints/action-properties, 64-action boundaries, equivariant symmetry,
//! `MemBudget` freezing, and `StoreGc` root safety.

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;

use tlx_runtime::{
    explore, Caps, ErrorKind, FpConfig, GcEvent, GcResult, Model, ModelError, Options, Outcome, PorSelection, StoreGc, TraceStep,
    TransitionPor, MAX_POR_ACTIONS,
};

fn opts(workers: usize, check_deadlock: bool) -> Options {
    Options { workers, check_deadlock, fp: FpConfig::growing(1 << 20).with_initial(1024), ..Default::default() }
}

fn fp_mix(v: u64) -> u64 {
    v.wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A_1234_5678
}

fn sweep_all<M: Model>(m: &M, s: &M::State, out: &mut dyn FnMut(M::State, u32) -> bool) -> Result<(), ModelError> {
    for a in 0..m.action_names().len() as u32 {
        if !m.action_successors(s, a, out)? {
            break;
        }
    }
    Ok(())
}

/// Verify that `trace` is a non-empty valid concrete path of `model` starting
/// at an initial state and following valid transitions of `model`.
fn assert_valid_trace<M: Model>(model: &M, trace: &[TraceStep<M::State>])
where
    M::State: PartialEq + std::fmt::Debug,
{
    assert!(!trace.is_empty(), "counterexample trace must be non-empty");
    let mut inits = Vec::new();
    model.init_states(&mut |s| inits.push(s)).expect("init_states");
    assert!(inits.contains(&trace[0].state), "trace[0] {:?} is not an initial state", trace[0].state);
    assert!(trace[0].action.is_none(), "initial step must have action = None");
    for w in trace.windows(2) {
        let act = w[1].action.expect("non-initial trace step must record an action");
        let mut succs = Vec::new();
        model
            .action_successors(&w[0].state, act, &mut |t, a| {
                assert_eq!(a, act);
                succs.push(t);
                true
            })
            .expect("action_successors");
        assert!(
            succs.contains(&w[1].state),
            "step {:?} --({})--> {:?} is not a valid transition (got {:?})",
            w[0].state,
            act,
            w[1].state,
            succs
        );
    }
}

// ============================================================================
// 1. Diamond Sleep-Set Transition Pruning (k-dimensional hypercube, 1w & 4w)
// ============================================================================

struct Hypercube {
    bidirectional: bool,
    enable_por: bool,
    actions: Vec<String>,
}

impl Hypercube {
    fn new(k: usize, bidirectional: bool, enable_por: bool) -> Self {
        Self { bidirectional, enable_por, actions: (0..k).map(|i| format!("Flip{i}")).collect() }
    }
}

impl TransitionPor<u64> for Hypercube {
    fn select_actions(&self, _s: &u64) -> Result<PorSelection, ModelError> {
        Ok(PorSelection { stubborn_mask: u64::MAX, requires_cycle_proviso: false })
    }

    fn independent_with(&self, action: u32) -> u64 {
        !(1u64 << action)
    }
}

impl Model for Hypercube {
    type State = u64;
    tlx_runtime::model_without_checks!();

    fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }

    fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
        sweep_all(self, s, out)
    }

    fn action_successors(&self, s: &u64, action: u32, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<bool, ModelError> {
        let bit = 1u64 << action;
        if self.bidirectional {
            Ok(out(s ^ bit, action))
        } else if (s & bit) == 0 {
            Ok(out(s | bit, action))
        } else {
            Ok(true)
        }
    }

    fn fingerprint(&self, s: &u64) -> u64 {
        fp_mix(*s)
    }

    fn check_invariants(&self, _s: &u64) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }

    fn invariant_names(&self) -> &[String] {
        &[]
    }

    fn action_names(&self) -> &[String] {
        &self.actions
    }

    fn render(&self, s: &u64) -> String {
        format!("bits={s:#b}")
    }

    fn transition_por(&self) -> Option<&dyn TransitionPor<u64>> {
        self.enable_por.then_some(self)
    }
}

#[test]
fn hypercube_sleep_set_prunes_to_exact_spanning_tree_1w_and_4w() {
    let k = 10usize;
    let expected_states = 1u64 << k; // 1,024

    // Baseline without POR: 1,024 distinct states, 5,120 raw transitions.
    let base = Hypercube::new(k, false, false);
    let r_base = explore(&base, &opts(1, false));
    assert_eq!(r_base.outcome, Outcome::Ok);
    assert_eq!(r_base.stats.distinct, expected_states);
    assert_eq!(r_base.stats.generated - r_base.stats.init_generated, (k as u64) * (expected_states / 2));

    // Sleep-set POR visits all 1,024 distinct states with exact spanning tree: 1,023 transitions!
    let por = Hypercube::new(k, false, true);
    for workers in [1, 4] {
        let r = explore(&por, &opts(workers, false));
        assert_eq!(r.outcome, Outcome::Ok, "workers={workers}");
        assert_eq!(r.stats.distinct, expected_states, "workers={workers}");
        assert_eq!(
            r.stats.generated - r.stats.init_generated,
            expected_states - 1,
            "workers={workers}: sleep-set POR must emit exact spanning tree (1,023 transitions)"
        );
    }

    // Bidirectional 6D hypercube (64 states, 384 raw transitions): visits all 64 states on 1w & 4w
    // with substantial transition reduction.
    let bi_base = Hypercube::new(6, true, false);
    let r_bi_base = explore(&bi_base, &opts(1, false));
    assert_eq!(r_bi_base.stats.distinct, 64);
    assert_eq!(r_bi_base.stats.generated - r_bi_base.stats.init_generated, 384);

    let bi_por = Hypercube::new(6, true, true);
    for workers in [1, 4] {
        let r = explore(&bi_por, &opts(workers, false));
        assert_eq!(r.outcome, Outcome::Ok, "workers={workers}");
        assert_eq!(r.stats.distinct, 64, "workers={workers}");
        let trans = r.stats.generated - r.stats.init_generated;
        assert!(trans < 150, "workers={workers}: expected strong sleep-set reduction on bidirectional hypercube, got {trans}");
    }
}

// ============================================================================
// 2. Multi-Arrival Asymmetric Sleep-Mask Soundness & Delta Wakeup (1w & 4w)
// ============================================================================

/// States:
/// - `0`: initial state `s0`
/// - `1`: safe dead-end reached via `s0 --a0--> 1`
/// - `2`: shared target `t`
///   - Short path (depth 2): `s0 --a1--> t` arrives with `a0` SLEPT (since `a0`
///     and `a1` are declared independent and `a0 < a1`)!
///   - Longer path (depth 3): `s0 --a2--> mid(3) --a2--> t` arrives with `a0`
///     UNSLEPT (since `a2` is NOT independent with `a0`)!
/// - `3`: intermediate state `mid`
/// - `4`: unique violation `bad` reached ONLY via `t --a0--> bad` (or, when
///   `corner_mode == true`, `t --a0--> 4` is safe and `4 --a1--> 5(bad)` tests
///   that waking `a0` does NOT sleep previously dispatched `a1`!).
/// - `5`: `corner_bad` (violates invariant when `corner_mode == true`).
struct AsymmetricDiamond {
    corner_mode: bool,
    actions: Vec<String>,
    invs: Vec<String>,
    t_action_runs: [AtomicUsize; 3],
}

impl AsymmetricDiamond {
    fn new(corner_mode: bool) -> Self {
        Self {
            corner_mode,
            actions: vec!["Act0".into(), "Act1".into(), "Act2".into()],
            invs: vec!["Safe".into()],
            t_action_runs: [AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0)],
        }
    }
    fn emit_for(&self, s: u64, action: u32, out: &mut dyn FnMut(u64, u32) -> bool) -> bool {
        match (s, action) {
            (0, 0) => out(1, 0),
            (0, 1) => out(2, 1), // Level 1 -> Level 2: reaches t with Act0 slept
            (0, 2) => out(3, 2), // Level 1 -> Level 2: longer sibling path (empty sleep)
            (3, 2) => out(6, 2), // Level 2 -> Level 3: ensures t is CLOSED before Level 3 arrives
            (6, 2) => out(2, 2), // Level 3 -> Level 4: arrives at CLOSED t with Act0 unslept
            (2, 0) => out(4, 0), // only reachable once Act0 is woken on t!
            (2, 1) => out(1, 1), // dispatched during initial Level-2 expansion of t
            (4, 1) if self.corner_mode => out(5, 1),
            _ => true,
        }
    }
}

impl TransitionPor<u64> for AsymmetricDiamond {
    fn select_actions(&self, _s: &u64) -> Result<PorSelection, ModelError> {
        Ok(PorSelection { stubborn_mask: u64::MAX, requires_cycle_proviso: false })
    }

    fn independent_with(&self, action: u32) -> u64 {
        // Act0 (0) and Act1 (1) are mutually independent; Act2 (2) is dependent on both.
        match action {
            0 => 1 << 1,
            1 => 1 << 0,
            _ => 0,
        }
    }
}

impl Model for AsymmetricDiamond {
    type State = u64;
    tlx_runtime::model_without_checks!();

    fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }

    fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
        // Trace replay calls `successors`, so delegate to `emit_for` directly without
        // disturbing `t_action_runs` (which tracks POR `action_successors` calls only).
        for a in 0..3 {
            if !self.emit_for(*s, a, out) {
                break;
            }
        }
        Ok(())
    }

    fn action_successors(&self, s: &u64, action: u32, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<bool, ModelError> {
        if *s == 2 {
            self.t_action_runs[action as usize].fetch_add(1, Ordering::Relaxed);
        }
        Ok(self.emit_for(*s, action, out))
    }

    fn fingerprint(&self, s: &u64) -> u64 {
        fp_mix(*s)
    }

    fn check_invariants(&self, s: &u64) -> Result<Option<usize>, ModelError> {
        let bad = if self.corner_mode { 5 } else { 4 };
        Ok((*s == bad).then_some(0))
    }

    fn invariant_names(&self) -> &[String] {
        &self.invs
    }

    fn action_names(&self) -> &[String] {
        &self.actions
    }

    fn render(&self, s: &u64) -> String {
        format!("state={s}")
    }

    fn transition_por(&self) -> Option<&dyn TransitionPor<u64>> {
        Some(self)
    }
}

#[test]
fn multi_arrival_asymmetric_sleep_mask_wakes_delta_and_reconstructs_cex_1w_and_4w() {
    for workers in [1, 4] {
        let m = AsymmetricDiamond::new(false);
        let r = explore(&m, &opts(workers, false));
        assert_eq!(r.outcome, Outcome::InvariantViolated("Safe".into()), "workers={workers}");
        // Snapshot POR expansion counts before `assert_valid_trace` calls `action_successors`.
        let runs = [
            m.t_action_runs[0].load(Ordering::Relaxed),
            m.t_action_runs[1].load(Ordering::Relaxed),
            m.t_action_runs[2].load(Ordering::Relaxed),
        ];
        assert_eq!(runs, [1, 1, 1], "workers={workers}: each action on t must run exactly once across initial + delta wakeup");
        assert_valid_trace(&m, &r.trace);
        assert_eq!(r.trace.last().unwrap().state, 4, "trace must end at bad state");
    }
}

#[test]
fn wakeup_action_does_not_sleep_previously_dispatched_action_1w_and_4w() {
    // Regression test proving `cur_sleep` on a wakeup batch excludes `prev_dispatched`:
    // `t` ran Act1 first (with Act0 slept), then woke up for Act0 reaching state 4;
    // Act0 must NOT sleep Act1 on state 4, otherwise `4 --Act1--> 5(bad)` would be missed!
    for workers in [1, 4] {
        let m = AsymmetricDiamond::new(true);
        let r = explore(&m, &opts(workers, false));
        assert_eq!(r.outcome, Outcome::InvariantViolated("Safe".into()), "workers={workers}");
        assert_valid_trace(&m, &r.trace);
        assert_eq!(r.trace.last().unwrap().state, 5, "trace must reach corner_bad state 5");
    }
}

// ============================================================================
// 3. GSEA BFS Cycle Proviso Tests (Ignoring-Problem Regressions, 1w & 4w)
// ============================================================================

/// 2-process model:
/// - Process 1 spins in a local cycle `p1: 0 <-> 1` (or self-loop `0 -> 0` when
///   `self_loop == true`), with `stubborn_mask = {p1}`.
/// - Process 2 holds an independent action `p2: 0 -> error(1)` violating `NoError`.
struct IgnoringCycle {
    self_loop: bool,
    enforce_proviso: bool,
    actions: Vec<String>,
    invs: Vec<String>,
}

impl IgnoringCycle {
    fn new(self_loop: bool, enforce_proviso: bool) -> Self {
        Self { self_loop, enforce_proviso, actions: vec!["P1Spin".into(), "P2Err".into()], invs: vec!["NoError".into()] }
    }
}

impl TransitionPor<(u8, u8)> for IgnoringCycle {
    fn select_actions(&self, _s: &(u8, u8)) -> Result<PorSelection, ModelError> {
        Ok(PorSelection { stubborn_mask: 1 << 0, requires_cycle_proviso: self.enforce_proviso })
    }

    fn independent_with(&self, action: u32) -> u64 {
        match action {
            0 => 1 << 1,
            1 => 1 << 0,
            _ => 0,
        }
    }
}

impl Model for IgnoringCycle {
    type State = (u8, u8);
    tlx_runtime::model_without_checks!();

    fn init_states(&self, out: &mut dyn FnMut((u8, u8))) -> Result<(), ModelError> {
        out((0, 0));
        Ok(())
    }

    fn successors(&self, s: &(u8, u8), out: &mut dyn FnMut((u8, u8), u32) -> bool) -> Result<(), ModelError> {
        sweep_all(self, s, out)
    }

    fn action_successors(&self, &(p1, p2): &(u8, u8), action: u32, out: &mut dyn FnMut((u8, u8), u32) -> bool) -> Result<bool, ModelError> {
        match action {
            0 => {
                let next_p1 = if self.self_loop { p1 } else { 1 - p1 };
                Ok(out((next_p1, p2), 0))
            }
            1 if p2 == 0 => Ok(out((p1, 1), 1)),
            _ => Ok(true),
        }
    }

    fn fingerprint(&self, &(p1, p2): &(u8, u8)) -> u64 {
        fp_mix(((p1 as u64) << 8) | p2 as u64)
    }

    fn check_invariants(&self, &(_, p2): &(u8, u8)) -> Result<Option<usize>, ModelError> {
        Ok((p2 != 0).then_some(0))
    }

    fn invariant_names(&self) -> &[String] {
        &self.invs
    }

    fn action_names(&self) -> &[String] {
        &self.actions
    }

    fn render(&self, &(p1, p2): &(u8, u8)) -> String {
        format!("p1={p1}, p2={p2}")
    }

    fn transition_por(&self) -> Option<&dyn TransitionPor<(u8, u8)>> {
        Some(self)
    }
}

#[test]
fn gsea_cycle_proviso_prevents_ignoring_problem_1w_and_4w() {
    // Negative control: without the GSEA proviso, P2Err is ignored forever.
    let unsafe_ctrl = IgnoringCycle::new(false, false);
    let r_ctrl = explore(&unsafe_ctrl, &opts(1, false));
    assert_eq!(r_ctrl.outcome, Outcome::Ok, "control without proviso ignores P2Err around 0<->1");
    assert_eq!(r_ctrl.stats.distinct, 2);

    // With GSEA CLOSED proviso active: catches NoError on both 2-cycle and self-loop across 1w & 4w.
    for self_loop in [false, true] {
        let m = IgnoringCycle::new(self_loop, true);
        for workers in [1, 4] {
            let r = explore(&m, &opts(workers, false));
            assert_eq!(r.outcome, Outcome::InvariantViolated("NoError".into()), "self_loop={self_loop}, workers={workers}");
            assert_valid_trace(&m, &r.trace);
            assert_eq!(r.trace.last().unwrap().state.1, 1);
        }
    }
}

/// Same-level concurrent 2-cycle stress test:
/// `root` spawns `width` disjoint pairs `(2i, 2i+1)` at Level 2 where each pair
/// cycles `2i <-> 2i+1` under `stubborn_mask = {Cycle}` while `Err` transitions
/// to a violation. Proves claim-time `SeqCst` `FLAG_CLOSED` prevents two workers
/// expanding `2i` and `2i+1` simultaneously from both seeing each other Open.
struct SameLevelCycle {
    pairs: u32,
    actions: Vec<String>,
    invs: Vec<String>,
}

impl SameLevelCycle {
    fn new(pairs: u32) -> Self {
        Self { pairs, actions: vec!["FanOut".into(), "Cycle".into(), "Err".into()], invs: vec!["NoError".into()] }
    }
}

impl TransitionPor<u64> for SameLevelCycle {
    fn select_actions(&self, s: &u64) -> Result<PorSelection, ModelError> {
        if *s == 0 {
            Ok(PorSelection { stubborn_mask: u64::MAX, requires_cycle_proviso: false })
        } else {
            Ok(PorSelection { stubborn_mask: 1 << 1, requires_cycle_proviso: true })
        }
    }

    fn independent_with(&self, _action: u32) -> u64 {
        0
    }
}

impl Model for SameLevelCycle {
    type State = u64;
    tlx_runtime::model_without_checks!();

    fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }

    fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
        sweep_all(self, s, out)
    }

    fn action_successors(&self, s: &u64, action: u32, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<bool, ModelError> {
        match (*s, action) {
            (0, 0) => {
                // Spawn `2 * pairs` states at Level 2 so pairs `(2k+1, 2k+2)` expand in parallel.
                for k in 0..self.pairs {
                    let a = 2 * k as u64 + 1;
                    let b = a + 1;
                    if !out(a, 0) || !out(b, 0) {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (v, 1) if v >= 1 && v <= 2 * self.pairs as u64 => {
                let partner = if v % 2 == 1 { v + 1 } else { v - 1 };
                Ok(out(partner, 1))
            }
            (v, 2) if v == 2 * self.pairs as u64 || v == 2 * self.pairs as u64 - 1 => Ok(out(u64::MAX, 2)),
            _ => Ok(true),
        }
    }

    fn fingerprint(&self, s: &u64) -> u64 {
        fp_mix(*s)
    }

    fn check_invariants(&self, s: &u64) -> Result<Option<usize>, ModelError> {
        Ok((*s == u64::MAX).then_some(0))
    }

    fn invariant_names(&self) -> &[String] {
        &self.invs
    }

    fn action_names(&self) -> &[String] {
        &self.actions
    }

    fn render(&self, s: &u64) -> String {
        format!("node={s}")
    }

    fn transition_por(&self) -> Option<&dyn TransitionPor<u64>> {
        Some(self)
    }
}

#[test]
fn gsea_same_level_concurrent_cycle_catches_violation_4w() {
    let m = SameLevelCycle::new(16);
    for _ in 0..8 {
        let r = explore(&m, &opts(4, false));
        assert_eq!(r.outcome, Outcome::InvariantViolated("NoError".into()));
        assert_valid_trace(&m, &r.trace);
    }
}

// ============================================================================
// 4. Stubborn State Collapse on N Independent Pipelines + Barrier (1w & 4w)
// ============================================================================

/// `N = 5` independent local pipelines (`0 -> 1 -> ... -> L`) synchronizing at a
/// shared barrier `(L, ..., L) -> done`.
const N_PIPES: usize = 5;
const PIPE_LEN: u8 = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BarrierState {
    pc: [u8; N_PIPES],
    done: bool,
}

struct PipelineBarrier {
    enable_por: bool,
    inject_bug_at_done: bool,
    actions: Vec<String>,
    invs: Vec<String>,
}

impl PipelineBarrier {
    fn new(enable_por: bool, inject_bug_at_done: bool) -> Self {
        let mut actions: Vec<String> = (0..N_PIPES).map(|i| format!("Step{i}")).collect();
        actions.push("Barrier".into());
        Self { enable_por, inject_bug_at_done, actions, invs: vec!["NoBug".into()] }
    }
}

impl TransitionPor<BarrierState> for PipelineBarrier {
    fn select_actions(&self, s: &BarrierState) -> Result<PorSelection, ModelError> {
        if let Some(i) = s.pc.iter().position(|&p| p < PIPE_LEN) {
            // Pick one unfinished independent pipeline as the stubborn singleton.
            Ok(PorSelection { stubborn_mask: 1u64 << i, requires_cycle_proviso: true })
        } else {
            Ok(PorSelection { stubborn_mask: 1u64 << N_PIPES, requires_cycle_proviso: true })
        }
    }

    fn independent_with(&self, action: u32) -> u64 {
        if (action as usize) < N_PIPES {
            ((1u64 << N_PIPES) - 1) & !(1u64 << action)
        } else {
            0
        }
    }
}

impl Model for PipelineBarrier {
    type State = BarrierState;
    tlx_runtime::model_without_checks!();

    fn init_states(&self, out: &mut dyn FnMut(BarrierState)) -> Result<(), ModelError> {
        out(BarrierState { pc: [0; N_PIPES], done: false });
        Ok(())
    }

    fn successors(&self, s: &BarrierState, out: &mut dyn FnMut(BarrierState, u32) -> bool) -> Result<(), ModelError> {
        sweep_all(self, s, out)
    }

    fn action_successors(&self, s: &BarrierState, action: u32, out: &mut dyn FnMut(BarrierState, u32) -> bool) -> Result<bool, ModelError> {
        if s.done {
            return Ok(true);
        }
        let idx = action as usize;
        if idx < N_PIPES {
            if s.pc[idx] < PIPE_LEN {
                let mut next = *s;
                next.pc[idx] += 1;
                return Ok(out(next, action));
            }
        } else if s.pc.iter().all(|&p| p == PIPE_LEN) {
            let mut next = *s;
            next.done = true;
            return Ok(out(next, action));
        }
        Ok(true)
    }

    fn fingerprint(&self, s: &BarrierState) -> u64 {
        let mut key = u64::from(s.done);
        for &p in &s.pc {
            key = (key << 8) | u64::from(p);
        }
        fp_mix(key)
    }

    fn check_invariants(&self, s: &BarrierState) -> Result<Option<usize>, ModelError> {
        Ok((self.inject_bug_at_done && s.done).then_some(0))
    }

    fn invariant_names(&self) -> &[String] {
        &self.invs
    }

    fn action_names(&self) -> &[String] {
        &self.actions
    }

    fn render(&self, s: &BarrierState) -> String {
        format!("pc={:?}, done={}", s.pc, s.done)
    }

    fn transition_por(&self) -> Option<&dyn TransitionPor<BarrierState>> {
        self.enable_por.then_some(self)
    }
}

#[test]
fn stubborn_sets_collapse_independent_pipelines_preserving_safety_and_deadlock() {
    // Baseline without POR: (4 + 1)^5 + 1 = 3,126 distinct states.
    let base = PipelineBarrier::new(false, false);
    let r_base = explore(&base, &opts(1, false));
    assert_eq!(r_base.outcome, Outcome::Ok);
    assert_eq!(r_base.stats.distinct, 3_126);

    // Stubborn POR collapses exponentially to N*L + 2 = 22 states across 1w & 4w!
    let por_safe = PipelineBarrier::new(true, false);
    for workers in [1, 4] {
        let r = explore(&por_safe, &opts(workers, false));
        assert_eq!(r.outcome, Outcome::Ok, "workers={workers}");
        assert_eq!(r.stats.distinct, (N_PIPES * PIPE_LEN as usize + 2) as u64, "workers={workers}");

        // Exact deadlock preserved at `done` when `check_deadlock = true`.
        let r_dl = explore(&por_safe, &opts(workers, true));
        assert_eq!(r_dl.outcome, Outcome::Deadlock, "workers={workers}");
        assert_valid_trace(&por_safe, &r_dl.trace);
        assert!(r_dl.trace.last().unwrap().state.done);
    }

    // Injected safety violation at barrier is caught with valid concrete trace on 1w & 4w.
    let por_bug = PipelineBarrier::new(true, true);
    for workers in [1, 4] {
        let r_bug = explore(&por_bug, &opts(workers, true));
        assert_eq!(r_bug.outcome, Outcome::InvariantViolated("NoBug".into()), "workers={workers}");
        assert_valid_trace(&por_bug, &r_bug.trace);
        assert!(r_bug.trace.last().unwrap().state.done);
    }
}

// ============================================================================
// 5. Deadlock Preservation Under Sleep-Set Blocking & Empty Stubborn Mask
// ============================================================================

/// 2D independent cyclic model (`x in 0..2, y in 0..2`) where every state has
/// enabled actions, yet sleep-set propagation reaches states where all enabled
/// actions are slept (sleep-set blocked). Must NEVER trigger a false deadlock!
struct SleepBlockedNoDeadlock {
    actions: Vec<String>,
}

impl SleepBlockedNoDeadlock {
    fn new() -> Self {
        Self { actions: vec!["IncX".into(), "IncY".into()] }
    }
}

impl TransitionPor<(u8, u8)> for SleepBlockedNoDeadlock {
    fn select_actions(&self, _s: &(u8, u8)) -> Result<PorSelection, ModelError> {
        Ok(PorSelection { stubborn_mask: u64::MAX, requires_cycle_proviso: false })
    }

    fn independent_with(&self, action: u32) -> u64 {
        match action {
            0 => 1 << 1,
            1 => 1 << 0,
            _ => 0,
        }
    }
}

impl Model for SleepBlockedNoDeadlock {
    type State = (u8, u8);
    tlx_runtime::model_without_checks!();

    fn init_states(&self, out: &mut dyn FnMut((u8, u8))) -> Result<(), ModelError> {
        out((0, 0));
        Ok(())
    }

    fn successors(&self, s: &(u8, u8), out: &mut dyn FnMut((u8, u8), u32) -> bool) -> Result<(), ModelError> {
        sweep_all(self, s, out)
    }

    fn action_successors(&self, &(x, y): &(u8, u8), action: u32, out: &mut dyn FnMut((u8, u8), u32) -> bool) -> Result<bool, ModelError> {
        // At (0, 1), only IncX is enabled (IncY is disabled), AND IncX is slept
        // when arriving from (0, 0) --IncY--> (0, 1)! So (0, 1) has count == 0
        // from unslept actions yet is NOT a deadlock!
        match action {
            0 if x == 0 => Ok(out((1, y), 0)),
            1 if y == 0 => Ok(out((x, 1), 1)),
            0 if x == 1 && y == 1 => Ok(out((0, 0), 0)),
            _ => Ok(true),
        }
    }

    fn fingerprint(&self, &(x, y): &(u8, u8)) -> u64 {
        fp_mix(((x as u64) << 4) | y as u64)
    }

    fn check_invariants(&self, _s: &(u8, u8)) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }

    fn invariant_names(&self) -> &[String] {
        &[]
    }

    fn action_names(&self) -> &[String] {
        &self.actions
    }

    fn render(&self, &(x, y): &(u8, u8)) -> String {
        format!("({x},{y})")
    }

    fn transition_por(&self) -> Option<&dyn TransitionPor<(u8, u8)>> {
        Some(self)
    }
}

#[test]
fn deadlock_check_distinguishes_sleep_blocked_from_genuine_deadlock_1w_and_4w() {
    // Sleep-set blocked state `(0, 1)` must NOT report a false deadlock!
    let no_dl = SleepBlockedNoDeadlock::new();
    for workers in [1, 4] {
        let r = explore(&no_dl, &opts(workers, true));
        assert_eq!(r.outcome, Outcome::Ok, "workers={workers}: sleep-set blocked state is not a deadlock");
        assert_eq!(r.stats.distinct, 4);
    }

    // Genuine deadlock at corner `0b1111` of 4D one-way hypercube (reached ONLY with non-empty sleep set!)
    // MUST still be caught as Outcome::Deadlock with a valid trace!
    let dl = Hypercube::new(4, false, true);
    for workers in [1, 4] {
        let r = explore(&dl, &opts(workers, true));
        assert_eq!(r.outcome, Outcome::Deadlock, "workers={workers}: genuine slept-corner deadlock must be detected");
        assert_valid_trace(&dl, &r.trace);
        assert_eq!(r.trace.last().unwrap().state, 0b1111);
    }
}

/// Model where `stubborn_mask` selects an action disabled at state `s` (0
/// successors from `stubborn_mask`) while a non-stubborn action is enabled (or
/// reaches a violation). Verifies deadlock fallback expands remaining actions.
struct EmptyStubbornFallback {
    has_other_action: bool,
    actions: Vec<String>,
}

impl EmptyStubbornFallback {
    fn new(has_other_action: bool) -> Self {
        Self { has_other_action, actions: vec!["DisabledStub".into(), "LiveOther".into()] }
    }
}

impl TransitionPor<u64> for EmptyStubbornFallback {
    fn select_actions(&self, _s: &u64) -> Result<PorSelection, ModelError> {
        // Deliberately pick action 0 (which emits 0 successors) with requires_cycle_proviso=false
        // so only deadlock preservation triggers fallback to action 1!
        Ok(PorSelection { stubborn_mask: 1 << 0, requires_cycle_proviso: false })
    }

    fn independent_with(&self, _action: u32) -> u64 {
        0
    }
}

impl Model for EmptyStubbornFallback {
    type State = u64;
    tlx_runtime::model_without_checks!();

    fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }

    fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
        sweep_all(self, s, out)
    }

    fn action_successors(&self, s: &u64, action: u32, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<bool, ModelError> {
        if action == 1 && self.has_other_action {
            Ok(out(*s, 1))
        } else {
            Ok(true)
        }
    }

    fn fingerprint(&self, s: &u64) -> u64 {
        fp_mix(*s)
    }

    fn check_invariants(&self, _s: &u64) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }

    fn invariant_names(&self) -> &[String] {
        &[]
    }

    fn action_names(&self) -> &[String] {
        &self.actions
    }

    fn render(&self, s: &u64) -> String {
        format!("s={s}")
    }

    fn transition_por(&self) -> Option<&dyn TransitionPor<u64>> {
        Some(self)
    }
}

#[test]
fn empty_stubborn_mask_expands_remaining_actions_before_deadlock() {
    let live = EmptyStubbornFallback::new(true);
    let r_live = explore(&live, &opts(1, true));
    assert_eq!(r_live.outcome, Outcome::Ok, "fallback to LiveOther must prevent false deadlock");

    let dead = EmptyStubbornFallback::new(false);
    let r_dead = explore(&dead, &opts(1, true));
    assert_eq!(r_dead.outcome, Outcome::Deadlock, "genuine deadlock after full fallback must be reported");
}

// ============================================================================
// 6. Persistent + Sleep Intersection Fallback (`stubborn & in_sleep != 0`)
// ============================================================================

/// State `1` is reached from `0` via `Act1` with `Act0` in `in_sleep`, and at
/// state `1` `select_actions` returns `stubborn_mask = {Act0}` (overlapping
/// `in_sleep`!). Per Valmari/Godefroid Persistent+Sleep soundness, POR must fall
/// back to expanding all unslept actions (`Act1`, `Act2`) and catch `bad(2)`!
struct StubbornSleepOverlap {
    actions: Vec<String>,
    invs: Vec<String>,
}

impl StubbornSleepOverlap {
    fn new() -> Self {
        Self { actions: vec!["Act0".into(), "Act1".into(), "Act2".into()], invs: vec!["Safe".into()] }
    }
}

impl TransitionPor<u64> for StubbornSleepOverlap {
    fn select_actions(&self, s: &u64) -> Result<PorSelection, ModelError> {
        if *s == 1 {
            Ok(PorSelection { stubborn_mask: 1 << 0, requires_cycle_proviso: true })
        } else {
            Ok(PorSelection { stubborn_mask: u64::MAX, requires_cycle_proviso: false })
        }
    }

    fn independent_with(&self, action: u32) -> u64 {
        match action {
            0 => 1 << 1,
            1 => 1 << 0,
            _ => 0,
        }
    }
}

impl Model for StubbornSleepOverlap {
    type State = u64;
    tlx_runtime::model_without_checks!();

    fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }

    fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
        sweep_all(self, s, out)
    }

    fn action_successors(&self, s: &u64, action: u32, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<bool, ModelError> {
        match (*s, action) {
            (0, 0) => Ok(out(0, 0)), // puts Act0 into cur_sleep before Act1
            (0, 1) => Ok(out(1, 1)), // arrives at state 1 with in_sleep = {Act0}
            (1, 2) => Ok(out(2, 2)), // must run because stubborn {Act0} overlaps in_sleep {Act0}
            _ => Ok(true),
        }
    }

    fn fingerprint(&self, s: &u64) -> u64 {
        fp_mix(*s)
    }

    fn check_invariants(&self, s: &u64) -> Result<Option<usize>, ModelError> {
        Ok((*s == 2).then_some(0))
    }

    fn invariant_names(&self) -> &[String] {
        &self.invs
    }

    fn action_names(&self) -> &[String] {
        &self.actions
    }

    fn render(&self, s: &u64) -> String {
        format!("s={s}")
    }

    fn transition_por(&self) -> Option<&dyn TransitionPor<u64>> {
        Some(self)
    }
}

#[test]
fn stubborn_overlapping_sleep_set_falls_back_to_all_unslept_actions() {
    let m = StubbornSleepOverlap::new();
    for workers in [1, 4] {
        let r = explore(&m, &opts(workers, false));
        assert_eq!(r.outcome, Outcome::InvariantViolated("Safe".into()), "workers={workers}");
        assert_valid_trace(&m, &r.trace);
    }
}

// ============================================================================
// 7. Constraints, Action Properties, 64 Actions, Symmetry, MemBudget & StoreGc
// ============================================================================

/// Stubborn action emits only a constraint-rejected successor (`!in_model`):
/// must NOT satisfy the GSEA cycle proviso, so remaining actions run and catch
/// either an invariant violation or an action-property violation.
struct ConstrainedPorModel {
    check_action_prop: bool,
    actions: Vec<String>,
    invs: Vec<String>,
    act_props: Vec<String>,
}

impl ConstrainedPorModel {
    fn new(check_action_prop: bool) -> Self {
        Self {
            check_action_prop,
            actions: vec!["RejectedStub".into(), "Other".into()],
            invs: vec!["Safe".into()],
            act_props: vec!["NoBadStep".into()],
        }
    }
}

impl TransitionPor<u64> for ConstrainedPorModel {
    fn select_actions(&self, _s: &u64) -> Result<PorSelection, ModelError> {
        Ok(PorSelection { stubborn_mask: 1 << 0, requires_cycle_proviso: true })
    }

    fn independent_with(&self, _action: u32) -> u64 {
        0
    }
}

impl Model for ConstrainedPorModel {
    type State = u64;

    fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
        out(0);
        Ok(())
    }

    fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
        sweep_all(self, s, out)
    }

    fn action_successors(&self, s: &u64, action: u32, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<bool, ModelError> {
        match (*s, action) {
            (0, 0) => Ok(out(99, 0)), // rejected by CONSTRAINT (state 99)
            (0, 1) => Ok(out(if self.check_action_prop { 0 } else { 2 }, 1)),
            _ => Ok(true),
        }
    }

    fn fingerprint(&self, s: &u64) -> u64 {
        fp_mix(*s)
    }

    fn coarse_fingerprint(&self) -> bool {
        false
    }

    fn check_invariants(&self, s: &u64) -> Result<Option<usize>, ModelError> {
        Ok((*s == 2).then_some(0))
    }

    fn check_init_property(&self, _s: &u64) -> Result<Option<String>, ModelError> {
        Ok(None)
    }

    fn constraint(&self, s: &u64) -> Result<bool, ModelError> {
        Ok(*s != 99)
    }

    fn action_constraint(&self, _s: &u64, _t: &u64) -> Result<bool, ModelError> {
        Ok(true)
    }

    fn check_transition(&self, s: &u64, t: &u64) -> Result<Option<usize>, ModelError> {
        Ok((self.check_action_prop && *s == 0 && *t == 0).then_some(0))
    }

    fn action_property_names(&self) -> &[String] {
        &self.act_props
    }

    fn extra_generated(&self) -> u64 {
        0
    }

    fn stop_requested(&self) -> bool {
        false
    }

    fn invariant_names(&self) -> &[String] {
        &self.invs
    }

    fn action_names(&self) -> &[String] {
        &self.actions
    }

    fn render(&self, s: &u64) -> String {
        format!("s={s}")
    }

    fn transition_por(&self) -> Option<&dyn TransitionPor<u64>> {
        Some(self)
    }
}

#[test]
fn rejected_stubborn_successor_triggers_gsea_fallback_and_checks_action_properties() {
    let inv_m = ConstrainedPorModel::new(false);
    let r_inv = explore(&inv_m, &opts(1, false));
    assert_eq!(r_inv.outcome, Outcome::InvariantViolated("Safe".into()));
    assert_valid_trace(&inv_m, &r_inv.trace);

    let act_m = ConstrainedPorModel::new(true);
    let r_act = explore(&act_m, &opts(1, false));
    assert_eq!(r_act.outcome, Outcome::ActionPropertyViolated("NoBadStep".into()));
    assert_valid_trace(&act_m, &r_act.trace);
}

#[test]
fn sixty_four_actions_boundary_and_tight_mem_budget_stay_sound() {
    // 64 actions: actions 0..63 where action 63 reaches violation state 2 and
    // actions 0..63 are pairwise independent (tests bit 63 without shift overflow!).
    struct MaxActionsModel {
        actions: Vec<String>,
        invs: Vec<String>,
    }
    impl TransitionPor<u64> for MaxActionsModel {
        fn select_actions(&self, _s: &u64) -> Result<PorSelection, ModelError> {
            Ok(PorSelection { stubborn_mask: u64::MAX, requires_cycle_proviso: false })
        }
        fn independent_with(&self, action: u32) -> u64 {
            // Deliberately return u64::MAX to verify por.rs masks out self-bit cleanly!
            let _ = action;
            u64::MAX
        }
    }
    impl Model for MaxActionsModel {
        type State = u64;
        tlx_runtime::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
            out(0);
            Ok(())
        }
        fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
            sweep_all(self, s, out)
        }
        fn action_successors(&self, s: &u64, action: u32, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<bool, ModelError> {
            if *s == 0 && action == 0 {
                Ok(out(1, 0))
            } else if *s == 1 && action == (MAX_POR_ACTIONS as u32 - 1) {
                Ok(out(2, action))
            } else {
                Ok(true)
            }
        }
        fn fingerprint(&self, s: &u64) -> u64 {
            fp_mix(*s)
        }
        fn check_invariants(&self, s: &u64) -> Result<Option<usize>, ModelError> {
            Ok((*s == 2).then_some(0))
        }
        fn invariant_names(&self) -> &[String] {
            &self.invs
        }
        fn action_names(&self) -> &[String] {
            &self.actions
        }
        fn render(&self, s: &u64) -> String {
            format!("s={s}")
        }
        fn transition_por(&self) -> Option<&dyn TransitionPor<u64>> {
            Some(self)
        }
    }

    let m64 = MaxActionsModel { actions: (0..MAX_POR_ACTIONS).map(|i| format!("A{i}")).collect(), invs: vec!["Safe".into()] };
    for workers in [1, 4] {
        let r = explore(&m64, &opts(workers, false));
        assert_eq!(r.outcome, Outcome::InvariantViolated("Safe".into()));
        assert_valid_trace(&m64, &r.trace);
    }

    // Tight MemBudget freezing PorTable shards mid-search must remain 100% sound
    // on both hypercube reachability and asymmetric wakeup violation detection!
    let cube = Hypercube::new(8, false, true);
    let tight = Options { workers: 4, check_deadlock: false, maxmem: 8 << 10, ..Default::default() };
    let r_tight = explore(&cube, &tight);
    assert_eq!(r_tight.outcome, Outcome::Ok);
    assert_eq!(r_tight.stats.distinct, 256, "frozen PorTable fallback must still visit every reachable state");

    let asym = AsymmetricDiamond::new(false);
    let tiny = Options { workers: 4, check_deadlock: false, maxmem: 1, ..Default::default() };
    let r_tiny = explore(&asym, &tiny);
    assert_eq!(r_tiny.outcome, Outcome::InvariantViolated("Safe".into()));
    assert_valid_trace(&asym, &r_tiny.trace);
}

#[test]
fn orbit_coarse_fingerprint_disables_unpermuted_sleep_sets_1w_and_4w() {
    // Regression: two interchangeable counters (0..=2) with sorted-pair orbit fingerprint,
    // full stubborn mask, and symmetric cross-counter independence (actions Y2, X2, Y1, X1).
    // Even when (1,1) reaches (2,1) before (0,2) reaches (1,2) so both arrivals would sleep
    // raw bit Y2, default `sleep_set_coarse_safe() == false` disables un-permuted sleep sets
    // on coarse fingerprints so (2,2) is never missed on 1w or 4w.
    struct OrbitPair {
        actions: Vec<String>,
        invs: Vec<String>,
        enable_por: bool,
        bias_schedule: bool,
    }
    impl TransitionPor<(u8, u8)> for OrbitPair {
        fn select_actions(&self, s: &(u8, u8)) -> Result<PorSelection, ModelError> {
            if self.bias_schedule && (*s == (0, 2) || *s == (0, 0) || *s == (0, 1)) {
                std::thread::sleep(std::time::Duration::from_millis(2));
            }
            Ok(PorSelection { stubborn_mask: 0b1111, requires_cycle_proviso: false })
        }
        fn independent_with(&self, a: u32) -> u64 {
            if a.is_multiple_of(2) {
                0b1010
            } else {
                0b0101
            }
        }
    }
    impl Model for OrbitPair {
        type State = (u8, u8);
        tlx_runtime::model_without_checks!(but coarse_fingerprint);
        fn coarse_fingerprint(&self) -> bool {
            true
        }
        fn representative_order(&self) -> bool {
            false
        }
        fn init_states(&self, out: &mut dyn FnMut((u8, u8))) -> Result<(), ModelError> {
            out((0, 0));
            Ok(())
        }
        fn successors(&self, s: &(u8, u8), out: &mut dyn FnMut((u8, u8), u32) -> bool) -> Result<(), ModelError> {
            sweep_all(self, s, out)
        }
        fn action_successors(&self, s: &(u8, u8), a: u32, out: &mut dyn FnMut((u8, u8), u32) -> bool) -> Result<bool, ModelError> {
            let mut t = *s;
            let v = if a.is_multiple_of(2) { &mut t.1 } else { &mut t.0 };
            if *v == 1 - (a / 2) as u8 {
                *v += 1;
                return Ok(out(t, a));
            }
            Ok(true)
        }
        fn fingerprint(&self, s: &(u8, u8)) -> u64 {
            fp_mix((s.0.min(s.1) * 4 + s.0.max(s.1)) as u64)
        }
        fn check_invariants(&self, s: &(u8, u8)) -> Result<Option<usize>, ModelError> {
            Ok((*s == (2, 2)).then_some(0))
        }
        fn action_names(&self) -> &[String] {
            &self.actions
        }
        fn invariant_names(&self) -> &[String] {
            &self.invs
        }
        fn render(&self, s: &(u8, u8)) -> String {
            format!("{s:?}")
        }
        fn transition_por(&self) -> Option<&dyn TransitionPor<(u8, u8)>> {
            self.enable_por.then_some(self)
        }
    }

    let mk_pair = |enable_por, bias_schedule| OrbitPair {
        actions: vec!["Y2".into(), "X2".into(), "Y1".into(), "X1".into()],
        invs: vec!["Safe".into()],
        enable_por,
        bias_schedule,
    };
    assert_eq!(explore(&mk_pair(false, false), &opts(4, false)).outcome, Outcome::InvariantViolated("Safe".into()));
    let pair_por = mk_pair(true, true);
    for workers in [1, 4] {
        let iters = if workers == 4 { 8 } else { 1 };
        for _ in 0..iters {
            let r = explore(&pair_por, &opts(workers, false));
            assert_eq!(r.outcome, Outcome::InvariantViolated("Safe".into()), "workers={workers}");
            assert_valid_trace(&pair_por, &r.trace);
            assert_eq!(r.trace.last().unwrap().state, (2, 2));
        }
    }
}

#[test]
fn certified_equivariant_symmetry_works_with_por() {
    // Opt-in `sleep_set_coarse_safe() == true` for certified G-invariant actions:
    // `(p0, p1)` quotiented by sorted orbit fingerprint, paired with G-invariant `IncQ`.
    struct OrbitPorModel {
        enable_por: bool,
        inject_bug: bool,
        actions: Vec<String>,
        invs: Vec<String>,
    }
    impl TransitionPor<(u8, u8, u8)> for OrbitPorModel {
        fn select_actions(&self, _s: &(u8, u8, u8)) -> Result<PorSelection, ModelError> {
            Ok(PorSelection { stubborn_mask: u64::MAX, requires_cycle_proviso: false })
        }
        fn independent_with(&self, action: u32) -> u64 {
            match action {
                1 | 2 => 1 << 0,
                _ => 0,
            }
        }
        fn sleep_set_coarse_safe(&self) -> bool {
            true
        }
    }
    impl Model for OrbitPorModel {
        type State = (u8, u8, u8);
        tlx_runtime::model_without_checks!(but coarse_fingerprint);
        fn init_states(&self, out: &mut dyn FnMut((u8, u8, u8))) -> Result<(), ModelError> {
            out((0, 0, 0));
            Ok(())
        }
        fn successors(&self, s: &(u8, u8, u8), out: &mut dyn FnMut((u8, u8, u8), u32) -> bool) -> Result<(), ModelError> {
            sweep_all(self, s, out)
        }
        fn action_successors(
            &self,
            &(a, b, q): &(u8, u8, u8),
            action: u32,
            out: &mut dyn FnMut((u8, u8, u8), u32) -> bool,
        ) -> Result<bool, ModelError> {
            match action {
                0 if q < 2 => Ok(out((a, b, q + 1), 0)),
                1 if a < 2 => Ok(out((a + 1, b, q), 1)),
                2 if b < 2 => Ok(out((a, b + 1, q), 2)),
                _ => Ok(true),
            }
        }
        fn fingerprint(&self, &(a, b, q): &(u8, u8, u8)) -> u64 {
            let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
            fp_mix(((lo as u64) << 8) | ((hi as u64) << 4) | q as u64)
        }
        fn coarse_fingerprint(&self) -> bool {
            true
        }
        fn representative_order(&self) -> bool {
            false
        }
        fn check_invariants(&self, &(a, b, q): &(u8, u8, u8)) -> Result<Option<usize>, ModelError> {
            Ok((self.inject_bug && a == 2 && b == 2 && q == 2).then_some(0))
        }
        fn invariant_names(&self) -> &[String] {
            &self.invs
        }
        fn action_names(&self) -> &[String] {
            &self.actions
        }
        fn render(&self, &(a, b, q): &(u8, u8, u8)) -> String {
            format!("({a},{b},{q})")
        }
        fn transition_por(&self) -> Option<&dyn TransitionPor<(u8, u8, u8)>> {
            self.enable_por.then_some(self)
        }
    }

    let mk = |enable_por, inject_bug| OrbitPorModel {
        enable_por,
        inject_bug,
        actions: vec!["IncQ".into(), "Inc0".into(), "Inc1".into()],
        invs: vec!["NotAllTwo".into()],
    };
    let r_base = explore(&mk(false, false), &opts(1, false));
    assert_eq!(r_base.outcome, Outcome::Ok);
    assert_eq!(r_base.stats.distinct, 18);

    for workers in [1, 4] {
        let r_safe = explore(&mk(true, false), &opts(workers, false));
        assert_eq!(r_safe.outcome, Outcome::Ok, "workers={workers}");
        assert_eq!(r_safe.stats.distinct, 18, "workers={workers}");
        assert!(r_safe.stats.generated < r_base.stats.generated, "workers={workers}: orbit POR must prune IncQ diamonds");

        let m_bug = mk(true, true);
        let r_bug = explore(&m_bug, &opts(workers, false));
        assert_eq!(r_bug.outcome, Outcome::InvariantViolated("NotAllTwo".into()), "workers={workers}");
        assert_valid_trace(&m_bug, &r_bug.trace);
        assert_eq!(r_bug.trace.last().unwrap().state, (2, 2, 2));
    }
}

#[test]
fn store_gc_safepoints_root_in_flight_states_under_por() {
    struct GcPorModel {
        actions: Vec<String>,
        invs: Vec<String>,
        select_forced_gc: AtomicBool,
        collections: AtomicUsize,
        marked_roots: Mutex<Vec<u64>>,
    }

    impl StoreGc<u64> for GcPorModel {
        fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync> {
            Box::new(())
        }
        fn needs_gc(&self) -> bool {
            false
        }
        fn mark_full(&self) {}
        fn mark_state(&self, s: &u64, mark: &mut dyn FnMut(u64)) {
            mark(*s);
        }
        fn mark_words(&self, _words: &[u64], _mark: &mut dyn FnMut(u64)) {}
        fn collect(&self, visit_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>) -> Result<GcResult, String> {
            let mut roots = Vec::new();
            visit_roots(&mut |h| roots.push(h))?;
            self.marked_roots.lock().unwrap().extend(roots);
            self.collections.fetch_add(1, Ordering::Relaxed);
            Ok(GcResult { live_bytes: 0, budget: 1 << 20, reclaimed_bytes: 0, full: false })
        }
    }

    impl TransitionPor<u64> for GcPorModel {
        fn select_actions(&self, s: &u64) -> Result<PorSelection, ModelError> {
            // Trigger one StoreFull during select_actions on state 1 to test GC retry + rooting.
            if *s == 1 && !self.select_forced_gc.swap(true, Ordering::AcqRel) {
                return Err(ModelError::of_kind(ErrorKind::StoreFull, "synthetic select_actions StoreFull"));
            }
            Ok(PorSelection { stubborn_mask: u64::MAX, requires_cycle_proviso: false })
        }
        fn independent_with(&self, action: u32) -> u64 {
            !(1u64 << action)
        }
    }

    impl Model for GcPorModel {
        type State = u64;
        tlx_runtime::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
            out(0);
            Ok(())
        }
        fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
            sweep_all(self, s, out)
        }
        fn action_successors(&self, s: &u64, action: u32, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<bool, ModelError> {
            let bit = 1u64 << action;
            if (s & bit) == 0 {
                Ok(out(s | bit, action))
            } else {
                Ok(true)
            }
        }
        fn action_successors_gc(&self, s: &u64, action: u32, out: &mut dyn FnMut(GcEvent<u64>) -> bool) -> Result<bool, ModelError> {
            // Request a mid-emission collection on action 1 of state 0 while keeping `s` rooted.
            if *s == 0 && action == 1 && !out(GcEvent::Collect { force_drop_archive: false }) {
                return Ok(false);
            }
            self.action_successors(s, action, &mut |t, a| out(GcEvent::Emit(t, a)))
        }
        fn fingerprint(&self, s: &u64) -> u64 {
            fp_mix(*s)
        }
        fn check_invariants(&self, _s: &u64) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &self.invs
        }
        fn action_names(&self) -> &[String] {
            &self.actions
        }
        fn render(&self, s: &u64) -> String {
            format!("{s:#b}")
        }
        fn caps(&self) -> Caps<'_, u64> {
            Caps { gc: Some(self), ..Caps::default() }
        }
        fn transition_por(&self) -> Option<&dyn TransitionPor<u64>> {
            Some(self)
        }
    }

    for workers in [1, 4] {
        let m = GcPorModel {
            actions: (0..4).map(|i| format!("Flip{i}")).collect(),
            invs: Vec::new(),
            select_forced_gc: AtomicBool::new(false),
            collections: AtomicUsize::new(0),
            marked_roots: Mutex::new(Vec::new()),
        };
        let r = explore(&m, &opts(workers, false));
        assert_eq!(r.outcome, Outcome::Ok, "workers={workers}");
        assert_eq!(r.stats.distinct, 16, "workers={workers}");
        assert_eq!(r.stats.generated - r.stats.init_generated, 15, "workers={workers}");
        assert!(m.collections.load(Ordering::Relaxed) >= 2, "expected both select_actions and mid-emission GC");
        let roots = m.marked_roots.lock().unwrap();
        assert!(roots.contains(&0), "in-flight state 0 must be rooted during mid-emission GC");
        assert!(roots.contains(&1), "in-flight state 1 must be rooted during select_actions GC retry");
    }
}
