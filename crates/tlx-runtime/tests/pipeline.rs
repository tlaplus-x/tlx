//! Explorer parity, violation-order, boundary-straddling, and mid-ring
//! safepoint-growth tests for software-pipelined successor probing.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;

use tlx_runtime::fpset::MIN_SLOTS;
use tlx_runtime::{explore, FpConfig, Model, ModelError, Options, Outcome};

#[derive(Clone)]
struct FanoutModel {
    pipeline: bool,
    num_actions: u32,
    fanout_per_action: u32,
    max_depth: u32,
    mod_width: u32,
    bad: Option<(u32, u32)>,
    deadlock_at: Option<(u32, u32)>,
    constraint_max: Option<u32>,
    action_constraint_parity: bool,
    use_inv_key: bool,
    error_at_j: Option<u32>,
    error_action: Option<u32>,
    a1_entered: Arc<AtomicBool>,
    extra_gen: Arc<AtomicU64>,
    prioritized: usize,
    inv_names: Vec<String>,
    act_names: Vec<String>,
}

impl FanoutModel {
    fn new(pipeline: bool, num_actions: u32, fanout_per_action: u32, max_depth: u32, mod_width: u32) -> Self {
        let act_names = (0..num_actions).map(|i| format!("A{i}")).collect();
        Self {
            pipeline,
            num_actions,
            fanout_per_action,
            max_depth,
            mod_width,
            bad: None,
            deadlock_at: None,
            constraint_max: None,
            action_constraint_parity: false,
            use_inv_key: false,
            error_at_j: None,
            error_action: None,
            a1_entered: Arc::new(AtomicBool::new(false)),
            extra_gen: Arc::new(AtomicU64::new(0)),
            prioritized: 0,
            inv_names: vec!["Inv".into()],
            act_names,
        }
    }

    fn emit_action(&self, &(d, x): &(u32, u32), a: u32, out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<bool, ModelError> {
        if a == 1 {
            self.a1_entered.store(true, Ordering::Relaxed);
        }
        if self.deadlock_at == Some((d, x)) || d >= self.max_depth {
            return Ok(true);
        }
        // When prioritized > 0, action 0 is enabled only on even `x`.
        if self.prioritized > 0 && a == 0 && !x.is_multiple_of(2) {
            return Ok(true);
        }
        for j in 0..self.fanout_per_action {
            let next_x = (x.wrapping_mul(3).wrapping_add(a * 17 + j)) % self.mod_width;
            let next = (d + 1, next_x);
            if self.error_at_j == Some(j) && self.error_action.is_none_or(|ea| ea == a) {
                self.extra_gen.fetch_add(1, Ordering::Relaxed);
                return Err(ModelError::new("later successor error").with_counted_generated());
            }
            if !out(next, a) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl Model for FanoutModel {
    type State = (u32, u32);

    fn can_pipeline_successors(&self) -> bool {
        self.pipeline
    }

    fn prioritized_action_count(&self) -> usize {
        self.prioritized
    }

    fn init_states(&self, out: &mut dyn FnMut((u32, u32))) -> Result<(), ModelError> {
        out((0, 0));
        Ok(())
    }

    fn successors(&self, s: &(u32, u32), out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<(), ModelError> {
        for a in 0..self.num_actions {
            let mut emitted = false;
            let go = self.action_successors(s, a, &mut |t, act| {
                emitted = true;
                out(t, act)
            })?;
            if !go || ((a as usize) < self.prioritized && emitted) {
                break;
            }
        }
        Ok(())
    }

    fn action_successors(&self, s: &(u32, u32), action: u32, out: &mut dyn FnMut((u32, u32), u32) -> bool) -> Result<bool, ModelError> {
        self.emit_action(s, action, out)
    }

    fn fingerprint(&self, &(d, x): &(u32, u32)) -> u64 {
        (((d as u64) << 32) | x as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A
    }

    fn coarse_fingerprint(&self) -> bool {
        false
    }

    fn check_invariants(&self, s: &(u32, u32)) -> Result<Option<usize>, ModelError> {
        Ok(if self.bad == Some(*s) { Some(0) } else { None })
    }

    fn invariant_key(&self, _s: &(u32, u32), fp: u64) -> Option<u64> {
        self.use_inv_key.then_some(fp)
    }

    fn check_init_property(&self, _s: &(u32, u32)) -> Result<Option<String>, ModelError> {
        Ok(None)
    }

    fn constraint(&self, &(_d, x): &(u32, u32)) -> Result<bool, ModelError> {
        Ok(self.constraint_max.is_none_or(|m| x < m))
    }

    fn action_constraint(&self, &(_sd, sx): &(u32, u32), &(_td, tx): &(u32, u32)) -> Result<bool, ModelError> {
        Ok(!self.action_constraint_parity || (sx + tx).is_multiple_of(2))
    }

    fn check_transition(&self, _s: &(u32, u32), _t: &(u32, u32)) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }

    fn action_property_names(&self) -> &[String] {
        &[]
    }

    fn extra_generated(&self) -> u64 {
        self.extra_gen.load(Ordering::Relaxed)
    }

    fn stop_requested(&self) -> bool {
        false
    }

    fn invariant_names(&self) -> &[String] {
        &self.inv_names
    }

    fn action_names(&self) -> &[String] {
        &self.act_names
    }

    fn render(&self, &(d, x): &(u32, u32)) -> String {
        format!("/\\ d = {d}\n/\\ x = {x}")
    }
}

#[test]
fn high_duplicate_fanout_and_pipe_cap_boundary_perturbation_parity() {
    // Straddle PIPE_CAP = 16 boundaries (1, 15, 16, 17, 32, 64) across 1, 4, 8 workers.
    for fanout in [1u32, 15, 16, 17, 32, 64] {
        for num_actions in [1u32, 3] {
            let base = FanoutModel::new(false, num_actions, fanout, 3, 29);
            let piped = FanoutModel::new(true, num_actions, fanout, 3, 29);
            for workers in [1, 4, 8] {
                let opts = Options { workers, check_deadlock: false, ..Default::default() };
                let r_base = explore(&base, &opts);
                let r_pipe = explore(&piped, &opts);
                assert_eq!(r_pipe.outcome, Outcome::Ok, "fanout={fanout} actions={num_actions} w={workers}");
                assert_eq!(r_pipe.outcome, r_base.outcome);
                assert_eq!(r_pipe.stats.distinct, r_base.stats.distinct, "fanout={fanout} actions={num_actions} w={workers}");
                assert_eq!(r_pipe.stats.generated, r_base.stats.generated, "fanout={fanout} actions={num_actions} w={workers}");
                assert_eq!(r_pipe.stats.depth, r_base.stats.depth, "fanout={fanout} actions={num_actions} w={workers}");
            }
        }
    }
}

#[test]
fn mid_batch_invariant_violation_exact_single_worker_counts_and_multi_worker_verdict() {
    // Action 0 emits valid states; action 1 successor `bad_j` violates Inv; action 2 emits more states.
    // Test bad_j both inside the first ring window (< 16) and beyond wrap-around (>= 16).
    for bad_j in [0u32, 5, 15, 16, 17, 20] {
        let mut base = FanoutModel::new(false, 3, 24, 3, 1000);
        // From (0, 0), action 1 successor `bad_j` has next_x = (17 + bad_j) % 1000.
        base.bad = Some((1, 17 + bad_j));
        let mut piped = base.clone();
        piped.pipeline = true;

        // Single-worker MUST match generated, distinct, depth, outcome, and trace identically.
        let opts1 = Options { workers: 1, check_deadlock: false, ..Default::default() };
        let r_base = explore(&base, &opts1);
        let r_pipe = explore(&piped, &opts1);
        assert_eq!(r_pipe.outcome, Outcome::InvariantViolated("Inv".into()), "bad_j={bad_j}");
        assert_eq!(r_pipe.outcome, r_base.outcome);
        assert_eq!(r_pipe.stats.generated, r_base.stats.generated, "exact 1w generated mismatch for bad_j={bad_j}");
        assert_eq!(r_pipe.stats.distinct, r_base.stats.distinct, "exact 1w distinct mismatch for bad_j={bad_j}");
        assert_eq!(r_pipe.stats.depth, r_base.stats.depth);
        assert_eq!(r_pipe.trace.len(), r_base.trace.len());
        assert_eq!(r_pipe.trace.last().unwrap().state, (1, 17 + bad_j));

        // Multi-worker (4, 8): exact verdict and valid shortest trace.
        for workers in [4, 8] {
            let opts = Options { workers, check_deadlock: false, ..Default::default() };
            let r_pipe = explore(&piped, &opts);
            assert_eq!(r_pipe.outcome, Outcome::InvariantViolated("Inv".into()));
            assert_eq!(r_pipe.trace.len(), 2);
            assert_eq!(r_pipe.trace[0].state, (0, 0));
            assert_eq!(r_pipe.trace[1].state, (1, 17 + bad_j));
        }
    }
}

#[test]
fn deadlock_state_parity_across_workers() {
    let mut base = FanoutModel::new(false, 2, 18, 4, 50);
    base.deadlock_at = Some((2, 17));
    let mut piped = base.clone();
    piped.pipeline = true;

    for workers in [1, 4, 8] {
        let opts = Options { workers, check_deadlock: true, ..Default::default() };
        let r_base = explore(&base, &opts);
        let r_pipe = explore(&piped, &opts);
        assert_eq!(r_pipe.outcome, Outcome::Deadlock, "w={workers}");
        assert_eq!(r_pipe.outcome, r_base.outcome);
        assert_eq!(r_pipe.trace.last().unwrap().state, (2, 17));
        if workers == 1 {
            assert_eq!(r_pipe.stats.generated, r_base.stats.generated);
            assert_eq!(r_pipe.stats.distinct, r_base.stats.distinct);
        }
    }
}

#[test]
fn outside_model_constraint_and_action_constraint_invariant_violation() {
    // State (1, 22) violates CONSTRAINT (x < 20) AND violates Inv: must still be detected!
    for use_inv_key in [false, true] {
        let mut base = FanoutModel::new(false, 2, 24, 3, 40);
        base.constraint_max = Some(20);
        base.bad = Some((1, 22));
        base.use_inv_key = use_inv_key;
        let mut piped = base.clone();
        piped.pipeline = true;

        for workers in [1, 4, 8] {
            let opts = Options { workers, check_deadlock: false, ..Default::default() };
            let r_base = explore(&base, &opts);
            let r_pipe = explore(&piped, &opts);
            assert_eq!(r_pipe.outcome, Outcome::InvariantViolated("Inv".into()));
            assert_eq!(r_pipe.trace.last().unwrap().state, (1, 22));
            if workers == 1 {
                assert_eq!(r_pipe.stats.generated, r_base.stats.generated);
                assert_eq!(r_pipe.stats.distinct, r_base.stats.distinct);
            }
        }
    }

    // ACTION_CONSTRAINT drops odd-sum transitions; outside-model successor (1, 19) violates Inv.
    let mut base = FanoutModel::new(false, 2, 24, 3, 40);
    base.action_constraint_parity = true;
    base.bad = Some((1, 19));
    let mut piped = base.clone();
    piped.pipeline = true;
    for workers in [1, 4, 8] {
        let opts = Options { workers, check_deadlock: false, ..Default::default() };
        let r_base = explore(&base, &opts);
        let r_pipe = explore(&piped, &opts);
        assert_eq!(r_pipe.outcome, Outcome::InvariantViolated("Inv".into()));
        assert_eq!(r_pipe.trace.last().unwrap().state, (1, 19));
        if workers == 1 {
            assert_eq!(r_pipe.stats.generated, r_base.stats.generated);
            assert_eq!(r_pipe.stats.distinct, r_base.stats.distinct);
        }
    }
}

#[test]
fn fpset_full_mid_ring_safepoint_table_growth() {
    // 1) A single state emitting 1,200 distinct successors exceeds `MIN_SLOTS = 1024`
    //    (`hard = 922`) inside ONE `expand` call, guaranteeing `insert_when_full`
    //    parks at a safepoint and grows the table while 15 entries sit in `PipeRing`.
    let burst_base = FanoutModel::new(false, 1, 1200, 1, 2000);
    let burst_pipe = FanoutModel::new(true, 1, 1200, 1, 2000);
    for workers in [1, 4, 8] {
        let opts = Options { workers, check_deadlock: false, fp: FpConfig::growing(1 << 16).with_initial(MIN_SLOTS), ..Default::default() };
        let r_base = explore(&burst_base, &opts);
        let r_pipe = explore(&burst_pipe, &opts);
        assert_eq!(r_pipe.outcome, Outcome::Ok, "burst w={workers}");
        assert_eq!(r_pipe.stats.distinct, 1201);
        assert_eq!(r_pipe.stats.distinct, r_base.stats.distinct, "burst w={workers}");
        assert_eq!(r_pipe.stats.generated, r_base.stats.generated, "burst w={workers}");
    }

    // 2) Multi-level high-fanout search exercising multiple growths across workers.
    let base = FanoutModel::new(false, 2, 32, 4, 1501);
    let piped = FanoutModel::new(true, 2, 32, 4, 1501);
    for workers in [1, 4, 8] {
        let opts = Options { workers, check_deadlock: false, fp: FpConfig::growing(1 << 16).with_initial(MIN_SLOTS), ..Default::default() };
        let r_base = explore(&base, &opts);
        let r_pipe = explore(&piped, &opts);
        assert_eq!(r_pipe.outcome, Outcome::Ok, "w={workers}");
        assert!(r_pipe.stats.distinct > MIN_SLOTS as u64 * 2, "expected multiple grows, distinct={}", r_pipe.stats.distinct);
        assert_eq!(r_pipe.stats.distinct, r_base.stats.distinct, "w={workers}");
        assert_eq!(r_pipe.stats.generated, r_base.stats.generated, "w={workers}");
        assert_eq!(r_pipe.stats.depth, r_base.stats.depth, "w={workers}");
    }

    // 3) Fixed-capacity FpSet hitting `Full` mid-ring reports `Outcome::FpSetFull` cleanly.
    let fixed_opts = Options { workers: 4, check_deadlock: false, fp: FpConfig::fixed(MIN_SLOTS), ..Default::default() };
    let r_full = explore(&burst_pipe, &fixed_opts);
    assert!(matches!(r_full.outcome, Outcome::FpSetFull { .. }), "expected FpSetFull, got {:?}", r_full.outcome);
}

#[test]
fn mid_action_error_after_buffered_violation_prefers_violation() {
    // 1) Within a single action: successor 3 violates Inv, successor 4 raises a
    //    counted generation error. Draining PipeRing must report Inv AND roll
    //    back the preempted `extra_generated` increment.
    let mut base = FanoutModel::new(false, 2, 10, 2, 100);
    base.bad = Some((1, 3));
    base.error_at_j = Some(4);
    let mut piped = FanoutModel::new(true, 2, 10, 2, 100);
    piped.bad = Some((1, 3));
    piped.error_at_j = Some(4);

    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
    let r_base = explore(&base, &opts);
    let r_pipe = explore(&piped, &opts);
    assert_eq!(r_pipe.outcome, Outcome::InvariantViolated("Inv".into()));
    assert_eq!(r_pipe.outcome, r_base.outcome);
    assert_eq!(r_pipe.stats.generated, r_base.stats.generated);
    assert_eq!(r_pipe.stats.distinct, r_base.stats.distinct);

    // 2) Control: when no earlier violation occurs, the counted generation error
    //    at successor 4 is reached and its failing state MUST still be counted.
    let mut err_base = FanoutModel::new(false, 2, 10, 2, 100);
    err_base.error_at_j = Some(4);
    let mut err_pipe = FanoutModel::new(true, 2, 10, 2, 100);
    err_pipe.error_at_j = Some(4);
    let r_err_base = explore(&err_base, &opts);
    let r_err_pipe = explore(&err_pipe, &opts);
    assert!(matches!(r_err_pipe.outcome, Outcome::Error(_)));
    assert_eq!(r_err_pipe.outcome, r_err_base.outcome);
    assert_eq!(r_err_pipe.stats.generated, r_err_base.stats.generated);
    assert_eq!(r_err_pipe.stats.distinct, r_err_base.stats.distinct);

    // 3) Cross-action boundary: Action 0's last successor (j = 3) violates Inv
    //    while Action 1's first successor (j = 0) raises a counted generation
    //    error. On single-worker runs, `Model::successors_pipelined` drains
    //    `PipeRing` at the action boundary after Action 0, so Action 1 is NEVER
    //    entered and exact `-workers 1` counts are preserved.
    let mut cross_base = FanoutModel::new(false, 2, 4, 2, 100);
    cross_base.bad = Some((1, 3));
    cross_base.error_at_j = Some(0);
    cross_base.error_action = Some(1);
    let mut cross_pipe = cross_base.clone();
    cross_pipe.pipeline = true;
    cross_pipe.a1_entered = Arc::new(AtomicBool::new(false));
    cross_pipe.extra_gen = Arc::new(AtomicU64::new(0));
    let r_cb = explore(&cross_base, &opts);
    let r_cp = explore(&cross_pipe, &opts);
    assert_eq!(r_cp.outcome, Outcome::InvariantViolated("Inv".into()));
    assert_eq!(r_cp.stats.generated, r_cb.stats.generated);
    assert_eq!(r_cp.stats.distinct, r_cb.stats.distinct);
    assert!(!cross_pipe.a1_entered.load(Ordering::Relaxed), "single-worker pipelined search must drain A0 violation before entering A1");
}

#[test]
fn prioritized_action_count_parity_across_workers() {
    let mut base = FanoutModel::new(false, 3, 20, 3, 41);
    base.prioritized = 1;
    let mut piped = base.clone();
    piped.pipeline = true;

    for workers in [1, 4, 8] {
        let opts = Options { workers, check_deadlock: false, ..Default::default() };
        let r_base = explore(&base, &opts);
        let r_pipe = explore(&piped, &opts);
        assert_eq!(r_pipe.outcome, Outcome::Ok);
        assert_eq!(r_pipe.stats.distinct, r_base.stats.distinct, "w={workers}");
        assert_eq!(r_pipe.stats.generated, r_base.stats.generated, "w={workers}");
        assert_eq!(r_pipe.stats.depth, r_base.stats.depth, "w={workers}");
    }
}
