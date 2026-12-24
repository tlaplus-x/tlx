//! Counting the coverage with several workers chooses the representatives
//! in BFS order (`explore::order`) and records the liveness behavior graph
//! too: the graph is the one worker's up to node numbering, the
//! coverage counts are the same, and an atom of the tableaux that fails on
//! a new state is reported (or interrupts the search) as with one worker.

use tlx_runtime::{explore, AtomBits, Caps, Effects, Model, ModelError, Options, Outcome, Report};
use tlx_testkit::report::{project, ComparisonPolicy, Projection, TracePolicy};

type S = (u32, u32);

/// A grid `0..=n` x `0..=n` with steps `x + 1`, `y + 1` and both; from the
/// last column, `x + 1` leaves the model (the constraint). Every state but
/// the corners is found by several actions, so the coverage credits the
/// representative's. Expanding a state costs about `spin` iterations of a
/// busy loop, so that levels are expanded in parallel.
struct Grid {
    n: u32,
    spin: u32,
    /// Evaluating the atoms of the tableaux on this state fails, with
    /// this message ("miss" interrupts the search, as a layout miss).
    trap: Option<(S, &'static str)>,
    inv: Vec<String>,
    acts: Vec<String>,
}

impl Grid {
    fn new(n: u32, spin: u32) -> Grid {
        Grid { n, spin, trap: None, inv: Vec::new(), acts: vec!["X".into(), "Y".into(), "XY".into()] }
    }
}

impl Model for Grid {
    type State = S;
    fn init_states(&self, out: &mut dyn FnMut(S)) -> Result<(), ModelError> {
        out((0, 0));
        out((0, 1));
        Ok(())
    }
    fn successors(&self, s: &S, out: &mut dyn FnMut(S, u32) -> bool) -> Result<(), ModelError> {
        let mut h = s.0 as u64;
        for i in 0..self.spin {
            h = std::hint::black_box(h.wrapping_mul(31).wrapping_add(i as u64));
        }
        let (x, y) = *s;
        let _ = (y < self.n && !out((x, y + 1), 1))
            || (x <= self.n && !out((x + 1, y), 0))
            || (x < self.n && y < self.n && !out((x + 1, y + 1), 2));
        Ok(())
    }
    fn fingerprint(&self, s: &S) -> u64 {
        ((s.0 as u64) << 32 | s.1 as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x2468
    }
    fn coarse_fingerprint(&self) -> bool {
        false
    }
    fn check_invariants(&self, _s: &S) -> Result<Option<usize>, ModelError> {
        Ok(None)
    }
    fn check_init_property(&self, _s: &S) -> Result<Option<String>, ModelError> {
        Ok(None)
    }
    fn constraint(&self, s: &S) -> Result<bool, ModelError> {
        Ok(s.0 <= self.n)
    }
    fn action_constraint(&self, _s: &S, _t: &S) -> Result<bool, ModelError> {
        Ok(true)
    }
    fn check_transition(&self, _s: &S, _t: &S) -> Result<Option<usize>, ModelError> {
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
    fn invariant_names(&self) -> &[String] {
        &self.inv
    }
    fn action_names(&self) -> &[String] {
        &self.acts
    }
    fn render(&self, s: &S) -> String {
        format!("/\\ x = {}\n/\\ y = {}", s.0, s.1)
    }
    fn caps(&self) -> Caps<'_, S> {
        Caps { format: None, live_atoms: Some(self), record_live_graph: true, effects: Some(self), checkpoint: None, gc: None }
    }
}

impl Effects for Grid {
    fn interrupts(&self, e: &ModelError) -> bool {
        e.message == "miss"
    }
}

/// State atom 0: `x + y` divisible by 3; 1: some step increments `x`
/// (ENABLED, from the steps); action atom 0: the step increments `x`.
impl AtomBits<S> for Grid {
    fn state(&self, s: &S, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        let inc = out.iter().any(|b| b[0] & 1 == 1);
        Ok(vec![u64::from((s.0 + s.1).is_multiple_of(3)) | u64::from(inc) << 1])
    }
    fn action(&self, s: &S, t: &S) -> Result<Vec<u64>, ModelError> {
        Ok(vec![u64::from(t.0 > s.0)])
    }
    fn tableau(&self, t: &S) -> Result<(), ModelError> {
        match self.trap {
            Some((at, message)) if at == *t => Err(ModelError::new(message)),
            _ => Ok(()),
        }
    }
}

fn opts(workers: usize, coverage: bool) -> Options {
    Options { workers, coverage, check_deadlock: false, ..Default::default() }
}

/// What must not depend on the number of workers.
fn summary(r: &Report<S>) -> Projection<S> {
    project(r, ComparisonPolicy { trace: TracePolicy::Ignore, coverage_graph: true, ..ComparisonPolicy::COUNTS_AND_LENGTH })
}

#[test]
fn counting_coverage_records_the_one_worker_graph() {
    let m = Grid::new(60, 2000);
    let one = summary(&explore(&m, &opts(1, true)));
    assert_eq!(one.outcome, Outcome::Ok);
    assert!(one.graph.as_ref().is_some_and(|g| g.nodes.len() == 61 * 61), "the graph of one worker");
    // (Without counting: the same graph, with the first inserters.)
    assert_eq!(summary(&explore(&m, &opts(4, false))).graph, one.graph);
    for workers in [2, 4] {
        for run in 0..3 {
            assert_eq!(summary(&explore(&m, &opts(workers, true))), one, "{workers} workers, run {run}");
        }
    }
}

#[test]
fn tableau_atom_errors_on_representatives() {
    // A non-interrupting evaluation error halts primary BFS early (at the
    // failing parent for 1 worker, and at the level barrier for >1 workers so
    // same-level safety violations on earlier states are never missed).
    let m = Grid { trap: Some(((7, 5), "boom")), ..Grid::new(30, 500) };
    let r1 = explore(&m, &opts(1, true));
    let one = summary(&r1);
    assert_eq!(one.outcome, Outcome::Ok);
    assert_eq!(one.graph, None);
    assert_eq!(one.live_error.as_deref(), Some("boom"));
    assert!(!r1.live_atoms_ok);
    assert!(r1.stats.left > 0 && r1.stats.distinct < 31 * 31, "1 worker must halt early: {:?}", r1.stats);
    let mut multi_summary = None;
    for workers in [2, 4] {
        let r = explore(&m, &opts(workers, true));
        let s = summary(&r);
        assert_eq!(s.outcome, Outcome::Ok, "{workers} workers");
        assert_eq!(s.graph, None, "{workers} workers");
        assert_eq!(s.live_error.as_deref(), Some("boom"), "{workers} workers");
        assert!(!r.live_atoms_ok, "{workers} workers");
        assert_eq!(s.depth, one.depth, "{workers} workers must halt at the same BFS depth");
        assert!(r.stats.left > 0 && r.stats.distinct < 31 * 31, "{workers} workers must halt early: {:?}", r.stats);
        if let Some(prev) = &multi_summary {
            assert_eq!(&s, prev, "{workers} workers must match level-boundary summary");
        } else {
            multi_summary = Some(s);
        }
    }
    // An error that interrupts the search (a layout miss): it stops there.
    let m = Grid { trap: Some(((7, 5), "miss")), ..Grid::new(30, 500) };
    for workers in [1, 2, 4] {
        let r = explore(&m, &opts(workers, true));
        assert!(matches!(&r.outcome, Outcome::Error(e) if e.message == "miss"), "{workers} workers: {:?}", r.outcome);
        assert!(r.live_graph.is_none());
    }
}

#[derive(Clone, Copy)]
enum LiveTrap {
    Tableau(u64),
    Action(u64),
    State(u64),
    InitLayoutMiss { interrupts: bool },
    InitStoreFullOnce,
}

struct LiveStopModel {
    init_count: u64,
    max_state: Option<u64>,
    trap: LiveTrap,
    fail_inv_at: Option<u64>,
    coarse: bool,
    record_live_graph: bool,
    expanded: std::sync::atomic::AtomicU64,
    inv_checked: std::sync::atomic::AtomicU64,
    gc_runs: std::sync::atomic::AtomicU64,
    marked_target: std::sync::atomic::AtomicBool,
    store_full_once: std::sync::atomic::AtomicBool,
    acts: Vec<String>,
    invs: Vec<String>,
}

impl LiveStopModel {
    fn new(init_count: u64, max_state: Option<u64>, trap: LiveTrap) -> Self {
        Self {
            init_count,
            max_state,
            trap,
            fail_inv_at: None,
            coarse: false,
            record_live_graph: true,
            expanded: std::sync::atomic::AtomicU64::new(0),
            inv_checked: std::sync::atomic::AtomicU64::new(0),
            gc_runs: std::sync::atomic::AtomicU64::new(0),
            marked_target: std::sync::atomic::AtomicBool::new(false),
            store_full_once: std::sync::atomic::AtomicBool::new(matches!(trap, LiveTrap::InitStoreFullOnce)),
            acts: vec!["Step".into()],
            invs: vec!["Inv".into()],
        }
    }
}

impl Model for LiveStopModel {
    type State = u64;
    tlx_runtime::model_without_checks!(but coarse_fingerprint);

    fn coarse_fingerprint(&self) -> bool {
        self.coarse
    }

    fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
        for i in 0..self.init_count {
            out(i);
        }
        Ok(())
    }

    fn init_states_while(&self, out: &mut dyn FnMut(u64) -> bool) -> Result<(), ModelError> {
        for i in 0..self.init_count {
            if !out(i) {
                break;
            }
        }
        Ok(())
    }

    fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
        self.expanded.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if self.max_state.is_none_or(|m| *s < m) {
            let _ = out(*s + 1, 0);
        }
        Ok(())
    }

    fn fingerprint(&self, s: &u64) -> u64 {
        s.wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }

    fn check_invariants(&self, s: &u64) -> Result<Option<usize>, ModelError> {
        self.inv_checked.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Ok((self.fail_inv_at == Some(*s)).then_some(0))
    }

    fn invariant_names(&self) -> &[String] {
        &self.invs
    }

    fn action_names(&self) -> &[String] {
        &self.acts
    }

    fn render(&self, s: &u64) -> String {
        format!("n = {s}")
    }

    fn caps(&self) -> Caps<'_, u64> {
        Caps {
            format: None,
            live_atoms: Some(self),
            record_live_graph: self.record_live_graph,
            effects: Some(self),
            checkpoint: None,
            gc: matches!(self.trap, LiveTrap::InitStoreFullOnce).then_some(self as _),
        }
    }
}

impl Effects for LiveStopModel {
    fn interrupts(&self, e: &ModelError) -> bool {
        matches!(self.trap, LiveTrap::InitLayoutMiss { interrupts: true }) && e.is_layout_miss()
    }
}

impl tlx_runtime::StoreGc<u64> for LiveStopModel {
    fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync> {
        Box::new(())
    }
    fn needs_gc(&self) -> bool {
        false
    }
    fn mark_full(&self) {}
    fn mark_state(&self, s: &u64, mark: &mut dyn FnMut(u64)) {
        if *s == 0 {
            self.marked_target.store(true, std::sync::atomic::Ordering::Relaxed);
        }
        mark(*s + 1);
    }
    fn mark_words(&self, _words: &[u64], _mark: &mut dyn FnMut(u64)) {}
    fn take_thread_roots(&self, _out: &mut Vec<u64>) {}
    fn collect(&self, mark_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>) -> Result<tlx_runtime::GcResult, String> {
        self.gc_runs.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        mark_roots(&mut |_| {})?;
        Ok(tlx_runtime::GcResult { live_bytes: 0, reclaimed_bytes: 0, budget: 1 << 20, full: false })
    }
}

impl AtomBits<u64> for LiveStopModel {
    fn state(&self, s: &u64, _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        if matches!(self.trap, LiveTrap::State(k) if k == *s) {
            return Err(ModelError::of_kind(tlx_runtime::ErrorKind::DivisionByZero, "state boom"));
        }
        Ok(vec![0])
    }

    fn action(&self, s: &u64, _t: &u64) -> Result<Vec<u64>, ModelError> {
        if matches!(self.trap, LiveTrap::Action(k) if k == *s) {
            return Err(ModelError::of_kind(tlx_runtime::ErrorKind::DivisionByZero, "action boom"));
        }
        Ok(vec![0])
    }

    fn tableau(&self, t: &u64) -> Result<(), ModelError> {
        match self.trap {
            LiveTrap::Tableau(k) if k == *t => Err(ModelError::of_kind(tlx_runtime::ErrorKind::DivisionByZero, "tableau boom")),
            LiveTrap::InitLayoutMiss { .. } if *t == 0 => Err(ModelError::of_kind(tlx_runtime::ErrorKind::LayoutMiss, "layout miss")),
            LiveTrap::InitStoreFullOnce if *t == 0 && self.store_full_once.swap(false, std::sync::atomic::Ordering::Relaxed) => {
                Err(ModelError::of_kind(tlx_runtime::ErrorKind::StoreFull, "store full"))
            }
            _ => Ok(()),
        }
    }
}

fn small_live_opts(workers: usize) -> Options {
    Options { workers, check_deadlock: false, fp: tlx_runtime::FpConfig::fixed(64), ..Default::default() }
}

#[test]
fn unbounded_bfs_halts_immediately_on_live_atom_errors() {
    for (trap, want_msg, max_expanded) in
        [(LiveTrap::Tableau(2), "tableau boom", 2u64), (LiveTrap::Action(2), "action boom", 3u64), (LiveTrap::State(2), "state boom", 3u64)]
    {
        for workers in [1, 4] {
            let m = LiveStopModel::new(1, None, trap);
            let r = explore(&m, &small_live_opts(workers));
            assert_eq!(r.outcome, Outcome::Ok, "workers={workers} msg={want_msg}");
            assert!(r.live_graph.is_none());
            assert!(!r.live_atoms_ok);
            assert_eq!(r.live_error.as_ref().map(|e| e.message.as_str()), Some(want_msg));
            assert_eq!(m.expanded.load(std::sync::atomic::Ordering::Relaxed), max_expanded, "workers={workers} msg={want_msg}");
            assert_eq!(r.stats.left, 1, "workers={workers} msg={want_msg}");
        }
    }
}

#[test]
fn init_tableau_error_stops_before_remaining_inits_invariants_and_init_done() {
    let m = LiveStopModel::new(100_000, Some(10), LiveTrap::Tableau(0));
    let init_done_called = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let flag = init_done_called.clone();
    let opts = Options {
        progress: Some(tlx_runtime::Progress {
            first: std::time::Duration::from_secs(60),
            every: std::time::Duration::from_secs(60),
            report: std::sync::Arc::new(|_| {}),
            init_done: std::sync::Arc::new(move |_, _| flag.store(true, std::sync::atomic::Ordering::Relaxed)),
        }),
        ..small_live_opts(4)
    };
    let r = explore(&m, &opts);
    assert_eq!(r.outcome, Outcome::Ok);
    assert!(!r.in_init);
    assert!(!r.live_atoms_ok);
    assert!(r.live_graph.is_none());
    assert_eq!(r.live_error.as_ref().map(|e| e.message.as_str()), Some("tableau boom"));
    assert_eq!((r.stats.init_generated, r.stats.distinct, r.stats.left, r.stats.depth), (1, 1, 1, 1));
    assert_eq!(m.inv_checked.load(std::sync::atomic::Ordering::Relaxed), 0, "init invariants must not run after tableau error");
    assert_eq!(m.expanded.load(std::sync::atomic::Ordering::Relaxed), 0, "workers must not expand states after init tableau error");
    assert!(!init_done_called.load(std::sync::atomic::Ordering::Relaxed), "init_done must not fire when init halted on live error");
}

#[test]
fn init_tableau_handles_store_gc_retry_and_layout_miss_modes() {
    // 1. StoreFull during init tableau retries via gc_store_exclusive with `&[t]` rooted.
    let m = LiveStopModel::new(1, Some(2), LiveTrap::InitStoreFullOnce);
    let r = explore(&m, &small_live_opts(1));
    assert_eq!(r.outcome, Outcome::Ok);
    assert!(r.live_atoms_ok);
    assert!(r.live_error.is_none());
    assert!(r.live_graph.is_some());
    assert_eq!(m.gc_runs.load(std::sync::atomic::Ordering::Relaxed), 1);
    assert!(m.marked_target.load(std::sync::atomic::Ordering::Relaxed), "initial state must stay rooted across GC");

    // 2. Interrupting LayoutMiss during init tableau interrupts immediately for widening.
    let m = LiveStopModel::new(100, Some(2), LiveTrap::InitLayoutMiss { interrupts: true });
    let r = explore(&m, &small_live_opts(1));
    assert!(matches!(&r.outcome, Outcome::Error(e) if e.is_layout_miss()));
    assert!(r.in_init);
    assert_eq!(r.stats.init_generated, 1);

    // 3. Non-interrupting LayoutMiss during init tableau does NOT truncate BFS:
    // full state space completes (and safety violations are still found).
    let m_safe = LiveStopModel::new(1, Some(3), LiveTrap::InitLayoutMiss { interrupts: false });
    let r = explore(&m_safe, &small_live_opts(2));
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!((r.stats.distinct, r.stats.left), (4, 0));
    assert!(r.live_graph.is_none());
    assert!(!r.live_atoms_ok);
    assert!(r.live_error.as_ref().is_some_and(ModelError::is_layout_miss));

    let mut m_unsafe = LiveStopModel::new(1, Some(3), LiveTrap::InitLayoutMiss { interrupts: false });
    m_unsafe.fail_inv_at = Some(3);
    let r = explore(&m_unsafe, &small_live_opts(2));
    assert_eq!(r.outcome, Outcome::InvariantViolated("Inv".into()));
}

#[test]
fn init_probe_uses_init_tableau_and_rejected_edges_use_rejected_action_in() {
    struct SplitHooksModel {
        reject_target: u64,
        has_rejected: bool,
        init_calls: std::sync::atomic::AtomicU64,
        rejected_calls: std::sync::atomic::AtomicU64,
        invs: Vec<String>,
        acts: Vec<String>,
    }

    impl Model for SplitHooksModel {
        type State = u64;

        fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
            out(0);
            Ok(())
        }
        fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
            if *s == 0 {
                let _ = out(1, 0) && out(self.reject_target, 0);
            } else if *s == 1 {
                let _ = out(2, 0);
            }
            Ok(())
        }
        fn fingerprint(&self, s: &u64) -> u64 {
            s.wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
        }
        fn coarse_fingerprint(&self) -> bool {
            false
        }
        fn check_init_property(&self, _s: &u64) -> Result<Option<String>, ModelError> {
            Ok(None)
        }
        fn constraint(&self, s: &u64) -> Result<bool, ModelError> {
            Ok(*s != self.reject_target)
        }
        fn action_constraint(&self, _s: &u64, _t: &u64) -> Result<bool, ModelError> {
            Ok(true)
        }
        fn check_transition(&self, _s: &u64, _t: &u64) -> Result<Option<usize>, ModelError> {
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
        fn check_invariants(&self, s: &u64) -> Result<Option<usize>, ModelError> {
            Ok((*s == 2).then_some(0))
        }
        fn invariant_names(&self) -> &[String] {
            &self.invs
        }
        fn action_names(&self) -> &[String] {
            &self.acts
        }
        fn render(&self, s: &u64) -> String {
            format!("x = {s}")
        }
        fn caps(&self) -> Caps<'_, u64> {
            Caps { format: None, live_atoms: Some(self), record_live_graph: true, effects: None, checkpoint: None, gc: None }
        }
    }

    impl AtomBits<u64> for SplitHooksModel {
        fn state(&self, _s: &u64, _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
            Ok(vec![0])
        }
        fn action(&self, _s: &u64, t: &u64) -> Result<Vec<u64>, ModelError> {
            if *t == self.reject_target {
                return Err(ModelError::new("non-enabled action evaluated on rejected step"));
            }
            Ok(vec![0])
        }
        fn has_rejected_action_atoms(&self) -> bool {
            self.has_rejected
        }
        fn rejected_action_in(
            &self,
            _memo: &mut tlx_runtime::SourceMemo,
            _s: &u64,
            _t: &u64,
            _mask: Option<&[u64]>,
        ) -> Result<Vec<u64>, ModelError> {
            self.rejected_calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            Ok(vec![0])
        }
        fn init_tableau(&self, _t: &u64) -> Result<(), ModelError> {
            self.init_calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            Ok(())
        }
        fn tableau(&self, t: &u64) -> Result<(), ModelError> {
            if *t == 0 {
                return Err(ModelError::new("full tableau must not be called for init state"));
            }
            Ok(())
        }
    }

    for has_rejected in [false, true] {
        let m = SplitHooksModel {
            reject_target: 99,
            has_rejected,
            init_calls: std::sync::atomic::AtomicU64::new(0),
            rejected_calls: std::sync::atomic::AtomicU64::new(0),
            invs: vec!["Inv".into()],
            acts: vec!["Next".into()],
        };
        let r = explore(&m, &small_live_opts(1));
        assert_eq!(r.outcome, Outcome::InvariantViolated("Inv".into()), "has_rejected={has_rejected}");
        assert_eq!(m.init_calls.load(std::sync::atomic::Ordering::Relaxed), 1, "init_tableau must run on initial state");
        assert_eq!(
            m.rejected_calls.load(std::sync::atomic::Ordering::Relaxed),
            u64::from(has_rejected),
            "rejected_action_in must run iff has_rejected_action_atoms"
        );
    }
}

#[test]
fn probe_only_mode_halts_unbounded_bfs_under_coarse_and_coverage() {
    for (trap, want_msg, max_expanded) in [
        (LiveTrap::Tableau(0), "tableau boom", 0u64),
        (LiveTrap::Tableau(2), "tableau boom", 2u64),
        (LiveTrap::Action(2), "action boom", 3u64),
        (LiveTrap::State(2), "state boom", 3u64),
    ] {
        for (workers, coverage, record_live_graph) in [(1, false, false), (4, false, false), (2, true, false), (2, true, true)] {
            let mut m = LiveStopModel::new(1, None, trap);
            m.coarse = true;
            m.record_live_graph = record_live_graph;
            let opts = Options { coverage, ..small_live_opts(workers) };
            let r = explore(&m, &opts);
            assert_eq!(r.outcome, Outcome::Ok, "workers={workers} cov={coverage} rec={record_live_graph} msg={want_msg}");
            assert!(r.live_graph.is_none());
            assert!(!r.live_atoms_ok);
            assert_eq!(r.live_error.as_ref().map(|e| e.message.as_str()), Some(want_msg));
            assert_eq!(
                m.expanded.load(std::sync::atomic::Ordering::Relaxed),
                max_expanded,
                "workers={workers} cov={coverage} rec={record_live_graph} msg={want_msg}"
            );
            assert_eq!(r.stats.left, 1);
        }
    }
}

#[test]
fn ordered_effectful_coarse_probe_checks_discarded_duplicate_once_without_double_evaluating_rep() {
    struct CoarseDupEffectModel {
        fail_dup: bool,
        rep_tableau_calls: std::sync::atomic::AtomicU64,
        dup_tableau_calls: std::sync::atomic::AtomicU64,
        acts: Vec<String>,
    }

    impl Model for CoarseDupEffectModel {
        type State = (u64, u64);
        tlx_runtime::model_without_checks!(but coarse_fingerprint);

        fn coarse_fingerprint(&self) -> bool {
            true
        }
        fn init_states(&self, out: &mut dyn FnMut((u64, u64))) -> Result<(), ModelError> {
            out((0, 0));
            Ok(())
        }
        fn successors(&self, &(x, _): &(u64, u64), out: &mut dyn FnMut((u64, u64), u32) -> bool) -> Result<(), ModelError> {
            if !self.fail_dup && x >= 1 {
                return Ok(());
            }
            let _ = out((x + 1, 0), 0) && out((x + 1, 1), 0);
            Ok(())
        }
        fn fingerprint(&self, &(x, _): &(u64, u64)) -> u64 {
            x.wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
        }
        fn check_invariants(&self, _s: &(u64, u64)) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &self.acts
        }
        fn render(&self, &(x, y): &(u64, u64)) -> String {
            format!("x = {x}, y = {y}")
        }
        fn caps(&self) -> Caps<'_, (u64, u64)> {
            Caps { live_atoms: Some(self), record_live_graph: false, ..Caps::default() }
        }
    }

    impl AtomBits<(u64, u64)> for CoarseDupEffectModel {
        fn has_effects(&self) -> bool {
            true
        }
        fn state(&self, _s: &(u64, u64), _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
            Ok(vec![0])
        }
        fn action(&self, _s: &(u64, u64), _t: &(u64, u64)) -> Result<Vec<u64>, ModelError> {
            Ok(vec![0])
        }
        fn init_tableau(&self, _t: &(u64, u64)) -> Result<(), ModelError> {
            Ok(())
        }
        fn tableau(&self, &(x, y): &(u64, u64)) -> Result<(), ModelError> {
            if x == 1 && y == 0 {
                self.rep_tableau_calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            } else if x == 1 && y == 1 {
                self.dup_tableau_calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if self.fail_dup {
                    return Err(ModelError::of_kind(tlx_runtime::ErrorKind::DivisionByZero, "dup-effect-div0"));
                }
            }
            Ok(())
        }
    }

    for workers in [1, 4] {
        // 1. Failing discarded duplicate halts unbounded BFS at depth 2 with each concrete successor checked once.
        let m_fail = CoarseDupEffectModel {
            fail_dup: true,
            rep_tableau_calls: std::sync::atomic::AtomicU64::new(0),
            dup_tableau_calls: std::sync::atomic::AtomicU64::new(0),
            acts: vec!["Next".into()],
        };
        let r = explore(&m_fail, &small_live_opts(workers));
        assert_eq!(r.outcome, Outcome::Ok, "workers={workers}");
        assert!(r.live_graph.is_none());
        assert_eq!(r.live_error.as_ref().map(|e| e.message.as_str()), Some("dup-effect-div0"), "workers={workers}");
        assert_eq!(r.stats.left, 1, "workers={workers} must halt at depth 2");
        assert_eq!(m_fail.rep_tableau_calls.load(std::sync::atomic::Ordering::Relaxed), 1, "rep probed once (workers={workers})");
        assert_eq!(m_fail.dup_tableau_calls.load(std::sync::atomic::Ordering::Relaxed), 1, "dup probed once (workers={workers})");

        // 2. Passing bounded run evaluates both representative and discarded duplicate exactly once.
        let m_ok = CoarseDupEffectModel {
            fail_dup: false,
            rep_tableau_calls: std::sync::atomic::AtomicU64::new(0),
            dup_tableau_calls: std::sync::atomic::AtomicU64::new(0),
            acts: vec!["Next".into()],
        };
        let r_ok = explore(&m_ok, &small_live_opts(workers));
        assert_eq!(r_ok.outcome, Outcome::Ok, "workers={workers}");
        assert!(r_ok.live_error.is_none(), "workers={workers}");
        assert_eq!(m_ok.rep_tableau_calls.load(std::sync::atomic::Ordering::Relaxed), 1, "rep probed once (workers={workers})");
        assert_eq!(m_ok.dup_tableau_calls.load(std::sync::atomic::Ordering::Relaxed), 1, "dup probed once (workers={workers})");
    }
}
