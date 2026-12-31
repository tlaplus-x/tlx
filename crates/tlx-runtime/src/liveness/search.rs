//! A second search evaluating the liveness predicates where TLC evaluates
//! them during its search, to find where TLC reports their errors (and the
//! violations it detects during its search).

use std::ops::{Deref, DerefMut};
use std::sync::Mutex;

use tlx_base::hash::IdMap;

use super::concrete::{at_point, violation_with_atoms, Concrete, GcHook, NO_STATE};
use super::{retry_store_gc, LiveInput, LiveResult, STUTTER};
use crate::live::LiveStats;
use crate::{AtomBits, ErrorContext, ExpandedBatch, Model, ModelError, Options, Outcome, Report, SearchObserver, StoreGc};

/// Per-`OrderOfSolution` atom evaluation results for an expanded state `s` and
/// its admitted successors `succ` (populated only when `need_bits` is true).
#[derive(Clone, Debug, Default)]
pub struct SlotExpansion {
    /// Packed state-atom bits of `s` for this slot.
    pub state_bits: Vec<u64>,
    /// Packed action-atom bits of `(s, t)` for each `t` in `succ`, followed by
    /// the stuttering step `(s, s)` last (`len == succ.len() + 1`).
    pub step_bits: Vec<Vec<u64>>,
    /// Packed tableau state-atom bits of each `t` in `succ`, followed by `s`
    /// last (`len == succ.len() + 1`).
    pub tab_bits: Vec<Vec<u64>>,
}

/// The liveness predicates of a spec evaluated on the states of a search as
/// TLC evaluates them during its search (`Worker.doNextCheckLiveness`,
/// `LiveCheck.addInitState` / `addNextState`), one `OrderOfSolution` slot at a
/// time. Their errors are reported in context `ErrorContext::Liveness`
/// (`find_error` sets it).
pub trait SearchAtoms<S>: Sync {
    /// Number of `OrderOfSolution` slots (aligned 1-to-1 with
    /// `tlx_live::ConcreteChecker::new`).
    fn slot_count(&self) -> Result<usize, ModelError>;

    /// On a new initial state `s`, evaluate `slot`'s `init_tableau` checks.
    /// When `need_bits` is true, returns the packed state-atom bits for `s`.
    fn init_slot(&self, slot: usize, s: &S, need_bits: bool) -> Result<Vec<u64>, ModelError>;

    /// After the search expanded `s` with admitted successors `succ`, evaluate
    /// `slot`'s checks in TLC's `LiveCheck.addNextState` order:
    /// 1. `check_action` on `(s, t)` for `t` in `[succ..., s]` (stuttering last);
    /// 2. `check_state` on `s`;
    /// 3. `tableau` on `t` for `t` in `[succ..., s]` (stuttering last).
    ///
    /// When `need_bits` is true, returns the packed bitvectors for `ConcreteChecker`.
    fn expand_slot(&self, slot: usize, s: &S, succ: &[S], need_bits: bool) -> Result<SlotExpansion, ModelError>;

    /// Evaluate a single state atom `atom` on `s` directly (for naming the
    /// properties violated by an early-fired counterexample lasso).
    fn eval_state_atom(&self, s: &S, atom: u32) -> Result<bool, ModelError>;

    /// Evaluate a single action atom `atom` on step `s -> t` directly (for
    /// naming the properties violated by an early-fired counterexample lasso).
    fn eval_action_atom(&self, s: &S, t: &S, atom: u32) -> Result<bool, ModelError>;
}

/// An observer of a search of `m` (`crate::SearchObserver`) that evaluates
/// the liveness predicates as TLC does during its search (`atoms`), one
/// `OrderOfSolution` slot at a time: on each new initial state the slot's
/// initial tableau predicates; after expanding a state whose successors
/// generated and passed per-successor checks without error, violation, or
/// deadlock, the slot's `check_action` (admitted steps then stuttering),
/// `check_state`, `tableau` (admitted steps then stuttering), and (with
/// `early`) that slot's product advancement. Any evaluation error or early
/// accepting-sink violation stops the search immediately without evaluating
/// subsequent slots (context `Liveness`).
enum EarlyState<'a, M: Model> {
    Off,
    Active(Box<Mutex<Early<'a, M>>>),
    /// Constructing the early-sink concrete checker exceeded the startup
    /// resource limit; propagate explicitly instead of silently skipping
    /// `next_slot` (which could let a later slot error replace an earlier
    /// temporal violation).
    Limit(tlx_live::LiveLimitError),
}

struct LiveErrors<'a, M: Model> {
    atoms: &'a dyn SearchAtoms<M::State>,
    early: EarlyState<'a, M>,
    gc: Option<&'a dyn StoreGc<M::State>>,
}

/// TLC's products during the search (see `LiveErrors`).
struct Early<'a, M: Model> {
    cx: Concrete<'a, M>,
    checker: tlx_live::ConcreteChecker<ModelError>,
    /// The state id of each state found and not yet expanded, by fingerprint.
    pending: IdMap<u32>,
    /// The violation found: the property and its counterexample.
    fired: Option<(usize, tlx_live::CLasso)>,
}

/// The message of the error that stops the search of `LiveErrors` at a
/// violation found during the search (not shown).
const FIRED: &str = "liveness: violation found during the search";

/// RAII guard clearing `Concrete`'s per-event `live` and `cache` tables on
/// every exit from `LiveErrors::run_expanded` (`CODE-12`).
struct EndEventGuard<'a, 'b, M: Model>(&'a mut Concrete<'b, M>);

impl<'b, M: Model> Deref for EndEventGuard<'_, 'b, M> {
    type Target = Concrete<'b, M>;
    fn deref(&self) -> &Self::Target {
        self.0
    }
}

impl<'b, M: Model> DerefMut for EndEventGuard<'_, 'b, M> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0
    }
}

impl<M: Model> Drop for EndEventGuard<'_, '_, M> {
    fn drop(&mut self) {
        self.0.end_event();
    }
}

/// Single-slot on-demand expander for `ConcreteChecker::next_slot`: evaluates
/// only `slot`'s `SearchAtoms` checks (matching TLC's private
/// `TableauLiveChecker.addNextState` recursion).
struct SlotExpand<'a, 'b, 'c, M: Model> {
    cx: &'a mut Concrete<'b, M>,
    atoms: &'a dyn SearchAtoms<M::State>,
    slot: usize,
    hook: &'a mut GcHook<'c, M::State>,
}

impl<M: Model> tlx_live::Expand for SlotExpand<'_, '_, '_, M> {
    type Error = ModelError;

    fn expand(&mut self, from: u32, idx: u32) -> Result<tlx_live::Expansion, ModelError> {
        self.cx.expand_slot_with(from, idx, self.atoms, self.slot, self.hook)
    }
}

impl<M: Model> LiveErrors<'_, M> {
    fn run_init(&self, s: &M::State, k: u64, mut park: Option<&mut dyn FnMut(&[&M::State], bool) -> bool>) -> Result<(), ModelError> {
        if let EarlyState::Limit(err) = &self.early {
            return Err(ModelError::new(err.to_string()).within(ErrorContext::Liveness));
        }
        let n_slots = self.atoms.slot_count().map_err(|e| e.within(ErrorContext::Liveness))?;
        let mut early = match &self.early {
            EarlyState::Active(m) => Some(m.lock().unwrap()),
            EarlyState::Off => None,
            EarlyState::Limit(_) => unreachable!(),
        };
        let early_meta = early.as_mut().map(|e| {
            debug_assert_eq!(n_slots, e.checker.slot_count(), "SearchAtoms slots must match ConcreteChecker");
            let fp = e.cx.m.fingerprint(s);
            e.cx.find(fp);
            let conc = e.cx.state_id((NO_STATE, k as u32));
            e.pending.insert(fp, conc);
            let node = e.cx.node(fp);
            (node, conc)
        });
        let roots = [s];
        for slot in 0..n_slots {
            let need_bits = early.is_some();
            let bits = match &mut park {
                Some(p) => retry_store_gc(self.gc, || self.atoms.init_slot(slot, s, need_bits), |force_drop| p(&roots, force_drop)),
                None => self.atoms.init_slot(slot, s, need_bits),
            }
            .map_err(|e| e.within(ErrorContext::Liveness))?;
            if let (Some(e), Some((node, conc))) = (&mut early, early_meta) {
                let Early { cx, checker, .. } = &mut **e;
                let ev = tlx_live::Event::Init { node, conc, bits: tlx_live::Bits::from_words(&bits) };
                checker.init_slot(slot, &ev, cx).map_err(|err| err.within(ErrorContext::Liveness))?;
            }
        }
        Ok(())
    }

    fn run_expanded(
        &self,
        s: &M::State,
        succ: &[M::State],
        batch: &ExpandedBatch<'_, M::State>,
        roots: &[&M::State],
        park: &mut dyn FnMut(&[&M::State], bool) -> bool,
    ) -> Result<(), ModelError> {
        let early_mutex = match &self.early {
            EarlyState::Limit(err) => return Err(ModelError::new(err.to_string()).within(ErrorContext::Liveness)),
            EarlyState::Active(m) => m,
            EarlyState::Off => {
                let n_slots = self.atoms.slot_count().map_err(|e| e.within(ErrorContext::Liveness))?;
                for slot in 0..n_slots {
                    retry_store_gc(self.gc, || self.atoms.expand_slot(slot, s, succ, false), |force_drop| park(roots, force_drop))
                        .map_err(|e| e.within(ErrorContext::Liveness))?;
                }
                return Ok(());
            }
        };
        let n_slots = self.atoms.slot_count().map_err(|e| e.within(ErrorContext::Liveness))?;
        let mut early = early_mutex.lock().unwrap();
        let Early { cx, checker, pending, fired } = &mut *early;
        debug_assert_eq!(n_slots, checker.slot_count(), "SearchAtoms slots must match ConcreteChecker");
        let s_fp = cx.m.fingerprint(s);
        let conc = pending.remove(&s_fp).expect("expanded state was discovered in BFS");
        let mut new = Vec::new();
        for (k, &(_, _, fp)) in batch.admitted.iter().enumerate() {
            if cx.find(fp) {
                new.push((fp, cx.state_id((conc, k as u32))));
            }
        }
        let s_node = cx.node(s_fp);
        let succ_nodes: Vec<u32> = batch.admitted.iter().map(|&(_, _, fp)| cx.node(fp)).collect();
        cx.begin_event(conc, s.clone(), succ.to_vec());
        cx.record_steps((succ.len() + 1) as u64);
        let mut cx = EndEventGuard(cx);

        for slot in 0..n_slots {
            let slot_exp = retry_store_gc(
                self.gc,
                || self.atoms.expand_slot(slot, s, succ, true),
                |force_drop| cx.collect_with(&mut GcHook::Park(park), force_drop, &[]),
            )
            .map_err(|e| e.within(ErrorContext::Liveness))?;

            let mut exp_succ = Vec::with_capacity(succ.len() + 1);
            for (k, &node) in succ_nodes.iter().enumerate() {
                exp_succ.push(tlx_live::Succ {
                    node,
                    idx: k as u32,
                    bits: tlx_live::Bits::from_words(&slot_exp.tab_bits[k]),
                    step: tlx_live::Bits::from_words(&slot_exp.step_bits[k]),
                    label: batch.admitted[k].1,
                });
            }
            exp_succ.push(tlx_live::Succ {
                node: s_node,
                idx: STUTTER,
                bits: tlx_live::Bits::from_words(&slot_exp.tab_bits[succ.len()]),
                step: tlx_live::Bits::from_words(&slot_exp.step_bits[succ.len()]),
                label: STUTTER,
            });
            let ev = tlx_live::Event::Next {
                node: s_node,
                exp: tlx_live::Expansion { conc, bits: tlx_live::Bits::from_words(&slot_exp.state_bits), succ: exp_succ },
            };
            let res = {
                let mut hook = GcHook::Park(park);
                let mut expander = SlotExpand { cx: &mut cx, atoms: self.atoms, slot, hook: &mut hook };
                checker.next_slot(slot, &ev, &mut expander)
            };
            cx.clear_slot_cache();
            match res {
                Ok(Some((prop, lasso))) => {
                    *fired = Some((prop, lasso));
                    return Err(ModelError::new(FIRED).within(ErrorContext::Liveness));
                }
                Ok(None) => {}
                Err(e) => return Err(e.within(ErrorContext::Liveness)),
            }
        }
        for (fp, id) in new {
            pending.insert(fp, id);
        }
        Ok(())
    }
}

impl<M: Model> SearchObserver<M::State> for LiveErrors<'_, M> {
    // No behavior graph is recorded: it would be a second one and, with
    // several workers, drop the BFS-order representative choice (`explore`).
    fn records_live_graph(&self) -> bool {
        false
    }

    // The successors are processed after the check, so that other workers
    // do not expand them before the search stops at an error (TLC: one
    // worker).
    fn buffers(&self) -> bool {
        true
    }

    fn filters_rejected(&self) -> bool {
        true
    }

    // TLC checks a new initial state before its invariants.
    fn on_init(&self, s: &M::State, k: u64) -> Result<(), ModelError> {
        self.run_init(s, k, None)
    }

    fn on_init_gc(&self, s: &M::State, k: u64, park: &mut dyn FnMut(&[&M::State], bool) -> bool) -> Result<(), ModelError> {
        self.run_init(s, k, Some(park))
    }

    fn on_expanded_gc(
        &self,
        s: &M::State,
        batch: &ExpandedBatch<'_, M::State>,
        park: &mut dyn FnMut(&[&M::State], bool) -> bool,
    ) -> Result<(), ModelError> {
        let succ: Vec<M::State> = batch.admitted.iter().map(|(t, ..)| t.clone()).collect();
        let mut roots: Vec<&M::State> = Vec::with_capacity(1 + succ.len());
        roots.push(s);
        roots.extend(succ.iter());
        let mut check = || self.run_expanded(s, &succ, batch, &roots, park);
        if batch.deferred_queued > 0 {
            if let Some(p) = crate::live::current() {
                // `generated`, `distinct`, and `diameter` are already published
                // as each successor is checked in generation order; add any
                // multi-worker deferred queue pushes to `queue`.
                let p = LiveStats { queue: p.queue + batch.deferred_queued, ..p };
                return at_point(p, check);
            }
        }
        check()
    }
}

/// The result of `find_error`: the report of the search stopped by an error
/// of a liveness predicate, or by a violation TLC finds during its search
/// (`fired`).
pub struct Found<'a, M: Model> {
    pub report: Report<M::State>,
    pub fired: Option<Fired<'a, M>>,
}

/// A violation TLC finds during its search (see `find_error`).
pub struct Fired<'a, M: Model> {
    cx: Concrete<'a, M>,
    prop: usize,
    lasso: tlx_live::CLasso,
}

impl<M: Model> Fired<'_, M> {
    /// The violation, its counterexample's states rebuilt by re-executing
    /// the model and its violated property names evaluated lazily via `atoms`.
    ///
    /// Under value-store GC (`Caps::gc`), this sweeps dead store handles
    /// before replaying the lasso, so callers holding encoded states in
    /// `Found::report` (e.g. `-continue` traces) must decode or drop them
    /// first.
    pub fn result(&self, input: &LiveInput, atoms: &dyn SearchAtoms<M::State>) -> LiveResult<M::State> {
        let _gc_guard = self.cx.m.caps().gc.map(|gc| gc.enter_scope());
        if let Some(gc) = self.cx.m.caps().gc {
            let _ = gc.collect(&mut |_| Ok(()));
        }
        violation_with_atoms(input, self.prop, &self.lasso, &self.cx, atoms)
    }
}

/// Search `m` again (with `opts`) evaluating the liveness predicates as
/// TLC does during its search (`atoms`): the report of the first error of
/// one of them, if any (TLC stops there; see `LiveErrors`). With `early`
/// (see `LiveInput::reports_early`), also a violation TLC finds during its
/// search, if it stops there (`Found::fired`). `before_search` runs before
/// each search (a second one, with one worker, finds TLC's counts when
/// several workers stopped at an error).
pub fn find_error<'a, M: Model>(
    m: &'a M,
    input: &LiveInput,
    bits: &'a (dyn AtomBits<M::State> + Sync),
    atoms: &'a dyn SearchAtoms<M::State>,
    opts: &Options,
    early: bool,
    before_search: &dyn Fn(),
) -> Option<Found<'a, M>> {
    let early = if early {
        match tlx_live::ConcreteChecker::new_early(&input.formulas(), &input.fairness) {
            Ok(checker) => EarlyState::Active(Box::new(Mutex::new(Early {
                cx: Concrete::new(m, bits),
                checker,
                pending: IdMap::default(),
                fired: None,
            }))),
            Err(err) => EarlyState::Limit(err),
        }
    } else {
        EarlyState::Off
    };
    find_error_with_early(m, atoms, opts, early, before_search)
}

fn find_error_with_early<'a, M: Model>(
    m: &'a M,
    atoms: &'a dyn SearchAtoms<M::State>,
    opts: &Options,
    early: EarlyState<'a, M>,
    before_search: &dyn Fn(),
) -> Option<Found<'a, M>> {
    let workers = if matches!(early, EarlyState::Off) { opts.workers } else { 1 };
    let lm = LiveErrors { atoms, early, gc: m.caps().gc };
    let is_live_error = |r: &Report<M::State>| matches!(&r.outcome, Outcome::Error(e) if matches!(e.context, ErrorContext::Liveness));
    before_search();
    // (TLC's products depend on the order of its search: one worker.)
    let mut r = crate::explore_observed(m, &Options { progress: None, coverage_report: None, workers, ..opts.clone() }, &lm);
    if is_live_error(&r) && workers > 1 {
        // Where several workers stop is a race: once more with one, for
        // TLC's counts.
        before_search();
        r = crate::explore_observed(m, &Options { progress: None, coverage_report: None, workers: 1, ..opts.clone() }, &lm);
    }
    if !is_live_error(&r) {
        return None;
    }
    let fired = match lm.early {
        EarlyState::Active(e) => {
            let Early { mut cx, fired, .. } = (*e).into_inner().unwrap();
            cx.enable_gc();
            fired.map(|(prop, lasso)| Fired { cx, prop, lasso })
        }
        EarlyState::Off | EarlyState::Limit(_) => None,
    };
    Some(Found { report: r, fired })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{ErrorKind, GcResult};
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    struct TestModel {
        acts: Vec<String>,
    }

    impl TestModel {
        fn new() -> Self {
            Self { acts: vec!["Next".into()] }
        }
    }

    impl Model for TestModel {
        type State = u32;
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
            out(0);
            Ok(())
        }
        fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
            if *s < 3 {
                let _ = out(s + 1, 0);
            }
            Ok(())
        }
        fn fingerprint(&self, s: &u32) -> u64 {
            *s as u64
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
            s.to_string()
        }
    }

    impl AtomBits<u32> for TestModel {
        fn state(&self, _s: &u32, _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
            Ok(vec![0])
        }
        fn action(&self, _s: &u32, _t: &u32) -> Result<Vec<u64>, ModelError> {
            Ok(vec![0])
        }
    }

    struct MockGc {
        marked_full: AtomicBool,
    }

    impl StoreGc<u32> for MockGc {
        fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync> {
            Box::new(())
        }
        fn needs_gc(&self) -> bool {
            false
        }
        fn mark_full(&self) {
            self.marked_full.store(true, Ordering::SeqCst);
        }
        fn mark_state(&self, _s: &u32, _mark: &mut dyn FnMut(u64)) {}
        fn mark_words(&self, _words: &[u64], _mark: &mut dyn FnMut(u64)) {}
        fn collect(&self, visit_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>) -> Result<GcResult, String> {
            visit_roots(&mut |_| {})?;
            Ok(GcResult::default())
        }
    }

    struct FirstStoreFullAtoms {
        init_calls: AtomicUsize,
        expanded_calls: AtomicUsize,
    }

    impl FirstStoreFullAtoms {
        fn new() -> Self {
            Self { init_calls: AtomicUsize::new(0), expanded_calls: AtomicUsize::new(0) }
        }
    }

    impl SearchAtoms<u32> for FirstStoreFullAtoms {
        fn slot_count(&self) -> Result<usize, ModelError> {
            Ok(1)
        }
        fn init_slot(&self, _slot: usize, _s: &u32, _need_bits: bool) -> Result<Vec<u64>, ModelError> {
            if self.init_calls.fetch_add(1, Ordering::SeqCst) == 0 {
                return Err(ModelError::of_kind(ErrorKind::StoreFull, "atoms init store full"));
            }
            Ok(Vec::new())
        }
        fn expand_slot(&self, _slot: usize, _s: &u32, _succ: &[u32], _need_bits: bool) -> Result<SlotExpansion, ModelError> {
            if self.expanded_calls.fetch_add(1, Ordering::SeqCst) == 0 {
                return Err(ModelError::of_kind(ErrorKind::StoreFull, "atoms expanded store full"));
            }
            Ok(SlotExpansion::default())
        }
        fn eval_state_atom(&self, _s: &u32, _atom: u32) -> Result<bool, ModelError> {
            Ok(false)
        }
        fn eval_action_atom(&self, _s: &u32, _t: &u32, _atom: u32) -> Result<bool, ModelError> {
            Ok(false)
        }
    }

    #[test]
    fn live_errors_retries_atoms_through_park_with_all_roots() {
        let atoms = FirstStoreFullAtoms::new();
        let gc = MockGc { marked_full: AtomicBool::new(false) };
        let lm = LiveErrors::<TestModel> { atoms: &atoms, early: EarlyState::Off, gc: Some(&gc) };

        let parks = std::cell::RefCell::new(Vec::<Vec<u32>>::new());
        let mut park = |roots: &[&u32], _force_drop: bool| {
            parks.borrow_mut().push(roots.iter().map(|r| **r).collect());
            true
        };
        lm.on_init_gc(&5, 0, &mut park).expect("init retried after park");
        assert_eq!(atoms.init_calls.load(Ordering::SeqCst), 2);
        assert_eq!(parks.borrow().as_slice(), [vec![5]], "init retry roots only the initial state");

        let admitted = [(5u32, 0u32, 5u64), (6, 0, 6), (7, 0, 7)];
        let batch = ExpandedBatch { admitted: &admitted, deferred_queued: 0, rejected_staged: &[], rejected_states: &[] };
        lm.on_expanded_gc(&5, &batch, &mut park).expect("expanded retried after park");
        assert_eq!(atoms.expanded_calls.load(Ordering::SeqCst), 2);
        assert_eq!(parks.borrow()[1], vec![5, 5, 6, 7], "expanded retry roots s and every successor");
        assert!(!gc.marked_full.load(Ordering::SeqCst));
    }

    #[test]
    fn live_errors_reports_liveness_store_full_when_park_refuses() {
        let atoms = FirstStoreFullAtoms::new();
        let gc = MockGc { marked_full: AtomicBool::new(false) };
        let lm = LiveErrors::<TestModel> { atoms: &atoms, early: EarlyState::Off, gc: Some(&gc) };
        let mut park = |_roots: &[&u32], _force_drop: bool| false;

        let err = lm.on_init_gc(&5, 0, &mut park).expect_err("park refusal propagates StoreFull");
        assert!(err.is_store_full(), "expected StoreFull, got: {err}");
        assert_eq!(err.context, ErrorContext::Liveness);
        assert_eq!(atoms.init_calls.load(Ordering::SeqCst), 1);

        let admitted = [(6u32, 0u32, 6u64), (7, 0, 7)];
        let batch = ExpandedBatch { admitted: &admitted, deferred_queued: 0, rejected_staged: &[], rejected_states: &[] };
        let err = lm.on_expanded_gc(&5, &batch, &mut park).expect_err("park refusal propagates StoreFull");
        assert!(err.is_store_full(), "expected StoreFull, got: {err}");
        assert_eq!(err.context, ErrorContext::Liveness);
        assert_eq!(atoms.expanded_calls.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn live_errors_per_slot_early_sink_halts_before_later_slot_error() {
        use tlx_live::Ltl;
        // Mirrors `IF x = 1 THEN <>(x > 0 /\ bad) ELSE FALSE`:
        // atom 0: `x = 1`, atom 1: `x > 0 /\ bad` (errors on `x = 1`).
        let prop_sink_first = Ltl::Or(vec![
            Ltl::And(vec![Ltl::State(0), Ltl::Eventually(Box::new(Ltl::State(1)))]),
            Ltl::And(vec![Ltl::Not(Box::new(Ltl::State(0))), Ltl::False]),
        ]);
        // Reversed: `(<>(x > 0 /\ bad) /\ x = 1) \/ FALSE` puts `[]~atom1` in slot 0.
        let prop_err_first = Ltl::Or(vec![Ltl::And(vec![Ltl::Eventually(Box::new(Ltl::State(1))), Ltl::State(0)]), Ltl::False]);

        struct TwoSlotAtoms {
            err_slot: usize,
            slots_expanded: Mutex<Vec<(usize, u32)>>,
        }
        impl SearchAtoms<u32> for TwoSlotAtoms {
            fn slot_count(&self) -> Result<usize, ModelError> {
                Ok(2)
            }
            fn init_slot(&self, slot: usize, s: &u32, need_bits: bool) -> Result<Vec<u64>, ModelError> {
                let b = if slot == self.err_slot {
                    if *s > 0 {
                        return Err(ModelError::new("slot error"));
                    }
                    0u64
                } else {
                    u64::from(*s == 1)
                };
                Ok(if need_bits { vec![b] } else { Vec::new() })
            }
            fn expand_slot(&self, slot: usize, s: &u32, succ: &[u32], need_bits: bool) -> Result<SlotExpansion, ModelError> {
                self.slots_expanded.lock().unwrap().push((slot, *s));
                let mut tab_bits = Vec::new();
                for t in succ.iter().chain(std::iter::once(s)) {
                    let b = if slot == self.err_slot {
                        if *t > 0 {
                            return Err(ModelError::new("slot error"));
                        }
                        0u64
                    } else {
                        u64::from(*t == 1)
                    };
                    if need_bits {
                        tab_bits.push(vec![b]);
                    }
                }
                let step_bits = if need_bits { vec![Vec::new(); succ.len() + 1] } else { Vec::new() };
                Ok(SlotExpansion { state_bits: Vec::new(), step_bits, tab_bits })
            }
            fn eval_state_atom(&self, s: &u32, atom: u32) -> Result<bool, ModelError> {
                match atom {
                    0 => Ok(*s == 1),
                    _ => {
                        if *s > 0 {
                            Err(ModelError::new("slot error"))
                        } else {
                            Ok(false)
                        }
                    }
                }
            }
            fn eval_action_atom(&self, _s: &u32, _t: &u32, _atom: u32) -> Result<bool, ModelError> {
                Ok(false)
            }
        }

        let m = TestModel::new();
        let opts = Options {
            workers: 1,
            check_deadlock: false,
            // Avoid the 1 MiB mapped-table path under Miri, which cannot model
            // partial munmap of the over-mapped buffer.
            fp: if cfg!(miri) { crate::FpConfig::fixed(64) } else { Default::default() },
            ..Default::default()
        };

        // 1. Sink in slot 0 fires immediately; slot 1 is never expanded.
        let props = vec![("Prop".to_string(), prop_sink_first.clone())];
        let alone = vec![prop_sink_first];
        let input = LiveInput { props: &props, alone: &alone, fairness: Vec::new(), concrete: false };
        let atoms = TwoSlotAtoms { err_slot: 1, slots_expanded: Mutex::new(Vec::new()) };
        let found = find_error(&m, &input, &m, &atoms, &opts, true, &|| {}).expect("early sink must stop search");
        let fired = found.fired.expect("slot 0 must fire early");
        assert!(
            atoms.slots_expanded.lock().unwrap().iter().all(|&(slot, _)| slot == 0),
            "slot 1 must never run after slot 0 fires: {:?}",
            *atoms.slots_expanded.lock().unwrap()
        );
        let LiveResult::Violated(v) = fired.result(&input, &atoms) else {
            panic!("expected violated result");
        };
        assert_eq!(v.names, ["Prop"]);
        assert_eq!(v.lasso.states, [(0, None)]);

        // 2. Error in slot 0 halts with slot 0's error; slot 1 never runs.
        let props_rev = vec![("Prop".to_string(), prop_err_first.clone())];
        let alone_rev = vec![prop_err_first];
        let input_rev = LiveInput { props: &props_rev, alone: &alone_rev, fairness: Vec::new(), concrete: false };
        let atoms_rev = TwoSlotAtoms { err_slot: 0, slots_expanded: Mutex::new(Vec::new()) };
        let found_rev = find_error(&m, &input_rev, &m, &atoms_rev, &opts, true, &|| {}).expect("slot 0 error must stop search");
        assert!(found_rev.fired.is_none(), "slot 0 error must prevent slot 1 firing");
        assert!(matches!(&found_rev.report.outcome, Outcome::Error(e) if e.message == "slot error"));
        assert!(
            atoms_rev.slots_expanded.lock().unwrap().iter().all(|&(slot, _)| slot == 0),
            "slot 1 must never run after slot 0 errors: {:?}",
            *atoms_rev.slots_expanded.lock().unwrap()
        );
    }

    #[test]
    fn live_errors_early_sink_preserves_large_companion_and_propagates_limit() {
        use tlx_live::{Fairness, Ltl};

        let ev = |f: Ltl| Ltl::Eventually(Box::new(f));
        let prop_sink_first =
            Ltl::Or(vec![Ltl::And(vec![Ltl::State(0), ev(Ltl::State(1))]), Ltl::And(vec![Ltl::Not(Box::new(Ltl::State(0))), Ltl::False])]);
        // `\E i \in 0..k : (WF(A_i) /\ <>P_i /\ WF(B_i))` with distinct atoms:
        // negated is `And` of k 3-way `Or([~WF_A, []~P, ~WF_B])` = `3^k` rows, `2^k` slots.
        let companion = |k: u32| {
            Ltl::Or(
                (0..k)
                    .map(|i| {
                        let base = 2 + 3 * i;
                        Ltl::And(vec![
                            Fairness { strong: false, enabled: base, taken: base }.to_ltl(),
                            ev(Ltl::State(base + 1)),
                            Fairness { strong: false, enabled: base + 2, taken: base + 2 }.to_ltl(),
                        ])
                    })
                    .collect(),
            )
        };

        struct MultiSlotAtoms {
            n_slots: usize,
            slots_expanded: Mutex<Vec<(usize, u32)>>,
        }
        impl SearchAtoms<u32> for MultiSlotAtoms {
            fn slot_count(&self) -> Result<usize, ModelError> {
                Ok(self.n_slots)
            }
            fn init_slot(&self, slot: usize, s: &u32, need_bits: bool) -> Result<Vec<u64>, ModelError> {
                if slot == 1 && *s > 0 {
                    return Err(ModelError::new("slot error"));
                }
                let b = u64::from(slot == 0 && *s == 1);
                Ok(if need_bits { vec![b] } else { Vec::new() })
            }
            fn expand_slot(&self, slot: usize, s: &u32, succ: &[u32], need_bits: bool) -> Result<SlotExpansion, ModelError> {
                self.slots_expanded.lock().unwrap().push((slot, *s));
                let mut tab_bits = Vec::new();
                for t in succ.iter().chain(std::iter::once(s)) {
                    if slot == 1 && *t > 0 {
                        return Err(ModelError::new("slot error"));
                    }
                    if need_bits {
                        tab_bits.push(vec![u64::from(slot == 0 && *t == 1)]);
                    }
                }
                let step_bits = if need_bits { vec![Vec::new(); succ.len() + 1] } else { Vec::new() };
                Ok(SlotExpansion { state_bits: Vec::new(), step_bits, tab_bits })
            }
            fn eval_state_atom(&self, s: &u32, atom: u32) -> Result<bool, ModelError> {
                match atom {
                    0 => Ok(*s == 1),
                    1 => {
                        if *s > 0 {
                            Err(ModelError::new("slot error"))
                        } else {
                            Ok(false)
                        }
                    }
                    _ => Ok(false),
                }
            }
            fn eval_action_atom(&self, _s: &u32, _t: &u32, _atom: u32) -> Result<bool, ModelError> {
                Ok(false)
            }
        }

        let m = TestModel::new();
        let opts = Options {
            workers: 1,
            check_deadlock: false,
            fp: if cfg!(miri) { crate::FpConfig::fixed(64) } else { Default::default() },
            ..Default::default()
        };

        // 1. Companion with k = 11 (2,050 total slots, `reports_early == true`, valid schedule):
        //    `ConcreteChecker::new_early` succeeds and slot 0's early sink fires before slot 1.
        let comp11 = companion(if cfg!(miri) { 4 } else { 11 });
        let sched = tlx_live::schedule_solution_checks([&prop_sink_first, &comp11], &[]).expect("k=11 schedule succeeds");
        let props11 = vec![("Prop0".to_string(), prop_sink_first.clone()), ("Prop1".to_string(), comp11.clone())];
        let alone11 = vec![prop_sink_first.clone(), comp11];
        let input11 = LiveInput { props: &props11, alone: &alone11, fairness: Vec::new(), concrete: false };
        assert!(input11.reports_early());
        let atoms11 = MultiSlotAtoms { n_slots: sched.solutions.len(), slots_expanded: Mutex::new(Vec::new()) };
        let found11 = find_error(&m, &input11, &m, &atoms11, &opts, true, &|| {}).expect("early sink must fire");
        assert!(found11.fired.is_some(), "slot 0 must fire early instead of falling back to slot 1 error");
        assert!(atoms11.slots_expanded.lock().unwrap().iter().all(|&(slot, _)| slot == 0));

        // 2. Over-limit companion (k = 14 -> 3^14 > 1,000,000 rows natively;
        //    injected `EarlyState::Limit` under Miri to avoid 1M-step interpreter cost):
        //    `find_error` MUST propagate that limit explicitly and never silently
        //    disable early checking or reach slot 1's predicate error.
        let atoms14 = MultiSlotAtoms { n_slots: 2, slots_expanded: Mutex::new(Vec::new()) };
        let found14 = if cfg!(miri) {
            find_error_with_early(&m, &atoms14, &opts, EarlyState::Limit(tlx_live::LiveLimitError), &|| {})
        } else {
            let comp14 = companion(14);
            let props14 = vec![("Prop0".to_string(), prop_sink_first.clone()), ("Prop1".to_string(), comp14.clone())];
            let alone14 = vec![prop_sink_first, comp14];
            let input14 = LiveInput { props: &props14, alone: &alone14, fairness: Vec::new(), concrete: false };
            find_error(&m, &input14, &m, &atoms14, &opts, true, &|| {})
        }
        .expect("limit must stop search");
        assert!(found14.fired.is_none());
        let want_msg = tlx_live::LiveLimitError.to_string();
        assert!(
            matches!(&found14.report.outcome, Outcome::Error(e) if matches!(e.context, ErrorContext::Liveness) && e.message == want_msg),
            "expected explicit LiveLimitError, got {:?}",
            found14.report.outcome
        );
        assert!(atoms14.slots_expanded.lock().unwrap().is_empty(), "must never silently run slot 1 after limit");
    }
}
