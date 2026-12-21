//! Single-threaded post-search replay of a model along a recorded path.
//!
//! Safety counterexample reconstruction (`explore::tracelog`) and liveness
//! lasso replay (`liveness::recorded`) both re-execute the model after the
//! search: once to find the initial state, then once per step to find the
//! next successor. This module owns that enumeration, sharing the GC-aware
//! `init_states_gc` / `action_successors_gc` loops, the root collection
//! (`take_thread_roots` plus the states the caller keeps live), and the
//! GC-aware admission predicates (`init_constraint_admitted` /
//! `step_admitted`) shared by recorded liveness replay. Each caller keeps its
//! own error policy for the enumeration itself, because a safety trace treats
//! a non-budget error as "unavailable" while a liveness replay propagates it.

use crate::model::{GcEvent, Model, ModelError, StoreGc};

/// Reclaim transient value-store allocations during a replayed enumeration,
/// keeping the roots `retained` marks and any buffered thread-local emit
/// handles rooted. Whether the collection ran and succeeded.
pub(crate) fn collect_roots_with_tls<S>(gc: &dyn StoreGc<S>, retained: &mut dyn FnMut(&mut dyn FnMut(u64))) -> bool {
    let mut tls = Vec::new();
    gc.take_thread_roots(&mut tls);
    gc.collect(&mut |mark| {
        retained(mark);
        for &h in &tls {
            mark(h);
        }
        Ok(())
    })
    .is_ok()
}

/// `collect_roots_with_tls` with the caller's in-flight `extra` states also
/// rooted (the candidate an acceptance check is evaluating, say).
pub(crate) fn collect_roots<S>(gc: &dyn StoreGc<S>, extra: &[&S], retained: &mut dyn FnMut(&mut dyn FnMut(u64))) -> bool {
    collect_roots_with_tls(gc, &mut |mark| {
        retained(mark);
        for s in extra {
            gc.mark_state(s, mark);
        }
    })
}

/// Decides a replayed candidate: `Ok(Some(s))` accepts it (and the
/// enumeration stops), `Ok(None)` tries the next candidate, and `Err` aborts
/// the replay. The `collect` function roots the caller's in-flight states
/// while it reclaims the value store (for a predicate the candidate is
/// evaluated under).
pub(crate) type Accept<'a, S> = dyn FnMut(S, u32, &mut dyn FnMut(&[&S]) -> bool) -> Result<Option<S>, ModelError> + 'a;

/// The outcome of re-executing the model to find one state: the accepted
/// candidate, if any, and the model's own enumeration error when the
/// enumeration ended with one (possibly after the candidate was accepted).
/// The caller applies its own error policy to `error`.
#[derive(Debug)]
pub(crate) struct Found<T> {
    pub(crate) item: Option<T>,
    pub(crate) error: Option<ModelError>,
}

/// Classify a replay admission predicate result: an ordinary TLA+ evaluation
/// error rejects the candidate (`Ok(false)`), while `StoreFull` (latching
/// `gc.mark_full()` when a value store is present) and `LayoutMiss` abort the
/// replay (`Err(e)`).
fn classify_admission<S>(gc: Option<&dyn StoreGc<S>>, result: Result<bool, ModelError>) -> Result<bool, ModelError> {
    match result {
        Ok(admitted) => Ok(admitted),
        Err(e) if e.is_store_full() => {
            if let Some(gc) = gc {
                gc.mark_full();
            }
            Err(e)
        }
        Err(e) if e.is_layout_miss() => Err(e),
        Err(_) => Ok(false),
    }
}

/// Whether replay admits initial state `s` under the model's `CONSTRAINT`,
/// using the GC-aware predicate when `store_gc` is active and rooting `s`
/// through `collect` when it collects. Propagates `StoreFull` and
/// `LayoutMiss`; an ordinary evaluation error rejects the candidate.
pub(crate) fn init_constraint_admitted<M: Model>(
    m: &M,
    store_gc: Option<&dyn StoreGc<M::State>>,
    s: &M::State,
    collect: &mut dyn FnMut(&[&M::State]) -> bool,
) -> Result<bool, ModelError> {
    let result = match store_gc {
        Some(_) => m.constraint_gc(s, &mut |_| collect(&[s])),
        None => m.constraint(s),
    };
    classify_admission(store_gc, result)
}

/// Whether replay admits the step `s -> t` (`CONSTRAINT` on `t`, then
/// `ACTION_CONSTRAINT` on `(s, t)`), using `admits_gc` when `store_gc` is
/// active and rooting `t` through `collect` when it collects. Propagates
/// `StoreFull` and `LayoutMiss`; an ordinary evaluation error rejects the
/// step.
pub(crate) fn step_admitted<M: Model>(
    m: &M,
    store_gc: Option<&dyn StoreGc<M::State>>,
    s: &M::State,
    t: &M::State,
    collect: &mut dyn FnMut(&[&M::State]) -> bool,
) -> Result<bool, ModelError> {
    let result = match store_gc {
        Some(_) => crate::model::admits_gc(m, s, t, &mut |_| collect(&[t])),
        None => crate::admits(m, s, t),
    };
    classify_admission(store_gc, result)
}

/// Find the initial state that `accept` accepts, re-executing the model as
/// the search did (with mid-enumeration value-store collections while
/// `store_gc` is active).
pub(crate) fn find_init_state<M: Model>(
    model: &M,
    store_gc: Option<&dyn StoreGc<M::State>>,
    retained: &mut dyn FnMut(&mut dyn FnMut(u64)),
    accept: &mut Accept<'_, M::State>,
) -> Result<Found<M::State>, ModelError> {
    let Some(gc) = store_gc else {
        let mut found = None;
        let mut err = None;
        let res = model.init_states(&mut |s| {
            if found.is_some() || err.is_some() {
                return;
            }
            match accept(s, 0, &mut |_| false) {
                Ok(Some(s)) => found = Some(s),
                Ok(None) => {}
                Err(e) => err = Some(e),
            }
        });
        return match err {
            Some(e) => Err(e),
            None => Ok(Found { item: found, error: res.err() }),
        };
    };
    let mut found = None;
    let mut err = None;
    let res = model.init_states_gc(&mut |ev| {
        if found.is_some() || err.is_some() {
            return false;
        }
        match ev {
            GcEvent::Emit(s, action) => match accept(s, action, &mut |extra| collect_roots(gc, extra, retained)) {
                Ok(Some(s)) => {
                    found = Some(s);
                    false
                }
                Ok(None) => true,
                Err(e) => {
                    err = Some(e);
                    false
                }
            },
            GcEvent::Collect { .. } => collect_roots(gc, &[], retained),
        }
    });
    if let Some(e) = err {
        return Err(e);
    }
    Ok(Found { item: found, error: res.err() })
}

/// Find the successor of `prev` that `accept` accepts, re-executing the model
/// as the search did: per action with mid-enumeration collections while
/// `store_gc` is active, else over `successors` at once. `Err` is the
/// enumeration's or an acceptance check's error (no candidate is accepted
/// then).
pub(crate) fn find_next_state<M: Model>(
    model: &M,
    prev: &M::State,
    store_gc: Option<&dyn StoreGc<M::State>>,
    retained: &mut dyn FnMut(&mut dyn FnMut(u64)),
    accept: &mut Accept<'_, M::State>,
) -> Result<Option<(M::State, u32)>, ModelError> {
    let Some(gc) = store_gc else {
        let mut next = None;
        let mut err = None;
        let res = model.successors(prev, &mut |t, action| {
            if err.is_some() {
                return false;
            }
            match accept(t, action, &mut |_| false) {
                Ok(Some(t)) => {
                    next = Some((t, action));
                    false
                }
                Ok(None) => true,
                Err(e) => {
                    err = Some(e);
                    false
                }
            }
        });
        if let Some(e) = err {
            return Err(e);
        }
        res?;
        return Ok(next);
    };
    if gc.needs_gc() {
        collect_roots(gc, &[], retained);
    }
    let mut next = None;
    let mut err = None;
    let res = model.successors_gc(prev, &mut |ev| {
        if err.is_some() {
            return false;
        }
        match ev {
            GcEvent::Emit(t, action) => match accept(t, action, &mut |extra| collect_roots(gc, extra, retained)) {
                Ok(Some(t)) => {
                    next = Some((t, action));
                    false
                }
                Ok(None) => true,
                Err(e) => {
                    err = Some(e);
                    false
                }
            },
            GcEvent::Collect { .. } => collect_roots(gc, &[], retained),
        }
    });
    if let Some(e) = err {
        return Err(e);
    }
    res?;
    Ok(next)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{ErrorKind, GcResult};
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::Mutex;

    /// The retained-root marker (`KEEP`) and the thread-local emit handle
    /// (`TLS`) a collection must mark.
    const KEEP: u64 = 0xAAAA;
    const TLS: u64 = 0xBBBB;

    fn store_full() -> ModelError {
        ModelError::of_kind(ErrorKind::StoreFull, "value store budget exhausted during replay")
    }

    /// A replay model whose enumerations can interleave `GcEvent::Collect`
    /// events and end with a `StoreFull` error, and whose `StoreGc` records
    /// every handle marked by a collection.
    struct ReplayModel {
        init: Vec<u64>,
        successors: Vec<(u64, u32)>,
        actions: Vec<String>,
        collect_each: bool,
        needs_gc: AtomicBool,
        fail_at_end: AtomicBool,
        honor_stop: AtomicBool,
        succ_store_full: AtomicBool,
        collections: AtomicUsize,
        marks: Mutex<Vec<u64>>,
    }

    impl ReplayModel {
        fn new(init: Vec<u64>, successors: Vec<(u64, u32)>) -> ReplayModel {
            ReplayModel {
                init,
                successors,
                actions: vec!["Next".into()],
                collect_each: false,
                needs_gc: AtomicBool::new(false),
                fail_at_end: AtomicBool::new(false),
                honor_stop: AtomicBool::new(true),
                succ_store_full: AtomicBool::new(false),
                collections: AtomicUsize::new(0),
                marks: Mutex::new(Vec::new()),
            }
        }
    }

    impl StoreGc<u64> for ReplayModel {
        fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync> {
            Box::new(())
        }
        fn needs_gc(&self) -> bool {
            self.needs_gc.load(Ordering::Relaxed)
        }
        fn mark_full(&self) {}
        fn mark_state(&self, s: &u64, mark: &mut dyn FnMut(u64)) {
            mark(*s);
        }
        fn mark_words(&self, words: &[u64], mark: &mut dyn FnMut(u64)) {
            for &w in words {
                mark(w);
            }
        }
        fn take_thread_roots(&self, out: &mut Vec<u64>) {
            out.push(TLS);
        }
        fn collect(&self, visit_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>) -> Result<GcResult, String> {
            let mut marks = self.marks.lock().unwrap();
            visit_roots(&mut |h| marks.push(h))?;
            self.collections.fetch_add(1, Ordering::Relaxed);
            Ok(GcResult::default())
        }
    }

    impl Model for ReplayModel {
        type State = u64;
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
            for &s in &self.init {
                out(s);
            }
            Ok(())
        }
        fn init_states_gc(&self, out: &mut dyn FnMut(GcEvent<u64>) -> bool) -> Result<(), ModelError> {
            for &s in &self.init {
                if !out(GcEvent::Emit(s, 0)) && self.honor_stop.load(Ordering::Relaxed) {
                    return Ok(());
                }
                if self.collect_each && !out(GcEvent::Collect { force_drop_archive: false }) && self.honor_stop.load(Ordering::Relaxed) {
                    return Ok(());
                }
            }
            if self.fail_at_end.load(Ordering::Relaxed) {
                return Err(store_full());
            }
            Ok(())
        }
        fn successors(&self, _s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
            if self.succ_store_full.load(Ordering::Relaxed) {
                return Err(store_full());
            }
            for &(t, a) in &self.successors {
                if !out(t, a) {
                    break;
                }
            }
            Ok(())
        }
        fn action_names(&self) -> &[String] {
            &self.actions
        }
        fn fingerprint(&self, s: &u64) -> u64 {
            *s
        }
        fn check_invariants(&self, _s: &u64) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, s: &u64) -> String {
            s.to_string()
        }
        fn caps(&self) -> crate::model::Caps<'_, u64> {
            crate::model::Caps::default()
        }
    }

    #[test]
    fn find_init_state_without_store_gc() {
        let m = ReplayModel::new(vec![10, 20], Vec::new());
        let mut retained = |_mark: &mut dyn FnMut(u64)| {};
        let mut accept = |s: u64, action: u32, _collect: &mut dyn FnMut(&[&u64]) -> bool| {
            assert_eq!(action, 0);
            Ok((s == 20).then_some(s))
        };
        let found = find_init_state(&m, None, &mut retained, &mut accept).expect("enumerates");
        assert!(found.error.is_none());
        assert_eq!(found.item, Some(20));
    }

    #[test]
    fn find_next_state_without_store_gc() {
        let m = ReplayModel::new(Vec::new(), vec![(1, 0), (2, 1), (3, 1)]);
        let mut retained = |_mark: &mut dyn FnMut(u64)| {};
        let mut accept = |s: u64, _action: u32, _collect: &mut dyn FnMut(&[&u64]) -> bool| Ok((s == 3).then_some(s));
        let found = find_next_state(&m, &0, None, &mut retained, &mut accept).expect("enumerates");
        assert_eq!(found, Some((3, 1)));
    }

    #[test]
    fn collections_root_retained_states_candidates_and_tls() {
        let m = ReplayModel::new(vec![10, 20], Vec::new());
        let mut m = m;
        m.collect_each = true;
        let mut retained = |mark: &mut dyn FnMut(u64)| mark(KEEP);
        let mut accept = |s: u64, _action: u32, collect: &mut dyn FnMut(&[&u64]) -> bool| {
            if s == 20 {
                assert!(collect(&[&s]), "the value store collection succeeded");
                Ok(Some(s))
            } else {
                Ok(None)
            }
        };
        let found = find_init_state(&m, Some(&m), &mut retained, &mut accept).expect("collects");
        assert_eq!(found.item, Some(20));
        assert_eq!(m.collections.load(Ordering::Relaxed), 2, "one mid-enumeration collection and one in the check");
        let marks = m.marks.lock().unwrap().clone();
        assert_eq!(marks.iter().filter(|&&h| h == KEEP).count(), 2);
        assert_eq!(marks.iter().filter(|&&h| h == TLS).count(), 2);
        assert_eq!(marks.iter().filter(|&&h| h == 20).count(), 1, "the candidate is rooted only while its check runs");
    }

    #[test]
    fn needs_gc_collects_before_enumerating() {
        let m = ReplayModel::new(Vec::new(), vec![(1, 0)]);
        m.needs_gc.store(true, Ordering::Relaxed);
        let mut retained = |mark: &mut dyn FnMut(u64)| mark(KEEP);
        let mut accept = |s: u64, _action: u32, _collect: &mut dyn FnMut(&[&u64]) -> bool| Ok((s == 1).then_some(s));
        let found = find_next_state(&m, &0, Some(&m), &mut retained, &mut accept).expect("finds");
        assert_eq!(found, Some((1, 0)));
        assert_eq!(m.collections.load(Ordering::Relaxed), 1);
        let marks = m.marks.lock().unwrap().clone();
        assert!(marks.contains(&KEEP) && marks.contains(&TLS));
    }

    #[test]
    fn store_full_aborts_both_replays() {
        let m = ReplayModel::new(vec![10], Vec::new());
        m.succ_store_full.store(true, Ordering::Relaxed);
        let mut retained = |_mark: &mut dyn FnMut(u64)| {};
        let mut accept_none = |_s: u64, _action: u32, _collect: &mut dyn FnMut(&[&u64]) -> bool| Ok(None);
        let err = find_next_state(&m, &0, Some(&m), &mut retained, &mut accept_none).expect_err("store full");
        assert!(err.is_store_full());
        let mut accept_err =
            |_s: u64, _action: u32, _collect: &mut dyn FnMut(&[&u64]) -> bool| -> Result<Option<u64>, ModelError> { Err(store_full()) };
        let err = find_init_state(&m, Some(&m), &mut retained, &mut accept_err).expect_err("store full");
        assert!(err.is_store_full());
    }

    #[test]
    fn an_enumeration_error_after_acceptance_is_reported() {
        let m = ReplayModel::new(vec![10], Vec::new());
        m.fail_at_end.store(true, Ordering::Relaxed);
        m.honor_stop.store(false, Ordering::Relaxed);
        let mut retained = |_mark: &mut dyn FnMut(u64)| {};
        let mut accept = |s: u64, _action: u32, _collect: &mut dyn FnMut(&[&u64]) -> bool| Ok(Some(s));
        let found = find_init_state(&m, Some(&m), &mut retained, &mut accept).expect("the enumeration ran");
        assert_eq!(found.item, Some(10));
        assert!(found.error.is_some_and(|e| e.is_store_full()));
    }
}
