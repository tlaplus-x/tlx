//! Unified RAII-guarded bounded BFS probe driver for state-reduction and
//! symmetry checks (`CODE-08`, `CODE-12`).
//!
//! Every bounded probe (`probe_reduced_size`, `projection_merges`,
//! `symcheck::probe_movement_with_layout`, and
//! `symcheck::check_perms_with_layout`) runs through [`bfs`] under a
//! [`ProbeScope`] guard so probe evaluations never leak into
//! `ip.composed_states`, `ip.init_rejected`, `_POSSIBLE` witnesses, or
//! `-stats` counters — including on early-stop, error, and panic-unwind paths.

use std::collections::HashSet;
use std::sync::atomic::Ordering;

use tlx_runtime::{Model, ModelError};

use super::{FpMode, InterpModel, State};

/// Scoped RAII guard isolating a bounded probe from search metrics and
/// interpreter scratch counters (`CODE-12`).
///
/// Suspends `tlx_runtime::stats` collection and snapshots `ip.composed_states`,
/// `ip.init_rejected`, and any `_POSSIBLE` witness flags on entry, restoring
/// all of them unconditionally on `Drop`.
pub(crate) struct ProbeScope<'a> {
    model: &'a InterpModel,
    saved_composed_states: u64,
    saved_init_rejected: u64,
    saved_possible: Vec<bool>,
    stats_was_on: bool,
}

impl<'a> ProbeScope<'a> {
    pub(crate) fn enter(model: &'a InterpModel) -> Self {
        let stats_was_on = tlx_runtime::stats::suspend();
        let saved_composed_states = model.ip.composed_states.load(Ordering::Relaxed);
        let saved_init_rejected = model.ip.init_rejected.load(Ordering::Relaxed);
        let saved_possible = if model.possible.is_empty() {
            Vec::new()
        } else {
            model.possible.iter().map(|p| p.witnessed.load(Ordering::Relaxed)).collect()
        };
        Self { model, saved_composed_states, saved_init_rejected, saved_possible, stats_was_on }
    }
}

impl Drop for ProbeScope<'_> {
    fn drop(&mut self) {
        for (p, &was) in self.model.possible.iter().zip(&self.saved_possible) {
            p.witnessed.store(was, Ordering::Relaxed);
        }
        self.model.ip.init_rejected.store(self.saved_init_rejected, Ordering::Relaxed);
        self.model.ip.composed_states.store(self.saved_composed_states, Ordering::Relaxed);
        tlx_runtime::stats::resume(self.stats_was_on);
    }
}

/// Decision for a newly generated initial or successor candidate state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Admit {
    /// Insert `s.fp` into `seen` and enqueue `s`; keep enumerating.
    Enqueue,
    /// Insert `s.fp` into `seen`, enqueue `s`, and stop enumerating the
    /// current state's successors (or initial states), keeping the BFS alive.
    EnqueueStopEnum,
    /// Insert `s.fp` into `seen`, enqueue `s`, and halt the entire BFS.
    EnqueueStopAll,
    /// Ignore `s` and keep enumerating.
    Skip,
    /// Ignore `s` and stop enumerating the current state's successors (or
    /// initial states), keeping the BFS alive.
    StopEnum,
    /// Ignore `s` and halt the entire BFS immediately.
    StopAll,
}

/// Decision for a frontier state popped for inspection and expansion.
pub(crate) enum Visit {
    /// Stream successors of the current state through `m.successors`.
    Expand,
    /// Feed a pre-collected successor list into `on_candidate`.
    ExpandGiven(Vec<(State, u32)>),
    /// Skip expanding successors of this state; continue the frontier.
    Skip,
    /// Halt the entire BFS immediately.
    Stop,
}

/// Visitor callbacks parameterizing [`bfs`].
pub(crate) trait BfsVisitor {
    /// Evaluate a newly enumerated initial state (`parent == None`) or
    /// successor (`parent == Some((parent_idx, parent_state, action))`).
    fn on_candidate(
        &mut self,
        m: &InterpModel,
        parent: Option<(usize, &State, u32)>,
        s: &State,
        seen: &HashSet<u64>,
    ) -> Result<Admit, ModelError>;

    /// Invoked immediately after an accepted candidate is inserted into `seen`
    /// and assigned its sequential `idx`.
    fn on_enqueued(&mut self, _idx: usize, _parent: Option<(usize, u32)>, _s: &State) {}

    /// Invoked when visiting frontier state `s` at BFS `depth` (`0` for
    /// initial states).
    fn on_visit(&mut self, m: &InterpModel, idx: usize, s: &State, depth: u32, seen_count: usize) -> Result<Visit, ModelError>;

    /// Invoked after completing a BFS level (`depth == 0` after initial states,
    /// `depth == d + 1` after expanding depth `d`). Return `false` to stop.
    fn on_level_done(&mut self, _depth: u32, _seen_count: usize, _next_empty: bool) -> bool {
        true
    }
}

/// Whether `s` satisfies state `CONSTRAINT`s and (when `parent` is `Some`)
/// `ACTION_CONSTRAINT`s on `parent -> s`.
pub(crate) fn state_admitted(m: &InterpModel, parent: Option<&State>, s: &State) -> Result<bool, ModelError> {
    if !m.constraint(s)? {
        return Ok(false);
    }
    if let Some(p) = parent {
        if !m.action_constraint(p, s)? {
            return Ok(false);
        }
    }
    Ok(true)
}

struct BfsState {
    seen: HashSet<u64>,
    next_idx: usize,
    stop_all: bool,
    err: Option<ModelError>,
}

impl BfsState {
    fn handle(
        &mut self,
        m: &InterpModel,
        visitor: &mut impl BfsVisitor,
        parent: Option<(usize, &State, u32)>,
        s: State,
        target: &mut Vec<(usize, State)>,
    ) -> bool {
        match visitor.on_candidate(m, parent, &s, &self.seen) {
            Ok(Admit::Skip) => true,
            Ok(Admit::StopEnum) => false,
            Ok(Admit::StopAll) => {
                self.stop_all = true;
                false
            }
            Ok(action @ (Admit::Enqueue | Admit::EnqueueStopEnum | Admit::EnqueueStopAll)) => {
                if self.seen.insert(s.fp) {
                    let idx = self.next_idx;
                    self.next_idx += 1;
                    visitor.on_enqueued(idx, parent.map(|(p_idx, _, a)| (p_idx, a)), &s);
                    target.push((idx, s));
                }
                match action {
                    Admit::Enqueue => true,
                    Admit::EnqueueStopEnum => false,
                    Admit::EnqueueStopAll => {
                        self.stop_all = true;
                        false
                    }
                    _ => unreachable!(),
                }
            }
            Err(e) => {
                self.err = Some(e);
                false
            }
        }
    }
}

/// Run a level-by-level bounded BFS on `model` in `fp_mode` under a
/// [`ProbeScope`] guard, delegating admission, per-state checks, and budget
/// cutoffs to `visitor`.
pub(crate) fn bfs(model: &InterpModel, fp_mode: FpMode, visitor: &mut impl BfsVisitor) -> Result<(), ModelError> {
    let _scope = ProbeScope::enter(model);
    let mut m = model.with_fp_mode(fp_mode);
    m.claim = None;

    let mut st = BfsState { seen: HashSet::new(), next_idx: 0, stop_all: false, err: None };
    let mut frontier: Vec<(usize, State)> = Vec::new();

    m.init_states_while(&mut |s| st.handle(&m, visitor, None, s, &mut frontier))?;
    if let Some(e) = st.err.take() {
        return Err(e);
    }
    if st.stop_all || !visitor.on_level_done(0, st.seen.len(), frontier.is_empty()) {
        return Ok(());
    }

    let mut depth = 0u32;
    while !frontier.is_empty() {
        let mut next_frontier: Vec<(usize, State)> = Vec::new();
        for (idx, s) in &frontier {
            match visitor.on_visit(&m, *idx, s, depth, st.seen.len())? {
                Visit::Stop => return Ok(()),
                Visit::Skip => continue,
                Visit::Expand => {
                    m.successors(s, &mut |t, a| st.handle(&m, visitor, Some((*idx, s, a)), t, &mut next_frontier))?;
                    if let Some(e) = st.err.take() {
                        return Err(e);
                    }
                    if st.stop_all {
                        return Ok(());
                    }
                }
                Visit::ExpandGiven(ts) => {
                    for (t, a) in ts {
                        if !st.handle(&m, visitor, Some((*idx, s, a)), t, &mut next_frontier) {
                            break;
                        }
                    }
                    if let Some(e) = st.err.take() {
                        return Err(e);
                    }
                    if st.stop_all {
                        return Ok(());
                    }
                }
            }
        }
        depth += 1;
        if !visitor.on_level_done(depth, st.seen.len(), next_frontier.is_empty()) {
            return Ok(());
        }
        frontier = next_frontier;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Interp;
    use tlx_sema::Program;

    const SIMPLE: &str = r#"---- MODULE ProbeScopeTest ----
VARIABLE x
Init == x = 0
Next == x' = 1
Poss == x = 1
====
"#;

    #[test]
    fn probe_scope_restores_counters_across_nesting_and_unwind() {
        let cfg = "INIT Init\nNEXT Next\n_POSSIBLE Poss\n";
        let dir = tlx_testkit::TempDir::with_spec("probe-scope", SIMPLE, cfg);
        let prog = Program::load(&dir.join("ProbeScopeTest.tla"), &[]).unwrap();
        let ip = Interp::new(prog, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        let model = InterpModel::new(ip).unwrap();

        model.ip.composed_states.store(11, Ordering::Relaxed);
        model.ip.init_rejected.store(7, Ordering::Relaxed);
        assert_eq!(model.possible.len(), 1);
        model.possible[0].witnessed.store(false, Ordering::Relaxed);

        // Nested scope restoration on normal exit.
        {
            let _outer = ProbeScope::enter(&model);
            model.ip.composed_states.store(99, Ordering::Relaxed);
            model.ip.init_rejected.store(88, Ordering::Relaxed);
            model.possible[0].witnessed.store(true, Ordering::Relaxed);
            {
                let _inner = ProbeScope::enter(&model);
                model.ip.composed_states.store(123, Ordering::Relaxed);
                model.ip.init_rejected.store(456, Ordering::Relaxed);
            }
            assert_eq!(model.ip.composed_states.load(Ordering::Relaxed), 99);
            assert_eq!(model.ip.init_rejected.load(Ordering::Relaxed), 88);
            assert!(model.possible[0].witnessed.load(Ordering::Relaxed));
        }
        assert_eq!(model.ip.composed_states.load(Ordering::Relaxed), 11);
        assert_eq!(model.ip.init_rejected.load(Ordering::Relaxed), 7);
        assert!(!model.possible[0].witnessed.load(Ordering::Relaxed));

        // Restoration across panic unwind (`CODE-12`).
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _guard = ProbeScope::enter(&model);
            model.ip.composed_states.store(777, Ordering::Relaxed);
            model.ip.init_rejected.store(555, Ordering::Relaxed);
            model.possible[0].witnessed.store(true, Ordering::Relaxed);
            panic!("simulated probe panic");
        }));
        assert!(unwound.is_err());
        assert_eq!(model.ip.composed_states.load(Ordering::Relaxed), 11);
        assert_eq!(model.ip.init_rejected.load(Ordering::Relaxed), 7);
        assert!(!model.possible[0].witnessed.load(Ordering::Relaxed));
    }
}
