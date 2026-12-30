//! Bounded BFS merge-witness and reduced-size probing for state-reduction
//! selection (`optimization.rs` and `autosym/driver.rs`).
//!
//! All probes execute through [`crate::model::probe::bfs`] (`ProbeScope`),
//! guaranteeing `-stats` suppression and generated-state counter restoration
//! on every exit path (`CODE-11`, `CODE-12`).

use std::collections::{HashMap, HashSet};

use tlx_runtime::ModelError;
use tlx_sema::hir::Expr;

use crate::model::probe::{self, Admit, BfsVisitor, Visit};
use crate::model::{FpMode, InterpModel, State};

/// Bounded BFS summary of a model's reduced state space, used to compare
/// mutually exclusive certified reductions (such as `phase-field-projection`
/// vs. automatic symmetry) without guessing from static counts alone.
#[derive(Clone, Debug)]
pub struct ReducedProbe {
    /// Total distinct reduced states discovered (including initial states).
    pub distinct: usize,
    /// Whether the entire reachable reduced graph finished within the budget.
    pub completed: bool,
    /// Cumulative distinct reduced states after each completed BFS level `0..=d`.
    pub cumulative_by_depth: Vec<usize>,
}

impl ReducedProbe {
    /// Return `true` only when the bounded probes affirmatively show that `self`
    /// explores strictly fewer states than `other`. Ties, timeouts, and
    /// inconclusive incomplete prefixes return `false`.
    pub(crate) fn strictly_smaller_than(&self, other: &Self) -> bool {
        match (self.completed, other.completed) {
            (true, true) | (true, false) => self.distinct < other.distinct,
            (false, true) => false,
            (false, false) => {
                let shared = self.cumulative_by_depth.len().min(other.cumulative_by_depth.len());
                shared > 0 && self.cumulative_by_depth[shared - 1] < other.cumulative_by_depth[shared - 1]
            }
        }
    }
}

impl InterpModel {
    /// Bound on the merge probe: admitted states and enumerated states (initial
    /// states plus generated successors). Both budgets are charged during
    /// enumeration, so no batch is queued before its states are checked.
    const MERGE_PROBE_STATES: usize = 4096;
    const MERGE_PROBE_ENUM: usize = 65_536;

    /// Whether the candidate projection identifies at least two distinct
    /// admitted states within a bounded exploration.
    ///
    /// A certified projection that merges no admitted state cannot reduce the
    /// search, so a rule whose action-check support made it applicable declines
    /// instead of installing a reduction that changes nothing. Initial states
    /// and successors share one admission path, both budgets are charged while
    /// enumerating, and every admitted state's projected key is compared as soon
    /// as it is generated (only unseen concrete states are queued), so a merge
    /// in a large fan-out is witnessed before the enumeration budget runs out.
    /// The bound is conservative in one direction: a merge beyond it is not
    /// observed and the projection declines. An evaluation error before a
    /// witness also declines the candidate, leaving the ordinary search to
    /// report the error. The probe suppresses `-stats` collection and restores
    /// the generated-state counter, so it changes no report.
    pub(super) fn projection_merges(&self, projection: &tlx_sema::optimize::FieldProjection) -> bool {
        let mut reduced = self.clone();
        reduced.view = Some(projection.view.clone());
        reduced.ordered_projection = projection.ordered.clone().map(std::sync::Arc::new);
        reduced.msg_count_layout = projection.msg_count_layout.clone().map(std::sync::Arc::new);
        reduced.state_projection = true;
        reduced.fp_mode = FpMode::Reduced;

        struct MergeVisitor<'a> {
            reduced: &'a InterpModel,
            view: &'a Expr,
            keys: HashMap<u64, u64>,
            enumerated: usize,
            admitted: usize,
            witness: bool,
        }
        impl BfsVisitor for MergeVisitor<'_> {
            fn on_candidate(
                &mut self,
                m: &InterpModel,
                parent: Option<(usize, &State, u32)>,
                s: &State,
                _seen: &HashSet<u64>,
            ) -> Result<Admit, ModelError> {
                self.enumerated += 1;
                if self.enumerated > InterpModel::MERGE_PROBE_ENUM {
                    return Ok(Admit::StopAll);
                }
                if !probe::state_admitted(m, parent.map(|(_, p, _)| p), s)? {
                    return Ok(Admit::Skip);
                }
                self.admitted += 1;
                if self.admitted > InterpModel::MERGE_PROBE_STATES {
                    return Ok(Admit::StopAll);
                }
                let Ok(projected) = self.reduced.projected_value(self.view, &s.vals, s.level) else {
                    return Ok(Admit::StopAll);
                };
                let Ok(key) = tlx_value::fingerprint::fingerprint(&projected) else {
                    return Ok(Admit::StopAll);
                };
                match self.keys.get(&key) {
                    Some(&full) if full != s.fp => {
                        self.witness = true;
                        return Ok(Admit::StopAll);
                    }
                    Some(_) => {}
                    None => {
                        self.keys.insert(key, s.fp);
                    }
                }
                Ok(Admit::Enqueue)
            }

            fn on_visit(
                &mut self,
                _m: &InterpModel,
                _idx: usize,
                _s: &State,
                _depth: u32,
                _seen_count: usize,
            ) -> Result<Visit, ModelError> {
                Ok(Visit::Expand)
            }
        }

        let mut visitor =
            MergeVisitor { reduced: &reduced, view: &projection.view, keys: HashMap::new(), enumerated: 0, admitted: 0, witness: false };
        let _ = probe::bfs(self, FpMode::Plain, &mut visitor);
        visitor.witness
    }

    /// Bounded level-by-level BFS of this model's reduced state space (`VIEW`
    /// and/or symmetry). Runs under [`probe::ProbeScope`] so probing never
    /// alters search metrics; returns `None` on evaluation error.
    pub fn probe_reduced_size(
        &self,
        max_states: usize,
        max_depth: u32,
        max_edges: usize,
        max_time: std::time::Duration,
    ) -> Option<ReducedProbe> {
        struct ReducedSizeVisitor {
            started: std::time::Instant,
            max_states: usize,
            max_depth: u32,
            max_edges: usize,
            max_time: std::time::Duration,
            total_edges: usize,
            distinct: usize,
            completed: bool,
            cumulative_by_depth: Vec<usize>,
        }
        impl BfsVisitor for ReducedSizeVisitor {
            fn on_candidate(
                &mut self,
                m: &InterpModel,
                parent: Option<(usize, &State, u32)>,
                s: &State,
                seen: &HashSet<u64>,
            ) -> Result<Admit, ModelError> {
                if parent.is_some() {
                    self.total_edges += 1;
                    if self.total_edges > self.max_edges {
                        return Ok(Admit::StopAll);
                    }
                }
                if self.started.elapsed() >= self.max_time {
                    return Ok(Admit::StopAll);
                }
                if seen.contains(&s.fp) {
                    return Ok(Admit::Skip);
                }
                if !probe::state_admitted(m, parent.map(|(_, p, _)| p), s)? {
                    return Ok(Admit::Skip);
                }
                if seen.len() + 1 > self.max_states {
                    Ok(Admit::EnqueueStopAll)
                } else {
                    Ok(Admit::Enqueue)
                }
            }

            fn on_enqueued(&mut self, _idx: usize, _parent: Option<(usize, u32)>, _s: &State) {
                self.distinct += 1;
            }

            fn on_visit(
                &mut self,
                _m: &InterpModel,
                _idx: usize,
                _s: &State,
                _depth: u32,
                _seen_count: usize,
            ) -> Result<Visit, ModelError> {
                if self.started.elapsed() >= self.max_time {
                    Ok(Visit::Stop)
                } else {
                    Ok(Visit::Expand)
                }
            }

            fn on_level_done(&mut self, depth: u32, seen_count: usize, next_empty: bool) -> bool {
                self.cumulative_by_depth.push(seen_count);
                if next_empty {
                    self.completed = true;
                    return false;
                }
                depth < self.max_depth
            }
        }

        let mut visitor = ReducedSizeVisitor {
            started: std::time::Instant::now(),
            max_states,
            max_depth,
            max_edges,
            max_time,
            total_edges: 0,
            distinct: 0,
            completed: false,
            cumulative_by_depth: Vec::new(),
        };
        probe::bfs(self, FpMode::Reduced, &mut visitor).ok()?;
        Some(ReducedProbe { distinct: visitor.distinct, completed: visitor.completed, cumulative_by_depth: visitor.cumulative_by_depth })
    }

    /// Bounded BFS non-triviality witness for a candidate sweep-line progress
    /// plan: returns `true` iff at least two distinct `Ψ(s)` values are observed
    /// on admitted reachable states with zero errors and zero regress edges.
    pub(super) fn progress_has_multiple_strata(&self, plan: &super::sweepline::EvalProgressPlan) -> bool {
        struct ProgressWitnessVisitor<'a> {
            plan: &'a super::sweepline::EvalProgressPlan,
            started: std::time::Instant,
            enumerated: usize,
            admitted: usize,
            first: Option<u32>,
            saw_multiple: bool,
            failed: bool,
        }
        impl BfsVisitor for ProgressWitnessVisitor<'_> {
            fn on_candidate(
                &mut self,
                m: &InterpModel,
                parent: Option<(usize, &State, u32)>,
                s: &State,
                _seen: &HashSet<u64>,
            ) -> Result<Admit, ModelError> {
                self.enumerated += 1;
                if self.enumerated > InterpModel::MERGE_PROBE_ENUM || self.started.elapsed() >= std::time::Duration::from_millis(25) {
                    return Ok(Admit::StopAll);
                }
                if !probe::state_admitted(m, parent.map(|(_, p, _)| p), s)? {
                    return Ok(Admit::Skip);
                }
                self.admitted += 1;
                if self.admitted > InterpModel::MERGE_PROBE_STATES {
                    return Ok(Admit::StopAll);
                }
                let Ok(p) = self.plan.eval(&s.vals) else {
                    self.failed = true;
                    return Ok(Admit::StopAll);
                };
                if let Some((_, parent_state, _)) = parent {
                    match self.plan.eval(&parent_state.vals) {
                        Ok(pp) if p < pp => {
                            self.failed = true;
                            return Ok(Admit::StopAll);
                        }
                        Err(_) => {
                            self.failed = true;
                            return Ok(Admit::StopAll);
                        }
                        Ok(_) => {}
                    }
                }
                match self.first {
                    None => self.first = Some(p),
                    Some(f) if f != p => {
                        self.saw_multiple = true;
                        return Ok(Admit::StopAll);
                    }
                    Some(_) => {}
                }
                Ok(Admit::Enqueue)
            }

            fn on_visit(
                &mut self,
                _m: &InterpModel,
                _idx: usize,
                _s: &State,
                _depth: u32,
                _seen_count: usize,
            ) -> Result<Visit, ModelError> {
                if self.started.elapsed() >= std::time::Duration::from_millis(25) {
                    Ok(Visit::Stop)
                } else {
                    Ok(Visit::Expand)
                }
            }
        }

        let mut visitor = ProgressWitnessVisitor {
            plan,
            started: std::time::Instant::now(),
            enumerated: 0,
            admitted: 0,
            first: None,
            saw_multiple: false,
            failed: false,
        };
        if probe::bfs(self, FpMode::Reduced, &mut visitor).is_err() {
            return false;
        }
        visitor.saw_multiple && !visitor.failed
    }
}
