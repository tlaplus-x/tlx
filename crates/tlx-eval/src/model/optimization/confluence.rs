//! Well-founded tau-confluence action prioritization installation, bounded
//! skip-witness probing, and composed confluence × symmetry certificate
//! dispatch on [`InterpModel`].

use std::collections::{BTreeSet, HashSet, VecDeque};
use std::sync::Arc;

use tlx_sema::hir::Expr;

use super::const_oracle::InterpConstOracle;
use super::{value_to_cfg_scalar, AppliedReductionStage, ProofCertKind, SymmetryCertificate};
use crate::model::probe;
use crate::model::{behavior, Behavior, FpMode, InterpModel, State};

impl InterpModel {
    /// Whether this model (with installed `tau_action_count > 0`) satisfies all
    /// unconstrained-safety preconditions for composed tau-confluence × symmetry.
    pub(super) fn confluence_symmetry_eligible(&self) -> bool {
        !self.compatibility
            && self.live.is_empty()
            && !self.has_non_identity_view()
            && !self.state_projection
            && !self.has_constraints()
            && !self.has_action_constraints()
            && self.action_props.is_empty()
            && self.init_props.is_empty()
            && self.actions.len() >= 2
            && !self.actions.iter().any(|a| a.at.is_some())
            && tlx_value::limits::max_set_size() >= tlx_value::limits::DEFAULT_MAX_SET_SIZE
    }

    /// Lower the model's current ground `Next` actions (preserving exact
    /// runtime action order) into `ConfluenceActionInput` descriptors.
    pub fn confluence_action_inputs(&self) -> Option<Vec<tlx_sema::optimize::ConfluenceActionInput>> {
        let mut inputs = Vec::with_capacity(self.actions.len());
        for (act, name) in self.actions.iter().zip(&self.action_names) {
            let val_bindings = act.env.value_bindings()?;
            let mut bindings = Vec::with_capacity(val_bindings.len());
            for (lid, val) in val_bindings {
                let cfg_val = value_to_cfg_scalar(&val)?;
                bindings.push((lid, cfg_val));
            }
            inputs.push(tlx_sema::optimize::ConfluenceActionInput { name: name.clone(), expr: act.expr.clone(), bindings });
        }
        Some(inputs)
    }

    /// Shared guard & input setup for composed tau-confluence × symmetry certification.
    fn with_confluence_sym_inputs(
        &self,
        groups: &[tlx_sema::optimize::SymGroup],
        f: impl FnOnce(
            &[tlx_sema::optimize::ConfluenceActionInput],
            tlx_sema::optimize::CheckSpec<'_>,
            &InterpConstOracle<'_>,
        ) -> Option<String>,
    ) -> Option<SymmetryCertificate> {
        if self.tau_action_count == 0
            || !self.confluence_symmetry_eligible()
            || groups.iter().any(|g| g.kind == tlx_sema::optimize::SymGroupKind::Int)
        {
            return None;
        }
        let inputs = self.confluence_action_inputs()?;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);
        let lean = f(&inputs, spec, &oracle)?;
        Some(SymmetryCertificate::new(ProofCertKind::ConfluenceSymmetry, lean))
    }

    /// Certify composed well-founded tau-confluence prioritization × full-product
    /// symmetry (`GeneratedConfluenceSymmetry`) for the currently installed
    /// leading `0..self.tau_action_count` tau actions.
    pub(super) fn confluence_symmetry_certificate(
        &self,
        next: &Expr,
        groups: &[tlx_sema::optimize::SymGroup],
    ) -> Option<SymmetryCertificate> {
        self.with_confluence_sym_inputs(groups, |inputs, spec, oracle| {
            tlx_sema::optimize::confluence_symmetry_certificate(
                &self.ip.prog,
                &self.ip.cfg,
                &self.init,
                next,
                inputs,
                self.tau_action_count,
                spec,
                groups,
                Some(oracle),
            )
        })
    }

    /// Certify composed well-founded tau-confluence prioritization × constant-
    /// stabilizing subgroup symmetry (`GeneratedConfluenceSymmetry`) for the
    /// currently installed leading `0..self.tau_action_count` tau actions.
    pub(super) fn confluence_subgroup_symmetry_certificate(
        &self,
        next: &Expr,
        subgroup: &tlx_sema::optimize::SymSubgroup,
    ) -> Option<SymmetryCertificate> {
        self.with_confluence_sym_inputs(&subgroup.groups, |inputs, spec, oracle| {
            tlx_sema::optimize::confluence_subgroup_symmetry_certificate(
                &self.ip.prog,
                &self.ip.cfg,
                &self.init,
                next,
                inputs,
                self.tau_action_count,
                spec,
                subgroup,
                Some(oracle),
            )
        })
    }

    /// Derive and install certified well-founded tau-confluence action
    /// prioritization for unconstrained safety models. Reorders certified tau
    /// actions to leading indices `0..tau_action_count` so both `-interp` and
    /// `-compile` skip remaining `Next` disjuncts whenever a tau action fires.
    pub fn apply_confluence(&mut self) -> Option<(&'static str, Vec<String>)> {
        self.apply_confluence_avoiding(&BTreeSet::new())
    }

    /// Like [`Self::apply_confluence`], keeping moved symmetry keys out of
    /// phase-slot value domains so downstream `GeneratedConfluenceSymmetry`
    /// composition sees matching `Data` slots.
    pub(super) fn apply_confluence_avoiding(&mut self, avoid_phase_keys: &BTreeSet<Arc<str>>) -> Option<(&'static str, Vec<String>)> {
        let cfg = &self.ip.cfg;
        if !self.confluence_symmetry_eligible()
            || !self.possible.is_empty()
            || !self.postconditions.is_empty()
            || self.alias.is_some()
            || !self.group.is_empty()
            || cfg.symmetry.is_some()
            || !self.cfg_constants_allow_symmetry()
        {
            return None;
        }
        let Ok(Behavior::Full { next, within: None, .. }) = behavior(&self.ip, cfg) else { return None };

        let inputs = self.confluence_action_inputs()?;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);
        let plan = tlx_sema::optimize::confluence_reduction_avoiding(
            &self.ip.prog,
            cfg,
            &self.init,
            &next,
            &inputs,
            spec,
            Some(&oracle),
            avoid_phase_keys,
        )?;
        if !self.confluence_skips(&plan.tau_actions) {
            return None;
        }

        let tau_set: HashSet<usize> = plan.tau_actions.iter().copied().collect();
        let mut order = plan.tau_actions.clone();
        for i in 0..self.actions.len() {
            if !tau_set.contains(&i) {
                order.push(i);
            }
        }
        let old_actions = std::mem::take(&mut self.actions);
        let old_names = std::mem::take(&mut self.action_names);
        let mut opt_actions: Vec<Option<crate::model::Action>> = old_actions.into_iter().map(Some).collect();
        let mut opt_names: Vec<Option<String>> = old_names.into_iter().map(Some).collect();
        self.actions = order.iter().map(|&i| opt_actions[i].take().unwrap()).collect();
        self.action_names = order.iter().map(|&i| opt_names[i].take().unwrap()).collect();
        self.tau_action_count = plan.tau_actions.len();
        let names = plan.names;
        let cert = SymmetryCertificate::new(plan.cert_kind, plan.certificate);
        self.set_single_reduction_stage(AppliedReductionStage::new("tau-confluence-prioritization", names.clone(), None, cert));
        Some(("tau-confluence-prioritization", names))
    }

    /// Bounded BFS probe verifying that at least one reachable state has both
    /// a prioritized tau action and at least one other action enabled (so
    /// prioritization actually skips work rather than acting as a no-op).
    /// Runs under [`probe::ProbeScope`] so counters and `-stats` are always
    /// restored on every exit path (`CODE-12`).
    fn confluence_skips(&self, tau_actions: &[usize]) -> bool {
        use std::time::{Duration, Instant};
        use tlx_runtime::Model;
        const MAX_STATES: usize = 1024;
        const MAX_EDGES: usize = 20_000;
        const MAX_TIME: Duration = Duration::from_millis(20);

        let _scope = probe::ProbeScope::enter(self);
        let started = Instant::now();
        let mut plain = self.with_fp_mode(FpMode::Plain);
        plain.claim = None;
        let tau_set: HashSet<usize> = tau_actions.iter().copied().collect();
        let mut seen: HashSet<u64> = HashSet::new();
        let mut queue: VecDeque<State> = VecDeque::new();
        let mut hit_budget = false;
        if plain
            .init_states_while(&mut |s| {
                if started.elapsed() >= MAX_TIME || seen.len() >= MAX_STATES {
                    hit_budget = true;
                    return false;
                }
                if seen.insert(s.fp) {
                    queue.push_back(s);
                }
                true
            })
            .is_err()
            || hit_budget
        {
            return false;
        }
        let mut edges = 0usize;
        while let Some(s) = queue.pop_front() {
            if started.elapsed() >= MAX_TIME || edges >= MAX_EDGES {
                return false;
            }
            // Try tau actions in priority order first.
            let mut fired_tau: Option<(usize, State)> = None;
            for &t_idx in tau_actions {
                let mut succ: Option<State> = None;
                let r = plain.successors_of(&s, t_idx, &mut |t, _| {
                    edges += 1;
                    succ = Some(t);
                    false
                });
                if r.is_err() {
                    return false;
                }
                if let Some(u) = succ {
                    fired_tau = Some((t_idx, u));
                    break;
                }
            }
            if let Some((t_idx, u)) = fired_tau {
                // Check whether any other action is also enabled on `s`.
                for b_idx in 0..plain.actions.len() {
                    if b_idx == t_idx {
                        continue;
                    }
                    if started.elapsed() >= MAX_TIME || edges >= MAX_EDGES {
                        return false;
                    }
                    let mut sibling_fired = false;
                    let r = plain.successors_of(&s, b_idx, &mut |_, _| {
                        edges += 1;
                        sibling_fired = true;
                        false
                    });
                    if r.is_err() {
                        return false;
                    }
                    if sibling_fired {
                        return true;
                    }
                }
                if seen.len() < MAX_STATES && seen.insert(u.fp) {
                    queue.push_back(u);
                }
            } else {
                for b_idx in 0..plain.actions.len() {
                    if tau_set.contains(&b_idx) {
                        continue;
                    }
                    if started.elapsed() >= MAX_TIME || edges >= MAX_EDGES {
                        return false;
                    }
                    let r = plain.successors_of(&s, b_idx, &mut |t, _| {
                        edges += 1;
                        if seen.len() < MAX_STATES && seen.insert(t.fp) {
                            queue.push_back(t);
                        }
                        edges < MAX_EDGES && started.elapsed() < MAX_TIME
                    });
                    if r.is_err() {
                        return false;
                    }
                }
            }
        }
        false
    }
}
