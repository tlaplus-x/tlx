//! Well-founded tau-confluence and Lipton right-mover action prioritization
//! installation, bounded skip-witness probing, and composed confluence ×
//! symmetry certificate dispatch on [`InterpModel`].

use std::collections::{BTreeSet, HashSet, VecDeque};
use std::sync::Arc;

use tlx_sema::hir::Expr;

use super::const_oracle::InterpConstOracle;
use super::symmetry_cert::convert_sym_layouts;
use super::{value_to_cfg_scalar, AppliedReductionStage, SymmetryCertificate};
use crate::model::probe;
use crate::model::{behavior, Behavior, FpMode, InterpModel, State, SymLayoutSpec};

/// Lower a slice of ground `Next` actions (preserving exact order) into
/// [`tlx_sema::optimize::ConfluenceActionInput`] descriptors (`CODE-08`, shared
/// by `confluence`, `sweepline`, and `por`).
pub(super) fn actions_to_inputs(actions: &[crate::enumerate::Action]) -> Option<Vec<tlx_sema::optimize::ConfluenceActionInput>> {
    let mut inputs = Vec::with_capacity(actions.len());
    for act in actions {
        let val_bindings = act.env.value_bindings()?;
        let mut bindings = Vec::with_capacity(val_bindings.len());
        for (lid, val) in val_bindings {
            let cfg_val = value_to_cfg_scalar(&val)?;
            bindings.push((lid, cfg_val));
        }
        inputs.push(tlx_sema::optimize::ConfluenceActionInput { name: act.name.to_string(), expr: act.expr.clone(), bindings });
    }
    Some(inputs)
}

impl InterpModel {
    /// Whether this model (with installed `tau_action_count > 0`) satisfies all
    /// safety preconditions (unconstrained or constrained) for composed
    /// tau-confluence × symmetry (`ConfluenceSymCertificate.lean`).
    pub(super) fn confluence_symmetry_eligible(&self) -> bool {
        !self.compatibility
            && self.live.is_empty()
            && !self.has_non_identity_view()
            && !self.has_automatic_projection()
            && self.actions.len() >= 2
            && !self.actions.iter().any(|a| a.at.is_some())
            && tlx_value::limits::max_set_size() >= tlx_value::limits::DEFAULT_MAX_SET_SIZE
    }

    /// Lower the model's current ground `Next` actions (preserving exact
    /// runtime action order) into `ConfluenceActionInput` descriptors.
    pub fn confluence_action_inputs(&self) -> Option<Vec<tlx_sema::optimize::ConfluenceActionInput>> {
        actions_to_inputs(&self.actions)
    }

    /// Shared guard & input setup for composed tau-confluence × symmetry certification.
    fn with_confluence_sym_inputs(
        &self,
        f: impl FnOnce(
            &[tlx_sema::optimize::ConfluenceActionInput],
            tlx_sema::optimize::CheckSpec<'_>,
            &InterpConstOracle<'_>,
        ) -> Option<tlx_sema::optimize::CertifiedSymmetry>,
    ) -> Option<(SymmetryCertificate, SymLayoutSpec)> {
        if self.tau_action_count == 0 || !self.confluence_symmetry_eligible() {
            return None;
        }
        let inputs = self.confluence_action_inputs()?;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);
        let certified = f(&inputs, spec, &oracle)?;
        let layouts = convert_sym_layouts(&certified);
        Some((SymmetryCertificate::new(certified.kind, certified.certificate), layouts))
    }

    /// Certify composed well-founded tau-confluence prioritization × full-product
    /// symmetry (`GeneratedConfluenceSymmetry`) for the currently installed
    /// leading `0..self.tau_action_count` tau actions.
    pub(super) fn confluence_symmetry_certificate(
        &self,
        next: &Expr,
        groups: &[tlx_sema::optimize::SymGroup],
    ) -> Option<(SymmetryCertificate, SymLayoutSpec)> {
        self.with_confluence_sym_inputs(|inputs, spec, oracle| {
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
    ) -> Option<(SymmetryCertificate, SymLayoutSpec)> {
        self.with_confluence_sym_inputs(|inputs, spec, oracle| {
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
    /// prioritization for unconstrained or constrained safety models. Reorders
    /// certified tau actions to leading indices `0..tau_action_count` so both
    /// `-interp` and `-compile` skip remaining `Next` disjuncts whenever a tau
    /// action fires.
    pub fn apply_confluence(&mut self) -> Option<(&'static str, Vec<String>)> {
        self.apply_confluence_avoiding_keys(&BTreeSet::new(), false)
    }

    /// Like [`Self::apply_confluence`], keeping moved globally-typed symmetry
    /// keys (`Model`/`Str`) out of phase-slot value domains so downstream
    /// `GeneratedConfluenceSymmetry` composition sees matching `Data` slots.
    ///
    /// When `allow_declared` is true, permits an active declared `.cfg` `SYMMETRY`
    /// (`!self.group.is_empty()`): downstream `apply_reductions` then requires a
    /// connected `ConfluenceSymmetry` certificate covering the declared group and
    /// reverts to verbatim declared search if none is produced.
    pub(super) fn apply_confluence_avoiding_keys(
        &mut self,
        avoid_phase_keys: &BTreeSet<Arc<str>>,
        allow_declared: bool,
    ) -> Option<(&'static str, Vec<String>)> {
        let cfg = &self.ip.cfg;
        if !self.confluence_symmetry_eligible()
            || !self.possible.is_empty()
            || !self.postconditions.is_empty()
            || self.alias.is_some()
            || (!allow_declared && !self.group.is_empty())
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

    /// Bounded BFS probe verifying that at least one admitted reachable state
    /// has both a prioritized tau action and at least one other action enabled
    /// (so prioritization actually skips work rather than acting as a no-op).
    /// Respects `CONSTRAINT` and `ACTION_CONSTRAINT` admission and runs under
    /// [`probe::ProbeScope`] so counters and `-stats` are always restored on
    /// every exit path (`CODE-12`).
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
        let mut constraint_err = false;
        if plain
            .init_states_while(&mut |s| {
                if started.elapsed() >= MAX_TIME || seen.len() >= MAX_STATES {
                    hit_budget = true;
                    return false;
                }
                match plain.constraint(&s) {
                    Ok(true) => {
                        if seen.insert(s.fp) {
                            queue.push_back(s);
                        }
                        true
                    }
                    Ok(false) => true,
                    Err(_) => {
                        constraint_err = true;
                        false
                    }
                }
            })
            .is_err()
            || hit_budget
            || constraint_err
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
                // Check whether any other action is also enabled on admitted state `s`.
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
                let admitted = match (plain.constraint(&u), plain.action_constraint(&s, &u)) {
                    (Ok(c), Ok(ac)) => c && ac,
                    _ => return false,
                };
                if admitted && seen.len() < MAX_STATES && seen.insert(u.fp) {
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
                    let mut step_err = false;
                    let r = plain.successors_of(&s, b_idx, &mut |t, _| {
                        edges += 1;
                        match (plain.constraint(&t), plain.action_constraint(&s, &t)) {
                            (Ok(true), Ok(true)) => {
                                if seen.len() < MAX_STATES && seen.insert(t.fp) {
                                    queue.push_back(t);
                                }
                            }
                            (Ok(_), Ok(_)) => {}
                            _ => {
                                step_err = true;
                                return false;
                            }
                        }
                        edges < MAX_EDGES && started.elapsed() < MAX_TIME
                    });
                    if r.is_err() || step_err {
                        return false;
                    }
                }
            }
        }
        false
    }
}
