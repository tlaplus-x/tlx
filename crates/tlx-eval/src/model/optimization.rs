//! Apply frontend state-reduction proofs through the existing VIEW machinery.

mod const_oracle;

use std::collections::{HashMap, HashSet, VecDeque};
use std::ops::Deref;

use tlx_front::cfg::ConstBinding;
use tlx_runtime::ModelError;
use tlx_sema::hir::*;
use tlx_value::Value;

use crate::{env::Env, error::EResult, eval::Ctx};

use super::probe::{self, Admit, BfsVisitor, Visit};
use super::{behavior, Behavior, FpMode, InterpModel, State};
use const_oracle::InterpConstOracle;

/// Typed scope/family of a connected symmetry Lean certificate emitted by
/// [`InterpModel`]'s certifiers, carried through installation to both the
/// runtime liveness gate and the CLI proof coverage report without scraping
/// rendered Lean text.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SymmetryCertKind {
    /// Safety-only symmetry certificate (`GeneratedSymmetry`,
    /// `GeneratedEquivSymmetry`, `GeneratedErasedSymmetry`,
    /// `GeneratedErasedEquivSymmetry`, `GeneratedFieldSymmetry`,
    /// `GeneratedThresholdSymmetry`, `GeneratedSubgroupSymmetry`, or
    /// `GeneratedChooseSymmetry`).
    Safety,
    /// Full-group temporal equivariant-symmetry certificate
    /// (`GeneratedTemporalSymmetry`).
    Temporal,
    /// Constant-stabilizing temporal subgroup-symmetry certificate
    /// (`GeneratedTemporalSubgroupSymmetry`).
    TemporalSubgroup,
}

impl SymmetryCertKind {
    /// Whether this certificate proves liveness soundness on the recorded
    /// quotient behavior graph.
    pub fn is_temporal(self) -> bool {
        matches!(self, Self::Temporal | Self::TemporalSubgroup)
    }
}

/// A connected Lean symmetry certificate together with its typed
/// [`SymmetryCertKind`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymmetryCertificate {
    pub kind: SymmetryCertKind,
    pub lean: String,
}

impl SymmetryCertificate {
    pub fn new(kind: SymmetryCertKind, lean: String) -> Self {
        Self { kind, lean }
    }
}

impl Deref for SymmetryCertificate {
    type Target = str;

    fn deref(&self) -> &str {
        &self.lean
    }
}

impl AsRef<str> for SymmetryCertificate {
    fn as_ref(&self) -> &str {
        &self.lean
    }
}

/// Which certified state-projection and partial-order reductions may be applied.
///
/// Single policy owner (`ARCH-02`) separating Class-A machine-integer-preserving
/// default-mode reductions from the broader `-optimize` suite that may apply
/// mathematical-integer overflow elimination (`docs/compat.md` §0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionMode {
    /// Class-A default-mode certified reductions that preserve exact 32-bit
    /// machine-integer overflow semantics: `unobserved-state-projection`,
    /// statically `i32`-bounded `threshold-counter-projection` (with merge
    /// witness), `phase-field-projection` (with merge witness), and
    /// `tau-confluence-prioritization`.
    DefaultSafe,
    /// Full `-optimize` suite, additionally permitting mathematical-integer
    /// counter saturation and heavier structural rewrite projections
    /// (`relative-age-projection`, `history-summary-projection`,
    /// `ordered-allocation-projection`, `sequence-length-projection`).
    FullOptimize,
}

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

/// Extract variable values directly when `view` is a flat tuple of unprimed
/// state variables (`<<v1, v2, ...>>`), avoiding general expression evaluation.
fn tuple_var_values(view: &Expr, values: &[Value]) -> Option<Vec<Value>> {
    let ExprKind::Tuple(es) = &*view.kind else { return None };
    es.iter()
        .map(|e| match &*e.kind {
            ExprKind::Var(v) => Some(values[v.idx()].clone()),
            _ => None,
        })
        .collect()
}

/// Convert a `tlx-sema` per-variable scalarset layout into a runtime
/// `tlx-value` layout (interning field symbols and collapsing `IntKey`-free
/// subtrees to `Plain`).
fn convert_scalarset_layout(layout: &tlx_sema::optimize::ScalarsetLayout) -> tlx_value::ScalarsetLayout {
    use tlx_sema::optimize::ScalarsetLayout as S;
    use tlx_value::ScalarsetLayout as V;
    match layout {
        S::Plain => V::Plain,
        S::IntKey(_) => V::IntKey,
        S::Set(e) => V::Set(Box::new(convert_scalarset_layout(e))),
        S::Seq(e) => V::Seq(Box::new(convert_scalarset_layout(e))),
        S::Tuple(es) => V::Tuple(es.iter().map(convert_scalarset_layout).collect()),
        S::Record(fs) => V::Record(fs.iter().map(|(k, v)| (tlx_value::Sym::new(k), convert_scalarset_layout(v))).collect()),
        S::Func { dom, range } => {
            V::Func { dom: Box::new(convert_scalarset_layout(dom)), range: Box::new(convert_scalarset_layout(range)) }
        }
        S::Union(arms) => V::Union(arms.iter().map(convert_scalarset_layout).collect()),
    }
    .normalize()
}

/// Convert `Option<Vec<tlx_sema::optimize::ScalarsetLayout>>` to runtime layouts.
fn convert_var_layouts(layouts: Option<Vec<tlx_sema::optimize::ScalarsetLayout>>) -> Option<Vec<tlx_value::ScalarsetLayout>> {
    layouts.map(|ls| ls.iter().map(convert_scalarset_layout).collect())
}

fn value_to_cfg_scalar(v: &Value) -> Option<tlx_front::cfg::CfgValue> {
    use tlx_front::cfg::CfgValue;
    match v {
        Value::Int(n) => Some(CfgValue::Int(*n)),
        Value::Bool(b) => Some(CfgValue::Bool(*b)),
        Value::Str(s) => Some(CfgValue::Str(s.as_str().to_owned())),
        Value::ModelValue(s) => Some(CfgValue::ModelValue(s.as_str().to_owned())),
        _ => None,
    }
}

impl InterpModel {
    /// The cfg bindings a certified state projection may be installed over.
    /// A zero-arity `Def = value` binding stays refused here: only the
    /// certified symmetry families lower the configured literal.
    fn cfg_constants_allow_certification(&self) -> bool {
        self.cfg_constants_allow(false)
    }

    /// The cfg bindings the certified symmetry families may be installed over:
    /// [`cfg_constants_allow_certification`] plus zero-arity `Def = value`
    /// literal assignments, whose configured value the equivariant lowering
    /// splices in and records in the raw certificate.
    fn cfg_constants_allow_symmetry(&self) -> bool {
        self.cfg_constants_allow(true)
    }

    fn cfg_constants_allow(&self, value_defs: bool) -> bool {
        let cfg = &self.ip.cfg;
        let supported = if value_defs {
            tlx_sema::optimize::cfg_constants_supported_with_value_defs(&self.ip.prog, cfg)
        } else {
            tlx_sema::optimize::cfg_constants_supported(&self.ip.prog, cfg)
        };
        supported
            && cfg.constants.iter().all(|b| match b {
                ConstBinding::Value { name, module: None, .. } => match self.ip.root_def(name) {
                    None => true,
                    // A zero-arity definition replaced by a literal is certified
                    // by the symmetry families only.
                    Some(d) => value_defs && self.ip.prog.defs[d.idx()].params.is_empty(),
                },
                // Pure definition and parameterized-constant substitutions are
                // resolved and certified by `cfg_constants_supported`.
                ConstBinding::Subst { module: None, .. } => true,
                _ => false,
            })
    }

    fn init_prop_exprs(&self) -> Vec<Expr> {
        self.init_props.iter().map(|(_, e)| e.clone()).collect()
    }

    fn check_spec<'a>(&'a self, init_props: &'a [Expr]) -> tlx_sema::optimize::CheckSpec<'a> {
        tlx_sema::optimize::CheckSpec {
            invariants: &self.invariants,
            init_props,
            constraints: &self.constraints,
            action_constraints: &self.action_constraints,
            action_props: &self.action_props,
        }
    }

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
    fn projection_merges(&self, projection: &tlx_sema::optimize::FieldProjection) -> bool {
        let mut reduced = self.clone();
        reduced.view = Some(projection.view.clone());
        reduced.ordered_projection = projection.ordered.clone().map(std::sync::Arc::new);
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

    /// Forget proved irrelevant values in fingerprints, retaining concrete
    /// values and original actions for execution and counterexample replay.
    /// Runs the full `-optimize` rule suite (`ProjectionMode::FullOptimize`);
    /// certified mathematical allocation may eliminate eventual overflow.
    /// Safety only. Existing VIEWs and symmetry exclude automatic projection.
    pub fn project_state(&mut self) -> Option<(&'static str, Vec<String>)> {
        self.project_state_with_sym_keys(&std::collections::BTreeSet::new(), ProjectionMode::FullOptimize)
    }

    /// Like [`Self::project_state`], parameterized by [`ProjectionMode`] while
    /// avoiding any model value in `sym_keys` as a dead-field sentinel so a
    /// phase-field `VIEW` stays equivariant under permutations moving `sym_keys`.
    pub fn project_state_with_sym_keys(
        &mut self,
        sym_keys: &std::collections::BTreeSet<std::sync::Arc<str>>,
        mode: ProjectionMode,
    ) -> Option<(&'static str, Vec<String>)> {
        let cfg = &self.ip.cfg;
        if !self.live.is_empty()
            || self.has_view()
            || !self.possible.is_empty()
            || !self.postconditions.is_empty()
            || self.alias.is_some()
            || !self.group.is_empty()
            || cfg.symmetry.is_some()
            || tlx_value::limits::max_set_size() < tlx_value::limits::DEFAULT_MAX_SET_SIZE
        {
            return None;
        }
        let full = mode == ProjectionMode::FullOptimize;
        if self.cfg_constants_allow_certification() {
            if let Ok(Behavior::Full { next, .. }) = behavior(&self.ip, cfg) {
                let init_props = self.init_prop_exprs();
                let spec = self.check_spec(&init_props);
                use tlx_sema::optimize as opt;
                let candidates = std::iter::once_with(|| {
                    ("unobserved-state-projection", opt::unobserved_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec))
                })
                .chain(std::iter::once_with(|| {
                    (
                        "relative-age-projection",
                        full.then(|| opt::age_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec)).flatten(),
                    )
                }))
                .chain(std::iter::once_with(|| {
                    (
                        "history-summary-projection",
                        full.then(|| opt::history_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec)).flatten(),
                    )
                }))
                .chain(std::iter::once_with(|| {
                    (
                        "ordered-allocation-projection",
                        full.then(|| opt::ordered_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec)).flatten(),
                    )
                }))
                .chain(std::iter::once_with(|| {
                    (
                        "threshold-counter-projection",
                        opt::threshold_counter_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec)
                            .filter(|p| full || !p.mathematical_counter_arithmetic),
                    )
                }))
                .chain(std::iter::once_with(|| {
                    (
                        "phase-field-projection",
                        opt::phase_projection_with_spec_avoiding(&self.ip.prog, cfg, &self.init, &next, spec, sym_keys),
                    )
                }))
                .chain(std::iter::once_with(|| {
                    (
                        "sequence-length-projection",
                        full.then(|| opt::sequence_length_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec)).flatten(),
                    )
                }));
                for (rule, candidate) in candidates {
                    let Some(projection) = candidate else { continue };
                    if projection.certificate.is_none() {
                        continue;
                    }
                    // The projections this rule change newly enables with action checks
                    // additionally require that the quotient actually merges admitted
                    // states: one that merges nothing cannot reduce the search. Rules
                    // that already supported action checks keep their selection.
                    let newly_enabled =
                        matches!(rule, "phase-field-projection" | "ordered-allocation-projection" | "threshold-counter-projection");
                    // A saturation whose caps no reachable counter value exceeds merges
                    // nothing, so its `VIEW` is pure overhead. The static bound on Init,
                    // `Next` and `CONSTRAINT` cannot see guards that bound a counter only
                    // in some control phases, so threshold counters always require a
                    // bounded merge witness; in `DefaultSafe` mode, `phase-field-projection`
                    // also requires a merge witness so non-merging views are never installed.
                    let needs_merge_witness = (newly_enabled && spec.has_action_checks())
                        || rule == "threshold-counter-projection"
                        || (!full && rule == "phase-field-projection");
                    if needs_merge_witness && !self.projection_merges(&projection) {
                        continue;
                    }
                    let Some(certificate) = projection.certificate else { continue };
                    self.projection_certificate = Some(certificate.into());
                    self.mathematical_counter_arithmetic = projection.mathematical_counter_arithmetic;
                    self.ordered_projection = projection.ordered.map(Into::into);
                    self.view = Some(projection.view);
                    self.state_projection = true;
                    return Some((rule, projection.fields));
                }
            }
        }
        self.apply_confluence()
    }

    /// Derive and install certified well-founded tau-confluence action
    /// prioritization for unconstrained safety models. Reorders certified tau
    /// actions to leading indices `0..tau_action_count` so both `-interp` and
    /// `-compile` skip remaining `Next` disjuncts whenever a tau action fires.
    pub fn apply_confluence(&mut self) -> Option<(&'static str, Vec<String>)> {
        let cfg = &self.ip.cfg;
        if !self.live.is_empty()
            || self.has_view()
            || !self.possible.is_empty()
            || !self.postconditions.is_empty()
            || self.alias.is_some()
            || !self.group.is_empty()
            || cfg.symmetry.is_some()
            || self.has_constraints()
            || self.has_action_constraints()
            || !self.action_props.is_empty()
            || !self.init_props.is_empty()
            || !self.cfg_constants_allow_symmetry()
            || self.actions.len() < 2
            || self.actions.iter().any(|a| a.at.is_some())
            || tlx_value::limits::max_set_size() < tlx_value::limits::DEFAULT_MAX_SET_SIZE
        {
            return None;
        }
        let Ok(Behavior::Full { next, within: None, .. }) = behavior(&self.ip, cfg) else { return None };

        let inputs = self.confluence_action_inputs()?;

        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);
        let plan = tlx_sema::optimize::confluence_reduction(&self.ip.prog, cfg, &self.init, &next, &inputs, spec, Some(&oracle))?;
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
        let mut opt_actions: Vec<Option<super::Action>> = old_actions.into_iter().map(Some).collect();
        let mut opt_names: Vec<Option<String>> = old_names.into_iter().map(Some).collect();
        self.actions = order.iter().map(|&i| opt_actions[i].take().unwrap()).collect();
        self.action_names = order.iter().map(|&i| opt_names[i].take().unwrap()).collect();
        self.tau_action_count = plan.tau_actions.len();
        self.projection_certificate = Some(plan.certificate.into());
        Some(("tau-confluence-prioritization", plan.names))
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

    /// Materialize the model's current action list in `ConfluenceActionInput`
    /// form (preserving exact runtime action order and ground scalar bindings).
    fn confluence_action_inputs(&self) -> Option<Vec<tlx_sema::optimize::ConfluenceActionInput>> {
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

    fn symmetry_cert_next(&self) -> Option<Expr> {
        self.symmetry_cert_next_with(false)
    }

    /// The next-state relation a symmetry certificate covers. `declared`
    /// permits a group installed from the cfg's `SYMMETRY` declaration: the
    /// caller certifies the combined product that includes the declared one
    /// (`augmented_symmetry_certificate`).
    fn symmetry_cert_next_with(&self, declared: bool) -> Option<Expr> {
        let cfg = &self.ip.cfg;
        let confluence_unsupported = self.tau_action_count > 0
            && (declared
                || !self.live.is_empty()
                || self.has_view()
                || self.state_projection
                || self.has_constraints()
                || self.has_action_constraints()
                || !self.action_props.is_empty()
                || !self.init_props.is_empty());
        if (!self.live.is_empty() && (self.state_projection || (self.has_view() && !self.view_retains_all())))
            || (self.has_view() && !self.state_projection && self.tuple_view_vars().is_none())
            || self.ordered_projection.is_some()
            || confluence_unsupported
            || (!declared && (!self.group.is_empty() || cfg.symmetry.is_some()))
            || !self.possible.is_empty()
            || !self.postconditions.is_empty()
            || self.alias.is_some()
            || !self.cfg_constants_allow_symmetry()
        {
            return None;
        }
        let Ok(Behavior::Full { next, .. }) = behavior(&self.ip, cfg) else { return None };
        Some(next)
    }

    /// The maximum nesting of `VIEW` variable-group definitions resolved
    /// before the declared view fails closed.
    const VIEW_GROUP_RESOLUTION_LIMIT: usize = 64;

    /// Flatten the declared cfg `VIEW` when it is exactly an unprimed state
    /// variable or a (possibly nested) tuple of distinct state variables, in
    /// the order the user wrote them. Zero-arity variable-group definitions
    /// (`serverVars == <<pc, log>>`, `View == <<serverVars, logVars>>`) expand
    /// recursively after `.cfg` `Def <- OtherDef` redirects. This is the single
    /// cfg-aware resolver: the certificate emitter is handed the retained list
    /// it returns, so eligibility and emission cannot disagree.
    ///
    /// Any other `VIEW` returns `None`, so automatic symmetry fails closed
    /// while the declared `VIEW` search stays exactly as it was: computed or
    /// primed subexpressions, repeated variables (including across groups),
    /// empty tuples, parameterized or function definitions, builtins, a
    /// definition assigned a `.cfg` value (`serverVars = <<1, 2>>`), and a
    /// definition-reference cycle.
    pub fn tuple_view_vars(&self) -> Option<Vec<VarId>> {
        let mut retained = Vec::new();
        let mut stack = Vec::new();
        self.fold_tuple_view(self.view.as_ref()?, &mut stack, 0, &mut |v| (!retained.contains(&v)).then(|| retained.push(v)), &mut |_| {
            Some(())
        })?;
        (!retained.is_empty()).then_some(retained)
    }

    /// Build the exact [`tlx_value::ScalarsetLayout`] matching the declared cfg `VIEW` expression
    /// structure (preserving nested tuples and single-variable views), using the same
    /// 0-ary pure-definition expansion as [`Self::tuple_view_vars`].
    pub fn view_scalarset_layout(&self, var_layouts: &[tlx_value::ScalarsetLayout]) -> Option<tlx_value::ScalarsetLayout> {
        let mut stack = Vec::new();
        self.fold_tuple_view(
            self.view.as_ref()?,
            &mut stack,
            0,
            &mut |v| Some(var_layouts.get(v.idx()).cloned().unwrap_or(tlx_value::ScalarsetLayout::Plain)),
            &mut |parts| Some(tlx_value::ScalarsetLayout::Tuple(parts.into_boxed_slice()).normalize()),
        )
    }

    /// Single cfg-aware recursive resolver for pure tuple-of-variables `VIEW`
    /// expressions (`ExprKind::Var`, non-empty `ExprKind::Tuple`, and 0-ary
    /// pure variable-group definitions after `.cfg` `Def <- OtherDef`
    /// redirects). Consumers fold leaves and tuples on the fly so distinctness
    /// checks reject immediately on the first repeated variable without
    /// materializing an expanded tree.
    fn fold_tuple_view<T>(
        &self,
        e: &Expr,
        stack: &mut Vec<DefId>,
        depth: usize,
        on_var: &mut impl FnMut(VarId) -> Option<T>,
        on_tuple: &mut impl FnMut(Vec<T>) -> Option<T>,
    ) -> Option<T> {
        if depth > Self::VIEW_GROUP_RESOLUTION_LIMIT {
            return None;
        }
        match &*e.kind {
            ExprKind::Var(v) => (v.idx() < self.ip.prog.vars.len()).then_some(*v).and_then(on_var),
            ExprKind::Tuple(es) => {
                if es.is_empty() {
                    return None;
                }
                let mut items = Vec::with_capacity(es.len());
                for item in es {
                    items.push(self.fold_tuple_view(item, stack, depth + 1, on_var, on_tuple)?);
                }
                on_tuple(items)
            }
            ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                // `name = value` in the cfg replaces the definition with a
                // value; it is not a variable group, before or after redirect.
                if self.ip.has_def_value(*d) {
                    return None;
                }
                let d = self.ip.redirect_def(*d);
                if self.ip.has_def_value(d) || stack.contains(&d) {
                    return None;
                }
                let def = &self.ip.prog.defs[d.idx()];
                if !def.params.is_empty() || def.builtin.is_some() {
                    return None;
                }
                let DefKind::Op(body) = &def.kind else { return None };
                stack.push(d);
                let out = self.fold_tuple_view(body, stack, depth + 1, on_var, on_tuple);
                stack.pop();
                out
            }
            _ => None,
        }
    }

    /// Whether the declared tuple `VIEW` retains every state variable (a
    /// permutation of them), so a plain symmetry certificate covers it: the
    /// view is then a bijection on states and the orbit quotient is unchanged.
    pub fn view_retains_all(&self) -> bool {
        self.tuple_view_vars().is_some_and(|retained| retained.len() == self.ip.prog.vars.len())
    }

    /// Whether the declared `VIEW` is a pure (possibly nested) tuple of
    /// unprimed state variables retaining every state variable at least once
    /// (allowing repeated variables), with no `ordered_projection` or
    /// `has_projected_symmetry`.
    ///
    /// Such a `VIEW` is injective on concrete states and cannot raise an
    /// evaluation error, so under `SYMMETRY` it induces the exact same orbit
    /// quotient as plain symmetry reduction whenever TLC orbit comparison
    /// cannot raise an incomparable-value error.
    pub fn view_is_bijective_tuple(&self) -> bool {
        if self.view.is_none() || self.ordered_projection().is_some() || self.has_projected_symmetry() {
            return false;
        }
        let nvars = self.ip.prog.vars.len();
        if nvars == 0 {
            return false;
        }
        let mut retained = Vec::new();
        let mut stack = Vec::new();
        let ok = self
            .fold_tuple_view(
                self.view.as_ref().unwrap(),
                &mut stack,
                0,
                &mut |v| {
                    if !retained.contains(&v) {
                        retained.push(v);
                    }
                    Some(())
                },
                &mut |_| Some(()),
            )
            .is_some();
        ok && retained.len() == nvars
    }

    /// Canonicalize the declared tuple `VIEW`'s projected value at the
    /// fingerprint boundary after a certified erasure+symmetry group is
    /// installed. The composed certificate's key is exactly the orbit of the
    /// projected value, whereas the plain `VIEW`-with-symmetry fingerprint
    /// picks a whole-state least representative first, which would refine the
    /// certified quotient and can lose counterexample replay.
    pub fn install_view_projection(&mut self) {
        self.view_projection = true;
    }

    /// Certify a disjoint product of full key permutation groups. This does not install it.
    pub fn symmetry_certificate(&self, groups: &[tlx_sema::optimize::SymGroup]) -> Option<SymmetryCertificate> {
        self.symmetry_certificate_with_layout(groups).map(|(cert, _)| cert)
    }

    /// Certify a disjoint product of full key permutation groups, returning the
    /// connected Lean certificate (with its typed [`SymmetryCertKind`]) and
    /// optional per-variable `ScalarsetLayout`s (present whenever any group has
    /// `SymGroupKind::Int`).
    pub fn symmetry_certificate_with_layout(
        &self,
        groups: &[tlx_sema::optimize::SymGroup],
    ) -> Option<(SymmetryCertificate, Option<Vec<tlx_value::ScalarsetLayout>>)> {
        let has_int = groups.iter().any(|g| g.kind == tlx_sema::optimize::SymGroupKind::Int);
        let next = self.symmetry_cert_next()?;
        let cfg = &self.ip.cfg;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);
        if self.tau_action_count > 0 {
            if has_int {
                return None;
            }
            let inputs = self.confluence_action_inputs()?;
            let cert = tlx_sema::optimize::confluence_symmetry_certificate(
                &self.ip.prog,
                cfg,
                &self.init,
                &next,
                &inputs,
                self.tau_action_count,
                spec,
                groups,
                Some(&oracle),
            )?;
            return Some((SymmetryCertificate::new(SymmetryCertKind::Safety, cert), None));
        }
        if !self.live.is_empty() {
            let reified = self.live.reify_temporal(&self.ip)?;
            let mut fair_buf = Vec::new();
            let temporal = reified.as_temporal_spec(&mut fair_buf);
            let certified = tlx_sema::optimize::temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                &self.ip.prog,
                cfg,
                &self.init,
                &next,
                spec,
                temporal,
                groups,
                Some(&oracle),
            )?;
            return Some((
                SymmetryCertificate::new(SymmetryCertKind::Temporal, certified.certificate),
                convert_var_layouts(certified.var_layouts),
            ));
        }
        if self.state_projection {
            if has_int {
                return None;
            }
            let cert = tlx_sema::optimize::symmetry_projection_certificate_with_typed_groups(
                &self.ip.prog,
                cfg,
                &self.init,
                &next,
                spec,
                groups,
                self.view.as_ref()?,
            )?;
            Some((SymmetryCertificate::new(SymmetryCertKind::Safety, cert), None))
        } else if let Some(retained) = self.tuple_view_vars() {
            // A declared tuple `VIEW`: a full-retention view is a bijection on
            // states (plain symmetry certificate); an omitting view composes
            // certified erasure with the orbit quotient over the exact
            // retained tuple (fail closed for `Int` groups when omitting vars).
            if has_int && retained.len() < self.ip.prog.vars.len() {
                return None;
            }
            if has_int {
                let certified = tlx_sema::optimize::symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                    &self.ip.prog,
                    cfg,
                    &self.init,
                    &next,
                    spec,
                    groups,
                    Some(&oracle),
                )?;
                return Some((
                    SymmetryCertificate::new(SymmetryCertKind::Safety, certified.certificate),
                    convert_var_layouts(certified.var_layouts),
                ));
            }
            let span = self.view.as_ref()?.span;
            let cert = tlx_sema::optimize::symmetry_view_certificate_with_typed_groups(
                &self.ip.prog,
                cfg,
                &self.init,
                &next,
                spec,
                groups,
                &retained,
                span,
            )?;
            Some((SymmetryCertificate::new(SymmetryCertKind::Safety, cert), None))
        } else {
            let certified = tlx_sema::optimize::symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                &self.ip.prog,
                cfg,
                &self.init,
                &next,
                spec,
                groups,
                Some(&oracle),
            )?;
            Some((SymmetryCertificate::new(SymmetryCertKind::Safety, certified.certificate), convert_var_layouts(certified.var_layouts)))
        }
    }

    /// Certify a constant-stabilizing permutation subgroup (`SubgroupSymCertificate.lean`).
    /// Only applies when no state projection or omitting `VIEW` is installed (a
    /// full-retention tuple `VIEW` is a bijection on states and stays eligible).
    /// This does not install the subgroup.
    pub fn subgroup_symmetry_certificate(&self, subgroup: &tlx_sema::optimize::SymSubgroup) -> Option<SymmetryCertificate> {
        self.subgroup_symmetry_certificate_with_layout(subgroup).map(|(cert, _)| cert)
    }

    /// Like [`Self::subgroup_symmetry_certificate`], also returning certified
    /// per-variable `ScalarsetLayout`s whenever any sort has `SymGroupKind::Int`.
    pub fn subgroup_symmetry_certificate_with_layout(
        &self,
        subgroup: &tlx_sema::optimize::SymSubgroup,
    ) -> Option<(SymmetryCertificate, Option<Vec<tlx_value::ScalarsetLayout>>)> {
        if self.state_projection || (self.has_view() && !self.view_retains_all()) {
            return None;
        }
        let next = self.symmetry_cert_next()?;
        let cfg = &self.ip.cfg;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);
        if self.tau_action_count > 0 {
            let inputs = self.confluence_action_inputs()?;
            let cert = tlx_sema::optimize::confluence_subgroup_symmetry_certificate(
                &self.ip.prog,
                cfg,
                &self.init,
                &next,
                &inputs,
                self.tau_action_count,
                spec,
                subgroup,
                Some(&oracle),
            )?;
            return Some((SymmetryCertificate::new(SymmetryCertKind::Safety, cert), None));
        }
        let (kind, certified) = if !self.live.is_empty() {
            let reified = self.live.reify_temporal(&self.ip)?;
            let mut fair_buf = Vec::new();
            let temporal = reified.as_temporal_spec(&mut fair_buf);
            let c = tlx_sema::optimize::temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(
                &self.ip.prog,
                cfg,
                &self.init,
                &next,
                spec,
                temporal,
                subgroup,
                Some(&oracle),
            )?;
            (SymmetryCertKind::TemporalSubgroup, c)
        } else {
            let c = tlx_sema::optimize::subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(
                &self.ip.prog,
                cfg,
                &self.init,
                &next,
                spec,
                subgroup,
                Some(&oracle),
            )?;
            (SymmetryCertKind::Safety, c)
        };
        Some((SymmetryCertificate::new(kind, certified.certificate), convert_var_layouts(certified.var_layouts)))
    }

    /// Certify `combined` — the declared `.cfg` `SYMMETRY` factors plus extra
    /// disjoint full symmetric groups — as one connected product. Fails closed
    /// unless the declared group factors into full symmetric groups and every
    /// one of those factors appears verbatim in `combined`, so the certificate
    /// covers the group actually installed. This does not install it.
    pub fn augmented_symmetry_certificate(&self, combined: &[tlx_sema::optimize::SymGroup]) -> Option<SymmetryCertificate> {
        if self.state_projection || (self.has_view() && !self.view_retains_all()) || self.ip.cfg.symmetry.is_none() {
            return None;
        }
        let declared: Vec<tlx_sema::optimize::SymGroup> =
            self.symmetry_factors()?.into_iter().map(super::autosym::sym_group_from_atoms).collect::<Option<_>>()?;
        if !declared.iter().all(|factor| combined.contains(factor)) {
            return None;
        }
        let next = self.symmetry_cert_next_with(true)?;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);
        if !self.live.is_empty() {
            let reified = self.live.reify_temporal(&self.ip)?;
            let mut fair_buf = Vec::new();
            let temporal = reified.as_temporal_spec(&mut fair_buf);
            return tlx_sema::optimize::temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                &self.ip.prog,
                &self.ip.cfg,
                &self.init,
                &next,
                spec,
                temporal,
                combined,
                Some(&oracle),
            )
            .map(|c| SymmetryCertificate::new(SymmetryCertKind::Temporal, c.certificate));
        }
        tlx_sema::optimize::symmetry_certificate_with_typed_groups_and_layout_with_oracle(
            &self.ip.prog,
            &self.ip.cfg,
            &self.init,
            &next,
            spec,
            combined,
            Some(&oracle),
        )
        .map(|c| SymmetryCertificate::new(SymmetryCertKind::Safety, c.certificate))
    }

    /// Certify a disjoint product of full key permutation groups via the
    /// choice-symmetry certificate (`ChooseSymCertificate`), which proves
    /// `Init` equivariance as well as `CHOOSE` invariance. This does not install it.
    pub fn choose_symmetry_certificate(&self, groups: &[tlx_sema::optimize::SymGroup]) -> Option<SymmetryCertificate> {
        if !self.live.is_empty() || self.state_projection || self.tau_action_count > 0 {
            return None;
        }
        // Choice symmetry has no erasure counterpart, so a declared `VIEW` that
        // omits a variable cannot use it; a full-retention tuple view is a
        // bijection on states and the plain certificate still covers it.
        if self.has_view() && !self.view_retains_all() {
            return None;
        }
        let next = self.symmetry_cert_next()?;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        tlx_sema::optimize::choose_symmetry_certificate_with_typed_groups(&self.ip.prog, &self.ip.cfg, &self.init, &next, spec, groups)
            .map(|lean| SymmetryCertificate::new(SymmetryCertKind::Safety, lean))
    }

    /// Retain the proof of the automatic group actually installed by the caller.
    pub fn record_symmetry_certificate(&mut self, certificate: SymmetryCertificate) {
        let temporal = !self.live.is_empty() && certificate.kind.is_temporal();
        self.symmetry_cert_kind = Some(certificate.kind);
        if temporal {
            self.warnings.retain(|w| w.kind != super::WarningKind::LivenessSymmetry);
        }
        self.projection_certificate = Some(certificate.lean.into());
    }

    /// The accepted pass's generated proof; generation never invokes Lean.
    pub fn projection_certificate(&self) -> Option<&str> {
        self.projection_certificate.as_deref()
    }

    pub fn mathematical_counter_arithmetic(&self) -> bool {
        self.mathematical_counter_arithmetic
    }

    pub fn ordered_projection(&self) -> Option<&tlx_sema::optimize::OrderedPlan> {
        self.ordered_projection.as_deref()
    }

    pub(super) fn projected_value(&self, view: &Expr, values: &[Value], level: u32) -> EResult<Value> {
        if let Some(plan) = &self.ordered_projection {
            super::ordered::project(plan, values)
        } else if let Some(parts) = tuple_var_values(view, values) {
            Ok(Value::tuple(parts))
        } else {
            Ok(self.ip.eval(view, &Env::default(), &Ctx::state(values, level))?.normalize()?)
        }
    }

    /// An automatically certified projection, distinct from a declared VIEW.
    pub fn has_automatic_projection(&self) -> bool {
        self.state_projection
    }

    pub fn has_projected_symmetry(&self) -> bool {
        (self.state_projection || self.view_projection) && !self.group.is_empty()
    }

    /// Canonicalize the projected value, so forgotten fields cannot decide
    /// which permutation represents its orbit. Internal sentinels may have
    /// different types from retained values; use the total structural order.
    pub(super) fn projected_orbit(&self, projected: Value) -> EResult<Value> {
        let Some(p) = self.group.least_total_perm(&projected)? else {
            return Ok(projected);
        };
        Ok(p.apply(&projected)?.unwrap_or(projected))
    }

    /// Fast fingerprint for projected symmetry when `view` is a pure tuple of
    /// retained state variables: compares permutations in-place via
    /// `Group::least_perm` (building only the winning permutation's image) and
    /// falls back to `projected_orbit` if TLC comparison encounters mixed types.
    pub(super) fn projected_orbit_fp(&self, view: &Expr, vals: &[Value], level: u32) -> EResult<u64> {
        if self.ordered_projection.is_none() {
            if let Some(retained) = tuple_var_values(view, vals).filter(|v| !v.is_empty()) {
                let order: Vec<usize> = (0..retained.len()).collect();
                if let Ok(opt_p) = self.group.least_perm(&mut super::symmetry::StateVals::Given(&retained), &order) {
                    let mut fps = Vec::with_capacity(retained.len());
                    match opt_p {
                        None => {
                            for v in &retained {
                                fps.push(tlx_value::fingerprint::fingerprint(v)?);
                            }
                        }
                        Some(perm) => {
                            for v in &retained {
                                let fp = match perm.apply(v)? {
                                    Some(img) => tlx_value::fingerprint::fingerprint(&img)?,
                                    None => tlx_value::fingerprint::fingerprint(v)?,
                                };
                                fps.push(fp);
                            }
                        }
                    }
                    return super::symmetry::combine_fps(&fps);
                }
            }
        }
        let projected = self.projected_value(view, vals, level)?;
        let canonical = self.projected_orbit(projected)?;
        Ok(tlx_value::fingerprint::fingerprint(&canonical)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Interp;
    use tlx_sema::Program;

    const AGE: &str = r#"---- MODULE Age ----
EXTENDS Naturals, Sequences
VARIABLE clock, records, h
Empty == [status |-> "empty", payload |-> ""]
Init == /\ clock = 0 /\ records = [k \in {1} |-> Empty] /\ h = <<>>
Tick == /\ clock' = clock + 1 /\ UNCHANGED <<records, h>>
Put == /\ records' = [records EXCEPT ![1] = [created |-> clock, payload |-> "x"]]
       /\ h' = Append(h, "put") /\ UNCHANGED clock
Drop == /\ records[1] # Empty /\ records[1].created + 2 <= clock
        /\ records' = [records EXCEPT ![1] = Empty]
        /\ h' = Append(h, "drop") /\ UNCHANGED clock
Next == Tick \/ Put \/ Drop
Inv == /\ clock \in Nat /\ records \in [{1} -> [created: Nat, payload: {"x"}] \cup {Empty}]
       /\ h \in Seq({"put", "drop"})
====
"#;

    #[test]
    fn age_installs_a_connected_composition_certificate() {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let dir = tlx_testkit::TempDir::with_spec("age-eval", AGE, cfg);
        let p = Program::load(&dir.join("Age.tla"), &[]).unwrap();
        let ip = Interp::new(p, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        let mut m = InterpModel::new(ip).unwrap();
        let (rule, _) = m.project_state().unwrap();
        assert_eq!(rule, "relative-age-projection");
        assert!(m.projection_certificate().unwrap().contains("GeneratedAgeHistory"));
    }

    const DECLARED: &str = r#"---- MODULE Declared ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS TxId, Key
VARIABLES tx, key
Init == tx = [t \in TxId |-> 0] /\ key = [k \in Key |-> 0]
Next == \/ \E t \in TxId : tx[t] < 1 /\ tx' = [tx EXCEPT ![t] = 1] /\ UNCHANGED key
        \/ \E k \in Key : key[k] < 1 /\ key' = [key EXCEPT ![k] = 1] /\ UNCHANGED tx
Inv == \A t \in TxId : tx[t] <= 1 /\ \A k \in Key : key[k] <= 1
Syn == Permutations(TxId)
====
"#;

    #[test]
    fn an_augmented_certificate_must_cover_the_declared_factors() {
        let cfg =
            "CONSTANTS\n  TxId = {t1, t2}\n  Key = {k1, k2}\nSYMMETRY Syn\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec("declared-augment", DECLARED, cfg);
        let p = Program::load(&dir.join("Declared.tla"), &[]).unwrap();
        let ip = Interp::new(p, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        let m = InterpModel::new(ip).unwrap();
        let declared: Vec<tlx_sema::optimize::SymGroup> = m
            .symmetry_factors()
            .expect("the declared group factors")
            .into_iter()
            .filter_map(crate::model::autosym::sym_group_from_atoms)
            .collect();
        assert_eq!(declared.len(), 1);
        assert_eq!(declared[0].keys.len(), 2);
        let mut combined = declared.clone();
        combined.push(tlx_sema::optimize::SymGroup::model(vec!["k1".to_owned(), "k2".to_owned()]));
        assert!(m.augmented_symmetry_certificate(&combined).is_some());
        // The certificate must cover every declared factor: dropping one is refused.
        assert!(m.augmented_symmetry_certificate(&combined[1..]).is_none());
        // Without a declared SYMMETRY the certificate is refused outright.
        let plain = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS TxId = {t1, t2} Key = {k1, k2}\n";
        let p = Program::load(&dir.join("Declared.tla"), &[]).unwrap();
        let ip = Interp::new(p, tlx_front::cfg::parse_cfg(plain).unwrap()).unwrap();
        assert!(InterpModel::new(ip).unwrap().augmented_symmetry_certificate(&combined[1..]).is_none());
    }

    const NESTED_VIEW: &str = r#"---- MODULE NestedView ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANT Proc
VARIABLES pc, phase, ghost
serverVars == <<pc>>
logVars == <<phase>>
ghostVars == <<ghost>>
Init == pc = [p \in Proc |-> 0] /\ phase = FALSE /\ ghost = FALSE
Next == UNCHANGED <<pc, phase, ghost>>
Inv == TRUE
View == <<logVars, serverVars>>
====
"#;

    fn nested_view_model(cfg: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::with_spec("nested-view", NESTED_VIEW, cfg);
        let program = Program::load(&dir.join("NestedView.tla"), &[]).unwrap();
        let ip = Interp::new(program, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        InterpModel::new(ip).unwrap()
    }

    #[test]
    fn declared_view_group_definitions_resolve_recursively_and_fail_closed() {
        let cfg = "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nVIEW View\n";
        // `<<logVars, serverVars>>` expands to `<<phase, pc>>` in that order.
        assert_eq!(nested_view_model(cfg).tuple_view_vars(), Some(vec![VarId(1), VarId(0)]));
        // A `.cfg` value assignment replaces the group with a value.
        let value = "CONSTANT Proc = {p1, p2}\nCONSTANT serverVars = <<1, 2>>\nINIT Init\nNEXT Next\nVIEW View\n";
        assert!(nested_view_model(value).tuple_view_vars().is_none());
        // A `.cfg` `Def <- OtherDef` redirect is followed to the replacement group.
        let redirect = "CONSTANT Proc = {p1, p2}\nCONSTANT serverVars <- ghostVars\nINIT Init\nNEXT Next\nVIEW View\n";
        assert_eq!(nested_view_model(redirect).tuple_view_vars(), Some(vec![VarId(1), VarId(2)]));
    }

    #[test]
    fn shared_subgroup_view_rejects_duplicate_early_without_tree_blowup() {
        // 28 levels of doubling shared definitions (`2^28` leaves if fully
        // expanded) sit comfortably inside `VIEW_GROUP_RESOLUTION_LIMIT` (64).
        // First verify the same nesting depth without duplicates is accepted,
        // then verify `tuple_view_vars` rejects the doubling DAG immediately at
        // the first repeated variable rather than materializing an expanded tree.
        let mut defs = String::from("h0 == <<pc>>\ng0 == <<pc>>\n");
        for i in 1..=28 {
            defs.push_str(&format!("h{i} == <<h{}>>\n", i - 1));
            defs.push_str(&format!("g{i} == <<g{}, g{}>>\n", i - 1, i - 1));
        }
        let spec = format!(
            "---- MODULE SharedView ----\nVARIABLE pc\n{defs}Init == pc = 0\nNext == UNCHANGED pc\nViewOk == h28\nViewDup == g28\n====\n"
        );
        let dir = tlx_testkit::TempDir::new("shared-view-dag");
        let path = dir.write("SharedView.tla", &spec);
        let ok_cfg = "INIT Init\nNEXT Next\nVIEW ViewOk\n";
        let ok_prog = Program::load(&path, &[]).unwrap();
        let ok_model = InterpModel::new(Interp::new(ok_prog, tlx_front::cfg::parse_cfg(ok_cfg).unwrap()).unwrap()).unwrap();
        assert_eq!(ok_model.tuple_view_vars(), Some(vec![VarId(0)]));

        let dup_cfg = "INIT Init\nNEXT Next\nVIEW ViewDup\n";
        let dup_prog = Program::load(&path, &[]).unwrap();
        let dup_model = InterpModel::new(Interp::new(dup_prog, tlx_front::cfg::parse_cfg(dup_cfg).unwrap()).unwrap()).unwrap();
        assert_eq!(dup_model.tuple_view_vars(), None);
    }

    #[test]
    fn representative_order_reflects_certified_reductions_and_compatibility() {
        use tlx_runtime::Model;

        // 1. Plain model without VIEW or SYMMETRY never needs Order.
        let plain_cfg = "CONSTANTS\n  TxId = {t1, t2}\n  Key = {k1, k2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec("rep-order-decl", DECLARED, plain_cfg);
        let load = |cfg: &str| {
            let p = Program::load(&dir.join("Declared.tla"), &[]).unwrap();
            let ip = Interp::new(p, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
            InterpModel::new(ip).unwrap()
        };
        let plain = load(plain_cfg);
        assert!(!plain.coarse_fingerprint());
        assert!(!plain.representative_order());

        // 2. Uncertified declared .cfg SYMMETRY retains Order.
        let sym_cfg =
            "CONSTANTS\n  TxId = {t1, t2}\n  Key = {k1, k2}\nSYMMETRY Syn\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let mut decl_sym = load(sym_cfg);
        assert!(decl_sym.coarse_fingerprint());
        assert!(decl_sym.representative_order());

        // 3. Certified superset augmentation of declared .cfg SYMMETRY skips Order,
        //    unless compatibility mode (`-tlc`) is set.
        let mv = |s: &str| tlx_value::SymAtom::Model(tlx_value::Sym::new(s));
        let factors: Vec<Vec<tlx_value::SymAtom>> = vec![vec![mv("t1"), mv("t2")], vec![mv("k1"), mv("k2")]];
        let groups: Vec<tlx_sema::optimize::SymGroup> =
            factors.iter().map(|f| crate::model::autosym::sym_group_from_atoms(f).unwrap()).collect();
        let cert = decl_sym.augmented_symmetry_certificate(&groups).expect("certified superset");
        decl_sym.install_augmented_symmetry(factors, Vec::new(), cert).unwrap();
        assert!(decl_sym.coarse_fingerprint());
        assert!(!decl_sym.representative_order());
        decl_sym.compatibility = true;
        assert!(decl_sym.representative_order());

        // 4. Certified automatic symmetry skips Order; uncertified `apply_symmetry`
        //    (without a recorded certificate) retains Order.
        let mut auto_sym = load(plain_cfg);
        let sym_groups = vec![tlx_sema::optimize::SymGroup::model(vec!["t1".to_owned(), "t2".to_owned()])];
        let sym_cert = auto_sym.symmetry_certificate(&sym_groups).expect("certified autosym");
        let swap = std::collections::HashMap::from([
            (mv("t1"), Value::ModelValue(tlx_value::Sym::new("t2"))),
            (mv("t2"), Value::ModelValue(tlx_value::Sym::new("t1"))),
        ]);
        auto_sym.apply_symmetry(vec![swap.clone()]).unwrap();
        assert!(auto_sym.representative_order(), "apply_symmetry without certificate must stay conservative");
        auto_sym.record_symmetry_certificate(sym_cert);
        assert!(!auto_sym.representative_order());
        auto_sym.compatibility = true;
        assert!(auto_sym.representative_order());

        // 5. Certified -optimize projection skips Order; calling apply_symmetry
        //    clears the projection-only certificate until a composed cert is recorded.
        let age_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let age_dir = tlx_testkit::TempDir::with_spec("rep-order-age", AGE, age_cfg);
        let p = Program::load(&age_dir.join("Age.tla"), &[]).unwrap();
        let ip = Interp::new(p, tlx_front::cfg::parse_cfg(age_cfg).unwrap()).unwrap();
        let mut age = InterpModel::new(ip).unwrap();
        assert!(age.project_state().is_some());
        assert!(age.coarse_fingerprint());
        assert!(!age.representative_order());
        age.compatibility = true;
        assert!(age.representative_order());
        age.compatibility = false;
        age.apply_symmetry(vec![swap]).unwrap();
        assert!(age.representative_order(), "stale projection cert must be cleared by apply_symmetry");

        // 6. Declared omitting & bijective tuple VIEWs: uncertified retains Order;
        //    certified composition skips Order unless compatibility is set.
        let view_omit_cfg = "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nVIEW View\n";
        let mut omit_view = nested_view_model(view_omit_cfg);
        assert!(omit_view.representative_order());
        let p_swap = std::collections::HashMap::from([
            (mv("p1"), Value::ModelValue(tlx_value::Sym::new("p2"))),
            (mv("p2"), Value::ModelValue(tlx_value::Sym::new("p1"))),
        ]);
        let p_groups = vec![tlx_sema::optimize::SymGroup::model(vec!["p1".to_owned(), "p2".to_owned()])];
        let omit_cert = omit_view.symmetry_certificate(&p_groups).expect("certified erased+sym view");
        omit_view.apply_symmetry(vec![p_swap.clone()]).unwrap();
        omit_view.install_view_projection();
        omit_view.record_symmetry_certificate(omit_cert);
        assert!(!omit_view.representative_order());
        omit_view.compatibility = true;
        assert!(omit_view.representative_order());

        let bij_spec = NESTED_VIEW.replace("View == <<logVars, serverVars>>", "View == <<logVars, serverVars, ghostVars>>");
        let bij_dir = tlx_testkit::TempDir::with_spec("rep-order-bij", &bij_spec, view_omit_cfg);
        let bij_prog = Program::load(&bij_dir.join("NestedView.tla"), &[]).unwrap();
        let mut bij_view = InterpModel::new(Interp::new(bij_prog, tlx_front::cfg::parse_cfg(view_omit_cfg).unwrap()).unwrap()).unwrap();
        assert!(bij_view.view_retains_all());
        assert!(bij_view.representative_order(), "uncertified bijective VIEW must retain Order");
        let bij_cert = bij_view.symmetry_certificate(&p_groups).expect("certified bijective view+sym");
        bij_view.apply_symmetry(vec![p_swap]).unwrap();
        bij_view.record_symmetry_certificate(bij_cert);
        assert!(!bij_view.representative_order());
        bij_view.compatibility = true;
        assert!(bij_view.representative_order());

        // 7. Computed (non-tuple) VIEW always retains Order even if a certificate
        //    string were manually attached.
        let comp_spec = NESTED_VIEW.replace("View == <<logVars, serverVars>>", "View == IF phase THEN 1 ELSE 0");
        let comp_dir = tlx_testkit::TempDir::with_spec("rep-order-comp", &comp_spec, view_omit_cfg);
        let comp_prog = Program::load(&comp_dir.join("NestedView.tla"), &[]).unwrap();
        let mut comp_view = InterpModel::new(Interp::new(comp_prog, tlx_front::cfg::parse_cfg(view_omit_cfg).unwrap()).unwrap()).unwrap();
        comp_view.record_symmetry_certificate(SymmetryCertificate::new(SymmetryCertKind::Safety, "-- synthetic".into()));
        assert!(comp_view.representative_order());
    }

    #[test]
    fn temporal_symmetry_controls_recorded_edges_and_representative_order() {
        use crate::model::WarningKind;
        use tlx_runtime::Model;

        const LIVE_SPEC: &str = r#"---- MODULE TempSymUnit ----
EXTENDS TLC, Naturals
CONSTANT Proc
VARIABLE pc
Init == pc = [p \in Proc |-> 0]
Step == \E p \in Proc : pc[p] = 0 /\ pc' = [pc EXCEPT ![p] = 1]
Next == Step \/ UNCHANGED pc
Spec == Init /\ [][Next]_pc /\ WF_pc(Step)
Live == <>(\E p \in Proc : pc[p] = 1)
Sym == Permutations(Proc)
====
"#;
        let plain_cfg = "CONSTANT Proc = {p1, p2}\nSPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
        let sym_cfg = "CONSTANT Proc = {p1, p2}\nSYMMETRY Sym\nSPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec("temp-sym-unit", LIVE_SPEC, plain_cfg);
        let load = |cfg: &str| {
            let p = Program::load(&dir.join("TempSymUnit.tla"), &[]).unwrap();
            let ip = Interp::new(p, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
            InterpModel::new(ip).unwrap()
        };

        // 1. Plain temporal model records live edges and needs no representative order.
        let plain = load(plain_cfg);
        assert!(plain.records_live_edges());
        assert!(!plain.representative_order());
        assert!(!plain.liveness_input().concrete);
        assert!(!plain.has_certified_temporal_symmetry());

        // 2. Uncertified .cfg SYMMETRY disables recorded edges and retains Order + warning.
        let decl_sym = load(sym_cfg);
        assert!(!decl_sym.records_live_edges());
        assert!(decl_sym.representative_order());
        assert!(decl_sym.liveness_input().concrete);
        assert!(decl_sym.warnings.iter().any(|w| w.kind == WarningKind::LivenessSymmetry));

        // 3. Certified temporal symmetry enables recorded edges, clears Order and
        //    `LivenessSymmetry`, clears compiled action_masks/next_steps, and survives `with_fp_mode`.
        let mut m = load(plain_cfg);
        let groups = vec![tlx_sema::optimize::SymGroup::model(vec!["p1".to_owned(), "p2".to_owned()])];
        let cert = m.symmetry_certificate(&groups).expect("certified temporal symmetry");
        assert_eq!(cert.kind, SymmetryCertKind::Temporal);
        assert!(cert.contains("GeneratedTemporalSymmetry"), "{}", cert.lean);
        let mv = |s: &str| tlx_value::SymAtom::Model(tlx_value::Sym::new(s));
        let swap = std::collections::HashMap::from([
            (mv("p1"), Value::ModelValue(tlx_value::Sym::new("p2"))),
            (mv("p2"), Value::ModelValue(tlx_value::Sym::new("p1"))),
        ]);
        m.apply_symmetry(vec![swap]).unwrap();
        assert!(m.live.action_masks.is_none());
        assert!(m.live.next_steps.is_empty());
        assert!(!m.records_live_edges(), "uncertified symmetry must stay conservative");
        assert!(m.representative_order());

        m.record_symmetry_certificate(cert);
        assert!(m.has_certified_temporal_symmetry());
        assert!(m.records_live_edges());
        assert!(!m.representative_order());
        assert!(!m.liveness_input().concrete);
        assert!(!m.warnings.iter().any(|w| w.kind == WarningKind::LivenessSymmetry));

        // `with_fp_mode(FpMode::Plain)` preserves `certified_temporal_symmetry`.
        let plain_fp = m.with_fp_mode(FpMode::Plain);
        assert!(plain_fp.has_certified_temporal_symmetry());

        // Compatibility mode (`-tlc`) restores concrete TLC checking and representative order.
        m.compatibility = true;
        assert!(!m.records_live_edges());
        assert!(m.representative_order());
        assert!(m.liveness_input().concrete);
    }

    #[test]
    #[ignore = "requires the local external pragmatic corpus; analysis only"]
    fn external_cleaner_age_filter_has_a_connected_certificate() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../third_party/external/pragmatic/database-blob/storage-cleaner-improved/storagecleanerimproved.tla");
        let cfg = "SPECIFICATION Spec\nCONSTANTS SERVERS = {s1} CLEANERS = {c1}\n\
            METADATAS = {m1} USERIDS = {u1} IMAGES = {i1} UUIDS = {ui1}\nINVARIANTS TypeOk ConsistentReads\n";
        let ip = Interp::new(Program::load(&path, &[]).unwrap(), tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        let mut model = InterpModel::new(ip).unwrap();
        // CleanerStartGetBlobKeys stores a set filtered by timestamp age.
        // Its predicate and selected keys are explicit in the certificate.
        let (rule, _) = model.project_state().expect("certified relative-age filtering");
        assert_eq!(rule, "relative-age-projection");
        assert!(model.projection_certificate().unwrap().contains("Test.select"));
        assert!(model.projection_certificate().unwrap().contains("GeneratedAgeHistory"));
    }
}
