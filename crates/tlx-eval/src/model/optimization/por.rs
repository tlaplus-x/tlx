//! Certified guard-based NES/NDS stubborn-set and multi-arrival BFS sleep-set
//! partial-order reduction (`StubbornPorCertificate.lean`) synthesis, bounded
//! reduction probing, and runtime action selection on [`InterpModel`].

use std::collections::HashSet;
use std::sync::Arc;
use std::time::{Duration, Instant};

use tlx_runtime::{ModelError, PorSelection};
use tlx_sema::optimize::{synthesize_por_plan, PorCmpOp, PorGuardAtom, PorGuardPred, PorPlan, PorSlotStep, MAX_POR_ACTIONS};
use tlx_value::{eval_value_guard, GuardCmpOp, GuardLeafPredicate, GuardStep, Sym, Value};

use super::confluence::actions_to_inputs;
use super::const_oracle::InterpConstOracle;
use super::sweepline::cfg_to_value;
use super::{AppliedReductionStage, SymmetryCertificate};
use crate::enumerate::Action;
use crate::model::probe::{self, Admit, BfsVisitor, Visit};
use crate::model::{behavior, Behavior, FpMode, InterpModel, State};

const POR_PROBE_MAX_STATES: usize = 1024;
const POR_PROBE_MAX_TIME: Duration = Duration::from_millis(20);

/// Pre-interned runtime form of one [`PorGuardAtom`], avoiding repeated string
/// interning and `CfgValue -> Value` conversion on the hot BFS path.
#[derive(Clone, Debug)]
struct CompiledPorGuard {
    var: usize,
    path: Vec<GuardStep>,
    pred: GuardLeafPredicate,
}

impl CompiledPorGuard {
    fn compile(atom: &PorGuardAtom, type_field: Sym) -> Option<Self> {
        let mut path = Vec::with_capacity(atom.path.len());
        for step in &atom.path {
            match step {
                PorSlotStep::Index(k) => path.push(GuardStep::Index(cfg_to_value(k)?)),
                PorSlotStep::Field(f) => path.push(GuardStep::Field(Sym::new(f))),
            }
        }
        let pred = match &atom.pred {
            PorGuardPred::InAtoms(vs) => {
                let vals: Vec<Value> = vs.iter().map(cfg_to_value).collect::<Option<_>>()?;
                GuardLeafPredicate::InAtoms(vals)
            }
            PorGuardPred::NeAtom(v) => GuardLeafPredicate::NeAtom(cfg_to_value(v)?),
            PorGuardPred::IntCmp { op, bound } => GuardLeafPredicate::IntCmp {
                op: match op {
                    PorCmpOp::Lt => GuardCmpOp::Lt,
                    PorCmpOp::Le => GuardCmpOp::Le,
                    PorCmpOp::Gt => GuardCmpOp::Gt,
                    PorCmpOp::Ge => GuardCmpOp::Ge,
                    PorCmpOp::Eq => GuardCmpOp::Eq,
                    PorCmpOp::Neq => GuardCmpOp::Neq,
                },
                bound: *bound,
            },
            PorGuardPred::SetNonEmpty => GuardLeafPredicate::SetNonEmpty,
            PorGuardPred::SetHasRecordTag(tag) => GuardLeafPredicate::SetHasRecordTag { type_field, tag: cfg_to_value(tag)? },
        };
        Some(Self { var: atom.var.idx(), path, pred })
    }
}

/// Runtime POR plan shared by [`InterpModel`] and compiled execution
/// (`EncModel`), owning lowered guard atoms, NES/interference stubborn-set
/// closure, and independence masks (`ARCH-02`, `CODE-08`).
#[derive(Clone, Debug)]
pub struct EvalPorPlan {
    raw: PorPlan,
    action_guards: Vec<Vec<CompiledPorGuard>>,
    sleep_coarse_safe: bool,
    stubborn_enabled: bool,
    full_mask: u64,
}

impl EvalPorPlan {
    pub(super) fn from_plan(plan: PorPlan, sleep_coarse_safe: bool) -> Option<Self> {
        let n_acts = plan.action_guards.len();
        if !(2..=MAX_POR_ACTIONS).contains(&n_acts) {
            return None;
        }
        let type_field = Sym::new("type");
        let mut action_guards = Vec::with_capacity(n_acts);
        for guards in &plan.action_guards {
            let mut compiled = Vec::with_capacity(guards.len());
            for g in guards {
                compiled.push(CompiledPorGuard::compile(g, type_field)?);
            }
            action_guards.push(compiled);
        }
        let full_mask = if n_acts >= 64 { u64::MAX } else { (1u64 << n_acts) - 1 };
        let stubborn_enabled = plan.has_stubborn;
        Some(Self { raw: plan, action_guards, sleep_coarse_safe, stubborn_enabled, full_mask })
    }

    pub(crate) fn disable_stubborn(&mut self) {
        self.stubborn_enabled = false;
    }

    pub fn raw(&self) -> &PorPlan {
        &self.raw
    }

    #[inline]
    pub fn independent_with(&self, action: u32) -> u64 {
        self.raw.independent_masks.get(action as usize).copied().unwrap_or(0)
    }

    #[inline]
    pub fn sleep_coarse_safe(&self) -> bool {
        self.sleep_coarse_safe
    }

    /// Compute a certified stubborn-set selection using `eval_var` to evaluate
    /// each action's compiled guard atoms on the current state.
    ///
    /// Matches `StubbornPorCertificate.lean`'s `ValidStubbornSet` predicate:
    /// for each action `x` in the candidate closure `T`:
    /// - if some extracted guard `g` of `x` evaluates to `false`, add `nes[x][g]`
    ///   (provably disabled actions require no invisibility check),
    /// - otherwise `x` is potentially enabled: require `invisible(x)` (else
    ///   abort this seed) and add `interference[x]`.
    pub fn select_actions_with(&self, mut eval_var: impl FnMut(usize, &[GuardStep], &GuardLeafPredicate) -> bool) -> PorSelection {
        if !self.stubborn_enabled {
            return PorSelection { stubborn_mask: self.full_mask, requires_cycle_proviso: false };
        }
        let n_acts = self.action_guards.len();
        let mut falsified_nes = [None::<u64>; MAX_POR_ACTIONS];
        let mut pot_enabled = 0u64;

        for (a, slot) in falsified_nes.iter_mut().enumerate().take(n_acts) {
            let mut best_nes: Option<u64> = None;
            for (g_idx, guard) in self.action_guards[a].iter().enumerate() {
                if !eval_var(guard.var, &guard.path, &guard.pred) {
                    let nes = self.raw.nes_masks[a][g_idx];
                    if best_nes.is_none_or(|prev| nes.count_ones() < prev.count_ones()) {
                        best_nes = Some(nes);
                    }
                }
            }
            if let Some(nes) = best_nes {
                *slot = Some(nes);
            } else {
                pot_enabled |= 1u64 << a;
            }
        }

        let mut seeds = pot_enabled & self.raw.invisible_mask;
        let mut best_mask: Option<u64> = None;
        let mut best_size = u32::MAX;

        while seeds != 0 {
            let c = seeds.trailing_zeros() as usize;
            seeds &= seeds - 1;
            let mut t = 1u64 << c;
            let mut work = t;
            let mut valid = true;

            while work != 0 {
                let x = work.trailing_zeros() as usize;
                work &= work - 1;
                let add = if let Some(nes) = falsified_nes[x] {
                    nes
                } else if ((self.raw.invisible_mask >> x) & 1) == 0 {
                    valid = false;
                    break;
                } else {
                    self.raw.interference_masks[x]
                };
                let fresh = add & !t;
                t |= fresh;
                work |= fresh;
                if t == self.full_mask {
                    valid = false;
                    break;
                }
            }

            if valid {
                let sz = t.count_ones();
                if sz < best_size {
                    best_size = sz;
                    best_mask = Some(t);
                    if sz == 1 {
                        break;
                    }
                }
            }
        }

        match best_mask {
            Some(mask) => PorSelection { stubborn_mask: mask, requires_cycle_proviso: true },
            None => PorSelection { stubborn_mask: self.full_mask, requires_cycle_proviso: false },
        }
    }

    pub(in crate::model) fn select_actions(&self, vals: &[Value]) -> Result<PorSelection, ModelError> {
        Ok(self.select_actions_with(|var, path, pred| match vals.get(var) {
            Some(v) => eval_value_guard(v, path, pred),
            None => true,
        }))
    }
}

/// Synthesized, Lean-certified POR candidate ready to commit onto an
/// [`InterpModel`] after resolving precedence with `sweep-line-progress`.
pub(crate) struct PreparedPor {
    eval_plan: EvalPorPlan,
    refined_actions: Option<(Vec<Action>, Vec<String>)>,
    /// True iff `has_stubborn` AND a bounded probe witnessed at least one
    /// admitted reachable state where stubborn selection strictly reduces
    /// `Next` (`requires_cycle_proviso == true`).
    pub(crate) stubborn_active: bool,
    /// True iff BFS sleep-set propagation will be active at runtime
    /// (`!coarse_fingerprint() || sleep_coarse_safe`).
    pub(crate) sleep_enabled: bool,
}

struct StubbornProbeVisitor<'a> {
    plan: &'a EvalPorPlan,
    deadline: Instant,
    closed: HashSet<u64>,
    cur_sel: PorSelection,
    cur_from_fp: u64,
    cur_selected_fresh: bool,
    cur_unselected_distinct: bool,
    found_strict: bool,
}

impl BfsVisitor for StubbornProbeVisitor<'_> {
    fn on_candidate(
        &mut self,
        m: &InterpModel,
        parent: Option<(usize, &State, u32)>,
        s: &State,
        seen: &HashSet<u64>,
    ) -> Result<Admit, ModelError> {
        if self.found_strict || Instant::now() >= self.deadline {
            return Ok(Admit::StopAll);
        }
        if !probe::state_admitted(m, parent.map(|(_, p, _)| p), s)? {
            return Ok(Admit::Skip);
        }
        if let Some((_, _, a)) = parent {
            if self.cur_sel.requires_cycle_proviso {
                if (self.cur_sel.stubborn_mask >> a) & 1 != 0 {
                    // Selected stubborn action must admit a non-closed successor
                    // (specifically not a self-loop or already-closed cycle) so
                    // GSEA cycle proviso does not immediately fall back.
                    if !self.closed.contains(&s.fp) {
                        self.cur_selected_fresh = true;
                    }
                } else if s.fp != self.cur_from_fp {
                    // Unselected action must admit a distinct transition that
                    // stubborn selection actually prunes.
                    self.cur_unselected_distinct = true;
                }
                if self.cur_selected_fresh && self.cur_unselected_distinct {
                    self.found_strict = true;
                    return Ok(Admit::StopAll);
                }
            }
        }
        if seen.len() >= POR_PROBE_MAX_STATES {
            return Ok(Admit::StopAll);
        }
        Ok(Admit::Enqueue)
    }

    fn on_visit(&mut self, _m: &InterpModel, _idx: usize, s: &State, _depth: u32, _seen_count: usize) -> Result<Visit, ModelError> {
        if self.found_strict || Instant::now() >= self.deadline {
            return Ok(Visit::Stop);
        }
        self.closed.insert(s.fp);
        self.cur_sel = self.plan.select_actions(&s.vals)?;
        self.cur_from_fp = s.fp;
        self.cur_selected_fresh = false;
        self.cur_unselected_distinct = false;
        Ok(Visit::Expand)
    }
}

impl InterpModel {
    /// Whether every currently installed automatic projection stage preserves
    /// per-action transition indices across states sharing a projected
    /// fingerprint (`unobserved-state-projection` / `derived-state-projection`).
    fn reduction_pipeline_preserves_action_indices(&self) -> bool {
        let pipe = self.reduction_pipeline();
        !pipe.is_empty() && pipe.stages.iter().all(|st| matches!(st.rule, "unobserved-state-projection" | "derived-state-projection"))
    }

    /// Synthesize, Lean-certify, and bounded-probe a guard-based stubborn-set
    /// and BFS sleep-set POR plan (`StubbornPorCertificate.lean`) under
    /// `-optimize` (`!tlc && !noproject`) without mutating `self` yet.
    pub(crate) fn prepare_stubborn_por(&self, optimize: bool, tlc: bool, noproject: bool) -> Option<PreparedPor> {
        if !optimize || tlc || noproject {
            return None;
        }
        let identity_view_only = self.group.is_empty() && self.view_retains_all();
        if self.compatibility
            || self.tau_action_count > 0
            || !self.live.is_empty()
            || (self.needs_representative_order() && !identity_view_only)
            || self.ip.uses_trace()
            || !self.possible.is_empty()
            || !self.postconditions.is_empty()
            || self.alias.is_some()
            || self.ordered_projection().is_some()
            || !self.cfg_constants_allow_symmetry()
            || tlx_value::limits::max_set_size() < tlx_value::limits::DEFAULT_MAX_SET_SIZE
            || crate::model::autosym::has_order_sensitive_effects(self)
        {
            return None;
        }
        // Refuse uncertified/lossy user VIEWs (`CODE-09`): allow only `ViewKind::None`,
        // `ViewKind::IdentityTuple`, or a certified automatic projection.
        if !self.has_automatic_projection() && self.has_non_identity_view() {
            return None;
        }
        let Ok(Behavior::Full { next, within: None, .. }) = behavior(&self.ip, &self.ip.cfg) else {
            return None;
        };

        let split_actions = self.ip.split_actions_for_por(&next, None, MAX_POR_ACTIONS);
        let (cand_actions, refined) = match split_actions {
            Some(acts) if acts.len() > self.actions.len() => (acts, true),
            _ => (self.actions.clone(), false),
        };
        if !(2..=MAX_POR_ACTIONS).contains(&cand_actions.len()) || cand_actions.iter().any(|a| a.at.is_some()) {
            return None;
        }

        let action_inputs = actions_to_inputs(&cand_actions)?;
        let sym = self.build_sym_context()?;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);

        let plan = synthesize_por_plan(&self.ip.prog, &self.ip.cfg, &self.init, &next, &action_inputs, spec, &sym, Some(&oracle))?;

        let view_sleep_safe = self.view.is_none()
            || self.view_retains_all()
            || (self.has_automatic_projection() && self.reduction_pipeline_preserves_action_indices());
        let sym_sleep_safe = self.group.is_empty() || plan.actions_symmetry_invariant;
        let sleep_coarse_safe = view_sleep_safe && sym_sleep_safe;
        let sleep_enabled = !self.has_view_or_symmetry() || sleep_coarse_safe;

        if !sleep_enabled && !plan.has_stubborn {
            return None;
        }

        let mut eval_plan = EvalPorPlan::from_plan(plan, sleep_coarse_safe)?;
        let stubborn_active = if eval_plan.raw().has_stubborn {
            self.probe_stubborn_active(&eval_plan, refined.then_some(cand_actions.as_slice()))
        } else {
            false
        };
        if !stubborn_active {
            eval_plan.disable_stubborn();
        }
        if !sleep_enabled && !stubborn_active {
            return None;
        }

        let refined_actions = if refined {
            let names = cand_actions.iter().map(|a| a.name.to_string()).collect();
            Some((cand_actions, names))
        } else {
            None
        };

        Some(PreparedPor { eval_plan, refined_actions, stubborn_active, sleep_enabled })
    }

    fn probe_stubborn_active(&self, eval_plan: &EvalPorPlan, refined_actions: Option<&[Action]>) -> bool {
        let mut visitor = StubbornProbeVisitor {
            plan: eval_plan,
            deadline: Instant::now() + POR_PROBE_MAX_TIME,
            closed: HashSet::new(),
            cur_sel: PorSelection { stubborn_mask: eval_plan.full_mask, requires_cycle_proviso: false },
            cur_from_fp: 0,
            cur_selected_fresh: false,
            cur_unselected_distinct: false,
            found_strict: false,
        };
        if let Some(acts) = refined_actions {
            let mut probe_model = self.with_fp_mode(FpMode::Reduced);
            probe_model.actions = acts.to_vec();
            let _ = probe::bfs(&probe_model, FpMode::Reduced, &mut visitor);
        } else {
            let _ = probe::bfs(self, FpMode::Reduced, &mut visitor);
        }
        visitor.found_strict
    }

    /// Commit a previously prepared [`PreparedPor`] onto this model, installing
    /// any fine-grained split actions, the runtime [`EvalPorPlan`], and the
    /// `"stubborn-por"` [`AppliedReductionStage`] with its Lean certificate.
    pub(crate) fn commit_stubborn_por(&mut self, mut prepared: PreparedPor) -> Vec<String> {
        if !prepared.stubborn_active {
            prepared.eval_plan.disable_stubborn();
        }
        if let Some((acts, names)) = prepared.refined_actions {
            self.actions = acts;
            self.action_names = names;
        }
        let invisible_count = prepared.eval_plan.raw().invisible_mask.count_ones();
        let mode_label = match (prepared.stubborn_active, prepared.sleep_enabled) {
            (true, true) => format!("{invisible_count} invisible (stubborn+sleep)"),
            (true, false) => format!("{invisible_count} invisible (stubborn-only)"),
            (false, true) => "sleep-sets".to_owned(),
            (false, false) => unreachable!("prepare_stubborn_por requires stubborn or sleep"),
        };
        let mut details = prepared.eval_plan.raw().details.clone();
        if let Some(last) = details.last_mut() {
            *last = mode_label;
        } else {
            details.push(mode_label);
        }
        let cert = SymmetryCertificate::new(prepared.eval_plan.raw().cert_kind, prepared.eval_plan.raw().certificate.clone());
        self.por_plan = Some(Arc::new(prepared.eval_plan));
        self.push_reduction_stage(AppliedReductionStage::new("stubborn-por", details.clone(), None, cert));
        details
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Interp;
    use tlx_runtime::Model;
    use tlx_sema::Program;

    #[test]
    fn shared_body_if_split_preserves_exact_successors_and_sleep_only_disables_stubborn() {
        let cases_tla = r#"---- MODULE CasesSplit ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Bad == x' = 2 /\ UNCHANGED y
Idle == x' = 0 /\ UNCHANGED y
Tick == y' = 1 /\ UNCHANGED x
Reset == y' = 0 /\ UNCHANGED x
Next == (IF x = 1 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 2 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 3 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 4 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 5 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 6 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 7 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 8 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 9 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 10 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 11 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 0 THEN (Bad \/ Idle) ELSE FALSE)
     \/ Tick \/ Reset
Safe == x < 2 /\ y < 2
====
"#;
        let cfg_src = "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec("por-cases-unit", cases_tla, cfg_src);
        let prog = Program::load(&dir.join("CasesSplit.tla"), &[]).unwrap();
        let ip = Interp::new(prog, tlx_front::cfg::parse_cfg(cfg_src).unwrap()).unwrap();
        let mut model = InterpModel::new(ip).unwrap();
        let prepared = model.prepare_stubborn_por(true, false, false).expect("CasesSplit POR plan");
        assert!(!prepared.stubborn_active, "CasesSplit has no invisible actions, so sleep-only mode");
        assert!(prepared.sleep_enabled);
        let _ = model.commit_stubborn_por(prepared);

        let mut inits = Vec::new();
        model
            .init_states(&mut |s| {
                inits.push(s);
            })
            .unwrap();
        assert_eq!(inits.len(), 1);
        let init = &inits[0];
        let sel = model.por_plan.as_ref().unwrap().select_actions(&init.vals).unwrap();
        assert!(!sel.requires_cycle_proviso, "sleep-only fallback must disable strict stubborn selection");

        let mut succs: Vec<(i64, i64)> = Vec::new();
        model
            .successors(init, &mut |t, _| {
                if let (Value::Int(x), Value::Int(y)) = (&t.vals[0], &t.vals[1]) {
                    succs.push((*x, *y));
                }
                true
            })
            .unwrap();
        succs.sort_unstable();
        succs.dedup();
        assert_eq!(succs, vec![(0, 0), (0, 1), (2, 0)], "shared-body IF split must preserve exact successors");
    }
}
