//! Concrete one-sided diamond checks for guarded writes that preserve an
//! already assigned value.
//!
//! The local fixtures exercise a deterministic guarded local step against
//! conditional writers, including a nondeterministically indexed writer, over
//! the complete concrete transition graph.  The ignored cloud-only test
//! inspects a bounded sample of the unchanged pinned SlushLarge input.

use std::collections::{BTreeMap, VecDeque};
use std::time::{Duration, Instant};

use tlx_eval::model::autosym::{self, ReductionKind, ReductionOptions};
use tlx_eval::model::State;
use tlx_eval::InterpModel;
use tlx_runtime::Model;
use tlx_testkit::spec;
use tlx_value::Value;

const PINNED_EXAMPLES_REVISION: &str = "334c3983a2f44ac78fce89d1d20aa79ceb3e6987";
const CLOUD_MAX_STATES: usize = 16384;
const CLOUD_SAMPLE_TIME: Duration = Duration::from_secs(30);
const CLOUD_CHECK_TIME: Duration = Duration::from_secs(120);
const MAX_ACTION_OUTCOMES: usize = 4096;
const MAX_RETAINED_WITNESSES: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mutation {
    None,
    ResetRespond,
    ResetAssign,
    BadAssignBranch,
    Boundary,
    StallReady,
}

#[derive(Clone, Debug)]
struct Fixture {
    module: String,
    keys: Vec<u32>,
    sentinel_name: String,
    sentinel_value: i64,
    reverse_guard: bool,
    guard_helper: bool,
    mutation: Mutation,
    forbid_ready_constraint: bool,
}

impl Fixture {
    fn base(module: &str, keys: &[u32]) -> Self {
        Self {
            module: module.into(),
            keys: keys.to_vec(),
            sentinel_name: "Sentinel".into(),
            sentinel_value: 0,
            reverse_guard: false,
            guard_helper: false,
            mutation: Mutation::None,
            forbid_ready_constraint: false,
        }
    }

    fn tla(&self) -> String {
        let guard =
            if self.reverse_guard { format!("{} /= pick[k]", self.sentinel_name) } else { format!("pick[k] /= {}", self.sentinel_name) };
        let helper = if self.guard_helper {
            let body = if self.reverse_guard { "empty /= pick[k]".to_string() } else { "pick[k] /= empty".to_string() };
            format!("Guarded(k, empty) ==\n  {body}")
        } else {
            String::new()
        };
        let guard_expr = if self.guard_helper { format!("Guarded(k, {})", self.sentinel_name) } else { guard.clone() };
        let ready_effect = match self.mutation {
            Mutation::StallReady => "loopPc' = loopPc".to_string(),
            _ => "loopPc' = [loopPc EXCEPT ![k] = \"ready\"]".to_string(),
        };
        let respond_effect = match self.mutation {
            Mutation::ResetRespond => {
                format!("pick' = [pick EXCEPT ![k] = IF pick[k] = {} THEN c ELSE {}]", self.sentinel_name, self.sentinel_name)
            }
            Mutation::Boundary => format!("pick' = [pick EXCEPT ![k] = IF pick[k] = {} THEN c ELSE 99]", self.sentinel_name),
            _ => format!("pick' = KeepOrSet(pick, k, c, {})", self.sentinel_name),
        };
        let assign_else = match self.mutation {
            Mutation::ResetAssign => {
                format!("pick' = [pick EXCEPT ![k] = {}]", self.sentinel_name)
            }
            Mutation::BadAssignBranch => {
                let key = self.keys[0];
                format!("IF k = {key} /\\ c = 1 THEN pick' = [pick EXCEPT ![k] = {}] ELSE pick' = pick", self.sentinel_name)
            }
            _ => "pick' = pick".to_string(),
        };
        const TEMPLATE: &str = r#"---- MODULE @MODULE@ ----
EXTENDS Naturals, FiniteSets

CONSTANTS Keys, Colors
VARIABLES loopPc, queryPc, pick, clientPc

@SENTINEL@ == @SENTINEL_VALUE@

vars == <<loopPc, queryPc, pick, clientPc>>

@GUARD_HELPER@

KeepOrSet(f, k, fresh, empty) ==
  [f EXCEPT ![k] = IF f[k] = empty THEN fresh ELSE f[k]]

Ready(k) ==
  /\ loopPc[k] = "wait"
  /\ @GUARD_EXPR@
  /\ @READY_EFFECT@
  /\ UNCHANGED <<queryPc, pick, clientPc>>

ClaimReady(k) ==
  /\ loopPc[k] = "wait"
  /\ @GUARD_EXPR@
  /\ @READY_EFFECT@
  /\ UNCHANGED <<queryPc, pick, clientPc>>

Respond(k, c) ==
  /\ queryPc[k] = "respond"
  /\ @RESPOND_EFFECT@
  /\ queryPc' = [queryPc EXCEPT ![k] = "idle"]
  /\ UNCHANGED <<loopPc, clientPc>>

Assign(k, c) ==
  /\ clientPc = "assign"
  /\ IF pick[k] = @SENTINEL@
     THEN pick' = [pick EXCEPT ![k] = c]
     ELSE @ASSIGN_ELSE@
  /\ clientPc' = "loop"
  /\ UNCHANGED <<loopPc, queryPc>>

Finish(k) ==
  /\ loopPc[k] = "ready"
  /\ loopPc' = [loopPc EXCEPT ![k] = "done"]
  /\ UNCHANGED <<queryPc, pick, clientPc>>

Init ==
  /\ loopPc = [k \in Keys |-> "wait"]
  /\ queryPc = [k \in Keys |-> "respond"]
  /\ pick = [k \in Keys |-> @SENTINEL@]
  /\ clientPc = "assign"

Next ==
  \/ (\E k \in Keys, c \in Colors : Respond(k, c))
  \/ (\E k \in Keys, c \in Colors : Assign(k, c))
  \/ (\E k \in Keys : Ready(k))
  \/ (\E k \in Keys : ClaimReady(k))
  \/ (\E k \in Keys : Finish(k))

TypeOK ==
  /\ loopPc \in [Keys -> {"wait", "ready", "done"}]
  /\ queryPc \in [Keys -> {"respond", "idle"}]
  /\ pick \in [Keys -> Colors \cup {@SENTINEL@}]
  /\ clientPc \in {"assign", "loop"}

PickBound ==
  \A k \in Keys : pick[k] \in Colors \cup {@SENTINEL@}

PickStep ==
  \A k \in Keys : pick'[k] \in Colors \cup {@SENTINEL@}

PickProp ==
  [][\A k \in Keys : pick'[k] \in Colors \cup {@SENTINEL@}]_vars

OnlyWaiting ==
  \A k \in Keys : loopPc[k] = "wait"

Spec == Init /\ [][Next]_vars
====
"#;
        TEMPLATE
            .replace("@MODULE@", &self.module)
            .replace("@SENTINEL@", &self.sentinel_name)
            .replace("@SENTINEL_VALUE@", &self.sentinel_value.to_string())
            .replace("@GUARD_HELPER@", &helper)
            .replace("@GUARD_EXPR@", &guard_expr)
            .replace("@READY_EFFECT@", &ready_effect)
            .replace("@RESPOND_EFFECT@", &respond_effect)
            .replace("@ASSIGN_ELSE@", &assign_else)
    }

    fn cfg(&self) -> String {
        let keys = self.keys.iter().map(u32::to_string).collect::<Vec<_>>().join(", ");
        let constraint = if self.forbid_ready_constraint { "OnlyWaiting" } else { "PickBound" };
        format!(
            "CONSTANTS\n  Keys = {{{keys}}}\n  Colors = {{1, 2}}\n\nINIT Init\nNEXT Next\nINVARIANTS\n  TypeOK\nCONSTRAINT {constraint}\nACTION_CONSTRAINT PickStep\nPROPERTY PickProp\nCHECK_DEADLOCK FALSE\n"
        )
    }

    fn load(&self) -> InterpModel {
        let tla = self.tla();
        let cfg = self.cfg();
        spec::try_load_with(&tla, &[], &cfg).unwrap_or_else(|error| panic!("loading {} failed: {error}\n{tla}\n{cfg}", self.module))
    }
}

#[derive(Clone, Debug)]
struct ActionRef {
    index: usize,
    name: String,
    location: String,
    params: Vec<(String, Value)>,
}

impl ActionRef {
    fn label(&self) -> String {
        if self.params.is_empty() {
            return self.name.clone();
        }
        let args = self.params.iter().map(|(name, value)| format!("{name}={value}")).collect::<Vec<_>>().join(", ");
        format!("{}({args})", self.name)
    }

    fn param(&self, name: &str) -> Option<&Value> {
        self.params.iter().find(|(field, _)| field == name).map(|(_, value)| value)
    }
}

fn action_ref(model: &InterpModel, index: usize) -> ActionRef {
    let info = model.action_info(index);
    ActionRef {
        index,
        name: info.name,
        location: info.location.to_string(),
        params: info.params.into_iter().map(|(name, value)| (name, value.clone())).collect(),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WitnessKind {
    CandidateDisabled,
    CandidateNondeterministic,
    NoProgress,
    EvaluationError,
    TruncatedEnumeration,
    SafetyObservation,
    Admission,
    ActionConstraint,
    ActionProperty,
    Diamond,
}

#[derive(Clone, Debug)]
struct WitnessDetail {
    s: State,
    r: ActionRef,
    b: ActionRef,
    candidate_outcomes: Vec<State>,
    sibling_outcome: Option<State>,
    b_from_u: Vec<State>,
    r_from_t: Vec<State>,
}

#[derive(Clone, Debug)]
struct Witness {
    kind: WitnessKind,
    reason: String,
    detail: Box<WitnessDetail>,
}

impl std::ops::Deref for Witness {
    type Target = WitnessDetail;

    fn deref(&self) -> &Self::Target {
        &self.detail
    }
}

impl Witness {
    fn render(&self, model: &InterpModel) -> String {
        let mut out = format!(
            "{}: {}\n  candidate {} (#{}) at {}\n  sibling {} (#{}) at {}\n  state s = {}\n",
            self.kind_label(),
            self.reason,
            self.r.label(),
            self.r.index,
            self.r.location,
            self.b.label(),
            self.b.index,
            self.b.location,
            render_state(model, &self.s)
        );
        for (label, states) in [("R(s)", &self.candidate_outcomes), ("B(u)", &self.b_from_u), ("R(t)", &self.r_from_t)] {
            out.push_str(&format!("  {label}: {} outcome(s)\n", states.len()));
            for state in states {
                out.push_str(&format!("    {}\n", render_state(model, state)));
            }
        }
        if let Some(state) = &self.sibling_outcome {
            out.push_str(&format!("  sibling outcome t = {}\n", render_state(model, state)));
        }
        out
    }

    fn kind_label(&self) -> &'static str {
        match self.kind {
            WitnessKind::CandidateDisabled => "candidate guard disabled",
            WitnessKind::CandidateNondeterministic => "candidate nondeterministic",
            WitnessKind::NoProgress => "candidate does not progress",
            WitnessKind::EvaluationError => "evaluation error",
            WitnessKind::TruncatedEnumeration => "truncated enumeration",
            WitnessKind::SafetyObservation => "safety observation violated",
            WitnessKind::Admission => "admission/constraint mismatch",
            WitnessKind::ActionConstraint => "action constraint mismatch",
            WitnessKind::ActionProperty => "action property mismatch",
            WitnessKind::Diamond => "diamond refuted",
        }
    }
}

fn render_state(model: &InterpModel, state: &State) -> String {
    model.state_fields(&state.vals).into_iter().map(|(name, value)| format!("/\\ {name} = {value}")).collect::<Vec<_>>().join(" ")
}

#[derive(Clone, Debug, Default)]
struct RefusalDetail {
    candidate_outcomes: Vec<State>,
    sibling_outcome: Option<State>,
    b_from_u: Vec<State>,
    r_from_t: Vec<State>,
}

#[derive(Clone, Debug)]
struct Refusal {
    kind: WitnessKind,
    reason: String,
    detail: Box<RefusalDetail>,
}

impl std::ops::Deref for Refusal {
    type Target = RefusalDetail;

    fn deref(&self) -> &Self::Target {
        &self.detail
    }
}

impl std::ops::DerefMut for Refusal {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.detail
    }
}

impl Refusal {
    fn new(kind: WitnessKind, reason: String) -> Self {
        Self { kind, reason, detail: Box::default() }
    }

    fn into_witness(self, s: &State, r: &ActionRef, b: &ActionRef) -> Witness {
        let detail = self.detail;
        Witness {
            kind: self.kind,
            reason: self.reason,
            detail: Box::new(WitnessDetail {
                s: s.clone(),
                r: r.clone(),
                b: b.clone(),
                candidate_outcomes: detail.candidate_outcomes,
                sibling_outcome: detail.sibling_outcome,
                b_from_u: detail.b_from_u,
                r_from_t: detail.r_from_t,
            }),
        }
    }
}

fn enumerate_action(model: &InterpModel, state: &State, action: usize) -> Result<Vec<State>, Refusal> {
    let label = action_ref(model, action).label();
    let mut outcomes = Vec::new();
    let completed = model
        .successors_of(state, action, &mut |successor, _| {
            if outcomes.len() >= MAX_ACTION_OUTCOMES {
                return false;
            }
            outcomes.push(successor);
            true
        })
        .map_err(|error| Refusal::new(WitnessKind::EvaluationError, format!("{label}: {}", error.message)))?;
    if !completed || outcomes.len() >= MAX_ACTION_OUTCOMES {
        return Err(Refusal::new(
            WitnessKind::TruncatedEnumeration,
            format!("{label}: enumeration stopped before exhausting its outcomes (limit {MAX_ACTION_OUTCOMES})"),
        ));
    }
    Ok(outcomes)
}

fn safety_violation(model: &InterpModel, state: &State) -> Result<Option<String>, Refusal> {
    if let Some(index) = model
        .check_invariants(state)
        .map_err(|error| Refusal::new(WitnessKind::EvaluationError, format!("invariant evaluation failed: {}", error.message)))?
    {
        return Ok(Some(format!("invariant {} is false", model.invariant_names()[index])));
    }
    Ok(None)
}

#[derive(Clone, Copy, Debug)]
struct EdgeChecks {
    action_constraint: bool,
    action_safe: bool,
}

fn edge_checks(model: &InterpModel, from: &State, to: &State) -> Result<EdgeChecks, Refusal> {
    let action_constraint = model
        .action_constraint(from, to)
        .map_err(|error| Refusal::new(WitnessKind::EvaluationError, format!("action constraint evaluation failed: {}", error.message)))?;
    let action_safe = model
        .check_transition(from, to)
        .map_err(|error| Refusal::new(WitnessKind::EvaluationError, format!("action property evaluation failed: {}", error.message)))?
        .is_none();
    Ok(EdgeChecks { action_constraint, action_safe })
}

fn constraint_holds(model: &InterpModel, state: &State) -> Result<bool, Refusal> {
    model
        .constraint(state)
        .map_err(|error| Refusal::new(WitnessKind::EvaluationError, format!("constraint evaluation failed: {}", error.message)))
}

fn changed_vars(model: &InterpModel, before: &State, after: &State) -> Vec<String> {
    model
        .state_fields(&before.vals)
        .into_iter()
        .zip(model.state_fields(&after.vals))
        .filter_map(|((name, left), (right_name, right))| {
            debug_assert_eq!(name, right_name);
            (left != right).then_some(name.to_string())
        })
        .collect()
}

#[derive(Clone, Debug)]
enum JoinKind {
    Direct,
    Joined { common: State },
}

#[derive(Clone, Debug)]
struct BOutcome {
    state: State,
    join: JoinKind,
    changed_vars: Vec<String>,
}

#[derive(Clone, Debug)]
struct PairEvidence {
    b_enabled: bool,
    u: State,
    r_changed_vars: Vec<String>,
    outcomes: Vec<BOutcome>,
    direct: usize,
    joined: usize,
}

fn state_equal(left: &State, right: &State) -> bool {
    left.vals == right.vals
}

#[derive(Clone)]
struct PairCheck<'a> {
    model: &'a InterpModel,
    s: &'a State,
    u: &'a State,
    r_ref: &'a ActionRef,
    b_ref: &'a ActionRef,
}

impl<'a> PairCheck<'a> {
    fn witness(&self, refusal: Refusal) -> Witness {
        refusal.into_witness(self.s, self.r_ref, self.b_ref)
    }

    fn check_safety(&self, state: &State, role: &str) -> Result<(), Witness> {
        if let Some(reason) = safety_violation(self.model, state).map_err(|r| self.witness(r))? {
            let boundary = !constraint_holds(self.model, state).map_err(|r| self.witness(r))?;
            let suffix = if boundary { " on an un-admitted CONSTRAINT boundary successor" } else { "" };
            let mut refusal = Refusal::new(WitnessKind::SafetyObservation, format!("{reason} at {role}{suffix}"));
            refusal.candidate_outcomes = vec![self.u.clone()];
            refusal.sibling_outcome = Some(state.clone());
            return Err(self.witness(refusal));
        }
        Ok(())
    }

    fn check_join(&self, t: &State, checks_t: EdgeChecks, b_u: &[State], r_t: &[State]) -> Result<State, Witness> {
        for state in b_u {
            self.check_safety(state, "B(u) outcome")?;
        }
        for state in r_t {
            self.check_safety(state, "R(t) outcome")?;
        }
        let common = r_t.iter().find(|w| b_u.iter().any(|candidate| state_equal(candidate, w)));
        let Some(w) = common else {
            let mut refusal = Refusal::new(
                WitnessKind::Diamond,
                format!("no common successor: {} outcomes from B(u), {} from R(t)", b_u.len(), r_t.len()),
            );
            refusal.candidate_outcomes = vec![self.u.clone()];
            refusal.sibling_outcome = Some(t.clone());
            refusal.b_from_u = b_u.to_vec();
            refusal.r_from_t = r_t.to_vec();
            return Err(self.witness(refusal));
        };
        let uw = edge_checks(self.model, self.u, w).map_err(|r| self.witness(r))?;
        let tw = edge_checks(self.model, t, w).map_err(|r| self.witness(r))?;
        if !tw.action_constraint {
            return Err(self.failure(WitnessKind::ActionConstraint, "candidate R(t)->w violates ACTION_CONSTRAINT".into(), t, b_u, r_t));
        }
        if !tw.action_safe {
            return Err(self.failure(WitnessKind::ActionProperty, "candidate R(t)->w violates an action property".into(), t, b_u, r_t));
        }
        if constraint_holds(self.model, t).map_err(|r| self.witness(r))? != constraint_holds(self.model, w).map_err(|r| self.witness(r))? {
            return Err(self.failure(WitnessKind::Admission, "candidate R(t)->w changes CONSTRAINT admission".into(), t, b_u, r_t));
        }
        if state_equal(t, w) {
            return Err(self.failure(WitnessKind::NoProgress, "candidate R(t)->w does not change the state".into(), t, b_u, r_t));
        }
        if checks_t.action_constraint != uw.action_constraint {
            return Err(self.failure(
                WitnessKind::ActionConstraint,
                format!(
                    "ACTION_CONSTRAINT differs between sibling edge ({}) and joined B(u)->w edge ({})",
                    checks_t.action_constraint, uw.action_constraint
                ),
                t,
                b_u,
                r_t,
            ));
        }
        if checks_t.action_safe != uw.action_safe {
            return Err(self.failure(
                WitnessKind::ActionProperty,
                format!(
                    "action property differs between sibling edge ({}) and joined B(u)->w edge ({})",
                    checks_t.action_safe, uw.action_safe
                ),
                t,
                b_u,
                r_t,
            ));
        }
        Ok(w.clone())
    }

    fn failure(&self, kind: WitnessKind, reason: String, t: &State, b_u: &[State], r_t: &[State]) -> Witness {
        let mut refusal = Refusal::new(kind, reason);
        refusal.candidate_outcomes = vec![self.u.clone()];
        refusal.sibling_outcome = Some(t.clone());
        refusal.b_from_u = b_u.to_vec();
        refusal.r_from_t = r_t.to_vec();
        self.witness(refusal)
    }
}

fn check_pair(model: &InterpModel, s: &State, r: usize, b: usize) -> Result<PairEvidence, Witness> {
    let r_ref = action_ref(model, r);
    let b_ref = action_ref(model, b);
    let initial_refusal = |kind, reason| Refusal::new(kind, reason).into_witness(s, &r_ref, &b_ref);
    if let Some(reason) = safety_violation(model, s).map_err(|refusal| refusal.into_witness(s, &r_ref, &b_ref))? {
        return Err(initial_refusal(WitnessKind::SafetyObservation, format!("{reason} at start state s")));
    }
    if !constraint_holds(model, s).map_err(|refusal| refusal.into_witness(s, &r_ref, &b_ref))? {
        return Err(initial_refusal(WitnessKind::Admission, "start state s is not admitted by CONSTRAINT".into()));
    }

    let r_outcomes = enumerate_action(model, s, r).map_err(|refusal| refusal.into_witness(s, &r_ref, &b_ref))?;
    if r_outcomes.is_empty() {
        let mut refusal = Refusal::new(WitnessKind::CandidateDisabled, format!("candidate {} guard is disabled", r_ref.label()));
        refusal.candidate_outcomes = r_outcomes;
        return Err(refusal.into_witness(s, &r_ref, &b_ref));
    }
    if r_outcomes.len() != 1 {
        let mut refusal = Refusal::new(
            WitnessKind::CandidateNondeterministic,
            format!("candidate {} produced {} outcomes from s", r_ref.label(), r_outcomes.len()),
        );
        refusal.candidate_outcomes = r_outcomes;
        return Err(refusal.into_witness(s, &r_ref, &b_ref));
    }
    let u = &r_outcomes[0];
    if state_equal(s, u) {
        let mut refusal = Refusal::new(WitnessKind::NoProgress, "candidate outcome u equals s".into());
        refusal.candidate_outcomes = r_outcomes;
        return Err(refusal.into_witness(s, &r_ref, &b_ref));
    }
    if let Some(reason) = safety_violation(model, u).map_err(|refusal| refusal.into_witness(s, &r_ref, &b_ref))? {
        let mut refusal = Refusal::new(WitnessKind::SafetyObservation, format!("{reason} at candidate outcome u"));
        refusal.candidate_outcomes = r_outcomes;
        return Err(refusal.into_witness(s, &r_ref, &b_ref));
    }
    if !constraint_holds(model, u).map_err(|refusal| refusal.into_witness(s, &r_ref, &b_ref))? {
        let mut refusal = Refusal::new(WitnessKind::Admission, "candidate R(s)->u crosses CONSTRAINT admission".into());
        refusal.candidate_outcomes = r_outcomes;
        return Err(refusal.into_witness(s, &r_ref, &b_ref));
    }
    let checks_u = edge_checks(model, s, u).map_err(|refusal| refusal.into_witness(s, &r_ref, &b_ref))?;
    if !checks_u.action_constraint {
        return Err(initial_refusal(WitnessKind::ActionConstraint, "candidate R(s)->u violates ACTION_CONSTRAINT".into()));
    }
    if !checks_u.action_safe {
        return Err(initial_refusal(WitnessKind::ActionProperty, "candidate R(s)->u violates an action property".into()));
    }

    let b_outcomes = enumerate_action(model, s, b).map_err(|refusal| refusal.into_witness(s, &r_ref, &b_ref))?;
    if b_outcomes.is_empty() {
        return Ok(PairEvidence {
            b_enabled: false,
            u: u.clone(),
            r_changed_vars: changed_vars(model, s, u),
            outcomes: Vec::new(),
            direct: 0,
            joined: 0,
        });
    }

    let checker = PairCheck { model, s, u, r_ref: &r_ref, b_ref: &b_ref };
    let mut outcomes = Vec::new();
    let mut direct = 0;
    let mut joined = 0;
    for t in b_outcomes {
        checker.check_safety(&t, "sibling outcome t")?;
        let checks_t = edge_checks(model, s, &t).map_err(|r| checker.witness(r))?;
        let changed = changed_vars(model, s, &t);
        if state_equal(&t, u) {
            direct += 1;
            outcomes.push(BOutcome { state: t, join: JoinKind::Direct, changed_vars: changed });
            continue;
        }
        let b_u = enumerate_action(model, u, b).map_err(|r| checker.witness(r))?;
        let r_t = enumerate_action(model, &t, r).map_err(|r| checker.witness(r))?;
        let common = checker.check_join(&t, checks_t, &b_u, &r_t)?;
        joined += 1;
        outcomes.push(BOutcome { state: t, join: JoinKind::Joined { common }, changed_vars: changed });
    }
    Ok(PairEvidence { b_enabled: true, u: u.clone(), r_changed_vars: changed_vars(model, s, u), outcomes, direct, joined })
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct WriterStats {
    pairs: usize,
    direct: usize,
    joined: usize,
}

#[derive(Clone, Debug)]
struct PairRecord {
    source: State,
    candidate: ActionRef,
    writer: ActionRef,
    evidence: PairEvidence,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct CoverageSummary {
    states: usize,
    emitted_edges: usize,
    unique_edges: usize,
    checked_pairs: usize,
    direct: usize,
    joined: usize,
    candidate_enabled_states: usize,
    per_writer: BTreeMap<String, WriterStats>,
}

#[derive(Clone, Debug)]
struct AuditLimits {
    max_states: usize,
    max_edges: usize,
    max_pairs: usize,
    max_time: Duration,
}

impl AuditLimits {
    fn tiny() -> Self {
        Self { max_states: 4096, max_edges: 262_144, max_pairs: 262_144, max_time: Duration::from_secs(20) }
    }
}

#[derive(Debug)]
enum AuditFailure {
    Witness(Box<Witness>),
    Truncated(String),
    Error(String),
}

struct AuditReport {
    summary: CoverageSummary,
    records: Vec<PairRecord>,
}

fn report_truncated(reason: &str) -> AuditFailure {
    AuditFailure::Truncated(reason.to_string())
}

fn audit_complete_graph(model: &InterpModel, candidates: &[usize], limits: &AuditLimits) -> Result<AuditReport, AuditFailure> {
    let started = Instant::now();
    let mut states: Vec<State> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut init_error: Option<AuditFailure> = None;
    model
        .init_states_until(&mut |state| {
            if started.elapsed() >= limits.max_time {
                init_error = Some(report_truncated("time budget during initial states"));
                return false;
            }
            if states.iter().any(|known| state_equal(known, &state)) {
                return true;
            }
            if states.len() >= limits.max_states {
                init_error = Some(report_truncated("state bound during initial states"));
                return false;
            }
            queue.push_back(states.len());
            states.push(state);
            true
        })
        .map_err(|error| AuditFailure::Error(format!("initial states: {}", error.message)))?;
    if let Some(failure) = init_error {
        return Err(failure);
    }

    let mut summary = CoverageSummary::default();
    let mut records = Vec::new();
    let mut unique_edges: Vec<(usize, usize)> = Vec::new();
    let mut candidate_state_seen = vec![false; states.len()];
    while let Some(state_index) = queue.pop_front() {
        if started.elapsed() >= limits.max_time {
            return Err(report_truncated("time budget before exhausting reachable states"));
        }
        let source = states[state_index].clone();
        if let Some(reason) = safety_violation(model, &source).map_err(|r| AuditFailure::Error(r.reason))? {
            return Err(AuditFailure::Error(format!("{reason} at reachable state {}", render_state(model, &source))));
        }
        if !constraint_holds(model, &source).map_err(|r| AuditFailure::Error(r.reason))? {
            return Err(AuditFailure::Error(format!("reachable state violates CONSTRAINT: {}", render_state(model, &source))));
        }
        let action_count = model.actions().len();
        let mut enabled = vec![false; action_count];
        for (action, slot) in enabled.iter_mut().enumerate() {
            let outcomes = enumerate_action(model, &source, action).map_err(|r| AuditFailure::Error(r.reason))?;
            *slot = !outcomes.is_empty();
            summary.emitted_edges += outcomes.len();
            if summary.emitted_edges > limits.max_edges {
                return Err(report_truncated("edge bound"));
            }
            for successor in outcomes {
                if !constraint_holds(model, &successor).map_err(|r| AuditFailure::Error(r.reason))?
                    || !model.action_constraint(&source, &successor).map_err(|e| AuditFailure::Error(e.message))?
                {
                    continue;
                }
                if let Some(target) = states.iter().position(|known| state_equal(known, &successor)) {
                    if !unique_edges.contains(&(state_index, target)) {
                        unique_edges.push((state_index, target));
                    }
                } else {
                    if states.len() >= limits.max_states {
                        return Err(report_truncated("state bound"));
                    }
                    let target = states.len();
                    states.push(successor);
                    candidate_state_seen.push(false);
                    queue.push_back(target);
                    unique_edges.push((state_index, target));
                }
            }
        }
        for &r in candidates {
            if !enabled[r] {
                continue;
            }
            if !candidate_state_seen[state_index] {
                candidate_state_seen[state_index] = true;
                summary.candidate_enabled_states += 1;
            }
            for (b, &b_enabled) in enabled.iter().enumerate() {
                if b == r || !b_enabled {
                    continue;
                }
                summary.checked_pairs += 1;
                if summary.checked_pairs > limits.max_pairs {
                    return Err(report_truncated("pair bound"));
                }
                let evidence = check_pair(model, &source, r, b).map_err(|witness| AuditFailure::Witness(Box::new(witness)))?;
                let candidate = action_ref(model, r);
                let writer = action_ref(model, b);
                let stats = summary.per_writer.entry(writer.name.clone()).or_default();
                stats.pairs += 1;
                stats.direct += evidence.direct;
                stats.joined += evidence.joined;
                summary.direct += evidence.direct;
                summary.joined += evidence.joined;
                records.push(PairRecord { source: source.clone(), candidate, writer, evidence });
            }
        }
    }
    summary.states = states.len();
    summary.unique_edges = unique_edges.len();
    Ok(AuditReport { summary, records })
}

fn actions_named(model: &InterpModel, name: &str) -> Vec<usize> {
    (0..model.actions().len()).filter(|&index| model.action_info(index).name == name).collect()
}

fn find_action(model: &InterpModel, name: &str, params: &[(&str, i64)]) -> usize {
    let found = actions_named(model, name)
        .into_iter()
        .find(|&index| {
            let info = model.action_info(index);
            params.iter().all(|(field, want)| {
                info.params
                    .iter()
                    .find(|(name, _)| name == field)
                    .is_some_and(|(_, value)| matches!(value, Value::Int(got) if *got == *want))
            })
        })
        .unwrap_or_else(|| panic!("no action {name}{params:?} in {:?}", model.action_names()));
    found
}

fn lookup_entry<'a>(value: &'a Value, key: &Value) -> Option<&'a Value> {
    match value {
        Value::Fcn(pairs, _) => pairs.iter().find(|(candidate, _)| candidate == key).map(|(_, found)| found),
        Value::Tuple(elements) => match key {
            Value::Int(index) if *index >= 1 => elements.get((*index - 1) as usize),
            _ => None,
        },
        _ => None,
    }
}

fn state_entry<'a>(model: &InterpModel, state: &'a State, variable: &str, key: &Value) -> &'a Value {
    let (_, value) = model
        .state_fields(&state.vals)
        .into_iter()
        .find(|(name, _)| *name == variable)
        .unwrap_or_else(|| panic!("state has no variable {variable}"));
    lookup_entry(value, key).unwrap_or_else(|| panic!("{variable} has no entry {key} in {}", render_state(model, state)))
}

fn state_scalar<'a>(model: &InterpModel, state: &'a State, variable: &str) -> &'a Value {
    let (_, value) = model
        .state_fields(&state.vals)
        .into_iter()
        .find(|(name, _)| *name == variable)
        .unwrap_or_else(|| panic!("state has no variable {variable}"));
    value
}

fn init_state(model: &InterpModel) -> State {
    let mut states = Vec::new();
    model
        .init_states_until(&mut |state| {
            states.push(state);
            true
        })
        .expect("initial states");
    assert_eq!(states.len(), 1, "fixture expects one initial state");
    states.remove(0)
}

fn outcome_count(model: &InterpModel, state: &State, action: usize) -> usize {
    match enumerate_action(model, state, action) {
        Ok(outcomes) => outcomes.len(),
        Err(refusal) => panic!("{:?}: {}", refusal.kind, refusal.reason),
    }
}

fn finish_audit(model: &InterpModel, label: &str, candidates: &[usize]) -> AuditReport {
    match audit_complete_graph(model, candidates, &AuditLimits::tiny()) {
        Ok(report) => report,
        Err(AuditFailure::Witness(witness)) => panic!("{label}: {}", witness.render(model)),
        Err(AuditFailure::Truncated(reason)) => panic!("{label}: truncated audit: {reason}"),
        Err(AuditFailure::Error(error)) => panic!("{label}: audit error: {error}"),
    }
}

fn find_reachable_state(model: &InterpModel, what: &str, predicate: impl Fn(&State) -> bool) -> State {
    let mut seen: Vec<State> = Vec::new();
    let mut queue: VecDeque<State> = VecDeque::new();
    let start = Instant::now();
    let limit = Duration::from_secs(20);
    model
        .init_states_until(&mut |state| {
            if !seen.iter().any(|known| state_equal(known, &state)) {
                queue.push_back(state.clone());
                seen.push(state);
            }
            true
        })
        .expect("initial states");
    while let Some(state) = queue.pop_front() {
        assert!(start.elapsed() < limit, "search for {what} exceeded its time bound");
        assert!(seen.len() <= 4096, "search for {what} exceeded its state bound");
        if constraint_holds_raw(model, &state) && predicate(&state) {
            return state;
        }
        model
            .successors(&state, &mut |successor, _| {
                if constraint_holds_raw(model, &successor) && !seen.iter().any(|known| state_equal(known, &successor)) {
                    seen.push(successor.clone());
                    queue.push_back(successor);
                }
                true
            })
            .expect("successor enumeration");
    }
    panic!("no reachable state matched {what}");
}

fn constraint_holds_raw(model: &InterpModel, state: &State) -> bool {
    model.constraint(state).expect("constraint evaluation")
}

fn sentinel_value(fixture: &Fixture) -> Value {
    Value::Int(fixture.sentinel_value)
}

fn assert_positive_records(model: &InterpModel, fixture: &Fixture, report: &AuditReport) {
    let sentinel = sentinel_value(fixture);
    let mut preservation = 0usize;
    let mut conditional_assignments = 0usize;
    let mut same_key = 0usize;
    let mut distinct_key = 0usize;
    let mut choices: BTreeMap<String, std::collections::BTreeSet<(i64, i64)>> = BTreeMap::new();
    let mut direct_outcomes = 0usize;
    let mut joined_common = 0usize;
    for record in &report.records {
        assert_eq!(record.candidate.name, "Ready");
        let k = record.candidate.param("k").cloned().expect("candidate key parameter");
        assert_eq!(lookup_entry(state_scalar(model, &record.source, "loopPc"), &k), Some(&Value::str("wait")));
        assert_eq!(lookup_entry(state_scalar(model, &record.evidence.u, "loopPc"), &k), Some(&Value::str("ready")));
        assert_eq!(record.evidence.r_changed_vars, vec!["loopPc".to_string()]);
        assert_ne!(state_entry(model, &record.source, "pick", &k), &sentinel, "candidate guard must hold");
        for outcome in &record.evidence.outcomes {
            assert_ne!(outcome.state.vals, record.source.vals);
            match &outcome.join {
                JoinKind::Direct => direct_outcomes += 1,
                JoinKind::Joined { common } => {
                    assert_ne!(common.vals, record.source.vals);
                    joined_common += 1;
                }
            }
            let writer = &record.writer;
            if !matches!(writer.name.as_str(), "Respond" | "Assign") {
                continue;
            }
            let k_b = writer.param("k").expect("writer key parameter").clone();
            let c = writer.param("c").expect("writer color parameter").clone();
            let before = state_entry(model, &record.source, "pick", &k_b);
            let after = state_entry(model, &outcome.state, "pick", &k_b);
            if k_b == k {
                same_key += 1;
            } else {
                distinct_key += 1;
            }
            if before == &sentinel {
                assert_eq!(after, &c, "conditional writer assigns on the sentinel branch");
                conditional_assignments += 1;
                assert!(outcome.changed_vars.contains(&"pick".to_string()));
            } else {
                assert_eq!(after, before, "conditional writer preserves an already assigned value");
                preservation += 1;
                assert!(!outcome.changed_vars.contains(&"pick".to_string()));
            }
            if writer.name == "Respond" {
                assert!(outcome.changed_vars.iter().all(|var| matches!(var.as_str(), "queryPc" | "pick")));
                assert!(outcome.changed_vars.contains(&"queryPc".to_string()));
            } else {
                assert!(outcome.changed_vars.iter().all(|var| matches!(var.as_str(), "clientPc" | "pick")));
                assert!(outcome.changed_vars.contains(&"clientPc".to_string()));
            }
            let (Value::Int(key), Value::Int(color)) = (k_b, c) else {
                panic!("expected integer key and color parameters");
            };
            choices.entry(writer.name.clone()).or_default().insert((key, color));
        }
    }
    assert!(preservation > 0, "zero already-assigned preservation coverage");
    assert!(conditional_assignments > 0, "zero sentinel-branch assignment coverage");
    assert!(same_key > 0, "zero same-key writer coverage");
    assert!(distinct_key > 0, "zero distinct-key writer coverage");
    assert!(direct_outcomes > 0, "zero direct t=u coverage");
    assert!(joined_common > 0, "zero joined-common-w coverage");
    for name in ["Respond", "Assign"] {
        let expected = fixture
            .keys
            .iter()
            .flat_map(|&key| [1, 2].into_iter().map(move |color| (i64::from(key), color)))
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(choices.get(name), Some(&expected), "missing nondeterministic {name} choices");
    }
}

fn writer_stats(pairs: usize, direct: usize, joined: usize) -> WriterStats {
    WriterStats { pairs, direct, joined }
}

fn expected_two_key_summary() -> CoverageSummary {
    CoverageSummary {
        states: 181,
        emitted_edges: 764,
        unique_edges: 452,
        checked_pairs: 444,
        direct: 108,
        joined: 336,
        candidate_enabled_states: 92,
        per_writer: BTreeMap::from([
            ("Assign".to_string(), writer_stats(112, 0, 112)),
            ("ClaimReady".to_string(), writer_stats(140, 108, 32)),
            ("Finish".to_string(), writer_stats(32, 0, 32)),
            ("Ready".to_string(), writer_stats(32, 0, 32)),
            ("Respond".to_string(), writer_stats(128, 0, 128)),
        ]),
    }
}

fn expected_three_key_summary() -> CoverageSummary {
    CoverageSummary {
        states: 1567,
        emitted_edges: 9066,
        unique_edges: 5376,
        checked_pairs: 7842,
        direct: 1386,
        joined: 6456,
        candidate_enabled_states: 1018,
        per_writer: BTreeMap::from([
            ("Assign".to_string(), writer_stats(1764, 0, 1764)),
            ("ClaimReady".to_string(), writer_stats(2202, 1386, 816)),
            ("Finish".to_string(), writer_stats(816, 0, 816)),
            ("Ready".to_string(), writer_stats(816, 0, 816)),
            ("Respond".to_string(), writer_stats(2244, 0, 2244)),
        ]),
    }
}

#[test]
fn guarded_writer_fixture_complete_two_key_graph() {
    let fixture = Fixture::base("GuardedTwo", &[1, 2]);
    let model = fixture.load();
    let candidates = actions_named(&model, "Ready");
    assert_eq!(candidates.len(), 2);
    let report = finish_audit(&model, &fixture.module, &candidates);
    assert_eq!(report.summary, expected_two_key_summary());
    assert_positive_records(&model, &fixture, &report);
    // An action that only becomes enabled after R is allowed.
    let ready = find_action(&model, "Ready", &[("k", 1)]);
    let respond = find_action(&model, "Respond", &[("k", 1), ("c", 1)]);
    let finish = find_action(&model, "Finish", &[("k", 1)]);
    let start = find_reachable_state(&model, "two-key growth witness", |state| {
        state_entry(&model, state, "pick", &Value::Int(1)) != &sentinel_value(&fixture)
            && lookup_entry(state_scalar(&model, state, "loopPc"), &Value::Int(1)) == Some(&Value::str("wait"))
            && outcome_count(&model, state, respond) > 0
            && outcome_count(&model, state, ready) == 1
    });
    let evidence = check_pair(&model, &start, ready, respond).expect("guarded diamond");
    assert_eq!(evidence.direct + evidence.joined, evidence.outcomes.len());
    assert_eq!(outcome_count(&model, &start, finish), 0, "Finish is disabled before Ready");
    assert_eq!(outcome_count(&model, &evidence.u, finish), 1, "Ready must newly enable Finish");
}

#[test]
fn guarded_writer_fixture_three_key_graph_and_syntactic_perturbations() {
    let two = Fixture::base("GuardedTwoPerturbed", &[1, 2]);
    let mut two_variant = two.clone();
    two_variant.sentinel_name = "UnsetMark".into();
    two_variant.sentinel_value = 7;
    two_variant.reverse_guard = true;
    two_variant.guard_helper = true;

    let three = Fixture::base("GuardedThree", &[1, 2, 3]);
    let mut three_variant = three.clone();
    three_variant.sentinel_name = "EmptyMarker".into();
    three_variant.sentinel_value = 8;
    three_variant.reverse_guard = true;
    three_variant.guard_helper = true;

    let mut summaries = Vec::new();
    for fixture in [&two, &two_variant, &three, &three_variant] {
        let model = fixture.load();
        let candidates = actions_named(&model, "Ready");
        assert_eq!(candidates.len(), fixture.keys.len());
        let report = finish_audit(&model, &fixture.module, &candidates);
        assert_positive_records(&model, fixture, &report);
        summaries.push((fixture, report.summary));
    }
    assert_eq!(summaries[0].1, summaries[1].1, "two-key perturbation changed coverage");
    assert_eq!(summaries[2].1, summaries[3].1, "three-key perturbation changed coverage");
    assert_eq!(summaries[0].1, expected_two_key_summary());
    assert_eq!(summaries[2].1, expected_three_key_summary());
    assert!(summaries[2].1.states > summaries[0].1.states);
    assert!(summaries[2].1.checked_pairs > summaries[0].1.checked_pairs);
}

#[test]
fn resetting_the_guarded_value_breaks_the_diamond_and_restoring_passes() {
    for (mutation, writer, expect_writer) in [(Mutation::ResetRespond, "Respond", "Respond"), (Mutation::ResetAssign, "Assign", "Assign")] {
        let mut fixture = Fixture::base("ResetFixture", &[1, 2]);
        fixture.mutation = mutation;
        let model = fixture.load();
        let ready = find_action(&model, "Ready", &[("k", 1)]);
        let respond = find_action(&model, "Respond", &[("k", 1), ("c", 1)]);
        let assign = find_action(&model, "Assign", &[("k", 1), ("c", 1)]);
        let bad_b = if writer == "Respond" { respond } else { assign };
        let state = find_reachable_state(&model, "resetting writer", |state| {
            state_entry(&model, state, "pick", &Value::Int(1)) != &sentinel_value(&fixture)
                && lookup_entry(state_scalar(&model, state, "loopPc"), &Value::Int(1)) == Some(&Value::str("wait"))
                && outcome_count(&model, state, ready) == 1
                && outcome_count(&model, state, bad_b) > 0
        });
        let witness = check_pair(&model, &state, ready, bad_b).expect_err("reset must refute the diamond");
        assert_eq!(witness.kind, WitnessKind::Diamond);
        assert_eq!(witness.r.name, "Ready");
        assert_eq!(witness.b.name, expect_writer);
        assert!(witness.r_from_t.is_empty(), "reset guarded value must disable R after B");
        let rendered = witness.render(&model);
        assert!(rendered.contains("diamond refuted"), "{rendered}");

        let mut restored = fixture.clone();
        restored.mutation = Mutation::None;
        let restored_model = restored.load();
        let restored_candidates = actions_named(&restored_model, "Ready");
        let report = finish_audit(&restored_model, &restored.module, &restored_candidates);
        assert!(report.summary.checked_pairs > 0);
        assert_positive_records(&restored_model, &restored, &report);
    }
}

#[test]
fn a_single_bad_nondeterministic_branch_is_detected() {
    let mut fixture = Fixture::base("BadBranch", &[1, 2]);
    fixture.mutation = Mutation::BadAssignBranch;
    let model = fixture.load();
    let ready = find_action(&model, "Ready", &[("k", 1)]);
    let bad = find_action(&model, "Assign", &[("k", 1), ("c", 1)]);
    let good = find_action(&model, "Assign", &[("k", 1), ("c", 2)]);
    let state = find_reachable_state(&model, "bad branch", |state| {
        state_entry(&model, state, "pick", &Value::Int(1)) != &sentinel_value(&fixture)
            && state_scalar(&model, state, "clientPc") == &Value::str("assign")
            && lookup_entry(state_scalar(&model, state, "loopPc"), &Value::Int(1)) == Some(&Value::str("wait"))
    });
    let witness = check_pair(&model, &state, ready, bad).expect_err("bad branch must be refuted");
    assert_eq!(witness.kind, WitnessKind::Diamond);
    assert_eq!(witness.b.name, "Assign");
    assert_eq!(witness.b.param("c"), Some(&Value::Int(1)));
    let evidence = check_pair(&model, &state, ready, good).expect("good branch preserves the diamond");
    assert!(evidence.b_enabled);
    let candidates = actions_named(&model, "Ready");
    let failure =
        audit_complete_graph(&model, &candidates, &AuditLimits::tiny()).err().expect("complete audit must also detect the bad branch");
    assert!(matches!(failure, AuditFailure::Witness(_)), "{failure:?}");
}

#[test]
fn disabled_guard_progress_admission_and_boundary_violations_are_explicit_witnesses() {
    let fixture = Fixture::base("DisabledGuard", &[1, 2]);
    let model = fixture.load();
    let initial = init_state(&model);
    let ready = find_action(&model, "Ready", &[("k", 1)]);
    let respond = find_action(&model, "Respond", &[("k", 1), ("c", 1)]);
    assert_eq!(state_entry(&model, &initial, "pick", &Value::Int(1)), &sentinel_value(&fixture));
    let disabled = check_pair(&model, &initial, ready, respond).expect_err("disabled guard must be reported");
    assert_eq!(disabled.kind, WitnessKind::CandidateDisabled);
    assert_eq!(disabled.r.name, "Ready");
    assert!(disabled.candidate_outcomes.is_empty());
    assert!(disabled.render(&model).contains("candidate guard disabled"));

    let mut stalled_fixture = fixture.clone();
    stalled_fixture.mutation = Mutation::StallReady;
    let stalled = stalled_fixture.load();
    let stalled_ready = find_action(&stalled, "Ready", &[("k", 1)]);
    let stalled_respond = find_action(&stalled, "Respond", &[("k", 1), ("c", 1)]);
    let assigned = find_reachable_state(&stalled, "stalled candidate", |state| {
        state_entry(&stalled, state, "pick", &Value::Int(1)) != &sentinel_value(&stalled_fixture)
            && lookup_entry(state_scalar(&stalled, state, "loopPc"), &Value::Int(1)) == Some(&Value::str("wait"))
    });
    let stalled_witness = check_pair(&stalled, &assigned, stalled_ready, stalled_respond).expect_err("stall must be reported");
    assert_eq!(stalled_witness.kind, WitnessKind::NoProgress);

    let mut constrained_fixture = fixture.clone();
    constrained_fixture.forbid_ready_constraint = true;
    let constrained = constrained_fixture.load();
    let constrained_ready = find_action(&constrained, "Ready", &[("k", 1)]);
    let constrained_respond = find_action(&constrained, "Respond", &[("k", 1), ("c", 1)]);
    let admitted = find_reachable_state(&constrained, "admitted crossing", |state| {
        state_entry(&constrained, state, "pick", &Value::Int(1)) != &sentinel_value(&constrained_fixture)
            && lookup_entry(state_scalar(&constrained, state, "loopPc"), &Value::Int(1)) == Some(&Value::str("wait"))
    });
    let admission =
        check_pair(&constrained, &admitted, constrained_ready, constrained_respond).expect_err("crossing CONSTRAINT must be reported");
    assert_eq!(admission.kind, WitnessKind::Admission);

    let mut boundary_fixture = fixture.clone();
    boundary_fixture.mutation = Mutation::Boundary;
    let boundary = boundary_fixture.load();
    let boundary_ready = find_action(&boundary, "Ready", &[("k", 1)]);
    let boundary_respond = find_action(&boundary, "Respond", &[("k", 1), ("c", 2)]);
    let boundary_state = find_reachable_state(&boundary, "boundary sibling", |state| {
        state_entry(&boundary, state, "pick", &Value::Int(1)) != &sentinel_value(&boundary_fixture)
            && lookup_entry(state_scalar(&boundary, state, "queryPc"), &Value::Int(1)) == Some(&Value::str("respond"))
            && lookup_entry(state_scalar(&boundary, state, "loopPc"), &Value::Int(1)) == Some(&Value::str("wait"))
    });
    let boundary_witness =
        check_pair(&boundary, &boundary_state, boundary_ready, boundary_respond).expect_err("boundary violation must be reported");
    assert_eq!(boundary_witness.kind, WitnessKind::SafetyObservation);
    let offending = boundary_witness.sibling_outcome.as_ref().expect("boundary state");
    assert!(!constraint_holds_raw(&boundary, offending), "witness must be the un-admitted boundary successor");
    assert_eq!(state_entry(&boundary, offending, "pick", &Value::Int(1)), &Value::Int(99));
    let rendered = boundary_witness.render(&boundary);
    assert!(rendered.contains("TypeOK") || rendered.contains("invariant"), "{rendered}");
    assert!(rendered.contains("CONSTRAINT boundary"), "{rendered}");
}

#[derive(Debug, Default)]
struct CloudReport {
    sampled_states: usize,
    checked_sample_states: usize,
    candidate_enabled_states: usize,
    candidate_enabled_no_priority_states: usize,
    competing_no_priority_states: usize,
    checked_pairs: usize,
    direct: usize,
    joined: usize,
    witness_count: usize,
    witnesses: Vec<String>,
    per_writer: BTreeMap<String, WriterStats>,
    check_truncated: bool,
}

fn enumerate_for_cloud(model: &InterpModel, state: &State, action: usize) -> Vec<State> {
    match enumerate_action(model, state, action) {
        Ok(outcomes) => outcomes,
        Err(refusal) => panic!("{:?}: {}", refusal.kind, refusal.reason),
    }
}

#[test]
#[ignore = "cloud-only: bounded sample of the unchanged pinned SlushLarge input; run explicitly with --ignored --nocapture"]
fn slush_large_conditional_write_diamond_cloud_sample() {
    const TEST: &str = "slush_large_conditional_write_diamond_cloud_sample";
    let Some(protocol) = tlx_testkit::require_third_party(TEST, "Examples/specifications/SlushProtocol") else {
        return;
    };
    let tla_path = protocol.join("Slush.tla");
    let cfg_path = protocol.join("SlushLarge.cfg");
    let tla = std::fs::read_to_string(&tla_path).expect("read Slush.tla");
    let cfg = std::fs::read_to_string(&cfg_path).expect("read SlushLarge.cfg");
    let model = spec::load(&tla, &cfg);
    let candidates = actions_named(&model, "RequireColorAssignment");
    assert_eq!(candidates.len(), 4, "expected four RequireColorAssignment instances: {:?}", model.action_names());
    let candidate_refs: Vec<ActionRef> = candidates.iter().map(|&index| action_ref(&model, index)).collect();

    let mut baseline = spec::load(&tla, &cfg);
    let outcome = autosym::apply_reductions(&mut baseline, &ReductionOptions::default()).expect("baseline reductions");
    let priority_count = baseline.tau_action_count();
    let priority_refs: Vec<ActionRef> = (0..priority_count).map(|index| action_ref(&baseline, index)).collect();
    assert_eq!(priority_count, 4, "expected four already-prioritized loop instances");
    assert!(priority_refs.iter().all(|action| action.name == "ExecuteSlushLoop"), "baseline priority list changed: {priority_refs:?}");
    let (symmetry_group, pipeline_details) = match &outcome.kind {
        ReductionKind::Applied { pipeline, symmetry } => (
            symmetry.as_ref().map(|applied| applied.group.clone()),
            pipeline.stages.iter().map(|stage| format!("{}: {:?}", stage.rule, stage.details)).collect::<Vec<_>>(),
        ),
        other => panic!("unexpected baseline reduction kind: {other:?}"),
    };
    let symmetry_group = symmetry_group.expect("baseline symmetry group");
    assert!(symmetry_group.contains("order 24"), "baseline symmetry changed: {symmetry_group}");
    assert!(pipeline_details.iter().any(|details| details.contains("ExecuteSlushLoop")), "{pipeline_details:?}");

    let sample_started = Instant::now();
    let sampled = tlx_testkit::corpus::sample_states(&tla_path, &cfg_path, CLOUD_MAX_STATES, CLOUD_SAMPLE_TIME)
        .expect("bounded SlushLarge state sample");
    let sample_elapsed = sample_started.elapsed();
    let sample_status = if sampled.len() >= CLOUD_MAX_STATES {
        "truncated at the state bound"
    } else if sample_elapsed >= CLOUD_SAMPLE_TIME {
        "truncated at the time budget"
    } else {
        "exhausted the bounded BFS sample"
    };

    let priority_actions: Vec<usize> = priority_refs
        .iter()
        .map(|priority| {
            let wanted = priority.label();
            (0..model.actions().len())
                .find(|&index| action_ref(&model, index).label() == wanted)
                .unwrap_or_else(|| panic!("baseline priority action {wanted} not found in the unreduced model"))
        })
        .collect();
    let report = cloud_check_sample(&model, &candidates, &priority_actions, &sampled);
    cloud_print_report(&report, &priority_refs, &pipeline_details, &symmetry_group, &candidate_refs, sample_status, sample_elapsed);
    assert!(report.sampled_states > 0, "zero sampled states");
    assert!(report.checked_pairs > 0, "zero positive pair coverage");
    assert!(report.candidate_enabled_states > 0, "zero candidate-enabled states");
    assert!(!report.check_truncated, "pair-check time budget truncated the sample audit");
    assert_eq!(report.witness_count, 0, "SlushLarge refuted a candidate pair; reproduced witnesses above");
}

fn cloud_check_sample(
    model: &InterpModel,
    candidates: &[usize],
    priority_actions: &[usize],
    sampled: &[std::sync::Arc<[Value]>],
) -> CloudReport {
    let action_count = model.actions().len();
    let mut report = CloudReport { sampled_states: sampled.len(), ..CloudReport::default() };
    let check_started = Instant::now();
    for vals in sampled {
        if check_started.elapsed() >= CLOUD_CHECK_TIME {
            report.check_truncated = true;
            break;
        }
        let state = State::new(vals.clone(), 1, 0);
        if let Some(reason) = safety_violation(model, &state).expect("sample invariant evaluation") {
            panic!("sampled SlushLarge state violates {reason}: {}", render_state(model, &state));
        }
        assert!(constraint_holds(model, &state).expect("sample constraint evaluation"));
        let mut enabled = vec![false; action_count];
        for (action, slot) in enabled.iter_mut().enumerate() {
            *slot = !enumerate_for_cloud(model, &state, action).is_empty();
        }
        let enabled_candidates: Vec<usize> = candidates.iter().copied().filter(|&r| enabled[r]).collect();
        if enabled_candidates.is_empty() {
            report.checked_sample_states += 1;
            continue;
        }
        report.candidate_enabled_states += 1;
        if priority_actions.iter().all(|&action| !enabled[action]) {
            report.candidate_enabled_no_priority_states += 1;
            let competing = enabled_candidates.iter().any(|&r| (0..action_count).any(|b| b != r && enabled[b]));
            if competing {
                report.competing_no_priority_states += 1;
            }
        }
        'pair_loop: for &r in &enabled_candidates {
            for (b, &b_enabled) in enabled.iter().enumerate() {
                if b == r || !b_enabled {
                    continue;
                }
                if check_started.elapsed() >= CLOUD_CHECK_TIME {
                    report.check_truncated = true;
                    break 'pair_loop;
                }
                report.checked_pairs += 1;
                match check_pair(model, &state, r, b) {
                    Ok(evidence) => {
                        assert!(evidence.b_enabled);
                        let writer = action_ref(model, b);
                        let stats = report.per_writer.entry(writer.name.clone()).or_default();
                        stats.pairs += 1;
                        stats.direct += evidence.direct;
                        stats.joined += evidence.joined;
                        report.direct += evidence.direct;
                        report.joined += evidence.joined;
                    }
                    Err(witness) => match witness.kind {
                        WitnessKind::EvaluationError | WitnessKind::TruncatedEnumeration => {
                            panic!("{}", witness.render(model));
                        }
                        _ => {
                            report.witness_count += 1;
                            if report.witnesses.len() < MAX_RETAINED_WITNESSES {
                                report.witnesses.push(witness.render(model));
                            }
                        }
                    },
                }
            }
        }
        report.checked_sample_states += 1;
        if report.check_truncated {
            break;
        }
    }
    report
}

fn cloud_print_report(
    report: &CloudReport,
    priority_refs: &[ActionRef],
    pipeline_details: &[String],
    symmetry_group: &str,
    candidate_refs: &[ActionRef],
    sample_status: &str,
    sample_elapsed: Duration,
) {
    eprintln!("SlushLarge conditional-write confluence sample");
    eprintln!("  input: third_party/Examples/specifications/SlushProtocol/Slush.tla + SlushLarge.cfg");
    eprintln!("  Examples revision: {PINNED_EXAMPLES_REVISION}");
    eprintln!(
        "  bounds: sample max_states={CLOUD_MAX_STATES}, sample time={CLOUD_SAMPLE_TIME:?}, pair-check time={CLOUD_CHECK_TIME:?}, retained witnesses={MAX_RETAINED_WITNESSES}"
    );
    eprintln!(
        "  actual coverage: sampled states={} ({sample_status}; elapsed {:?}), pair-checked states={} (pair-check truncated: {})",
        report.sampled_states, sample_elapsed, report.checked_sample_states, report.check_truncated
    );
    eprintln!(
        "  baseline priority list ({}): {}",
        priority_refs.len(),
        priority_refs.iter().map(ActionRef::label).collect::<Vec<_>>().join(", ")
    );
    eprintln!("  baseline pipeline: {}", pipeline_details.join("; "));
    eprintln!("  baseline symmetry: {symmetry_group}");
    eprintln!(
        "  candidate actions ({}): {}",
        candidate_refs.len(),
        candidate_refs.iter().map(ActionRef::label).collect::<Vec<_>>().join(", ")
    );
    eprintln!("  distinct candidate-enabled states: {}", report.candidate_enabled_states);
    eprintln!("  candidate-enabled states with no prioritized action firing: {}", report.candidate_enabled_no_priority_states);
    eprintln!("  ... of those with competing sibling actions: {}", report.competing_no_priority_states);
    eprintln!("  co-enabled pairs by writer:");
    for (writer, stats) in &report.per_writer {
        eprintln!("    {writer}: pairs={} direct={} joined={}", stats.pairs, stats.direct, stats.joined);
    }
    eprintln!(
        "  totals: pairs={} direct={} joined={} refutation witnesses={}",
        report.checked_pairs, report.direct, report.joined, report.witness_count
    );
    for witness in &report.witnesses {
        eprintln!("  witness:\n{witness}");
    }
    eprintln!(
        "  sampling bias: bounded BFS from Init visits shallow states first and stops at the state/time bound; \
the reported opportunity counts lower-bound full-run prevalence and are not uniform over the full SlushLarge graph."
    );
}
