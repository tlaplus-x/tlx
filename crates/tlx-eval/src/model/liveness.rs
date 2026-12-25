//! Liveness obligations of a model (design.md §7.4): the temporal parts of
//! the PROPERTYs and the fairness of the SPECIFICATION, translated into
//! formulas over *atoms* — state predicates evaluated on states and action
//! predicates evaluated on steps — that the liveness checker (tlx-live)
//! decides on the behavior graph.

use std::collections::HashMap;
use std::sync::Arc;

use tlx_live::Ltl;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;
use tlx_value::Value;

use super::spec::{bind_op_args, resolve_op, try_is_action_free_in, try_is_temporal_expr_in, ResolvedOp};
use crate::env::Env;
use crate::error::{ConfigErrorKind, EResult, EvalError};
use crate::eval::Ctx;
use crate::interp::Interp;

/// A predicate in the environment of its (possibly quantified) occurrence.
#[derive(Clone)]
pub struct Atom {
    pub expr: Expr,
    pub env: Env,
}

/// How a state atom is computed.
#[derive(Clone)]
pub enum StateAtom {
    /// A state predicate, evaluated on the state.
    Pred(Atom),
    /// `ENABLED <<A>>_v` of a fairness condition where every `<<A>>_v`
    /// step is a step of the next-state relation (A is the next-state
    /// relation or a disjunct of it, see `Builder::covered`): whether some
    /// step of the behavior graph from the state (stuttering included,
    /// steps leaving the constraints too) is an `<<A>>_v` step, i.e. action
    /// atom `.0` holds on an outgoing edge. `.1` is the predicate itself
    /// (`ENABLED <<A>>_v`), for evaluating it directly as TLC does (see
    /// `LiveSpec::eval_state_atom`). Fairness of other actions (outside the
    /// next-state relation, or subactions with fewer constraints) is a
    /// `Pred` atom: TLC evaluates ENABLED on the state (LNStateEnabled),
    /// whatever the next-state relation allows.
    EnabledVia(u32, Atom),
}

/// `WF_v(A)` / `SF_v(A)` of the SPECIFICATION: `enabled` is the state atom
/// `ENABLED <<A>>_v`, `taken` the action atom `<<A>>_v`.
#[derive(Clone, Copy, Debug)]
pub struct Fair {
    pub strong: bool,
    pub enabled: u32,
    pub taken: u32,
}

/// A liveness vector whose mutable access starts a new cache generation.
/// Keeping mutation behind `DerefMut` covers element replacement as well as
/// Vec operations. A cached generation retains its allocation, so a later
/// vector cannot acquire the same identity even after its owner is dropped.
pub struct LiveCacheVec<T> {
    values: Vec<T>,
    generation: Arc<()>,
}

impl<T> Default for LiveCacheVec<T> {
    fn default() -> Self {
        Self { values: Vec::new(), generation: Arc::new(()) }
    }
}

impl<T: Clone> Clone for LiveCacheVec<T> {
    fn clone(&self) -> Self {
        Self { values: self.values.clone(), generation: Arc::new(()) }
    }
}

impl<T> std::ops::Deref for LiveCacheVec<T> {
    type Target = Vec<T>;

    fn deref(&self) -> &Self::Target {
        &self.values
    }
}

impl<T> std::ops::DerefMut for LiveCacheVec<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.generation = Arc::new(());
        &mut self.values
    }
}

/// Everything the liveness checker needs.
#[derive(Clone, Default)]
pub struct LiveSpec {
    pub state_atoms: Vec<StateAtom>,
    pub action_atoms: LiveCacheVec<Atom>,
    /// One formula per temporal PROPERTY part (with its property's name),
    /// under the non-fairness temporal conjuncts of the SPECIFICATION.
    pub props: Vec<(String, Ltl)>,
    /// The formula of each part of `props` alone (TLC evaluates these on a
    /// counterexample to name the properties it violates).
    pub alone: Vec<Ltl>,
    pub fairness: Vec<Fair>,
    /// Propositional state-predicate check trees evaluated with left-to-right
    /// short-circuiting on every expanded state (`OrderOfSolution.checkState` +
    /// strong fairness `<>[]~enabled`), populated by `tlx_live::schedule_checks`.
    pub check_state: Vec<tlx_live::CheckExpr>,
    /// Propositional action-predicate check trees evaluated with left-to-right
    /// short-circuiting on every outgoing step `(s, t)` and `(s, s)`
    /// (`OrderOfSolution.checkAction`, weak/strong fairness, and state-guarded
    /// tableau action literals), populated by `tlx_live::schedule_checks`.
    pub check_action: Vec<tlx_live::CheckExpr>,
    /// Prefix-shared check trie over ordered `(atom, positive)` state-literal
    /// paths for every reachable static `TBGraphNode` across the properties'
    /// tableaux, populated by `tlx_live::schedule_checks` and evaluated
    /// depth-first with short-circuiting.
    pub tableau: tlx_live::StateCheckTrie,
    /// Ordered initial-node consistency check trie, built lazily when locating
    /// a liveness evaluation error on an initial state.
    initial_checks: std::sync::OnceLock<Result<tlx_live::StateCheckTrie, tlx_live::LiveLimitError>>,
    /// Cached result of whether any state or action atom reaches an effectful
    /// builtin (`TLCGet`/`TLCSet`, `Print`/`PrintT`, IO, random, `Trace`).
    pub(super) has_effects: std::sync::OnceLock<bool>,
    /// Per action atom (missing: `FromSteps::No`): whether it is an
    /// `<<A>>_v` evaluated from the enumeration of A's steps (see `Steps`).
    pub from_steps: LiveCacheVec<FromSteps>,
    /// Per action atom (missing: false): an `<<A>>_v` such that every step
    /// of the next-state relation is an A-step (see `Builder::covers_next`,
    /// e.g. the `<<Next>>_vars` of `WF_vars(Next)`). The atoms are only
    /// evaluated on steps of the behavior graph, which are steps of the
    /// next-state relation (or stuttering steps), so there it is whether
    /// `v` changes (`step_atom`). The model clears it with VIEW or
    /// SYMMETRY, where a counterexample's cycle may close on a state that is
    /// not a successor of its last state.
    pub next_steps: Vec<bool>,
    /// Per state atom (missing: None): for an `ENABLED <<A>>_v` `Pred`
    /// atom of a fairness condition, the action atom `<<A>>_v` (a
    /// `from_steps` one) whose enumeration of A's steps decides it in
    /// `state_bits` (see `Steps::enabled`); otherwise, and where that
    /// fails, the predicate is evaluated.
    pub enabled_steps: Vec<Option<u32>>,
    /// The `<<A>>_v` atoms decided by the actions of the model that
    /// generate a step (see `label_actions`, `tlx_runtime::ActionMasks`).
    pub action_masks: Option<tlx_runtime::ActionMasks>,
}

/// How an action atom `<<A>>_v` is evaluated on the steps from a state
/// (see `Steps`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FromSteps {
    /// On each step.
    #[default]
    No,
    /// From the enumeration of A: every step of A is a step of the
    /// next-state relation (see `Builder::covered`), so enumerating A costs
    /// at most as much as generating the successors.
    Covered,
    /// From the enumeration of A while it has at most `STEPS_BOUND` steps
    /// from the state (A is not part of the next-state relation: it may
    /// have many more steps than the state has successors).
    Bounded,
}

/// The most A-steps from a state enumerated for a `FromSteps::Bounded`
/// atom; after `STEPS_OVER` states with more, the atom is evaluated on each
/// step.
const STEPS_BOUND: usize = 64;
const STEPS_OVER: u32 = 8;

impl LiveSpec {
    pub fn is_empty(&self) -> bool {
        self.props.is_empty()
    }

    /// If `expr` is a standalone weak-fairness check (`~en \/ t` or `en /\ ~t`),
    /// return `(en, t)`. Its `en` atom is unguarded on every expanded state.
    pub fn standalone_wf(expr: &tlx_live::CheckExpr) -> Option<(usize, usize)> {
        use tlx_live::CheckExpr;
        match expr {
            CheckExpr::Or(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
                (CheckExpr::Not(inner), &CheckExpr::Action(t)) => match &**inner {
                    &CheckExpr::State(en) => Some((en as usize, t as usize)),
                    _ => None,
                },
                _ => None,
            },
            CheckExpr::And(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
                (&CheckExpr::State(en), CheckExpr::Not(inner)) => match &**inner {
                    &CheckExpr::Action(t) => Some((en as usize, t as usize)),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// If `expr` is a standalone weak-fairness check (`~en \/ t` or `en /\ ~t`)
    /// whose `en` is a covered `StateAtom::EnabledVia(t, _)`, return `(en, t)`.
    pub fn standalone_wf_enabled_via(&self, expr: &tlx_live::CheckExpr) -> Option<(usize, usize)> {
        let (en, t) = Self::standalone_wf(expr)?;
        matches!(self.state_atoms.get(en), Some(StateAtom::EnabledVia(a, _)) if *a as usize == t).then_some((en, t))
    }

    /// Evaluate a [`tlx_live::CheckExpr`] left-to-right with short-circuiting,
    /// caching state-atom verdicts in `state_memo` and action-atom verdicts in
    /// `action_memo`.
    pub fn eval_check_expr_into<E>(
        expr: &tlx_live::CheckExpr,
        state_memo: &mut tlx_live::AtomMemo,
        action_memo: &mut tlx_live::AtomMemo,
        eval_state: &mut impl FnMut(usize) -> Result<bool, E>,
        eval_action: &mut impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<bool, E> {
        expr.eval(
            &mut |atom| {
                let idx = atom as usize;
                match state_memo.get(idx) {
                    Some(b) => Ok(b),
                    None => {
                        let b = eval_state(idx)?;
                        state_memo.set(idx, b);
                        Ok(b)
                    }
                }
            },
            &mut |atom| {
                let idx = atom as usize;
                match action_memo.get(idx) {
                    Some(b) => Ok(b),
                    None => {
                        let b = eval_action(idx)?;
                        action_memo.set(idx, b);
                        Ok(b)
                    }
                }
            },
        )
    }

    /// Evaluate a prefix-shared state-predicate check trie depth-first with
    /// short-circuiting and per-state memoization into `memo`.
    fn eval_trie_into<E>(
        trie: &tlx_live::StateCheckTrie,
        memo: &mut tlx_live::AtomMemo,
        eval: &mut impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<(), E> {
        trie.eval(|atom, positive| {
            let idx = atom as usize;
            let holds = match memo.get(idx) {
                Some(b) => b,
                None => {
                    let b = eval(idx)?;
                    memo.set(idx, b);
                    b
                }
            };
            Ok(holds == positive)
        })
    }

    /// Evaluate `check_state` PEM trees (with propositional short-circuiting),
    /// any uncached standalone weak-fairness `enabled` guard, and then `tableau`
    /// depth-first with short-circuiting, reusing atom verdicts in `memo`.
    pub fn eval_state_checks_into<E>(
        &self,
        memo: &mut tlx_live::AtomMemo,
        eval: &mut impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<(), E> {
        memo.ensure(self.state_atoms.len());
        let mut no_action = tlx_live::AtomMemo::default();
        for expr in &self.check_state {
            Self::eval_check_expr_into(expr, memo, &mut no_action, eval, &mut |_| unreachable!("action atom in check_state"))?;
        }
        for expr in &self.check_action {
            if let Some((en, _)) = Self::standalone_wf(expr) {
                if memo.get(en).is_none() {
                    let b = eval(en)?;
                    memo.set(en, b);
                }
            }
        }
        Self::eval_trie_into(&self.tableau, memo, eval)
    }

    /// Prefix-shared ordered state-predicate checks for the initial tableau
    /// nodes (`0..initNodeCnt`), computed once via `tableau_initial_checks`.
    pub fn initial_tableau_checks(&self) -> Result<&tlx_live::StateCheckTrie, &tlx_live::LiveLimitError> {
        self.initial_checks
            .get_or_init(|| {
                let fairness = self
                    .fairness
                    .iter()
                    .map(|f| tlx_live::Fairness { strong: f.strong, enabled: f.enabled, taken: f.taken })
                    .collect::<Vec<_>>();
                tlx_live::tableau_initial_checks(self.props.iter().map(|(_, f)| f), &fairness)
            })
            .as_ref()
    }

    /// Evaluate the initial-node tableau check trie (`tableau_initial_checks`)
    /// depth-first with short-circuiting using caller-supplied evaluator `eval`.
    pub fn eval_initial_tableau_with<E>(
        &self,
        mut eval: impl FnMut(usize) -> Result<bool, E>,
        map_limit: impl FnOnce(&tlx_live::LiveLimitError) -> E,
    ) -> Result<(), E> {
        let checks = self.initial_tableau_checks().map_err(map_limit)?;
        let mut memo = tlx_live::AtomMemo::new(self.state_atoms.len());
        Self::eval_trie_into(checks, &mut memo, &mut eval)
    }

    /// Evaluate `tableau` depth-first with short-circuiting using caller-supplied
    /// atom evaluator `eval`.
    pub fn eval_tableau_with<E>(&self, mut eval: impl FnMut(usize) -> Result<bool, E>) -> Result<(), E> {
        let mut memo = tlx_live::AtomMemo::new(self.state_atoms.len());
        Self::eval_trie_into(&self.tableau, &mut memo, &mut eval)
    }

    /// Evaluate `tableau` depth-first with short-circuiting and return the packed
    /// bitvector of evaluated state atoms (unreached atoms remain 0).
    pub fn eval_tableau_bits_with<E>(&self, mut eval: impl FnMut(usize) -> Result<bool, E>) -> Result<Vec<u64>, E> {
        let n = self.state_atoms.len();
        let mut memo = tlx_live::AtomMemo::new(n);
        Self::eval_trie_into(&self.tableau, &mut memo, &mut eval)?;
        Ok(memo.to_bits(n))
    }

    /// Evaluate `check_state` and `tableau` into an existing per-source-state
    /// `memo` (preserving verdicts already cached during `check_action`), and
    /// return the packed bitvector of state atoms (unreached atoms remain 0).
    pub fn eval_state_bits_in<E>(
        &self,
        memo: &mut tlx_live::AtomMemo,
        mut eval: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<Vec<u64>, E> {
        let n = self.state_atoms.len();
        self.eval_state_checks_into(memo, &mut eval)?;
        Ok(memo.to_bits(n))
    }

    /// Evaluate `check_action` PEM and guarded tableau-action trees
    /// left-to-right with short-circuiting, caching source-state atom verdicts
    /// in `state_memo` and returning the packed action-atom bitvector for this
    /// step (unreached action atoms remain 0).
    pub fn eval_action_bits_with<E>(
        &self,
        state_memo: &mut tlx_live::AtomMemo,
        mut eval_state: impl FnMut(usize) -> Result<bool, E>,
        mut eval_action: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<Vec<u64>, E> {
        let n_act = self.action_atoms.len();
        state_memo.ensure(self.state_atoms.len());
        let mut action_memo = tlx_live::AtomMemo::new(n_act);
        for expr in &self.check_action {
            Self::eval_check_expr_into(expr, state_memo, &mut action_memo, &mut eval_state, &mut eval_action)?;
        }
        Ok(action_memo.to_bits(n_act))
    }

    /// Whether any state atom derives `ENABLED` from outgoing action-atom bits
    /// (`StateAtom::EnabledVia`), requiring constraint-rejected transitions to
    /// evaluate those `ENABLED`-only action atoms.
    pub fn has_enabled_via(&self) -> bool {
        self.state_atoms.iter().any(|a| matches!(a, StateAtom::EnabledVia(..)))
    }

    /// Evaluate `StateAtom::EnabledVia` action atoms on a rejected step,
    /// skipping already-cached or already-deferred atoms and deferring
    /// speculative non-control errors to `memo.mark_direct_enabled` so
    /// `state_in` evaluates `ENABLED` directly in true source order.
    pub fn eval_rejected_action_bits_with<E>(
        &self,
        memo: &mut tlx_runtime::SourceMemo,
        mut eval_action: impl FnMut(usize) -> Result<bool, E>,
        mut is_control: impl FnMut(&E) -> bool,
    ) -> Result<Vec<u64>, E> {
        let n_act = self.action_atoms.len();
        let mut bits = vec![0u64; n_act.div_ceil(64)];
        let mut seen = vec![false; n_act];
        for (state_idx, atom) in self.state_atoms.iter().enumerate() {
            let StateAtom::EnabledVia(t, _) = atom else { continue };
            let k = *t as usize;
            if seen[k] || memo.state.get(state_idx).is_some() || memo.needs_direct_enabled(k) {
                continue;
            }
            seen[k] = true;
            match eval_action(k) {
                Ok(true) => bits[k / 64] |= 1u64 << (k % 64),
                Ok(false) => {}
                Err(e) if is_control(&e) => return Err(e),
                Err(_) => memo.mark_direct_enabled(k),
            }
        }
        Ok(bits)
    }

    /// Evaluate the initial-node tableau state-predicate checks on `s` at
    /// `level` (matching TLC's `LiveCheck.addInitState`).
    pub fn eval_initial_tableau(&self, ip: &Arc<Interp>, s: &[Value], level: u32) -> EResult<()> {
        let cx = Ctx::state(s, level);
        self.eval_initial_tableau_with(|i| self.eval_state_atom_ctx(ip, i, &cx), |e| EvalError::new(e.to_string()))
    }

    /// Evaluate the tableaux' ordered state-predicate checks on `s` at `level`
    /// (`TLCGet("level")`, as TLC's `s0.getLevel()`), short-circuiting each
    /// subtree on its first mismatch.
    pub fn eval_tableau(&self, ip: &Arc<Interp>, s: &[Value], level: u32) -> EResult<()> {
        let cx = Ctx::state(s, level);
        self.eval_tableau_with(|i| self.eval_state_atom_ctx(ip, i, &cx))
    }

    /// State atom `i` on `s` at `level`, consulting `STEPS` for `enabled_steps`
    /// `Pred` atoms and direct `ENABLED` evaluation for `EnabledVia` atoms.
    fn eval_state_with_steps(
        &self,
        ip: &Arc<Interp>,
        steps: &std::cell::RefCell<Steps>,
        i: usize,
        s: &[Value],
        level: u32,
        cx: &Ctx<'_>,
    ) -> EResult<bool> {
        match &self.state_atoms[i] {
            StateAtom::Pred(a) => {
                if !ip.bypass_fast_paths() {
                    if let Some(t) = self.enabled_steps.get(i).copied().flatten() {
                        let cached = {
                            let mut st = steps.borrow_mut();
                            st.from(self, ip, s, level);
                            st.enabled(self, ip, t as usize, s, level)
                        };
                        if let Some(b) = cached {
                            return Ok(b);
                        }
                    }
                }
                ip.eval_bool(&a.expr, &a.env, cx)
            }
            StateAtom::EnabledVia(_, a) => ip.eval_bool(&a.expr, &a.env, cx),
        }
    }

    /// The bits of the state atoms on state `s` (at `level`) whose outgoing
    /// steps have the action-atom bits `out`, reusing and completing `memo`.
    pub fn state_bits_in(
        &self,
        ip: &Arc<Interp>,
        memo: &mut tlx_runtime::SourceMemo,
        s: &[Value],
        level: u32,
        out: &[&[u64]],
    ) -> EResult<Vec<u64>> {
        let cx = Ctx::state(s, level);
        let (state_memo, direct) = memo.split_state();
        STEPS.with(|steps| {
            self.eval_state_bits_in(state_memo, |i| match &self.state_atoms[i] {
                StateAtom::Pred(_) => self.eval_state_with_steps(ip, steps, i, s, level, &cx),
                StateAtom::EnabledVia(t, a) if tlx_runtime::SourceMemo::bit_set(direct, *t as usize) => ip.eval_bool(&a.expr, &a.env, &cx),
                StateAtom::EnabledVia(t, _) => Ok(out.iter().any(|b| b[*t as usize / 64] >> (t % 64) & 1 == 1)),
            })
        })
    }

    /// The bits of the state atoms on state `s` (at `level`) whose outgoing
    /// steps have the action-atom bits `out`: evaluates `check_state` and
    /// `tableau` with short-circuiting.
    pub fn state_bits(&self, ip: &Arc<Interp>, s: &[Value], level: u32, out: &[&[u64]]) -> EResult<Vec<u64>> {
        let mut memo = tlx_runtime::SourceMemo::new(self.state_atoms.len());
        self.state_bits_in(ip, &mut memo, s, level, out)
    }

    /// The bits of the tableau state atoms reached on `s` via per-particle
    /// short-circuiting (unreached and non-tableau atoms remain 0).
    pub fn tableau_bits(&self, ip: &Arc<Interp>, s: &[Value], level: u32) -> EResult<Vec<u64>> {
        let cx = Ctx::state(s, level);
        self.eval_tableau_bits_with(|i| self.eval_state_atom_ctx(ip, i, &cx))
    }

    /// State atom `i` on `cx`, evaluated directly (an `EnabledVia` atom as its
    /// predicate `ENABLED <<A>>_v`).
    fn eval_state_atom_ctx(&self, ip: &Arc<Interp>, i: usize, cx: &Ctx<'_>) -> EResult<bool> {
        let (StateAtom::Pred(a) | StateAtom::EnabledVia(_, a)) = &self.state_atoms[i];
        ip.eval_bool(&a.expr, &a.env, cx)
    }

    /// State atom `i` on `s` (at `level`), evaluated directly (an
    /// `EnabledVia` atom as its predicate `ENABLED <<A>>_v`).
    pub fn eval_state_atom(&self, ip: &Arc<Interp>, i: usize, s: &[Value], level: u32) -> EResult<bool> {
        self.eval_state_atom_ctx(ip, i, &Ctx::state(s, level))
    }

    /// Action atom `i` on the step `s -> t` of the behavior graph, if it is
    /// a `next_steps` atom and its `v` evaluates on both states.
    pub fn step_atom(&self, ip: &Arc<Interp>, i: usize, s: &[Value], t: &[Value], level: u32) -> Option<bool> {
        if ip.bypass_fast_paths() || !self.next_steps.get(i).is_some_and(|&b| b) {
            return None;
        }
        let a = &self.action_atoms[i];
        let ExprKind::AngleAction { sub, .. } = &*a.expr.kind else { return None };
        let vs = ip.eval(sub, &a.env, &Ctx::state(s, level)).ok()?;
        let vt = ip.eval(sub, &a.env, &Ctx::state(t, level + 1)).ok()?;
        Some(!tlx_value::order::eq_tlc(&vs, &vt).ok()?)
    }

    /// The `<<A>>_v` atoms whose A is a union of the model's `actions`
    /// (each of A's disjuncts is an action: the same expression in an
    /// environment with the same bindings, see `leaves`): A's steps from a
    /// state are the successors these actions generate, so on a step
    /// generated by another action the atom holds only if one of them
    /// generates the same successor (`action_masks`). Action atoms that guard
    /// short-circuiting of a later operand in `check_action` are excluded so
    /// branching always sees their exact value before `EdgeRec::share_decided`
    /// merges duplicate targets. Not with VIEW or SYMMETRY (the caller does
    /// not set it then: steps to states with the same fingerprint need not be
    /// steps to the same state).
    pub fn label_actions(&mut self, ip: &Arc<Interp>, actions: &[crate::enumerate::Action]) {
        let mut guard_actions = vec![false; self.action_atoms.len()];
        let mut guards = Vec::new();
        for expr in &self.check_action {
            expr.collect_guard_actions(&mut guards);
        }
        for a in guards {
            if let Some(slot) = guard_actions.get_mut(a as usize) {
                *slot = true;
            }
        }
        let mut by_expr: HashMap<*const ExprKind, Vec<usize>> = HashMap::new();
        for (j, a) in actions.iter().enumerate() {
            by_expr.entry(Arc::as_ptr(&a.expr.kind)).or_default().push(j);
        }
        let words = self.action_atoms.len().div_ceil(64);
        let mut decided = vec![0u64; words];
        let mut per_action = vec![vec![0u64; words]; actions.len()];
        for (i, atom) in self.action_atoms.iter().enumerate() {
            if guard_actions[i] {
                continue;
            }
            let ExprKind::AngleAction { action, .. } = &*atom.expr.kind else { continue };
            let mut mine = Vec::new();
            leaves(ip, action, &atom.env, &mut mine);
            let mut of = Vec::new();
            let all = !mine.is_empty()
                && mine.iter().all(|(e, env)| {
                    let before = of.len();
                    for &j in by_expr.get(&Arc::as_ptr(&e.kind)).into_iter().flatten() {
                        if env.same_bindings(&actions[j].env, &ip.prog) {
                            of.push(j);
                        }
                    }
                    of.len() > before
                });
            if all {
                decided[i / 64] |= 1 << (i % 64);
                for j in of {
                    per_action[j][i / 64] |= 1 << (i % 64);
                }
            }
        }
        let masks = tlx_runtime::ActionMasks::new(decided, per_action);
        self.action_masks = masks.any().then_some(masks);
    }

    /// Action atom `i` on the step `s -> t` (`s` at `level`).
    pub fn eval_action_atom(&self, ip: &Arc<Interp>, i: usize, s: &[Value], t: &[Value], level: u32) -> EResult<bool> {
        let t1: Vec<Option<Value>> = t.iter().cloned().map(Some).collect();
        self.eval_action_atom_ctx(ip, i, s, &t1, level)
    }

    /// Evaluate action atom `i` on `s -> t1` (`s` at `level`), matching TLC's
    /// `LNAction.eval`: a top-level `<<A>>_v` atom (from `OPCODE_aa`, `WF`, or
    /// `SF`, where `LNAction.subscript != null`) checks `v' # v` first and
    /// short-circuits `A` on stuttering steps (`v' = v`), while other action
    /// atoms (including `[A]_v`, where `LNAction.subscript == null`) delegate
    /// directly to `Interp::eval_bool` (`Tool.evalApplImpl`).
    fn eval_action_atom_ctx(&self, ip: &Arc<Interp>, i: usize, s: &[Value], t1: &[Option<Value>], level: u32) -> EResult<bool> {
        let a = &self.action_atoms[i];
        let cx = Ctx::action(s, t1, level);
        if let ExprKind::AngleAction { action, sub } = &*a.expr.kind {
            return Ok(!ip.unchanged(sub, &a.env, &cx)? && ip.eval_bool(action, &a.env, &cx)?);
        }
        ip.eval_bool(&a.expr, &a.env, &cx)
    }

    /// Validate `v` on `s` and `t` and their equality for an `action_masks`-skipped
    /// `<<A>>_v` atom (`LNAction.eval` checks `v' # v` before `A`, so a masked edge
    /// can skip `A` only after confirming `v` evaluates and compares on `s -> t`).
    pub fn check_masked_action_sub(&self, ip: &Arc<Interp>, i: usize, s: &[Value], t: &[Value], level: u32) -> EResult<()> {
        let mut t1 = None;
        self.check_masked_action_sub_with(ip, i, s, t, &mut t1, level)
    }

    fn check_masked_action_sub_with(
        &self,
        ip: &Arc<Interp>,
        i: usize,
        s: &[Value],
        t: &[Value],
        t1: &mut Option<Vec<Option<Value>>>,
        level: u32,
    ) -> EResult<()> {
        let a = &self.action_atoms[i];
        let ExprKind::AngleAction { sub, .. } = &*a.expr.kind else { return Ok(()) };
        if let ExprKind::Var(v) = &*sub.kind {
            if let (Some(vs), Some(vt)) = (s.get(v.idx()), t.get(v.idx())) {
                let _ = tlx_value::order::eq_tlc(vs, vt)?;
                return Ok(());
            }
        }
        let t1 = t1.get_or_insert_with(|| t.iter().cloned().map(Some).collect());
        let _ = ip.unchanged(sub, &a.env, &Ctx::action(s, t1, level))?;
        Ok(())
    }

    /// The bits of the action atoms on the step `s -> t` (`s` at `level`).
    pub fn action_bits(&self, ip: &Arc<Interp>, s: &[Value], t: &[Value], level: u32) -> EResult<Vec<u64>> {
        self.action_bits_only(ip, s, t, level, None)
    }

    /// The bits of the action atoms on the step `s -> t` (`s` at `level`), with
    /// `mask` only those of the atoms in it (the others 0).
    pub fn action_bits_only(&self, ip: &Arc<Interp>, s: &[Value], t: &[Value], level: u32, mask: Option<&[u64]>) -> EResult<Vec<u64>> {
        let mut state_memo = tlx_live::AtomMemo::new(self.state_atoms.len());
        self.action_bits_in(ip, &mut state_memo, s, t, level, mask)
    }

    /// Evaluate action atom `i` on `s -> t` (`s` at `level`), trying `step_atom`
    /// and `STEPS` (unless `bypass` is set for `TLX_PARANOID=1`) before falling
    /// back to direct `eval_action_atom_ctx`.
    #[allow(clippy::too_many_arguments, reason = "shares per-step caches across admitted and rejected action evaluation")]
    fn eval_step_action_atom(
        &self,
        ip: &Arc<Interp>,
        steps: &std::cell::RefCell<Steps>,
        i: usize,
        s: &[Value],
        t: &[Value],
        level: u32,
        bypass: bool,
        th: &std::cell::OnceCell<u64>,
        t1: &mut Option<Vec<Option<Value>>>,
    ) -> EResult<bool> {
        let fast = if bypass {
            None
        } else {
            self.step_atom(ip, i, s, t, level).or_else(|| steps.borrow_mut().angle(self, ip, i, s, t, level, th))
        };
        match fast {
            Some(b) => Ok(b),
            None => {
                let t1 = t1.get_or_insert_with(|| t.iter().cloned().map(Some).collect());
                self.eval_action_atom_ctx(ip, i, s, t1, level)
            }
        }
    }

    /// The bits of the action atoms on the step `s -> t` (`s` at `level`),
    /// evaluating `check_action` with left-to-right short-circuiting and
    /// caching source-state atom verdicts in `state_memo`.
    pub fn action_bits_in(
        &self,
        ip: &Arc<Interp>,
        state_memo: &mut tlx_live::AtomMemo,
        s: &[Value],
        t: &[Value],
        level: u32,
        mask: Option<&[u64]>,
    ) -> EResult<Vec<u64>> {
        let cx = Ctx::state(s, level);
        let mut t1: Option<Vec<Option<Value>>> = None;
        let bypass = ip.bypass_fast_paths();
        STEPS.with(|steps| {
            if !bypass {
                steps.borrow_mut().from(self, ip, s, level);
            }
            let th = std::cell::OnceCell::new();
            let skip = |i: usize| mask.is_some_and(|m| m[i / 64] >> (i % 64) & 1 == 0);
            self.eval_action_bits_with(
                state_memo,
                |i| self.eval_state_with_steps(ip, steps, i, s, level, &cx),
                |i| {
                    if skip(i) {
                        self.check_masked_action_sub_with(ip, i, s, t, &mut t1, level)?;
                        return Ok(false);
                    }
                    self.eval_step_action_atom(ip, steps, i, s, t, level, bypass, &th, &mut t1)
                },
            )
        })
    }

    /// `ENABLED`-required (`StateAtom::EnabledVia`) action-atom bits on a
    /// constraint-rejected step `s -> t` (`s` at `level`).
    pub fn rejected_action_bits(
        &self,
        ip: &Arc<Interp>,
        memo: &mut tlx_runtime::SourceMemo,
        s: &[Value],
        t: &[Value],
        level: u32,
        mask: Option<&[u64]>,
    ) -> EResult<Vec<u64>> {
        if !self.has_enabled_via() {
            return Ok(vec![0u64; self.action_atoms.len().div_ceil(64)]);
        }
        let mut t1: Option<Vec<Option<Value>>> = None;
        let bypass = ip.bypass_fast_paths();
        STEPS.with(|steps| {
            if !bypass {
                steps.borrow_mut().from(self, ip, s, level);
            }
            let th = std::cell::OnceCell::new();
            self.eval_rejected_action_bits_with(
                memo,
                |i| {
                    if mask.is_some_and(|m| m[i / 64] >> (i % 64) & 1 == 0) {
                        return Ok(false);
                    }
                    self.eval_step_action_atom(ip, steps, i, s, t, level, bypass, &th, &mut t1)
                },
                |_| false,
            )
        })
    }

    /// Diagnostic (CODE-19 test seam): whether this thread's `STEPS` cache is
    /// currently populated for `(self, ip)`.
    #[doc(hidden)]
    pub fn steps_cache_active(&self, ip: &Arc<Interp>) -> bool {
        STEPS.with(|steps| steps.borrow().is_active(self, ip))
    }
}

mod steps;
pub(crate) use steps::evict_steps;
#[cfg(test)]
use steps::AngleSteps;
use steps::{Steps, STEPS};

/// Translate the temporal property parts (with names) under the temporal
/// conjuncts of the SPECIFICATION (fairness and other assumptions).
/// `next` is the next-state relation.
pub(super) fn live_spec(ip: &Arc<Interp>, props: &[(String, Expr)], spec_temporal: &[Expr], next: &Expr) -> EResult<LiveSpec> {
    let mut next_leaves = Vec::new();
    if !props.is_empty() {
        leaves(ip, next, &Env::default(), &mut next_leaves);
    }
    let mut b = Builder { ip, next_leaves, spec: LiveSpec::default(), expanding: 0, quant_bindings: 0, formula_nodes: 0 };
    if props.is_empty() {
        return Ok(b.spec);
    }
    let mut assumptions = Vec::new();
    for e in spec_temporal {
        b.assumption(e, &Env::default(), &mut assumptions).map_err(|e| e.with_config(ConfigErrorKind::Eval))?;
    }
    for (name, e) in props {
        let f = b.formula(e, &Env::default()).map_err(|e| e.with_config(ConfigErrorKind::Eval))?;
        let extra = ltl_size_bounded(&f, b.remaining_nodes());
        b.charge_nodes(extra, e.span).map_err(|e| e.with_config(ConfigErrorKind::Eval))?;
        b.spec.alone.push(f.clone());
        // Non-fairness temporal conjuncts of the spec become antecedents.
        let f = if assumptions.is_empty() {
            f
        } else {
            let mut extra_a = 2usize;
            for a in &assumptions {
                extra_a = extra_a.saturating_add(ltl_size_bounded(a, b.remaining_nodes().saturating_sub(extra_a)));
            }
            b.charge_nodes(extra_a, e.span).map_err(|e| e.with_config(ConfigErrorKind::Eval))?;
            Ltl::Or(vec![Ltl::Not(Box::new(Ltl::And(assumptions.clone()))), f])
        };
        b.spec.props.push((name.clone(), f));
    }
    let fairness: Vec<tlx_live::Fairness> =
        b.spec.fairness.iter().map(|f| tlx_live::Fairness { strong: f.strong, enabled: f.enabled, taken: f.taken }).collect();
    if !assumptions.is_empty() {
        let spec_check = Ltl::Not(Box::new(Ltl::And(assumptions)));
        tlx_live::check_size(&spec_check, &fairness).map_err(|e| EvalError::new(e).with_config(ConfigErrorKind::Eval))?;
    }
    for (_, f) in &b.spec.props {
        tlx_live::check_size(f, &fairness).map_err(|e| EvalError::new(e).with_config(ConfigErrorKind::Eval))?;
    }
    let mut checks = tlx_live::schedule_checks(b.spec.props.iter().map(|(_, f)| f), &fairness)
        .map_err(|e| EvalError::new(e.to_string()).with_config(ConfigErrorKind::Eval))?;
    if let Some((state_map, action_map)) = b.spec.prune_unreferenced_atoms(&checks.referenced_states, &checks.referenced_actions) {
        checks.remap_atoms(&state_map, &action_map);
    }
    let n_states = b.spec.state_atoms.len();
    let n_actions = b.spec.action_atoms.len();
    debug_assert!(checks.all_atoms_lt(n_states, n_actions));
    b.spec.check_state = checks.check_state;
    b.spec.check_action = checks.check_action;
    b.spec.tableau = checks.tableau;
    b.spec.next_steps = b
        .spec
        .action_atoms
        .iter()
        .map(|a| matches!(&*a.expr.kind, ExprKind::AngleAction { action, .. } if b.covers_next(action, &a.env)))
        .collect();
    Ok(b.spec)
}

impl LiveSpec {
    /// Drop state and action atoms absent from `tlx_live::referenced_atoms`
    /// (atoms unreachable in TLC's PEMs and `TBGraph` particles after
    /// `negated_simplified`, keeping `fairness` atoms), compacting all live
    /// atom vectors to `0..live_len` and bijectively renumbering pruned atoms
    /// to distinct tail indices `live_len..old_len`.
    ///
    /// Keeping pruned atoms as distinct non-constant atom indices (rather than
    /// replacing them with `Ltl::False`) preserves the exact `Ltl` structure
    /// for downstream TLC metadata (`is_tautology`, `branches`,
    /// `tableau_initial_checks`, `schedule_checks`, `reports_early`) so
    /// pruning a trailing unreachable atom never collapses a sibling live
    /// predicate. During liveness checking and lasso evaluation, `Bits::get`
    /// reads any index `>= live_len` as `false`, which is semantically
    /// equivalent for every behavior because the pruned atoms are unreachable
    /// in every accepting run.
    /// Returns the bijective `(state_map, action_map)` remap tables
    /// (`old_idx -> new_idx`) if any state or action atom was pruned.
    fn prune_unreferenced_atoms(&mut self, ref_states: &[u32], ref_actions: &[u32]) -> Option<(Vec<u32>, Vec<u32>)> {
        debug_assert!(self.check_state.is_empty());
        debug_assert!(self.check_action.is_empty());
        debug_assert!(self.tableau.is_empty());
        debug_assert!(self.next_steps.is_empty());
        debug_assert!(self.action_masks.is_none());
        debug_assert!(self.initial_checks.get().is_none());

        let mut live_states = vec![false; self.state_atoms.len()];
        for &i in ref_states {
            live_states[i as usize] = true;
        }
        let mut live_actions = vec![false; self.action_atoms.len()];
        for &i in ref_actions {
            live_actions[i as usize] = true;
        }
        // Live `EnabledVia(t, _)` and `enabled_steps[i] == Some(t)` atoms
        // consult action atom `t` during evaluation, so retain `t` too.
        for (i, atom) in self.state_atoms.iter().enumerate() {
            if !live_states[i] {
                continue;
            }
            if let StateAtom::EnabledVia(t, _) = atom {
                live_actions[*t as usize] = true;
            }
            if let Some(t) = self.enabled_steps.get(i).copied().flatten() {
                live_actions[t as usize] = true;
            }
        }
        if live_states.iter().all(|&b| b) && live_actions.iter().all(|&b| b) {
            return None;
        }

        let mut action_map = vec![0u32; self.action_atoms.len()];
        {
            // Mutate through `DerefMut` so `LiveCacheVec` rotates `generation` (CODE-11).
            let actions = &mut *self.action_atoms;
            let from_steps = &mut *self.from_steps;
            let old_actions = std::mem::take(actions);
            let old_from_steps = std::mem::take(from_steps);
            for (old_i, atom) in old_actions.into_iter().enumerate() {
                if !live_actions[old_i] {
                    continue;
                }
                let new_i = actions.len();
                action_map[old_i] = new_i as u32;
                actions.push(atom);
                let how = old_from_steps.get(old_i).copied().unwrap_or_default();
                if how != FromSteps::No {
                    from_steps.resize(new_i + 1, FromSteps::No);
                    from_steps[new_i] = how;
                }
            }
            let mut next_dead = actions.len() as u32;
            for (old_i, &live) in live_actions.iter().enumerate() {
                if !live {
                    action_map[old_i] = next_dead;
                    next_dead += 1;
                }
            }
        }

        let mut state_map = vec![0u32; self.state_atoms.len()];
        let old_states = std::mem::take(&mut self.state_atoms);
        let old_enabled_steps = std::mem::take(&mut self.enabled_steps);
        for (old_i, atom) in old_states.into_iter().enumerate() {
            if !live_states[old_i] {
                continue;
            }
            let new_i = self.state_atoms.len();
            state_map[old_i] = new_i as u32;
            let atom = match atom {
                StateAtom::Pred(a) => StateAtom::Pred(a),
                StateAtom::EnabledVia(t, a) => {
                    debug_assert!(live_actions[t as usize], "live EnabledVia action atom");
                    StateAtom::EnabledVia(action_map[t as usize], a)
                }
            };
            self.state_atoms.push(atom);
            if let Some(t) = old_enabled_steps.get(old_i).copied().flatten() {
                debug_assert!(live_actions[t as usize], "live enabled_steps action atom");
                let new_t = action_map[t as usize];
                self.enabled_steps.resize(new_i + 1, None);
                self.enabled_steps[new_i] = Some(new_t);
            }
        }
        let mut next_dead = self.state_atoms.len() as u32;
        for (old_i, &live) in live_states.iter().enumerate() {
            if !live {
                state_map[old_i] = next_dead;
                next_dead += 1;
            }
        }

        for f in &mut self.fairness {
            debug_assert!(live_states[f.enabled as usize], "live fairness enabled atom");
            debug_assert!(live_actions[f.taken as usize], "live fairness taken atom");
            f.enabled = state_map[f.enabled as usize];
            f.taken = action_map[f.taken as usize];
        }
        for (_, f) in &mut self.props {
            remap_ltl(f, &state_map, &action_map);
        }
        for f in &mut self.alone {
            remap_ltl(f, &state_map, &action_map);
        }
        Some((state_map, action_map))
    }
}

fn remap_ltl(f: &mut Ltl, state_map: &[u32], action_map: &[u32]) {
    match f {
        Ltl::True | Ltl::False => {}
        Ltl::State(i) => *i = state_map[*i as usize],
        Ltl::Action(i) => *i = action_map[*i as usize],
        Ltl::Not(x) | Ltl::Always(x) | Ltl::Eventually(x) => remap_ltl(x, state_map, action_map),
        Ltl::And(xs) | Ltl::Or(xs) => xs.iter_mut().for_each(|x| remap_ltl(x, state_map, action_map)),
    }
}

struct Builder<'a> {
    ip: &'a Arc<Interp>,
    /// The disjuncts of the next-state relation (see `leaves`).
    next_leaves: Vec<(Expr, Env)>,
    spec: LiveSpec,
    /// Nesting of operator/thunk expansions being unwound.
    expanding: u32,
    /// Total temporal quantifier bindings unrolled across assumptions and
    /// properties (`CODE-15`).
    quant_bindings: usize,
    /// Cumulative translation steps and duplicated `Ltl` nodes produced across
    /// assumptions and properties (`CODE-15`).
    formula_nodes: usize,
}

/// Nesting of operator/thunk expansions in a temporal formula at which it
/// counts as a recursion that does not end.
const MAX_EXPANSION_DEPTH: u32 = 2000;

/// Maximum total temporal quantifier bindings unrolled by `Builder` across
/// assumptions and properties before rejecting the formula (`CODE-15`).
const MAX_LIVE_QUANT_BINDINGS: usize = 65_536;

/// Maximum cumulative translation steps and `Ltl` nodes built by `Builder`
/// across assumptions and properties before rejecting the formula (`CODE-15`).
const MAX_LIVE_FORMULA_NODES: usize = 65_536;

/// Count the nodes in `f`, stopping early once `limit` is exceeded so
/// pre-clone budget checks never walk an oversized tree (`CODE-15`).
fn ltl_size_bounded(f: &Ltl, limit: usize) -> usize {
    let mut stack = vec![f];
    let mut count = 0usize;
    while let Some(cur) = stack.pop() {
        count += 1;
        if count > limit {
            return count;
        }
        match cur {
            Ltl::True | Ltl::False | Ltl::State(_) | Ltl::Action(_) => {}
            Ltl::Not(x) | Ltl::Always(x) | Ltl::Eventually(x) => stack.push(x),
            Ltl::And(xs) | Ltl::Or(xs) => stack.extend(xs.iter()),
        }
    }
    count
}

/// RAII rollback guard restoring `Builder::spec`'s atom and fairness tables on
/// drop (`CODE-12`) while keeping `formula_nodes` / `quant_bindings` monotonic (`CODE-15`).
struct BuilderRollback<'a, 'b> {
    builder: &'a mut Builder<'b>,
    state_atoms: usize,
    enabled_steps: usize,
    action_atoms: usize,
    from_steps: usize,
    fairness: usize,
}

impl Drop for BuilderRollback<'_, '_> {
    fn drop(&mut self) {
        self.builder.spec.state_atoms.truncate(self.state_atoms);
        self.builder.spec.enabled_steps.truncate(self.enabled_steps);
        if self.builder.spec.action_atoms.len() > self.action_atoms {
            self.builder.spec.action_atoms.truncate(self.action_atoms);
        }
        if self.builder.spec.from_steps.len() > self.from_steps {
            self.builder.spec.from_steps.truncate(self.from_steps);
        }
        self.builder.spec.fairness.truncate(self.fairness);
    }
}

impl<'b> Builder<'b> {
    fn state_atom(&mut self, expr: Expr, env: &Env) -> Ltl {
        self.spec.state_atoms.push(StateAtom::Pred(Atom { expr, env: env.clone() }));
        Ltl::State(self.spec.state_atoms.len() as u32 - 1)
    }

    fn action_atom(&mut self, expr: Expr, env: &Env) -> Ltl {
        let i = self.spec.action_atoms.len();
        if let ExprKind::AngleAction { action, .. } = &*expr.kind {
            self.spec.from_steps.resize(i + 1, FromSteps::No);
            self.spec.from_steps[i] = if self.covered(action, env) { FromSteps::Covered } else { FromSteps::Bounded };
        }
        self.spec.action_atoms.push(Atom { expr, env: env.clone() });
        Ltl::Action(i as u32)
    }

    /// The atoms `ENABLED <<A>>_v` and `<<A>>_v`. `fresh`: the argument of
    /// the ENABLED where it is not `<<A>>_v` (in an instance, see
    /// `ExprKind::Fairness`): it is evaluated as is, not decided from the
    /// steps of the behavior graph (an A step of the instantiated module
    /// need not be a step of the spec).
    fn fairness_atoms(&mut self, sub: &Expr, action: &Expr, fresh: Option<&Expr>, span: Span, env: &Env) -> (u32, u32) {
        let angle = Expr::new(ExprKind::AngleAction { action: action.clone(), sub: sub.clone() }, span);
        let enabled_arg = fresh.cloned().unwrap_or_else(|| angle.clone());
        let enabled = Atom { expr: Expr::new(ExprKind::Builtin { op: B::Enabled, args: vec![enabled_arg] }, span), env: env.clone() };
        let Ltl::Action(t) = self.action_atom(angle, env) else { unreachable!() };
        if fresh.is_some() {
            self.spec.state_atoms.push(StateAtom::Pred(enabled));
            return (self.spec.state_atoms.len() as u32 - 1, t);
        }
        let covered = matches!(self.spec.from_steps.get(t as usize), Some(FromSteps::Covered));
        let atom = if covered { StateAtom::EnabledVia(t, enabled) } else { StateAtom::Pred(enabled) };
        if !covered {
            // (Decided by the enumeration of A's steps where it can be.)
            let k = self.spec.state_atoms.len();
            self.spec.enabled_steps.resize(k + 1, None);
            self.spec.enabled_steps[k] = Some(t);
        }
        self.spec.state_atoms.push(atom);
        (self.spec.state_atoms.len() as u32 - 1, t)
    }

    /// Whether every step of `action` (in `env`) is certainly a step of
    /// the next-state relation: each of its disjuncts is one of the
    /// next-state relation (the same expression in an environment with the
    /// same bindings; see `leaves`). Then `ENABLED <<A>>_v` is whether some
    /// successor of the state is an `<<A>>_v` step.
    fn covered(&self, action: &Expr, env: &Env) -> bool {
        let mut mine = Vec::new();
        leaves(self.ip, action, env, &mut mine);
        mine.iter().all(|(e, env)| {
            self.next_leaves.iter().any(|(n, nenv)| Arc::ptr_eq(&e.kind, &n.kind) && env.same_bindings(nenv, &self.ip.prog))
        })
    }

    /// Whether every step of the next-state relation is a step of `action`
    /// (in `env`): each disjunct of the next-state relation is one of
    /// `action`'s (the converse of `covered`).
    fn covers_next(&self, action: &Expr, env: &Env) -> bool {
        if self.next_leaves.is_empty() {
            return false;
        }
        let mut mine = Vec::new();
        leaves(self.ip, action, env, &mut mine);
        self.next_leaves
            .iter()
            .all(|(n, nenv)| mine.iter().any(|(e, env)| Arc::ptr_eq(&e.kind, &n.kind) && env.same_bindings(nenv, &self.ip.prog)))
    }

    fn remaining_nodes(&self) -> usize {
        MAX_LIVE_FORMULA_NODES.saturating_sub(self.formula_nodes)
    }

    fn charge_nodes(&mut self, n: usize, span: Span) -> EResult<()> {
        self.formula_nodes = self.formula_nodes.saturating_add(n);
        if self.formula_nodes > MAX_LIVE_FORMULA_NODES {
            return Err(EvalError::at("TLC cannot handle the temporal formula because it exceeds the maximum supported size.", span));
        }
        Ok(())
    }

    /// Run `f` under one additional operator/thunk expansion frame, enforcing
    /// `MAX_EXPANSION_DEPTH` and stack headroom (`CODE-12`, `CODE-15`).
    fn with_expansion_depth<T>(&mut self, span: Span, f: impl FnOnce(&mut Self) -> EResult<T>) -> EResult<T> {
        if self.expanding >= MAX_EXPANSION_DEPTH || tlx_base::stack::low() {
            return Err(crate::depth::error(span));
        }
        self.expanding += 1;
        let r = f(self);
        self.expanding -= 1;
        r
    }

    /// Unroll a temporal quantifier's bound domains in `Ctx::NONE`, bounding
    /// cumulative bindings across `Builder` by `MAX_LIVE_QUANT_BINDINGS` (`CODE-15`).
    fn collect_quant_bindings(&mut self, bounds: &[Bound], env: &Env, span: Span) -> EResult<Vec<Env>> {
        let ip = self.ip.clone();
        let mut envs = Vec::new();
        let mut limit_hit = false;
        let mut count = self.quant_bindings;
        ip.for_each_binding(bounds, env, &Ctx::NONE, &mut |env2| {
            count += 1;
            if count > MAX_LIVE_QUANT_BINDINGS {
                limit_hit = true;
                return Ok(false);
            }
            envs.push(env2.clone());
            Ok(true)
        })?;
        self.quant_bindings = count;
        if limit_hit {
            return Err(EvalError::at(
                "TLC cannot handle the temporal formula because quantifier unrolling exceeds the maximum supported size.",
                span,
            ));
        }
        Ok(envs)
    }

    /// Validate a discarded `FALSE => rhs` assumption consequent with
    /// `astToLive` semantics while rolling back all atom/fairness mutations.
    fn validate_discarded_formula(&mut self, e: &Expr, env: &Env) -> EResult<()> {
        let guard = BuilderRollback {
            state_atoms: self.spec.state_atoms.len(),
            enabled_steps: self.spec.enabled_steps.len(),
            action_atoms: self.spec.action_atoms.len(),
            from_steps: self.spec.from_steps.len(),
            fairness: self.spec.fairness.len(),
            builder: self,
        };
        guard.builder.formula(e, env).map(|_| ())
    }

    /// A temporal conjunct of the SPECIFICATION: fairness becomes a
    /// constraint of the checker; anything else an assumption formula.
    fn assumption(&mut self, e: &Expr, env: &Env, out: &mut Vec<Ltl>) -> EResult<()> {
        self.charge_nodes(1, e.span)?;
        match &*e.kind {
            ExprKind::Local(l) => match env.lookup(*l) {
                Some(b) => match b.by_name(&self.ip.prog) {
                    Some((target, target_env)) => {
                        let (target, target_env) = (target.clone(), target_env.clone());
                        self.with_expansion_depth(e.span, |this| this.assumption(&target, &target_env, out))
                    }
                    None => {
                        if !self.ip.eval_bool(e, env, &Ctx::NONE)? {
                            out.push(Ltl::False);
                        }
                        Ok(())
                    }
                },
                None => {
                    out.push(self.formula(e, env)?);
                    Ok(())
                }
            },
            ExprKind::And(es) => es.iter().try_for_each(|c| self.assumption(c, env, out)),
            ExprKind::Let { body, .. } => self.assumption(body, env, out),
            ExprKind::Quant { kind: QuantKind::Forall, bounds, body } if try_is_temporal_expr_in(self.ip, e, env)? => {
                let envs = self.collect_quant_bindings(bounds, env, e.span)?;
                envs.iter().try_for_each(|env2| self.assumption(body, env2, out))
            }
            ExprKind::Fairness { kind, sub, action, enabled } => {
                let (enabled, taken) = self.fairness_atoms(sub, action, enabled.as_ref(), e.span, env);
                self.spec.fairness.push(Fair { strong: matches!(kind, FairnessKind::Strong), enabled, taken });
                Ok(())
            }
            // Conditional fairness `(guard) => WF_v(A)`: with a constant `guard`
            // the conjunct is the fairness condition (guard TRUE) or dropped
            // (guard FALSE) after validating the consequent as TLC's `astToLive`
            // does before `simplify()` removes it.
            ExprKind::Builtin { op: B::Implies, args } if args.len() == 2 && self.foldable(&args[0], env)? => {
                if self.ip.eval_bool(&args[0], env, &Ctx::NONE)? {
                    self.assumption(&args[1], env, out)
                } else {
                    self.validate_discarded_formula(&args[1], env)
                }
            }
            ExprKind::Const(c) if try_is_temporal_expr_in(self.ip, e, env)? => match self.ip.const_def(*c) {
                Some(d) => match self.expand_op(OpRef::Def(d), &[], env, e.span)? {
                    Some((body, env2)) => self.with_expansion_depth(e.span, |this| this.assumption(&body, &env2, out)),
                    None => {
                        out.push(self.formula(e, env)?);
                        Ok(())
                    }
                },
                None => {
                    out.push(self.formula(e, env)?);
                    Ok(())
                }
            },
            ExprKind::Apply { op, args } if try_is_temporal_expr_in(self.ip, e, env)? => match self.expand_op(*op, args, env, e.span)? {
                Some((body, env2)) => self.with_expansion_depth(e.span, |this| this.assumption(&body, &env2, out)),
                None => {
                    out.push(self.formula(e, env)?);
                    Ok(())
                }
            },
            _ => {
                out.push(self.formula(e, env)?);
                Ok(())
            }
        }
    }

    /// Whether `e` is a state predicate whose value does not depend on the
    /// state (as `formula`: a constant subformula, evaluated now).
    fn foldable(&self, e: &Expr, env: &Env) -> EResult<bool> {
        Ok(try_is_action_free_in(self.ip, e, env)? && !try_is_temporal_expr_in(self.ip, e, env)? && self.ip.is_constant_in(e, env))
    }

    /// Resolve and expand an operator application (`OpRef::Def`, `OpRef::Param`,
    /// `OpRef::Const`, or `OpRef::Builtin`) into `(body, env2)`.
    fn expand_op(&self, op: OpRef, args: &[Expr], env: &Env, span: Span) -> EResult<Option<(Expr, Env)>> {
        match resolve_op(self.ip, op, env) {
            ResolvedOp::Def { id, params, body, base_env } => {
                let name = &self.ip.prog.defs[id.idx()].name;
                let env2 = bind_op_args(self.ip, name, params, args, base_env, env)?;
                Ok(Some((body.clone(), env2)))
            }
            ResolvedOp::Lambda(lam) => {
                let env2 = bind_op_args(self.ip, "LAMBDA", &lam.params, args, lam.env.clone(), env)?;
                Ok(Some((lam.body.clone(), env2)))
            }
            ResolvedOp::Builtin(b) => {
                let synth = Expr::new(ExprKind::Builtin { op: b, args: args.to_vec() }, span);
                Ok(Some((synth, env.clone())))
            }
            ResolvedOp::Fn { .. } | ResolvedOp::Other => Ok(None),
        }
    }

    /// Evaluate a non-temporal `IF` condition in `Ctx::NONE` (TLC `OPCODE_ite`):
    /// syntactically constant conditions evaluate directly (preserving startup
    /// errors); non-constant conditions are probed without side effects only
    /// when effect-free, so pure short-circuiting guards (`1 = 1 \/ x = 1`,
    /// `\E q \in {} : x = q`) fold without executing or discarding side effects.
    fn eval_const_if_cond(&self, cond: &Expr, env: &Env) -> EResult<Option<bool>> {
        if try_is_temporal_expr_in(self.ip, cond, env)? {
            return Ok(None);
        }
        if try_is_action_free_in(self.ip, cond, env)? && self.ip.is_constant_in(cond, env) {
            return Ok(Some(self.ip.eval_bool(cond, env, &Ctx::NONE)?));
        }
        if super::spec::exprs_may_have_effects(self.ip, [cond.clone()], env) {
            return Ok(None);
        }
        Ok(self.ip.without_effects(|| self.ip.eval_bool(cond, env, &Ctx::NONE)).ok())
    }

    /// Translate a temporal formula following TLC's `Liveness.astToLive` /
    /// `astToLiveAppl`: unwrap `Local` bindings, descend through `LET`, fold
    /// constant-evaluatable `IF` conditions and empty constant `\E`/`\A` bounds
    /// before leaf collapse, check constant propositional subformulas, collapse
    /// non-temporal state (`level <= 1`) and action (`level == 2`) compounds
    /// into single `StateAtom`/`ActionAtom`s, and reject unsupported temporal
    /// forms (`<=>`, `CASE`).
    fn formula(&mut self, e: &Expr, env: &Env) -> EResult<Ltl> {
        self.charge_nodes(1, e.span)?;
        match &*e.kind {
            ExprKind::Local(l) => {
                if let Some(b) = env.lookup(*l) {
                    if let Some((target, target_env)) = b.by_name(&self.ip.prog) {
                        let (target, target_env) = (target.clone(), target_env.clone());
                        return self.with_expansion_depth(e.span, |this| this.formula(&target, &target_env));
                    }
                    return Ok(if self.ip.eval_bool(e, env, &Ctx::NONE)? { Ltl::True } else { Ltl::False });
                }
            }
            ExprKind::Let { body, .. } => return self.formula(body, env),
            ExprKind::If { cond, then, els } => {
                if let Some(b) = self.eval_const_if_cond(cond, env)? {
                    return self.formula(if b { then } else { els }, env);
                }
                if try_is_temporal_expr_in(self.ip, cond, env)?
                    || try_is_temporal_expr_in(self.ip, then, env)?
                    || try_is_temporal_expr_in(self.ip, els, env)?
                {
                    let c = self.formula(cond, env)?;
                    let (t, f) = (self.formula(then, env)?, self.formula(els, env)?);
                    let extra = ltl_size_bounded(&c, self.remaining_nodes()).saturating_add(3);
                    self.charge_nodes(extra, e.span)?;
                    return Ok(Ltl::Or(vec![Ltl::And(vec![c.clone(), t]), Ltl::And(vec![neg(c), f])]));
                }
                // Guard already failed constant probing: check children once without re-probing `cond`.
                for x in [cond, then, els] {
                    self.check_constant_subformulas(x, env, 0)?;
                }
                if try_is_action_free_in(self.ip, e, env)? {
                    return Ok(self.state_atom(e.clone(), env));
                }
                return Ok(self.action_atom(e.clone(), env));
            }
            ExprKind::Quant { kind, bounds, body } => {
                let empty_ltl = || if *kind == QuantKind::Forall { Ltl::True } else { Ltl::False };
                if try_is_temporal_expr_in(self.ip, e, env)? {
                    let envs = self.collect_quant_bindings(bounds, env, e.span)?;
                    if envs.is_empty() {
                        return Ok(empty_ltl());
                    }
                    let parts = envs.iter().map(|env2| self.formula(body, env2)).collect::<EResult<Vec<_>>>()?;
                    return Ok(if *kind == QuantKind::Forall { Ltl::And(parts) } else { Ltl::Or(parts) });
                }
                if matches!(super::spec::probe_const_bounds(self.ip, bounds, env, false), super::spec::ConstBoundsProbe::Empty) {
                    return Ok(empty_ltl());
                }
            }
            _ => {}
        }
        // Non-temporal formulas (`level <= 2`) collapse directly to a constant
        // boolean, a single `StateAtom` (`level <= 1`), or a single monolithic
        // `ActionAtom` (`level == 2`) after checking constant propositional subformulas.
        if !try_is_temporal_expr_in(self.ip, e, env)? {
            if try_is_action_free_in(self.ip, e, env)? {
                if self.ip.is_constant_in(e, env) {
                    return Ok(if self.ip.eval_bool(e, env, &Ctx::NONE)? { Ltl::True } else { Ltl::False });
                }
                self.check_constant_subformulas(e, env, 0)?;
                return Ok(self.state_atom(e.clone(), env));
            }
            self.check_constant_subformulas(e, env, 0)?;
            return Ok(self.action_atom(e.clone(), env));
        }
        Ok(match &*e.kind {
            ExprKind::And(es) => Ltl::And(es.iter().map(|c| self.formula(c, env)).collect::<EResult<_>>()?),
            ExprKind::Or(es) => Ltl::Or(es.iter().map(|c| self.formula(c, env)).collect::<EResult<_>>()?),
            ExprKind::Builtin { op: B::Not, args } => Ltl::Not(Box::new(self.formula(&args[0], env)?)),
            ExprKind::Builtin { op: B::Implies, args } => {
                Ltl::Or(vec![Ltl::Not(Box::new(self.formula(&args[0], env)?)), self.formula(&args[1], env)?])
            }
            ExprKind::Builtin { op: B::Equiv, .. } => {
                return Err(EvalError::at("TLC cannot handle the temporal formula.", e.span));
            }
            ExprKind::Builtin { op: B::Always, args } => Ltl::Always(Box::new(self.formula(&args[0], env)?)),
            ExprKind::Builtin { op: B::Eventually, args } => Ltl::Eventually(Box::new(self.formula(&args[0], env)?)),
            ExprKind::Builtin { op: B::LeadsTo, args } => {
                let (p, q) = (self.formula(&args[0], env)?, self.formula(&args[1], env)?);
                Ltl::Always(Box::new(Ltl::Or(vec![neg(p), Ltl::Eventually(Box::new(q))])))
            }
            ExprKind::Fairness { kind, sub, action, enabled } => {
                let (enabled, taken) = self.fairness_atoms(sub, action, enabled.as_ref(), e.span, env);
                tlx_live::Fairness { strong: matches!(kind, FairnessKind::Strong), enabled, taken }.to_ltl()
            }
            ExprKind::Case { .. } => {
                return Err(EvalError::at("TLC cannot handle the temporal formula (CASE).", e.span));
            }
            ExprKind::Const(c) => match self.ip.const_def(*c) {
                Some(d) => match self.expand_op(OpRef::Def(d), &[], env, e.span)? {
                    Some((body, env2)) => self.with_expansion_depth(e.span, |this| this.formula(&body, &env2))?,
                    None => return Err(EvalError::at("TLC cannot handle the temporal formula.", e.span)),
                },
                None => return Err(EvalError::at("TLC cannot handle the temporal formula.", e.span)),
            },
            ExprKind::Apply { op, args } => match self.expand_op(*op, args, env, e.span)? {
                Some((body, env2)) => self.with_expansion_depth(e.span, |this| this.formula(&body, &env2))?,
                None => return Err(EvalError::at("TLC cannot handle the temporal formula.", e.span)),
            },
            _ => return Err(EvalError::at("TLC cannot handle the temporal formula.", e.span)),
        })
    }

    /// `Liveness.astToLiveAppl` visits propositional children under `/\`, `\/`,
    /// `~`, `=>`, `LET`, and `IF` (and `Local` thunks bound by operator
    /// expansion) before collapsing a state- or action-level formula into one
    /// `LNStateAST` / `LNAction`, so a constant boolean child there can fail at
    /// startup even when no initial state exists. `<=>` (`OPCODE_equiv`) is not
    /// in TLC's propositional switch: it falls through to the level-based
    /// default branch (`LNStateAST` for state-level, `LNAction` for
    /// action-level) without visiting its children unless the entire `<=>` is
    /// constant. Do not descend into `<=>`, `CASE`, `CHOOSE`, or operator calls:
    /// their evaluation is deferred to state/action evaluation.
    fn check_constant_subformulas(&self, e: &Expr, env: &Env, depth: u32) -> EResult<()> {
        if depth >= MAX_EXPANSION_DEPTH || tlx_base::stack::low() {
            return Err(crate::depth::error(e.span));
        }
        if self.ip.is_constant_in(e, env) {
            self.ip.eval_bool(e, env, &Ctx::NONE)?;
            return Ok(());
        }
        match &*e.kind {
            ExprKind::Local(l) => {
                if let Some((target, target_env)) = env.lookup(*l).and_then(|b| b.by_name(&self.ip.prog)) {
                    self.check_constant_subformulas(target, target_env, depth + 1)?;
                }
            }
            ExprKind::And(xs) | ExprKind::Or(xs) | ExprKind::Builtin { op: B::Not | B::Implies, args: xs } => {
                for x in xs {
                    self.check_constant_subformulas(x, env, depth)?;
                }
            }
            ExprKind::Let { body, .. } => self.check_constant_subformulas(body, env, depth)?,
            ExprKind::If { cond, then, els } => {
                if let Some(b) = self.eval_const_if_cond(cond, env)? {
                    self.check_constant_subformulas(if b { then } else { els }, env, depth)?;
                } else {
                    for x in [cond, then, els] {
                        self.check_constant_subformulas(x, env, depth)?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
}

/// The disjuncts of action `e` in `env`, the way the next-state relation is
/// split into actions (disjunctions, `\E` over constant sets, operators
/// with constant arguments; see `Interp::split_actions`), also through
/// one-conjunct conjunctions.
fn leaves(ip: &Arc<Interp>, e: &Expr, env: &Env, out: &mut Vec<(Expr, Env)>) {
    ip.without_effects(|| ip.with_eval_fuel(Interp::SPLIT_PASS_FUEL, || leaves_inner(ip, e, env, out)));
}

fn leaves_inner(ip: &Arc<Interp>, e: &Expr, env: &Env, out: &mut Vec<(Expr, Env)>) {
    match &*e.kind {
        ExprKind::Or(es) => es.iter().for_each(|c| leaves_inner(ip, c, env, out)),
        ExprKind::And(es) if es.len() == 1 => leaves_inner(ip, &es[0], env, out),
        ExprKind::Let { body, .. } => leaves_inner(ip, body, env, out),
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => match ip.collect_split_bindings(bounds, env) {
            Some(envs) => envs.iter().for_each(|env2| leaves_inner(ip, body, env2, out)),
            None => out.push((e.clone(), env.clone())),
        },
        ExprKind::Apply { op: OpRef::Def(d), args } => match ip.expand_for_split(*d, args, env) {
            Some((_, body, env2)) => leaves_inner(ip, body, &env2, out),
            None => out.push((e.clone(), env.clone())),
        },
        _ => out.push((e.clone(), env.clone())),
    }
}

fn neg(f: Ltl) -> Ltl {
    Ltl::Not(Box::new(f))
}

/// Evaluation of the atoms of a `LiveSpec` on the states of some model
/// (`EnabledVia` atoms from the action-atom bits of the outgoing steps).
pub use tlx_live::{AtomMemo, CheckExpr};
pub use tlx_runtime::AtomBits;

impl LiveSpec {
    /// All liveness state and action atoms with their captured environments.
    pub fn atoms(&self) -> impl Iterator<Item = (&Expr, &Env)> {
        let state = self.state_atoms.iter().map(|a| match a {
            StateAtom::Pred(a) | StateAtom::EnabledVia(_, a) => (&a.expr, &a.env),
        });
        state.chain(self.action_atoms.iter().map(|a| (&a.expr, &a.env)))
    }
}

/// The liveness predicates evaluated by the interpreter on the variable
/// values of a state, where TLC evaluates them during its search
/// (`tlx_runtime::liveness::find_error`).
pub struct InterpSearchAtoms<'a, S> {
    pub base: &'a super::InterpModel,
    pub values: &'a (dyn Fn(&S) -> Arc<[Value]> + Sync),
    /// The level of a state (`TLCGet("level")`).
    pub level: &'a (dyn Fn(&S) -> u32 + Sync),
}

impl<S> tlx_runtime::liveness::SearchAtoms<S> for InterpSearchAtoms<'_, S> {
    fn init(&self, s: &S) -> Result<(), tlx_runtime::ModelError> {
        let vs = (self.values)(s);
        self.base.live.eval_initial_tableau(&self.base.ip, &vs, (self.level)(s)).map_err(|e| self.base.error(e))
    }

    fn expanded(&self, s: &S, succ: &[S]) -> Result<(), tlx_runtime::ModelError> {
        let (live, ip) = (&self.base.live, &self.base.ip);
        let (vs, ls) = ((self.values)(s), (self.level)(s));
        let vts: Vec<_> = succ.iter().map(|t| ((self.values)(t), (self.level)(t))).collect();
        let mut state_memo = tlx_live::AtomMemo::new(live.state_atoms.len());
        let cx = Ctx::state(&vs, ls);
        live.eval_state_checks_into(&mut state_memo, &mut |i| live.eval_state_atom_ctx(ip, i, &cx).map_err(|e| self.base.error(e)))?;
        for vt in std::iter::once(&vs).chain(vts.iter().map(|(v, _)| v)) {
            live.action_bits_in(ip, &mut state_memo, &vs, vt, ls, None).map_err(|e| self.base.error(e))?;
        }
        for (vt, lt) in &vts {
            live.eval_tableau(ip, vt, *lt).map_err(|e| self.base.error(e))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
