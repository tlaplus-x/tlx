//! Runtime powerset narrowing: `CandidateState` maintenance, per-element
//! comparability/predicate probing, and execution of compiled `SubsetPred` and
//! `ActionConstraint` prefixes.

use std::sync::Arc;

use tlx_sema::hir::{BoundVars, Expr, LocalId};
use tlx_value::{ops, order, Value, ValueError};

use crate::env::Env;
use crate::error::EvalError;
use crate::eval::Ctx;
use crate::interp::Interp;

use super::{ActionConstraint, CardOp, Constraint, Step, SubsetPred};

/// Maximum base size for per-element constraint probing (`\A e \in E : Q(e)`,
/// `E \subseteq T`, membership comparability). Keeps up-front probing bounded
/// when a caller may stop early on a huge base set.
pub(crate) const MAX_PROBE_BASE: usize = 4096;

/// Maximum base size whose image values are probed pairwise for
/// comparability (image cardinality narrowing).
const MAX_IMAGE_PROBE: usize = 256;

fn verr(e: EvalError) -> ValueError {
    e.into()
}

/// Result of narrowing a powerset `SUBSET base` by leading action guards on `v'`.
pub(crate) struct ActionNarrowing {
    pub(crate) required: Vec<usize>,
    pub(crate) optional: Vec<usize>,
    pub(crate) min_card: usize,
    pub(crate) max_card: usize,
    /// Number of leading guards completely enforced by `(required, optional,
    /// min_card..=max_card)` that the caller can skip from the continuation.
    pub(crate) consumed: usize,
}

impl ActionNarrowing {
    pub(crate) fn is_empty(&self) -> bool {
        self.min_card > self.max_card || self.max_card < self.required.len() || self.min_card > self.required.len() + self.optional.len()
    }
}

/// Narrow `SUBSET base` by leading action guards on `var'` left-to-right,
/// stopping at the first guard that cannot be safely proven error-free on the
/// current candidate space. Returns `None` if `base.len() > MAX_PROBE_BASE` or
/// zero constraints could be applied (caller falls back to unpruned `SUBSET`
/// streaming).
pub(crate) fn narrow_action_guards(
    ip: &Arc<Interp>,
    cx: &Ctx,
    base: &ops::SubsetBase<'_>,
    guards: &[(ActionConstraint, &Env)],
) -> Option<ActionNarrowing> {
    if base.len() > MAX_PROBE_BASE {
        return None;
    }
    let mut state = CandidateState::new(base.len());
    let mut applied = 0usize;
    let mut consumed = 0usize;
    for (ActionConstraint(kind), env) in guards {
        match apply_constraint(kind, ip, env, cx, base, &mut state) {
            Applied::Consumed => {
                applied += 1;
                consumed += 1;
                state.canonicalize();
                if state.is_empty() {
                    break;
                }
            }
            Applied::TightenedKeepResidual => {
                applied += 1;
                state.canonicalize();
                break;
            }
            Applied::Stop => break,
        }
    }
    if applied == 0 {
        return None;
    }
    Some(ActionNarrowing {
        required: state.required,
        optional: state.optional,
        min_card: state.min_card,
        max_card: state.max_card,
        consumed,
    })
}

/// Narrowed subset search space `(required, optional, min_card..=max_card)`.
pub(crate) struct CandidateState {
    pub(crate) required: Vec<usize>,
    pub(crate) optional: Vec<usize>,
    pub(crate) min_card: usize,
    pub(crate) max_card: usize,
}

impl CandidateState {
    pub(crate) fn new(base_len: usize) -> Self {
        Self { required: Vec::new(), optional: (0..base_len).collect(), min_card: 0, max_card: base_len }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.min_card > self.max_card || self.max_card < self.required.len() || self.min_card > self.max_possible_card()
    }

    fn max_possible_card(&self) -> usize {
        self.required.len() + self.optional.len()
    }

    /// Tighten invariants: if `max_card == required.len()`, no optional element
    /// can ever be chosen; if `min_card == max_possible_card()`, every optional
    /// element must be chosen.
    pub(crate) fn canonicalize(&mut self) {
        if self.is_empty() {
            self.mark_empty();
            return;
        }
        self.min_card = self.min_card.max(self.required.len());
        self.max_card = self.max_card.min(self.max_possible_card());
        if self.max_card == self.required.len() {
            self.optional.clear();
        } else if self.min_card == self.max_possible_card() && !self.optional.is_empty() {
            let mut merged = Vec::with_capacity(self.required.len() + self.optional.len());
            let (mut ri, mut oi) = (0, 0);
            while ri < self.required.len() && oi < self.optional.len() {
                if self.required[ri] < self.optional[oi] {
                    merged.push(self.required[ri]);
                    ri += 1;
                } else {
                    merged.push(self.optional[oi]);
                    oi += 1;
                }
            }
            merged.extend_from_slice(&self.required[ri..]);
            merged.extend_from_slice(&self.optional[oi..]);
            self.required = merged;
            self.optional.clear();
        }
    }

    fn mark_empty(&mut self) {
        self.min_card = 1;
        self.max_card = 0;
        self.required.clear();
        self.optional.clear();
    }

    /// Require base index `idx` to appear in every candidate subset.
    fn require_index(&mut self, idx: usize) {
        if self.required.binary_search(&idx).is_ok() {
            return;
        }
        match self.optional.binary_search(&idx) {
            Ok(opt_pos) => {
                self.optional.remove(opt_pos);
                let req_pos = self.required.partition_point(|&r| r < idx);
                self.required.insert(req_pos, idx);
            }
            Err(_) => self.mark_empty(),
        }
    }

    /// Forbid base index `idx` from appearing in any candidate subset.
    fn forbid_index(&mut self, idx: usize) {
        if self.required.binary_search(&idx).is_ok() {
            self.mark_empty();
            return;
        }
        if let Ok(pos) = self.optional.binary_search(&idx) {
            self.optional.remove(pos);
        }
    }
}

pub(crate) enum Applied {
    /// Constraint proved total/error-free on the current candidate space and
    /// completely enforced by the updated `CandidateState`.
    Consumed,
    /// Constraint tightened `CandidateState` soundly (error-free on the current
    /// space), but must still be checked on surviving subsets (e.g. non-contiguous
    /// `Cardinality(E) \in {1, 3}`).
    TightenedKeepResidual,
    /// Constraint could not be safely applied (error on probe, non-int, large
    /// base, or incomparable element): stop prefix extraction and keep as residual.
    Stop,
}

/// Runtime narrowing plan produced by [`SubsetPred::narrow`], ready for either
/// streaming (`SubsetPred::filter`) or incremental `pop_first` pulls.
pub(crate) struct NarrowedSubset {
    pub(crate) state: CandidateState,
    aliases: Vec<LocalId>,
    stop_idx: usize,
}

impl SubsetPred {
    /// Narrow `SUBSET base` by the leading pure prefix of `self.steps`.
    /// Returns `None` if `base.len() > MAX_PROBE_BASE` or zero constraints
    /// could be applied (caller falls back to unpruned `SUBSET` streaming).
    pub(crate) fn narrow(&self, ip: &Arc<Interp>, env: &Env, cx: &Ctx, base: &ops::SubsetBase<'_>) -> Option<NarrowedSubset> {
        // Candidate index storage and up-front probing must stay bounded
        // even when a consumer stops after the first surviving subset.
        if base.len() > MAX_PROBE_BASE {
            return None;
        }
        let mut aliases: Vec<LocalId> = vec![self.var];
        let mut state = CandidateState::new(base.len());
        let mut applied = 0usize;
        let mut stop_idx = self.steps.len();

        for (i, step) in self.steps.iter().enumerate() {
            match step {
                Step::BindAlias(alias) => {
                    if !aliases.contains(alias) {
                        aliases.push(*alias);
                    }
                }
                Step::Constraint { kind, .. } => match apply_constraint(kind, ip, env, cx, base, &mut state) {
                    Applied::Consumed => {
                        applied += 1;
                        state.canonicalize();
                        if state.is_empty() {
                            // Earlier prefix conjunct already proved the set empty
                            // without error: short-circuit before evaluating any
                            // later conjuncts.
                            return Some(NarrowedSubset { state, aliases, stop_idx: self.steps.len() });
                        }
                    }
                    Applied::TightenedKeepResidual => {
                        applied += 1;
                        state.canonicalize();
                        if state.is_empty() {
                            return Some(NarrowedSubset { state, aliases, stop_idx: self.steps.len() });
                        }
                        stop_idx = i;
                        break;
                    }
                    Applied::Stop => {
                        stop_idx = i;
                        break;
                    }
                },
                Step::Residual(_) => {
                    stop_idx = i;
                    break;
                }
            }
        }

        if applied == 0 {
            return None;
        }
        Some(NarrowedSubset { state, aliases, stop_idx })
    }

    /// Evaluate the remaining unconsumed steps of `narrowed` on one surviving
    /// candidate subset.
    pub(crate) fn eval_remaining(
        &self,
        narrowed: &NarrowedSubset,
        subset: &Value,
        env: &Env,
        ip: &Arc<Interp>,
        cx: &Ctx,
    ) -> crate::error::EResult<bool> {
        let remaining = &self.steps[narrowed.stop_idx..];
        if remaining.is_empty() {
            return Ok(true);
        }
        eval_remaining(remaining, subset, env, &narrowed.aliases, ip, cx)
    }

    /// Stream filtered subsets of `base` in TLC's `SUBSET` order. Returns
    /// `Ok(None)` if no leading constraint could be applied at runtime (caller
    /// falls back to unpruned `SUBSET` streaming), else `Ok(Some(completed))`.
    pub(crate) fn filter(
        &self,
        ip: &Arc<Interp>,
        env: &Env,
        cx: &Ctx,
        base: &ops::SubsetBase<'_>,
        visit: &mut dyn FnMut(Value, Option<bool>) -> tlx_value::Result<bool>,
    ) -> tlx_value::Result<Option<bool>> {
        let Some(narrowed) = self.narrow(ip, env, cx, base) else {
            return Ok(None);
        };
        if narrowed.state.is_empty() {
            return Ok(Some(true));
        }

        let done = ops::for_each_constrained_subset(
            base,
            &narrowed.state.required,
            &narrowed.state.optional,
            narrowed.state.min_card,
            narrowed.state.max_card,
            &mut |subset| {
                if self.eval_remaining(&narrowed, &subset, env, ip, cx).map_err(verr)? {
                    visit(subset, Some(true))
                } else {
                    Ok(true)
                }
            },
        )?;
        Ok(Some(done))
    }
}

/// Evaluate remaining steps (`steps[stop_idx..]`) left-to-right for one
/// surviving subset `E`, short-circuiting on `false`.
fn eval_remaining(
    steps: &[Step],
    subset: &Value,
    base_env: &Env,
    aliases: &[LocalId],
    ip: &Arc<Interp>,
    cx: &Ctx,
) -> crate::error::EResult<bool> {
    let mut env = base_env.clone();
    for &id in aliases {
        env = env.bind_val(id, subset.clone());
    }
    for step in steps {
        match step {
            Step::BindAlias(alias) => {
                env = env.bind_val(*alias, subset.clone());
            }
            Step::Constraint { expr, .. } | Step::Residual(expr) => {
                if !ip.eval_bool(expr, &env, cx)? {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/// Runtime context shared by all constraint probers inside one narrowing call.
#[derive(Clone, Copy)]
struct ProbeCtx<'a> {
    ip: &'a Arc<Interp>,
    env: &'a Env,
    cx: &'a Ctx<'a>,
    base: &'a ops::SubsetBase<'a>,
}

impl ProbeCtx<'_> {
    /// Evaluate `e` if it reads no lazy callable and its value contains none.
    fn eval_plain(&self, e: &Expr) -> Option<Value> {
        if self.ip.expr_reads_lazy_callable(e, self.env, self.cx) {
            return None;
        }
        let val = self.ip.eval(e, self.env, self.cx).ok()?;
        (!val.has_lazy_callable()).then_some(val)
    }
}

/// Apply one prefix constraint to `state` if it is provably total and
/// error-free over the entire current candidate space.
pub(crate) fn apply_constraint(
    c: &Constraint,
    ip: &Arc<Interp>,
    env: &Env,
    cx: &Ctx,
    base: &ops::SubsetBase<'_>,
    state: &mut CandidateState,
) -> Applied {
    let probe = ProbeCtx { ip, env, cx, base };
    match c {
        Constraint::ForallElem { vars, body, negate } => {
            if ip.expr_reads_lazy_callable(body, env, cx) {
                return Applied::Stop;
            }
            apply_element_predicate(base, state, |val| {
                let b_env = ip.bind_bound_vars(vars, val.clone(), env).ok()?;
                let b = ip.eval_bool(body, &b_env, cx).ok()?;
                Some(if *negate { !b } else { b })
            })
        }
        Constraint::SubsetUpper { rhs } => {
            let Some(rhs_val) = probe.eval_plain(rhs) else { return Applied::Stop };
            apply_element_predicate(base, state, |val| ops::member(val, &rhs_val).ok())
        }
        Constraint::Disjoint { other, var_on_left } => apply_disjoint(probe, other, *var_on_left, state),
        Constraint::ElemMem { elem, required } => {
            let Some(val) = probe.eval_plain(elem) else { return Applied::Stop };
            let Some(found) = find_comparable_index(base, state, &val) else {
                return Applied::Stop;
            };
            match (found, *required) {
                (Some(idx), true) => state.require_index(idx),
                (None, true) => state.mark_empty(),
                (Some(idx), false) => state.forbid_index(idx),
                (None, false) => {}
            }
            Applied::Consumed
        }
        Constraint::SubsetLower { lhs } => apply_subset_lower(probe, lhs, state),
        Constraint::EmptyCmp { other, empty } => {
            if let Some(other_expr) = other {
                let Some(val) = probe.eval_plain(other_expr) else { return Applied::Stop };
                let concrete_empty =
                    matches!(val, Value::Set(ref es) if es.is_empty()) || matches!(val, Value::Interval(lo, hi) if hi < lo);
                if !concrete_empty {
                    return Applied::Stop;
                }
            }
            if *empty {
                state.max_card = 0;
            } else {
                state.min_card = state.min_card.max(1);
            }
            Applied::Consumed
        }
        Constraint::CardCmp { op, rhs } => {
            if ip.expr_reads_lazy_callable(rhs, env, cx) {
                return Applied::Stop;
            }
            let Ok(Value::Int(k)) = ip.eval(rhs, env, cx) else { return Applied::Stop };
            apply_card_cmp(*op, k as i128, state)
        }
        Constraint::ImageCard { vars, expr, op, rhs } => apply_image_card(probe, vars, expr, *op, rhs, state),
        Constraint::CardIn { set } => apply_card_in(probe, set, state),
    }
}

fn apply_disjoint(probe: ProbeCtx<'_>, other: &Expr, var_on_left: bool, state: &mut CandidateState) -> Applied {
    let Some(other_val) = probe.eval_plain(other) else { return Applied::Stop };
    if !var_on_left && ops::is_reducible(&other_val) {
        // `T \cap E` iterates `T` and tests `t \in E`; verify every
        // element of `T` compares cleanly with every reachable base
        // element without materializing huge intervals.
        match &other_val {
            Value::Set(t_elems) => {
                if t_elems.len().saturating_mul(state.max_possible_card()) > MAX_PROBE_BASE * 4 {
                    return Applied::Stop;
                }
                for t in t_elems.iter() {
                    if !all_reachable_comparable(probe.base, state, t) {
                        return Applied::Stop;
                    }
                }
            }
            Value::Interval(lo, hi) => {
                if ops::size_if_known(&other_val).is_none() {
                    return Applied::Stop;
                }
                if lo <= hi && !all_reachable_comparable(probe.base, state, &Value::Int(*lo)) {
                    return Applied::Stop;
                }
            }
            _ => return Applied::Stop,
        }
    }
    apply_element_predicate(probe.base, state, |val| ops::member(val, &other_val).ok().map(|m| !m))
}

fn apply_subset_lower(probe: ProbeCtx<'_>, lhs: &Expr, state: &mut CandidateState) -> Applied {
    let Some(lhs_val) = probe.eval_plain(lhs) else { return Applied::Stop };
    // Only handle small concrete enumerable lower bounds so we never
    // enumerate huge/infinite sets on `T \subseteq E`.
    let elems = match &lhs_val {
        Value::Set(es) if es.len() <= MAX_PROBE_BASE => es.to_vec(),
        Value::Interval(lo, hi) if *hi < *lo => Vec::new(),
        Value::Interval(lo, hi) if (*hi as i128 - *lo as i128 + 1) <= MAX_PROBE_BASE as i128 => (*lo..=*hi).map(Value::Int).collect(),
        Value::LazySet(_) if ops::size_if_known(&lhs_val).is_some_and(|n| n <= MAX_PROBE_BASE as i64) => {
            let Ok(es) = ops::enumerate(&lhs_val) else { return Applied::Stop };
            es
        }
        _ => return Applied::Stop,
    };
    // Verify comparability for ALL elements of `lhs` before mutating `state`
    // (so an error on a later element of `lhs` never gets swallowed by an
    // earlier missing element when `state` is non-empty).
    let mut to_require = Vec::with_capacity(elems.len());
    let mut missing = false;
    for t in &elems {
        let Some(found) = find_comparable_index(probe.base, state, t) else {
            return Applied::Stop;
        };
        match found {
            Some(idx) => to_require.push(idx),
            None => missing = true,
        }
    }
    if missing {
        state.mark_empty();
    } else {
        for idx in to_require {
            state.require_index(idx);
        }
    }
    Applied::Consumed
}

fn apply_image_card(probe: ProbeCtx<'_>, vars: &BoundVars, expr: &Expr, op: CardOp, rhs: &Expr, state: &mut CandidateState) -> Applied {
    // `|{expr : v \in E}| <= |E|`: only lower bounds on the image
    // bound `E`'s size. The comparison itself stays a residual (the
    // bound is necessary, not sufficient), so the caller keeps
    // evaluating the original body.
    let bound = match op {
        CardOp::Ge => CardOp::Ge,
        CardOp::Gt => CardOp::Gt,
        CardOp::Eq => CardOp::Ge,
        _ => return Applied::Stop,
    };
    if probe.ip.expr_reads_lazy_callable(expr, probe.env, probe.cx) || probe.ip.expr_reads_lazy_callable(rhs, probe.env, probe.cx) {
        return Applied::Stop;
    }
    let Ok(Value::Int(k)) = probe.ip.eval(rhs, probe.env, probe.cx) else { return Applied::Stop };
    // Building `{f(e) : e \in E}` for any subset of `base` must be
    // error-free: `-maxSetSize` bounds the constructed set, and its
    // normalization compares the image elements (mixed kinds raise).
    // The checked subset of `base` here is a superset of every image.
    if probe.base.len() as i64 > tlx_value::limits::growth_limit() || probe.base.len() > MAX_IMAGE_PROBE {
        return Applied::Stop;
    }
    let mut image = Vec::with_capacity(probe.base.len());
    for &idx in state.required.iter().chain(&state.optional) {
        let v = probe.base.get(idx);
        if v.has_lazy_callable() {
            return Applied::Stop;
        }
        let Ok(env2) = probe.ip.bind_bound_vars(vars, v.into_owned(), probe.env) else { return Applied::Stop };
        match probe.ip.eval(expr, &env2, probe.cx) {
            Ok(x) if !x.has_lazy_callable() => image.push(x),
            _ => return Applied::Stop,
        }
    }
    for (i, a) in image.iter().enumerate() {
        for b in &image[i + 1..] {
            if order::cmp_tlc(a, b).is_err() {
                return Applied::Stop;
            }
        }
    }
    apply_card_cmp(bound, k as i128, state);
    Applied::TightenedKeepResidual
}

fn apply_card_in(probe: ProbeCtx<'_>, set: &Expr, state: &mut CandidateState) -> Applied {
    if probe.ip.expr_reads_lazy_callable(set, probe.env, probe.cx) {
        return Applied::Stop;
    }
    let Ok(set_val) = probe.ip.eval(set, probe.env, probe.cx) else { return Applied::Stop };
    match &set_val {
        Value::Interval(lo, hi) => {
            if hi < lo {
                state.mark_empty();
            } else {
                apply_card_bounds(*lo as i128, *hi as i128, state);
            }
            Applied::Consumed
        }
        Value::Set(es) => {
            if es.is_empty() {
                state.mark_empty();
                return Applied::Consumed;
            }
            if !es.iter().all(|v| matches!(v, Value::Int(_))) {
                return Applied::Stop;
            }
            let lo = es.first().unwrap().as_int().unwrap() as i128;
            let hi = es.last().unwrap().as_int().unwrap() as i128;
            apply_card_bounds(lo, hi, state);
            if (hi - lo + 1) == es.len() as i128 {
                Applied::Consumed
            } else {
                Applied::TightenedKeepResidual
            }
        }
        _ => Applied::Stop,
    }
}

/// Probe `pred(b)` on EVERY reachable element `b` (`required \cup optional`).
/// Only commits the filter if ALL probes succeed (`Some(bool)`), ensuring no
/// error on any subset in the current candidate space can be skipped.
fn apply_element_predicate(
    base: &ops::SubsetBase<'_>,
    state: &mut CandidateState,
    mut pred: impl FnMut(&Value) -> Option<bool>,
) -> Applied {
    // Probe `required` first, then `optional` — but NEVER return early on a
    // `false` result because another reachable element might error!
    let mut req_conflict = false;
    for &idx in &state.required {
        let v = base.get(idx);
        if v.has_lazy_callable() {
            return Applied::Stop;
        }
        match pred(&v) {
            Some(true) => {}
            Some(false) => req_conflict = true,
            None => return Applied::Stop,
        }
    }
    let mut kept_optional = Vec::new();
    for &idx in &state.optional {
        let v = base.get(idx);
        if v.has_lazy_callable() {
            return Applied::Stop;
        }
        match pred(&v) {
            Some(true) => kept_optional.push(idx),
            Some(false) => {}
            None => return Applied::Stop,
        }
    }
    if req_conflict {
        state.mark_empty();
    } else {
        state.optional = kept_optional;
    }
    Applied::Consumed
}

/// Verify `val` compares cleanly (`cmp_tlc`) against every currently reachable
/// element of `base`, returning `Some(Some(idx))` if `val` equals `base[idx]`,
/// `Some(None)` if `val` is absent and comparable with all reachable elements,
/// or `None` if comparability cannot be guaranteed without error.
fn find_comparable_index(base: &ops::SubsetBase<'_>, state: &CandidateState, val: &Value) -> Option<Option<usize>> {
    // Fast path for integer intervals: O(1) comparability and index lookup.
    if let (Some((lo, hi)), Value::Int(x)) = (base.as_interval(), val) {
        if *x < lo || *x > hi {
            return Some(None);
        }
        let idx = (*x - lo) as usize;
        let present = state.required.binary_search(&idx).is_ok() || state.optional.binary_search(&idx).is_ok();
        return Some(present.then_some(idx));
    }
    let mut found = None;
    for &idx in state.required.iter().chain(&state.optional) {
        let v = base.get(idx);
        if v.has_lazy_callable() {
            return None;
        }
        match order::cmp_tlc(&v, val) {
            Ok(std::cmp::Ordering::Equal) => found = Some(idx),
            Ok(_) => {}
            Err(_) => return None,
        }
    }
    Some(found)
}

fn all_reachable_comparable(base: &ops::SubsetBase<'_>, state: &CandidateState, val: &Value) -> bool {
    find_comparable_index(base, state, val).is_some()
}

fn apply_card_bounds(lo: i128, hi: i128, state: &mut CandidateState) {
    if lo > hi || hi < 0 || lo > state.max_card as i128 || hi < state.min_card as i128 {
        state.mark_empty();
        return;
    }
    if lo > state.min_card as i128 {
        state.min_card = lo as usize;
    }
    if hi < state.max_card as i128 {
        state.max_card = hi as usize;
    }
}

fn apply_card_cmp(op: CardOp, k: i128, state: &mut CandidateState) -> Applied {
    match op {
        CardOp::Eq => {
            apply_card_bounds(k, k, state);
            Applied::Consumed
        }
        CardOp::Le => {
            apply_card_bounds(0, k, state);
            Applied::Consumed
        }
        CardOp::Lt => {
            apply_card_bounds(0, k - 1, state);
            Applied::Consumed
        }
        CardOp::Ge => {
            apply_card_bounds(k, state.max_card as i128, state);
            Applied::Consumed
        }
        CardOp::Gt => {
            apply_card_bounds(k + 1, state.max_card as i128, state);
            Applied::Consumed
        }
        CardOp::Neq => {
            let min = state.min_card as i128;
            let max = state.max_card as i128;
            if k < min || k > max {
                Applied::Consumed
            } else if k == min {
                apply_card_bounds(min + 1, max, state);
                Applied::Consumed
            } else if k == max {
                apply_card_bounds(min, max - 1, state);
                Applied::Consumed
            } else {
                Applied::Stop
            }
        }
    }
}
