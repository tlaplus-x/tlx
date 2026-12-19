//! Bound-variable product enumeration: `for_each_binding` (first variable
//! fastest, like TLC's `ContextEnumerator`), its one- and two-variable fast
//! paths, the flat three/four-slot frame whose advancing slots are rebound in
//! place, and the streaming traversal for `SUBSET` / `kSubset` domains.

use std::sync::Arc;

use tlx_sema::hir::{Bound, BoundVars, LocalId};
use tlx_value::{ops, Value};

use crate::env::{Binding, Env};
use crate::error::EResult;
use crate::eval::{BoundElems, Ctx, Elems};
use crate::interp::Interp;

/// Optional per-stream pruning hook for [`Interp::for_each_binding_with`]:
/// given `(local, stream_val, inner_slots, env, step)`, returns `Some(res)`
/// when it streams narrowed values into `step`, or `None` to fall back to
/// unpruned `ops::for_each_enumerated`.
pub(crate) type StreamPruneHook<'a> = dyn Fn(LocalId, &Value, &[(&BoundVars, Option<LocalId>, BoundElems)], &Env, &mut dyn FnMut(Value) -> EResult<bool>) -> Option<EResult<bool>>
    + 'a;

impl Interp {
    /// Bind `l` to each element of `elems` in turn, updating the binding frame
    /// in place unless `f` retained a clone of the environment. Stops early and
    /// returns `Ok(false)` as soon as `f` returns `Ok(false)`.
    #[inline]
    pub(crate) fn for_each_rebound_elems(
        l: LocalId,
        mut elems: impl Iterator<Item = Value>,
        env: &Env,
        mut f: impl FnMut(&Env) -> EResult<bool>,
    ) -> EResult<bool> {
        let Some(first) = elems.next() else {
            return Ok(true);
        };
        let budgeted = crate::interp::eval_fuel_active();
        let mut env2 = env.bind_val(l, first);
        loop {
            if budgeted {
                crate::interp::tick_eval_fuel()?;
            }
            if !f(&env2)? {
                return Ok(false);
            }
            let Some(x) = elems.next() else {
                return Ok(true);
            };
            if let Err(x) = env2.rebind_head(x) {
                env2 = env.bind_val(l, x);
            }
        }
    }

    /// Bind `l` to each element of the streamed set `v`
    /// (`ops::for_each_enumerated`), updating the binding frame in place unless
    /// `f` retained a clone of the environment. Stops early and returns
    /// `Ok(false)` as soon as `f` returns `Ok(false)`, propagating the first
    /// `EvalError` or enumeration `ValueError`.
    #[inline]
    pub(crate) fn for_each_rebound_stream(l: LocalId, v: &Value, env: &Env, mut f: impl FnMut(&Env) -> EResult<bool>) -> EResult<bool> {
        let budgeted = crate::interp::eval_fuel_active();
        let mut env2: Option<Env> = None;
        let mut err = None;
        let done = ops::for_each_enumerated(v, &mut |x| {
            if budgeted {
                if let Err(e) = crate::interp::tick_eval_fuel() {
                    err = Some(e);
                    return Ok(false);
                }
            }
            let cur = match &mut env2 {
                Some(e) => {
                    if let Err(x) = e.rebind_head(x) {
                        *e = env.bind_val(l, x);
                    }
                    e
                }
                None => env2.insert(env.bind_val(l, x)),
            };
            match f(cur) {
                Ok(go_on) => Ok(go_on),
                Err(e) => {
                    err = Some(e);
                    Ok(false)
                }
            }
        })?;
        match err {
            Some(e) => Err(e),
            None => Ok(done),
        }
    }

    /// Enumerate the bindings of `bounds` (first variable varies fastest, like
    /// TLC's ContextEnumerator). `f` returns false to stop.
    pub(crate) fn for_each_binding(
        self: &Arc<Self>,
        bounds: &[Bound],
        env: &Env,
        cx: &Ctx,
        f: &mut dyn FnMut(&Env) -> EResult<bool>,
    ) -> EResult<bool> {
        // The common case: one variable over one set. The binding is
        // updated in place unless `f` kept the environment.
        if let [Bound { vars: BoundVars::Many(ls), set }] = bounds {
            if let [l] = ls.as_slice() {
                return match self.bound_elems(set, env, cx)? {
                    BoundElems::Elems(elems) => Self::for_each_rebound_elems(*l, elems, env, f),
                    // The domain cannot be materialized: stream it
                    // (`for_each_enumerated`, TLC's `Enumerable.elements()`)
                    // and stop as soon as `f` does.
                    BoundElems::Stream(v) => Self::for_each_rebound_stream(*l, &v, env, f),
                };
            }
        }
        self.for_each_binding_with(bounds, env, cx, &|_, _, _, _, _| None, f)
    }

    /// Like [`Self::for_each_binding`], using `prune` on streamed slots when
    /// any domain is [`BoundElems::Stream`].
    pub(crate) fn for_each_binding_with(
        self: &Arc<Self>,
        bounds: &[Bound],
        env: &Env,
        cx: &Ctx,
        prune: &StreamPruneHook<'_>,
        f: &mut dyn FnMut(&Env) -> EResult<bool>,
    ) -> EResult<bool> {
        let (slots, any_empty, has_stream) = self.binding_slots(bounds, env, cx)?;
        if any_empty {
            return Ok(true);
        }
        self.for_each_binding_slots_with(&slots, has_stream, env, prune, f)
    }

    /// Enumerate the product of pre-evaluated binding `slots` (first slot
    /// fastest, matching TLC's `ContextEnumerator`). Shared between
    /// `for_each_binding` and `collect_split_bindings` so split bounds evaluate
    /// each domain expression exactly once.
    pub(crate) fn for_each_binding_slots(
        self: &Arc<Self>,
        slots: &[(&BoundVars, Option<LocalId>, BoundElems)],
        has_stream: bool,
        env: &Env,
        f: &mut dyn FnMut(&Env) -> EResult<bool>,
    ) -> EResult<bool> {
        if let [(_, Some(l), BoundElems::Stream(v))] = slots {
            return Self::for_each_rebound_stream(*l, v, env, f);
        }
        self.for_each_binding_slots_with(slots, has_stream, env, &|_, _, _, _, _| None, f)
    }

    fn for_each_binding_slots_with(
        self: &Arc<Self>,
        slots: &[(&BoundVars, Option<LocalId>, BoundElems)],
        has_stream: bool,
        env: &Env,
        prune: &StreamPruneHook<'_>,
        f: &mut dyn FnMut(&Env) -> EResult<bool>,
    ) -> EResult<bool> {
        if has_stream {
            return self.for_each_stream_slot_with(slots, env, prune, f);
        }
        if let [(_, Some(l), BoundElems::Elems(e))] = slots {
            return Self::for_each_rebound_elems(*l, e.clone(), env, f);
        }
        if let [(_, Some(l0), BoundElems::Elems(e0)), (_, Some(l1), BoundElems::Elems(e1))] = slots {
            return for_each_pair(*l0, e0, *l1, e1, env, f);
        }
        // Three or four single-variable slots: one flat frame, whose advancing
        // slots are rebound in place (no allocation per tuple).
        if (3..=Env::FLAT_SLOTS).contains(&slots.len()) && slots.iter().all(|s| s.1.is_some()) {
            let mut locals = Vec::with_capacity(slots.len());
            let mut elems = Vec::with_capacity(slots.len());
            for (_, l, e) in slots {
                let BoundElems::Elems(e) = e else { unreachable!() };
                locals.push(l.expect("a single-variable slot"));
                elems.push(e);
            }
            return for_each_flat_pos(&locals, &elems, env, &mut |env2, _| f(env2));
        }
        let budgeted = crate::interp::eval_fuel_active();
        let mut idx = vec![0usize; slots.len()];
        loop {
            if budgeted {
                crate::interp::tick_eval_fuel()?;
            }
            let mut env2 = env.clone();
            for (k, (vars, l, elems)) in slots.iter().enumerate() {
                let BoundElems::Elems(e) = elems else { unreachable!() };
                let x = e.get(idx[k]);
                env2 = match l {
                    Some(l) => env2.bind_val(*l, x),
                    None => self.bind_bound_vars(vars, x, &env2)?,
                };
            }
            if !f(&env2)? {
                return Ok(false);
            }
            // Odometer, first slot fastest.
            let mut k = 0;
            loop {
                if k == slots.len() {
                    return Ok(true);
                }
                let BoundElems::Elems(e) = &slots[k].2 else { unreachable!() };
                idx[k] += 1;
                if idx[k] < e.len() {
                    break;
                }
                idx[k] = 0;
                k += 1;
            }
        }
    }

    /// The slots of `for_each_binding`'s product (one per variable), with
    /// whether any domain is empty and whether one is streamed. Every domain is
    /// evaluated in left-to-right source order before the product is iterated,
    /// matching TLC's Tool.contexts.
    pub(crate) fn binding_slots<'b>(
        self: &Arc<Self>,
        bounds: &'b [Bound],
        env: &Env,
        cx: &Ctx,
    ) -> EResult<(Vec<(&'b BoundVars, Option<LocalId>, BoundElems)>, bool, bool)> {
        // Flatten `x, y \in S` into one (var, domain) slot per variable.
        let mut slots: Vec<(&BoundVars, Option<LocalId>, BoundElems)> = Vec::new();
        let mut any_empty = false;
        let mut has_stream = false;
        for b in bounds {
            let elems = self.bound_elems(&b.set, env, cx)?;
            match &elems {
                BoundElems::Elems(e) => any_empty |= e.is_empty(),
                BoundElems::Stream(v) => {
                    has_stream = true;
                    // Probing the first element performs full Subset/KSubset
                    // base validation and detects empty kSubset(k, S) in
                    // O(|base|).
                    any_empty |= ops::for_each_enumerated(v, &mut |_| Ok(false))?;
                }
            }
            match &b.vars {
                BoundVars::Many(ls) => {
                    for l in ls {
                        slots.push((&b.vars, Some(*l), elems.clone()));
                    }
                }
                BoundVars::Tuple(_) => slots.push((&b.vars, None, elems)),
            }
        }
        Ok((slots, any_empty, has_stream))
    }

    /// `for_each_binding` for two to four single-variable slots over
    /// materialized domains, also handing `f` the odometer position of the
    /// bindings (slot 0, the first variable, fastest). `None` when the bounds
    /// have another shape: decided before any bound set is evaluated, so the
    /// caller can fall back to `for_each_binding` without evaluating a domain
    /// twice.
    pub(crate) fn for_each_binding_pos(
        self: &Arc<Self>,
        bounds: &[Bound],
        env: &Env,
        cx: &Ctx,
        f: &mut dyn FnMut(&Env, &[usize]) -> EResult<bool>,
    ) -> EResult<Option<bool>> {
        // (Syntactic, before any bound set is evaluated: one slot per
        // variable, with no tuple binder.)
        let slot_count = bounds.iter().try_fold(0usize, |n, b| match &b.vars {
            BoundVars::Many(ls) => Some(n + ls.len()),
            BoundVars::Tuple(_) => None,
        });
        if !matches!(slot_count, Some(2..=Env::FLAT_SLOTS)) {
            return Ok(None);
        }
        let (slots, any_empty, has_stream) = self.binding_slots(bounds, env, cx)?;
        if any_empty {
            return Ok(Some(true));
        }
        if has_stream {
            // (No positional index over a streamed domain: the caller does not
            // cache.)
            return Ok(Some(self.for_each_stream_slot(&slots, env, &mut |env2| f(env2, &[]))?));
        }
        let mut locals = Vec::with_capacity(slots.len());
        let mut elems = Vec::with_capacity(slots.len());
        for (_, l, e) in &slots {
            let BoundElems::Elems(e) = e else { unreachable!() };
            locals.push(l.expect("a single-variable slot"));
            elems.push(e);
        }
        Ok(Some(for_each_flat_pos(&locals, &elems, env, f)?))
    }

    /// Recursive product traversal when at least one slot is `BoundElems::Stream`.
    /// Descends from the last slot (outermost) down to slot 0 (innermost) so
    /// the first variable varies fastest, matching TLC's `ContextEnumerator`.
    fn for_each_stream_slot(
        self: &Arc<Self>,
        slots: &[(&BoundVars, Option<LocalId>, BoundElems)],
        env: &Env,
        f: &mut dyn FnMut(&Env) -> EResult<bool>,
    ) -> EResult<bool> {
        self.for_each_stream_slot_with(slots, env, &|_, _, _, _, _| None, f)
    }

    /// Like [`Self::for_each_stream_slot`], invoking `prune` on streamed scalar
    /// slots before falling back to `ops::for_each_enumerated`.
    fn for_each_stream_slot_with(
        self: &Arc<Self>,
        slots: &[(&BoundVars, Option<LocalId>, BoundElems)],
        env: &Env,
        prune: &StreamPruneHook<'_>,
        f: &mut dyn FnMut(&Env) -> EResult<bool>,
    ) -> EResult<bool> {
        let Some(((vars, local, elems), rest)) = slots.split_last() else {
            crate::interp::tick_eval_fuel()?;
            return f(env);
        };
        let mut step = |x: Value| -> EResult<bool> {
            let env2 = match local {
                Some(l) => env.bind_val(*l, x),
                None => self.bind_bound_vars(vars, x, env)?,
            };
            self.for_each_stream_slot_with(rest, &env2, prune, f)
        };
        match elems {
            BoundElems::Elems(e) => {
                for i in 0..e.len() {
                    if !step(e.get(i))? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            BoundElems::Stream(v) => {
                if let Some(l) = *local {
                    if let Some(res) = prune(l, v, rest, env, &mut step) {
                        return res;
                    }
                }
                let mut err = None;
                let done = ops::for_each_enumerated(v, &mut |x| match step(x) {
                    Ok(go_on) => Ok(go_on),
                    Err(e) => {
                        err = Some(e);
                        Ok(false)
                    }
                })?;
                match err {
                    Some(e) => Err(e),
                    None => Ok(done),
                }
            }
        }
    }
}

/// Two to four single-variable slots (`\A x, y \in D`): the bindings are
/// one flat frame (`bind_all`) whose advancing slots are updated in place via
/// `Env::rebind_slot`, so a tuple allocates nothing unless `f` retains the
/// environment (then the frame is rebuilt from the domains). The first
/// variable varies fastest, matching TLC's `ContextEnumerator`.
fn for_each_flat_pos(locals: &[LocalId], elems: &[&Elems], env: &Env, f: &mut dyn FnMut(&Env, &[usize]) -> EResult<bool>) -> EResult<bool> {
    let n = locals.len();
    debug_assert!((2..=Env::FLAT_SLOTS).contains(&n) && locals.len() == elems.len());
    let budgeted = crate::interp::eval_fuel_active();
    let mut idx = vec![0usize; n];
    let mut env2 = env.bind_all((0..n).map(|k| (locals[k], Binding::Val(elems[k].get(0)))));
    loop {
        if budgeted {
            crate::interp::tick_eval_fuel()?;
        }
        if !f(&env2, &idx)? {
            return Ok(false);
        }
        // Odometer, first slot fastest: advance slot `k` and reset the slots
        // below it, updating the frame in place.
        let mut k = 0;
        let mut detached = false;
        loop {
            if k == n {
                return Ok(true);
            }
            let next = idx[k] + 1;
            if next < elems[k].len() {
                idx[k] = next;
                detached |= env2.rebind_slot(k, elems[k].get(next)).is_err();
                break;
            }
            idx[k] = 0;
            detached |= env2.rebind_slot(k, elems[k].get(0)).is_err();
            k += 1;
        }
        if detached {
            env2 = env.bind_all((0..n).map(|k| (locals[k], Binding::Val(elems[k].get(idx[k])))));
        }
    }
}

/// Two non-empty single-variable slots (`\E x, y \in D`): updates both
/// bindings in place via `rebind_head` (first variable `l0` varies fastest,
/// matching TLC's `ContextEnumerator`).
fn for_each_pair(l0: LocalId, e0: &Elems, l1: LocalId, e1: &Elems, env: &Env, f: &mut dyn FnMut(&Env) -> EResult<bool>) -> EResult<bool> {
    let budgeted = crate::interp::eval_fuel_active();
    let mut env1 = env.bind_val(l1, e1.get(0));
    let mut i1 = 0;
    loop {
        {
            let mut env2 = env1.bind_val(l0, e0.get(0));
            let mut i0 = 0;
            loop {
                if budgeted {
                    crate::interp::tick_eval_fuel()?;
                }
                if !f(&env2)? {
                    return Ok(false);
                }
                i0 += 1;
                if i0 >= e0.len() {
                    break;
                }
                let x = e0.get(i0);
                if let Err(x) = env2.rebind_head(x) {
                    env2 = env1.bind_val(l0, x);
                }
            }
        }
        i1 += 1;
        if i1 >= e1.len() {
            return Ok(true);
        }
        let y = e1.get(i1);
        if let Err(y) = env1.rebind_head(y) {
            env1 = env.bind_val(l1, y);
        }
    }
}
