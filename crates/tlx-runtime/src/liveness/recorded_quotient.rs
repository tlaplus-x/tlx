//! Concrete lasso lifting and finite-orbit unrolling for recorded quotient
//! liveness graphs (`Model::coarse_fingerprint() == true`).
//!
//! Under certified equivariant temporal symmetry (`TemporalSymCertificate`), a
//! counterexample lasso `(prefix, cycle)` on the quotient behavior graph closes
//! on an orbit representative `[c_1]_G = [c_0]_G` where `c_1 = g · c_0` may
//! differ concretely from `c_0`. Unrolling `cycle` at most `MAX_ORBIT_UNROLL`
//! rounds (matching `AUTOSYM_MAX_ORDER`) is guaranteed by pigeonhole to hit a
//! concrete repeat `c_j == c_i` (`0 <= i < j <= |G|`), yielding a genuine
//! concrete TLA+ lasso with identical state- and action-atom truth sequences.

use super::recorded::ReplayStep;
use super::{retry_store_gc, STUTTER};
use crate::explore::AtomBits;
use crate::model::{Model, ModelError, StoreGc};

/// Maximum quotient cycle unrollings before failing closed (matches
/// `tlx_sema::optimize::AUTOSYM_MAX_ORDER = 7! = 5_040`).
const MAX_ORBIT_UNROLL: usize = 5_040;

/// A concrete unrolled lasso ready for `Shape::new` and `violated_names`.
pub(super) struct UnrolledLasso<S> {
    /// `(concrete_id, state, action, state_pat, action_pat)` per lasso step.
    pub(super) entries: Vec<(u32, S, u32, u32, u32)>,
    /// Start index of the concrete cycle in `entries`.
    pub(super) prefix: usize,
}

fn lost() -> ModelError {
    ModelError::new("internal error: a counterexample of the recorded liveness graph cannot be replayed")
}

/// Lift and unroll a recorded quotient lasso `(first, steps, prefix)` into a
/// genuine concrete TLA+ lasso using GC-aware replay (`crate::replay`).
pub(super) fn replay_quotient<M: Model>(
    m: &M,
    first: Option<u64>,
    steps: &[ReplayStep],
    prefix: usize,
    action_pats: &[tlx_live::Bits],
) -> Result<UnrolledLasso<M::State>, ModelError> {
    let first = first.ok_or_else(lost)?;
    if steps.is_empty() || prefix >= steps.len() {
        return Err(lost());
    }
    let atoms = m.caps().live_atoms;
    let store_gc = m.caps().gc;
    let _gc_guard = store_gc.map(|gc| gc.enter_scope());
    if let Some(gc) = store_gc {
        let _ = gc.collect(&mut |_| Ok(()));
    }

    let mut cur = find_initial(m, store_gc, first)?;
    let mut path: Vec<(M::State, u32, u32, u32)> = Vec::with_capacity(steps.len());

    // Lift prefix steps (0..prefix).
    for step in &steps[..prefix] {
        let (next, act) = lift_step(m, atoms, store_gc, &path, &cur, step, action_pats)?;
        path.push((std::mem::replace(&mut cur, next), act, step.state_pat, step.action_pat));
    }

    // Lift and unroll cycle steps (prefix..steps.len()) until concrete closure.
    let cycle_steps = &steps[prefix..];
    let cycle_len = cycle_steps.len();
    let mut closed_prefix = None;
    for round in 0..MAX_ORBIT_UNROLL {
        for step in cycle_steps {
            let (next, act) = lift_step(m, atoms, store_gc, &path, &cur, step, action_pats)?;
            path.push((std::mem::replace(&mut cur, next), act, step.state_pat, step.action_pat));
        }
        // `round + 1` concrete cycle-entry states sit at `path[prefix + i * cycle_len].0`.
        if let Some(i) = (0..=round).find(|&i| m.state_eq(&cur, &path[prefix + i * cycle_len].0)) {
            closed_prefix = Some(prefix + i * cycle_len);
            break;
        }
    }
    let concrete_prefix = closed_prefix
        .ok_or_else(|| ModelError::new("internal error: quotient liveness counterexample did not close within orbit bound"))?;

    // Assign concrete state IDs so `Shape::new` collapses only genuinely equal
    // concrete states (never distinct states sharing an orbit node).
    let mut entries: Vec<(u32, M::State, u32, u32, u32)> = Vec::with_capacity(path.len());
    let mut prev_id = 0u32;
    let mut cycle_start_id = 0u32;
    for (k, (state, act, state_pat, action_pat)) in path.into_iter().enumerate() {
        let id = if k > 0 && m.state_eq(&state, &entries[k - 1].1) {
            prev_id
        } else if k > concrete_prefix && m.state_eq(&state, &entries[concrete_prefix].1) {
            cycle_start_id
        } else {
            k as u32
        };
        if k == concrete_prefix {
            cycle_start_id = id;
        }
        prev_id = id;
        entries.push((id, state, act, state_pat, action_pat));
    }
    Ok(UnrolledLasso { entries, prefix: concrete_prefix })
}

fn find_initial<M: Model>(m: &M, store_gc: Option<&dyn StoreGc<M::State>>, first: u64) -> Result<M::State, ModelError> {
    let mut retained = |_mark: &mut dyn FnMut(u64)| {};
    let mut accept = |s: M::State, _action: u32, collect: &mut dyn FnMut(&[&M::State]) -> bool| -> Result<Option<M::State>, ModelError> {
        if m.fingerprint(&s) != first {
            return Ok(None);
        }
        let admitted = match store_gc {
            Some(_) => m.constraint_gc(&s, &mut |_| collect(&[&s])),
            None => m.constraint(&s),
        };
        match admitted {
            Ok(true) => Ok(Some(s)),
            Ok(false) => Ok(None),
            Err(e) if e.is_store_full() => {
                if let Some(gc) = store_gc {
                    gc.mark_full();
                }
                Err(e)
            }
            Err(e) if e.is_layout_miss() => Err(e),
            Err(_) => Ok(None),
        }
    };
    let init = crate::replay::find_init_state(m, store_gc, &mut retained, &mut accept)?;
    if let Some(e) = init.error {
        if e.is_store_full() {
            if let Some(gc) = store_gc {
                gc.mark_full();
            }
        }
        return Err(e);
    }
    init.item.ok_or_else(lost)
}

fn lift_step<M: Model>(
    m: &M,
    atoms: Option<&(dyn AtomBits<M::State> + Sync)>,
    store_gc: Option<&dyn StoreGc<M::State>>,
    path: &[(M::State, u32, u32, u32)],
    cur: &M::State,
    step: &ReplayStep,
    action_pats: &[tlx_live::Bits],
) -> Result<(M::State, u32), ModelError> {
    let expected_act = action_pats.get(step.action_pat as usize).ok_or_else(lost)?;
    let check_atoms = atoms.filter(|a| a.has_action_atoms());
    let mut retained = |mark: &mut dyn FnMut(u64)| {
        if let Some(gc) = store_gc {
            for (s, _, _, _) in path {
                gc.mark_state(s, mark);
            }
            gc.mark_state(cur, mark);
        }
    };
    if step.stutter {
        if m.fingerprint(cur) != step.target_fp {
            return Err(lost());
        }
        if let Some(a) = check_atoms {
            let words = eval_action_bits(a, store_gc, cur, cur, &mut |extra| {
                store_gc.is_some_and(|gc| crate::replay::collect_roots(gc, extra, &mut retained))
            })?;
            if tlx_live::Bits::from_words(&words) != *expected_act {
                return Err(lost());
            }
        }
        return Ok((cur.clone(), STUTTER));
    }

    let mut accept = |t: M::State, _action: u32, collect: &mut dyn FnMut(&[&M::State]) -> bool| -> Result<Option<M::State>, ModelError> {
        if m.fingerprint(&t) != step.target_fp {
            return Ok(None);
        }
        let admitted = match store_gc {
            Some(_) => crate::model::admits_gc(m, cur, &t, &mut |_| collect(&[&t])),
            None => crate::admits(m, cur, &t),
        };
        match admitted {
            Ok(true) => {}
            Ok(false) => return Ok(None),
            Err(e) if e.is_store_full() => {
                if let Some(gc) = store_gc {
                    gc.mark_full();
                }
                return Err(e);
            }
            Err(e) if e.is_layout_miss() => return Err(e),
            Err(_) => return Ok(None),
        }
        if let Some(a) = check_atoms {
            match eval_action_bits(a, store_gc, cur, &t, collect) {
                Ok(words) if tlx_live::Bits::from_words(&words) == *expected_act => {}
                Ok(_) => return Ok(None),
                Err(e) if e.is_store_full() || e.is_layout_miss() => return Err(e),
                Err(_) => return Ok(None),
            }
        }
        Ok(Some(t))
    };
    match crate::replay::find_next_state(m, cur, store_gc, &mut retained, &mut accept) {
        Ok(next) => next.ok_or_else(lost),
        Err(e) => {
            if e.is_store_full() {
                if let Some(gc) = store_gc {
                    gc.mark_full();
                }
            }
            Err(e)
        }
    }
}

fn eval_action_bits<S>(
    atoms: &(dyn AtomBits<S> + Sync),
    store_gc: Option<&dyn StoreGc<S>>,
    s: &S,
    t: &S,
    collect: &mut dyn FnMut(&[&S]) -> bool,
) -> Result<Vec<u64>, ModelError> {
    retry_store_gc(store_gc, || atoms.action(s, t), |_| collect(&[t]))
}
