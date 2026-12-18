//! Deterministic thread-local evaluation-step fuel for speculative constant
//! evaluation and startup action splitting.
//!
//! Unbudgeted runtime evaluation leaves the thread-local counter at
//! [`FUEL_UNLIMITED`], so checking [`is_active`] or [`tick`] costs a single
//! thread-local load and a predicted not-taken branch.

use std::cell::Cell;

use crate::{Result, ValueError};

/// Sentinel meaning no speculative step budget is active on this thread.
pub const FUEL_UNLIMITED: u64 = u64::MAX;

/// Sentinel meaning the active speculative step budget has been exhausted.
const FUEL_EXHAUSTED: u64 = 0;

/// Maximum finite fuel value storable in `EVAL_FUEL` without colliding with
/// [`FUEL_UNLIMITED`] when encoded as `remaining + 1`.
const MAX_FUEL: u64 = FUEL_UNLIMITED - 2;

/// Diagnostic message used for internal fuel-exhaustion aborts.
pub const FUEL_EXHAUSTED_MSG: &str = "speculative evaluation step budget exhausted";

thread_local! {
    /// Deterministic evaluation-step fuel for the current thread.
    /// `FUEL_UNLIMITED` = unbudgeted runtime fast path;
    /// `FUEL_EXHAUSTED` (0) = budget exhausted;
    /// `n + 1` = `n` steps remaining.
    static EVAL_FUEL: Cell<u64> = const { Cell::new(FUEL_UNLIMITED) };
}

#[inline]
fn exhausted_err() -> ValueError {
    ValueError::new(FUEL_EXHAUSTED_MSG)
}

/// True while a speculative step budget is active on this thread.
#[inline]
pub fn is_active() -> bool {
    EVAL_FUEL.get() != FUEL_UNLIMITED
}

/// True when the active speculative step budget on this thread has been
/// exhausted.
#[inline]
pub fn is_exhausted() -> bool {
    EVAL_FUEL.get() == FUEL_EXHAUSTED
}

/// Remaining steps in the active budget, or `None` when unbudgeted.
#[inline]
pub fn remaining() -> Option<u64> {
    let cur = EVAL_FUEL.get();
    if cur == FUEL_UNLIMITED {
        None
    } else {
        Some(cur.saturating_sub(1))
    }
}

/// Fail immediately if the active speculative budget is already exhausted.
#[inline]
pub fn check() -> Result<()> {
    if EVAL_FUEL.get() == FUEL_EXHAUSTED {
        Err(exhausted_err())
    } else {
        Ok(())
    }
}

/// Consume one evaluation step from the active budget, if any.
#[inline]
pub fn tick() -> Result<()> {
    let cur = EVAL_FUEL.get();
    if cur == FUEL_UNLIMITED {
        return Ok(());
    }
    tick_slow(cur)
}

#[cold]
fn tick_slow(cur: u64) -> Result<()> {
    if cur <= 1 {
        EVAL_FUEL.set(FUEL_EXHAUSTED);
        return Err(exhausted_err());
    }
    EVAL_FUEL.set(cur - 1);
    Ok(())
}

/// Consume `steps` from the active budget, if any.
#[inline]
pub fn charge(steps: u64) -> Result<()> {
    let cur = EVAL_FUEL.get();
    if cur == FUEL_UNLIMITED {
        return Ok(());
    }
    charge_slow(cur, steps)
}

#[cold]
fn charge_slow(cur: u64, steps: u64) -> Result<()> {
    if steps == 0 {
        return if cur == FUEL_EXHAUSTED { Err(exhausted_err()) } else { Ok(()) };
    }
    let rem = cur.saturating_sub(1);
    if rem < steps {
        EVAL_FUEL.set(FUEL_EXHAUSTED);
        return Err(exhausted_err());
    }
    EVAL_FUEL.set(cur - steps);
    Ok(())
}

/// Refuse an operation whose known work `steps` already exceeds the remaining
/// budget without consuming fuel when within budget (so the subsequent
/// streaming traversal accounts for actual work step by step).
#[inline]
pub fn precheck(steps: u64) -> Result<()> {
    let cur = EVAL_FUEL.get();
    if cur == FUEL_UNLIMITED {
        return Ok(());
    }
    precheck_slow(cur, steps)
}

#[cold]
fn precheck_slow(cur: u64, steps: u64) -> Result<()> {
    if cur == FUEL_EXHAUSTED {
        return Err(exhausted_err());
    }
    let rem = cur - 1;
    if steps > rem {
        EVAL_FUEL.set(FUEL_EXHAUSTED);
        return Err(exhausted_err());
    }
    Ok(())
}

/// RAII scope for deterministic evaluation-step fuel on the current thread.
/// Nested scopes cap the inner budget to the outer remaining budget and charge
/// spent steps back to the outer scope on drop (including error or unwind).
pub struct FuelGuard {
    prev: u64,
    budget: u64,
}

impl FuelGuard {
    fn enter(budget: u64) -> Self {
        let prev = EVAL_FUEL.get();
        let capped = budget.min(MAX_FUEL);
        let eff = if prev == FUEL_UNLIMITED { capped } else { prev.saturating_sub(1).min(capped) };
        if prev == FUEL_EXHAUSTED {
            EVAL_FUEL.set(FUEL_EXHAUSTED);
        } else {
            EVAL_FUEL.set(eff + 1);
        }
        Self { prev, budget: eff }
    }
}

impl Drop for FuelGuard {
    fn drop(&mut self) {
        let cur = EVAL_FUEL.get();
        if self.prev == FUEL_UNLIMITED {
            EVAL_FUEL.set(FUEL_UNLIMITED);
        } else if self.prev == FUEL_EXHAUSTED {
            EVAL_FUEL.set(FUEL_EXHAUSTED);
        } else {
            let outer_rem = self.prev - 1;
            let spent = if cur == FUEL_EXHAUSTED { self.budget } else { self.budget.saturating_sub(cur.saturating_sub(1)) };
            let next_rem = outer_rem.saturating_sub(spent);
            if next_rem == 0 && cur == FUEL_EXHAUSTED {
                EVAL_FUEL.set(FUEL_EXHAUSTED);
            } else {
                EVAL_FUEL.set(next_rem + 1);
            }
        }
    }
}

/// Run `f` under a deterministic evaluation-step budget on the current thread.
/// Nested calls cap the inner budget to the remaining outer budget and charge
/// spent steps back on normal return, error, or panic unwinding.
pub fn with_fuel<T>(budget: u64, f: impl FnOnce() -> T) -> T {
    let _guard = FuelGuard::enter(budget);
    f()
}
