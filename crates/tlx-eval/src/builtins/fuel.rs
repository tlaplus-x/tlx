//! Deterministic fuel accounting for binary set algebra (`\cup`, `\cap`, `\`,
//! `=`, `\subseteq`, `UNION`) during speculative probes (`with_eval_fuel`).
//!
//! Size classification and enumeration fuel live in `tlx_value::ops` and
//! `tlx_value::fuel` so `tlx-value` remains the single owner of set-size facts,
//! `-maxSetSize`, exemptions, and enumeration order.

use tlx_sema::builtins::Builtin as B;
use tlx_value::{ops, LazySet, Value};

use crate::error::EResult;

/// O(1) element-count estimate from `ops::size_fact`, plus whether `v` is an
/// unnormalized `LazySet::Enum` whose raw element slice scans linearly.
#[inline]
fn set_work_size(v: &Value) -> (u64, bool) {
    if let Value::LazySet(ls) = v {
        if let LazySet::Enum(es) = &**ls {
            return (es.len() as u64, true);
        }
    }
    (ops::size_fact_fuel(ops::size_fact(v)), false)
}

#[cold]
pub(super) fn charge_binary_set_fuel(op: B, a: &Value, b: &Value) -> EResult<()> {
    let cost = match op {
        B::In | B::NotIn => {
            let (sb, lb) = set_work_size(b);
            if lb {
                sb
            } else if sb > 0 {
                64 - sb.leading_zeros() as u64
            } else {
                0
            }
        }
        B::Cup | B::Cap | B::SetMinus | B::Eq | B::Neq | B::SubsetEq => {
            let (sa, la) = set_work_size(a);
            let (sb, lb) = set_work_size(b);
            if la || lb {
                sa.saturating_mul(sb).max(sa.saturating_add(sb))
            } else {
                sa.saturating_add(sb)
            }
        }
        _ => 0,
    };
    if cost > 0 {
        crate::interp::charge_eval_fuel(cost)?;
    }
    Ok(())
}

#[cold]
pub(super) fn charge_big_union_fuel(v: &Value) -> EResult<()> {
    let (outer, _) = set_work_size(v);
    let mut cost = outer;
    match v {
        Value::Set(es) => {
            for e in es.iter() {
                let (sz, lazy) = set_work_size(e);
                let step = if lazy { sz.saturating_mul(sz).max(sz) } else { sz };
                cost = cost.saturating_add(step);
            }
        }
        Value::LazySet(ls) => {
            if let LazySet::Enum(es) = &**ls {
                for e in es.iter() {
                    let (sz, lazy) = set_work_size(e);
                    let step = if lazy { sz.saturating_mul(sz).max(sz) } else { sz };
                    cost = cost.saturating_add(step);
                }
            }
        }
        _ => {}
    }
    if cost > 0 {
        crate::interp::charge_eval_fuel(cost)?;
    }
    Ok(())
}
