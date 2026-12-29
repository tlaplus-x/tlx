//! Value-level evaluation of certified monotonic sweep-line progress queries
//! (`ARCH-02`, `CODE-08`: single owner shared by `tlx-eval` and `tlx-layout`'s
//! `Dyn`/`Atom` encoded-word fallbacks).

use crate::intern::Sym;
use crate::ops;
use crate::value::Value;

/// Structural read query for one certified monotonic progress component `m_j(s)`.
#[derive(Clone, Copy, Debug)]
pub enum ProgressQuery<'a> {
    /// Non-negative scalar integer.
    ScalarInt,
    /// Non-negative integer field of a record (`r.field`).
    RecordFieldInt(Sym),
    /// Non-negative integer at a fixed map key (`f[key]`).
    MapKeyInt(&'a Value),
    /// Sum of non-negative integers over a 1D (`depth == 1`) or 2D (`depth == 2`) map.
    MapIntSum(u8),
    /// Sum of non-negative integer field `field` over a 1D (`depth == 1`) or
    /// 2D (`depth == 2`) map of records.
    MapRecordFieldIntSum(Sym, u8),
    /// Cardinality `|S|` (`map_depth == 0`) or sum of set cardinalities across
    /// a 1D/2D map of sets (`map_depth == 1 | 2`).
    SetCard(u8),
    /// Domain cardinality `|DOMAIN f|` of a finite function, record, tuple, or bag.
    FuncDomCard,
}

/// Evaluate `query` against `val`, clamping intermediate sums at `u32::MAX` to
/// match `SweepLineCertificate.lean`'s `clampU32 (rawProgress s)` semantics.
pub fn eval_value_progress(val: &Value, query: ProgressQuery<'_>) -> Result<u64, String> {
    match query {
        ProgressQuery::ScalarInt => match val {
            Value::Int(n) if *n >= 0 => Ok((*n as u64).min(u64::from(u32::MAX))),
            Value::Int(n) => Err(format!("sweep-line progress expected non-negative integer, got {n}")),
            other => Err(format!("sweep-line progress expected integer, got {other}")),
        },
        ProgressQuery::RecordFieldInt(field) => {
            let key = Value::Str(field);
            let field_val = ops::apply_ref(val, &key)
                .map_err(|e| format!("sweep-line progress field lookup failed: {e}"))?
                .ok_or_else(|| format!("sweep-line progress missing field {}", field.as_str()))?;
            eval_value_progress(field_val, ProgressQuery::ScalarInt)
        }
        ProgressQuery::MapKeyInt(key) => {
            let elem = ops::apply_ref(val, key)
                .map_err(|e| format!("sweep-line progress key lookup failed: {e}"))?
                .ok_or_else(|| format!("sweep-line progress key {key} outside domain"))?;
            eval_value_progress(elem, ProgressQuery::ScalarInt)
        }
        ProgressQuery::MapIntSum(0) => eval_value_progress(val, ProgressQuery::ScalarInt),
        ProgressQuery::MapIntSum(depth) => sum_over_map_values(val, ProgressQuery::MapIntSum(depth - 1)),
        ProgressQuery::MapRecordFieldIntSum(field, 0) => eval_value_progress(val, ProgressQuery::RecordFieldInt(field)),
        ProgressQuery::MapRecordFieldIntSum(field, depth) => {
            sum_over_map_values(val, ProgressQuery::MapRecordFieldIntSum(field, depth - 1))
        }
        ProgressQuery::SetCard(0) => {
            let n = ops::cardinality(val).map_err(|e| format!("sweep-line progress set cardinality failed: {e}"))?;
            if n < 0 {
                return Err(format!("sweep-line progress negative set cardinality {n}"));
            }
            Ok((n as u64).min(u64::from(u32::MAX)))
        }
        ProgressQuery::SetCard(depth) => sum_over_map_values(val, ProgressQuery::SetCard(depth - 1)),
        ProgressQuery::FuncDomCard => match val {
            Value::Fcn(f, _) => Ok((f.len() as u64).min(u64::from(u32::MAX))),
            Value::Tuple(t) => Ok((t.len() as u64).min(u64::from(u32::MAX))),
            Value::Record(r) => Ok((r.len() as u64).min(u64::from(u32::MAX))),
            Value::Str(s) => Ok((s.as_str().chars().count() as u64).min(u64::from(u32::MAX))),
            other => Err(format!("sweep-line progress expected finite function/bag, got {other}")),
        },
    }
}

fn sum_over_map_values(val: &Value, inner: ProgressQuery<'_>) -> Result<u64, String> {
    let cap = u64::from(u32::MAX);
    let mut acc = 0u64;
    match val {
        Value::Fcn(f, _) => {
            for (_, v) in f.iter() {
                acc = acc.saturating_add(eval_value_progress(v, inner)?).min(cap);
            }
            Ok(acc)
        }
        Value::Tuple(t) => {
            for v in t.iter() {
                acc = acc.saturating_add(eval_value_progress(v, inner)?).min(cap);
            }
            Ok(acc)
        }
        Value::Record(r) => {
            for (_, v) in r.iter() {
                acc = acc.saturating_add(eval_value_progress(v, inner)?).min(cap);
            }
            Ok(acc)
        }
        other => Err(format!("sweep-line progress expected map/function, got {other}")),
    }
}
