//! 128-bit integer interval abstract domain and binary range splitting for
//! `seqfilter`.

use tlx_sema::builtins::Builtin as B;
use tlx_value::Value;

use super::{extensions, Eval, SeqPred, V};

/// Integer range info for `range`: `(min, max)` when every element is an
/// integer, and whether those integers appear in non-decreasing order.
pub(super) fn range_int_info(range: &[Value]) -> (Option<(i64, i64)>, bool) {
    let Some(first) = range.first().and_then(|v| v.as_int().ok()) else {
        return (None, false);
    };
    let (mut lo, mut hi, mut prev, mut sorted) = (first, first, first, true);
    for v in &range[1..] {
        let Ok(x) = v.as_int() else {
            return (None, false);
        };
        if x < prev {
            sorted = false;
        }
        prev = x;
        lo = lo.min(x);
        hi = hi.max(x);
    }
    (Some((lo, hi)), sorted)
}

pub(super) fn int_val(lo: i64, hi: i64) -> V {
    if lo == hi {
        V::K(Value::Int(lo))
    } else {
        V::IntRange(lo, hi)
    }
}

pub(super) fn int_bounds_of(v: &V) -> Option<(i64, i64)> {
    match v {
        V::K(Value::Int(i)) => Some((*i, *i)),
        V::IntRange(lo, hi) => Some((*lo, *hi)),
        _ => None,
    }
}

fn checked_int_range(lo: i128, hi: i128) -> Option<V> {
    if lo < i32::MIN as i128 || hi > i32::MAX as i128 {
        return None;
    }
    Some(int_val(lo as i64, hi as i64))
}

impl SeqPred {
    /// The sequences extending `ev.prefix` when `range` consists of sorted
    /// integers: narrows `s[prefix.len() + 1]` by binary interval splitting
    /// over `range[lo..hi]` in left-to-right order so integer bounds and
    /// sums prune dead subranges in O(log |range|) evaluations.
    pub(super) fn walk_split(
        &self,
        ev: &mut Eval,
        range: &[Value],
        idx: &mut Vec<usize>,
        lo: usize,
        hi: usize,
        v: &mut dyn FnMut(Value, Option<bool>) -> tlx_value::Result<bool>,
    ) -> tlx_value::Result<bool> {
        let lo_val = range[lo].as_int().unwrap();
        let hi_val = range[hi - 1].as_int().unwrap();
        ev.next_bounds = Some((lo_val, hi_val));
        let res = ev.node(&self.root);
        ev.next_bounds = None;
        match res {
            Some(V::K(Value::Bool(false))) => Ok(true),
            Some(V::K(Value::Bool(true))) => emit_range(ev, range, idx, lo, hi, Some(true), v),
            Some(V::U(_)) => {
                if hi - lo == 1 {
                    ev.prefix.push(range[lo].clone());
                    idx.push(lo);
                    let done = if ev.prefix.len() < ev.n {
                        self.walk_split(ev, range, idx, 0, range.len(), v)
                    } else {
                        v(Value::tuple(ev.prefix.clone()), None)
                    };
                    ev.prefix.pop();
                    idx.pop();
                    done
                } else {
                    let mid = lo + (hi - lo) / 2;
                    if !self.walk_split(ev, range, idx, lo, mid, v)? {
                        return Ok(false);
                    }
                    self.walk_split(ev, range, idx, mid, hi, v)
                }
            }
            _ => emit_range(ev, range, idx, lo, hi, None, v),
        }
    }
}

/// Emit every sequence extending `ev.prefix` with `range[lo..hi]` at the next
/// position, in enumeration order.
fn emit_range(
    ev: &mut Eval,
    range: &[Value],
    idx: &mut Vec<usize>,
    lo: usize,
    hi: usize,
    known: Option<bool>,
    v: &mut dyn FnMut(Value, Option<bool>) -> tlx_value::Result<bool>,
) -> tlx_value::Result<bool> {
    for (i, r) in range[lo..hi].iter().enumerate() {
        ev.prefix.push(r.clone());
        idx.push(lo + i);
        let done = extensions(ev.n, range, idx, &ev.prefix, &mut |x| v(x, known));
        ev.prefix.pop();
        idx.pop();
        if !done? {
            return Ok(false);
        }
    }
    Ok(true)
}

impl Eval<'_> {
    /// Interval arithmetic and comparisons when at least one operand is
    /// `V::IntRange`: `Some(Ok_opt)` means handled (with `None` signaling a
    /// possible type or overflow error), `None` delegates to the generic path.
    pub(super) fn op_int_range(&self, op: B, vs: &[V]) -> Option<Option<V>> {
        match vs {
            [V::IntRange(a, b)] if op == B::Neg => {
                let lo = -(*b as i128);
                let hi = -(*a as i128);
                Some(checked_int_range(lo, hi))
            }
            [V::IntRange(..)] => Some(None),
            [x, y] if matches!(x, V::IntRange(..)) || matches!(y, V::IntRange(..)) => {
                if let (Some((a, b)), Some((c, d))) = (int_bounds_of(x), int_bounds_of(y)) {
                    return Some(self.int_binop(op, (a, b), (c, d)));
                }
                if matches!(op, B::In | B::NotIn) {
                    if let (V::IntRange(a, b), V::K(set)) = (x, y) {
                        return self.int_range_in(*a, *b, set, op == B::NotIn);
                    }
                }
                // Comparing or operating on an integer range with a known non-int
                // fails in TLC (except `x \in {}` handled above).
                if matches!(x, V::K(_)) || matches!(y, V::K(_)) {
                    return Some(None);
                }
                None
            }
            _ => None,
        }
    }

    fn int_binop(&self, op: B, (a, b): (i64, i64), (c, d): (i64, i64)) -> Option<V> {
        let (a128, b128, c128, d128) = (a as i128, b as i128, c as i128, d as i128);
        match op {
            B::Plus => checked_int_range(a128 + c128, b128 + d128),
            B::Minus => checked_int_range(a128 - d128, b128 - c128),
            B::Mul => {
                let ps = [a128 * c128, a128 * d128, b128 * c128, b128 * d128];
                checked_int_range(*ps.iter().min().unwrap(), *ps.iter().max().unwrap())
            }
            B::Lt => Some(if b < c {
                V::K(Value::Bool(true))
            } else if a >= d {
                V::K(Value::Bool(false))
            } else {
                self.unknown_bool()
            }),
            B::Le => Some(if b <= c {
                V::K(Value::Bool(true))
            } else if a > d {
                V::K(Value::Bool(false))
            } else {
                self.unknown_bool()
            }),
            B::Gt => Some(if a > d {
                V::K(Value::Bool(true))
            } else if b <= c {
                V::K(Value::Bool(false))
            } else {
                self.unknown_bool()
            }),
            B::Ge => Some(if a >= d {
                V::K(Value::Bool(true))
            } else if b < c {
                V::K(Value::Bool(false))
            } else {
                self.unknown_bool()
            }),
            B::Eq => Some(if b < c || d < a {
                V::K(Value::Bool(false))
            } else if a == b && c == d && a == c {
                V::K(Value::Bool(true))
            } else {
                self.unknown_bool()
            }),
            B::Neq => Some(if b < c || d < a {
                V::K(Value::Bool(true))
            } else if a == b && c == d && a == c {
                V::K(Value::Bool(false))
            } else {
                self.unknown_bool()
            }),
            _ => None,
        }
    }

    fn int_range_in(&self, a: i64, b: i64, set: &Value, negate: bool) -> Option<Option<V>> {
        let decide = |known: Option<bool>| {
            Some(match known {
                Some(res) => V::K(Value::Bool(res ^ negate)),
                None => self.unknown_bool(),
            })
        };
        match set {
            Value::Interval(slo, shi) => {
                let res = if *slo > *shi || b < *slo || a > *shi {
                    Some(false)
                } else if a >= *slo && b <= *shi {
                    Some(true)
                } else {
                    None
                };
                Some(decide(res))
            }
            Value::Set(es) if es.is_empty() => Some(decide(Some(false))),
            Value::Set(es) if es.iter().all(|e| matches!(e, Value::Int(_))) => {
                let first = es.first().unwrap().as_int().unwrap();
                let last = es.last().unwrap().as_int().unwrap();
                let res = if b < first || a > last { Some(false) } else { None };
                Some(decide(res))
            }
            _ => None,
        }
    }
}
