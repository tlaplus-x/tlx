//! Value-level evaluation of certified partial-order reduction guard atoms
//! (`ARCH-02`, `CODE-08`: single owner shared by `tlx-eval` and `tlx-layout`'s
//! `Dyn`/`Atom`/fallback encoded-word evaluation).
//!
//! Guard evaluation is deliberately conservative on unexpected runtime shapes
//! or missing fields/keys (returning `true`, i.e., "potentially enabled") so
//! POR never suppresses an action that would raise a TLA+ evaluation error.

use crate::intern::Sym;
use crate::ops;
use crate::value::Value;

/// Integer comparison operator for a certified POR guard atom.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardCmpOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Neq,
}

impl GuardCmpOp {
    #[inline]
    pub fn eval(self, lhs: i64, rhs: i64) -> bool {
        match self {
            Self::Lt => lhs < rhs,
            Self::Le => lhs <= rhs,
            Self::Gt => lhs > rhs,
            Self::Ge => lhs >= rhs,
            Self::Eq => lhs == rhs,
            Self::Neq => lhs != rhs,
        }
    }
}

/// One structural projection step from a state variable to a guarded slot leaf.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GuardStep {
    /// Constant function/tuple/record key index (`x[k]`).
    Index(Value),
    /// Constant record field lookup (`x.field`).
    Field(Sym),
}

/// Leaf predicate checked by a certified POR guard atom.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GuardLeafPredicate {
    /// Leaf equals one of the listed scalar atoms (`PhaseEq` as len 1, `PhaseIn`).
    InAtoms(Vec<Value>),
    /// Leaf does not equal `atom` (`PhaseNe`).
    NeAtom(Value),
    /// Integer comparison (`leaf <op> bound`).
    IntCmp { op: GuardCmpOp, bound: i64 },
    /// Set is non-empty (`S /= {}` / `Cardinality(S) > 0` / `\E m \in S : ...`).
    SetNonEmpty,
    /// Set contains at least one record whose `type_field` equals `tag`.
    SetHasRecordTag { type_field: Sym, tag: Value },
}

/// Evaluate `pred` at `path` under `val`.
///
/// Returns `true` conservatively on missing keys, non-function indexing,
/// type mismatches, or non-record elements inside `SetHasRecordTag` so
/// stubborn-set selection never hides a TLA+ evaluation error.
pub fn eval_value_guard(val: &Value, path: &[GuardStep], pred: &GuardLeafPredicate) -> bool {
    let mut cur = val;
    for step in path {
        let next = match step {
            GuardStep::Index(key) => ops::apply_ref(cur, key),
            GuardStep::Field(sym) => ops::apply_ref(cur, &Value::Str(*sym)),
        };
        match next {
            Ok(Some(v)) => cur = v,
            Ok(None) | Err(_) => return true,
        }
    }
    eval_value_guard_leaf(cur, pred)
}

/// Evaluate a leaf guard predicate directly on `val`.
pub fn eval_value_guard_leaf(val: &Value, pred: &GuardLeafPredicate) -> bool {
    match pred {
        GuardLeafPredicate::InAtoms(atoms) => atoms.iter().any(|a| val == a),
        GuardLeafPredicate::NeAtom(atom) => val != atom,
        GuardLeafPredicate::IntCmp { op, bound } => match val {
            Value::Int(n) => op.eval(*n, *bound),
            _ => true,
        },
        GuardLeafPredicate::SetNonEmpty => match ops::cardinality(val) {
            Ok(n) => n > 0,
            Err(_) => true,
        },
        GuardLeafPredicate::SetHasRecordTag { type_field, tag } => match val {
            Value::Set(es) => {
                let field_key = Value::Str(*type_field);
                for elem in es.iter() {
                    match ops::apply_ref(elem, &field_key) {
                        Ok(Some(v)) if v == tag => return true,
                        Ok(Some(_)) => {}
                        // Missing `.type` field or non-record element would raise a TLA+
                        // error when evaluating `\E m \in S : m.type = tag`; fail open.
                        Ok(None) | Err(_) => return true,
                    }
                }
                false
            }
            Value::Interval(lo, hi) => hi >= lo,
            _ => true,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evaluates_paths_and_leaf_predicates_with_conservative_fallbacks() {
        let d1 = Value::ModelValue(Sym::new("d1"));
        let p1 = Value::ModelValue(Sym::new("p1"));
        let inner = Value::fcn_from_pairs(vec![(p1.clone(), Value::Int(3))]).unwrap();
        let disk = Value::fcn_from_pairs(vec![(d1.clone(), inner)]).unwrap();

        let path = [GuardStep::Index(d1.clone()), GuardStep::Index(p1.clone())];
        assert!(eval_value_guard(&disk, &path, &GuardLeafPredicate::IntCmp { op: GuardCmpOp::Ge, bound: 3 }));
        assert!(!eval_value_guard(&disk, &path, &GuardLeafPredicate::IntCmp { op: GuardCmpOp::Gt, bound: 3 }));
        assert!(eval_value_guard(&disk, &path, &GuardLeafPredicate::InAtoms(vec![Value::Int(2), Value::Int(3)])));
        assert!(!eval_value_guard(&disk, &path, &GuardLeafPredicate::NeAtom(Value::Int(3))));

        // Missing key fails open (`true`).
        let missing = [GuardStep::Index(Value::ModelValue(Sym::new("d9")))];
        assert!(eval_value_guard(&disk, &missing, &GuardLeafPredicate::InAtoms(vec![Value::Int(0)])));

        // SetHasRecordTag discriminates tags cleanly and fails open on malformed elements.
        let tf = Sym::new("type");
        let m1a = Value::record(vec![(tf, Value::Str(Sym::new("1a")))]);
        let m2a = Value::record(vec![(tf, Value::Str(Sym::new("2a")))]);
        let set_1a = Value::set_from(vec![m1a.clone()]).unwrap();
        let set_both = Value::set_from(vec![m1a.clone(), m2a]).unwrap();
        let pred_2a = GuardLeafPredicate::SetHasRecordTag { type_field: tf, tag: Value::Str(Sym::new("2a")) };
        assert!(!eval_value_guard(&Value::empty_set(), &[], &pred_2a));
        assert!(!eval_value_guard(&set_1a, &[], &pred_2a));
        assert!(eval_value_guard(&set_both, &[], &pred_2a));
        let malformed = Value::record(vec![(Sym::new("other"), Value::Int(1))]);
        assert!(eval_value_guard(&Value::set_from(vec![m1a, malformed]).unwrap(), &[], &pred_2a));
    }
}
