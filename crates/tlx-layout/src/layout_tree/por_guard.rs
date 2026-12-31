//! Direct encoded-word and `ValueStore`-handle evaluation of
//! [`tlx_value::GuardStep`] / [`tlx_value::GuardLeafPredicate`] over
//! [`LayoutNode`] (`ARCH-02`, `CODE-08`).
//!
//! Scalar, `Fcn`, `Record`, `Tuple`, `Seq`, `Union`, `Set` (enumerated and
//! bitset), `Map` (`Dense` and `Sorted` with rankable/scalar keys), and
//! immediate `Ref` paths evaluate directly on encoded words without decoding
//! full values. Rare fallback paths (`Kind::Dyn`, non-immediate `Ref` keys,
//! and non-scalar compound leaf comparisons) delegate to value decoding/thawing.

use tlx_value::{eval_value_guard, eval_value_guard_leaf, GuardLeafPredicate, GuardStep, Value};

use super::progress::find_fcn_key;
use super::{Kind, LayoutNode, MapLayout};
use crate::dynval;
use crate::layout::FieldLoc;
use crate::store::{as_int, immediate, Body, StorePin};

/// Borrowed leaf predicate avoiding heap allocations for recursive element/key
/// equality checks (e.g., enumerated `SetHasRecordTag` and `Sorted` map keys).
#[derive(Clone, Copy)]
enum LeafPred<'a> {
    Full(&'a GuardLeafPredicate),
    EqValue(&'a Value),
}

impl LayoutNode {
    /// Evaluate a certified POR guard atom (`path` + `pred`) directly on
    /// `words` encoded under `self` without decoding unrelated variables.
    ///
    /// Matches [`tlx_value::eval_value_guard`] identically, including
    /// conservative `true` fail-open on missing keys or unexpected shapes.
    pub fn eval_guard(&self, words: &[u64], path: &[GuardStep], pred: &GuardLeafPredicate) -> bool {
        self.eval_guard_ref(words, path, LeafPred::Full(pred))
    }

    fn eval_guard_ref(&self, words: &[u64], path: &[GuardStep], pred: LeafPred<'_>) -> bool {
        if let Some((first, rest)) = path.split_first() {
            return self.eval_guard_step_ref(words, first, rest, pred);
        }
        self.eval_guard_leaf_ref(words, pred)
    }

    fn eval_guard_step_ref(&self, words: &[u64], step: &GuardStep, rest: &[GuardStep], pred: LeafPred<'_>) -> bool {
        match &self.kind {
            Kind::Fcn { dom, range, slot, key_variants, .. } => {
                let key_owned;
                let key = match step {
                    GuardStep::Index(k) => k,
                    GuardStep::Field(sym) => {
                        key_owned = Value::Str(*sym);
                        &key_owned
                    }
                };
                let Some(pos) = find_fcn_key(dom, key_variants, key) else {
                    return true;
                };
                eval_at_loc(range, words, slot.loc(0, pos), rest, pred)
            }
            Kind::Map { key, range, layout, .. } => {
                let key_owned;
                let k = match step {
                    GuardStep::Index(v) => v,
                    GuardStep::Field(sym) => {
                        key_owned = Value::Str(*sym);
                        &key_owned
                    }
                };
                match layout {
                    MapLayout::Dense { universe, dims } => {
                        let Some(r) = try_rank_scalar_no_alloc(key, k).or_else(|| key.rank_semantic(k).ok()) else {
                            return true;
                        };
                        if r >= *universe {
                            return true;
                        }
                        let wi = (r / 64) as usize;
                        let bi = (r % 64) as u32;
                        if (words[wi] >> bi) & 1 == 0 {
                            return true;
                        }
                        eval_at_loc(range, words, dims.slot_loc(r as usize), rest, pred)
                    }
                    MapLayout::Sorted { dims } => {
                        let len = words[0] as usize;
                        for i in 0..len {
                            let kw = &words[dims.key_offset(i)..];
                            if key.eval_guard_leaf_ref(kw, LeafPred::EqValue(k)) {
                                return range.eval_guard_ref(&words[dims.val_offset(i)..], rest, pred);
                            }
                        }
                        true
                    }
                }
            }
            Kind::Record { fields, .. } => {
                let sym = match step {
                    GuardStep::Field(sym) => *sym,
                    GuardStep::Index(Value::Str(sym)) => *sym,
                    _ => return true,
                };
                let Some((_, fnode, floc)) = fields.iter().find(|(k, _, _)| *k == sym) else {
                    return true;
                };
                eval_at_loc(fnode, words, *floc, rest, pred)
            }
            Kind::Tuple { elems, .. } => {
                let GuardStep::Index(Value::Int(k)) = step else {
                    return true;
                };
                if *k < 1 || (*k as usize) > elems.len() {
                    return true;
                }
                let (enode, eloc) = &elems[*k as usize - 1];
                eval_at_loc(enode, words, *eloc, rest, pred)
            }
            Kind::Seq { elem, slot, .. } => {
                let GuardStep::Index(Value::Int(k)) = step else {
                    return true;
                };
                let len = words[0] as usize;
                if *k < 1 || (*k as usize) > len {
                    return true;
                }
                eval_at_loc(elem, words, slot.loc(1, *k as usize - 1), rest, pred)
            }
            Kind::Union { arms, .. } => {
                let arm = words[0] as usize;
                match arms.get(arm) {
                    Some(node) => node.eval_guard_step_ref(&words[1..], step, rest, pred),
                    None => true,
                }
            }
            Kind::Ref(store) => {
                let pin = store.pin();
                eval_store_guard_step(&pin, words[0], step, rest, pred)
            }
            Kind::Dyn => {
                let v = dynval::lookup(words[0]);
                eval_value_guard_step_ref(&v, step, rest, pred)
            }
            Kind::Atom(u) => match u.get(words[0] as usize) {
                Some(v) => eval_value_guard_step_ref(v, step, rest, pred),
                None => true,
            },
            Kind::Never | Kind::Bool | Kind::Int { .. } | Kind::Set { .. } => true,
        }
    }

    fn eval_guard_leaf_ref(&self, words: &[u64], pred: LeafPred<'_>) -> bool {
        match &self.kind {
            Kind::Bool => {
                let b = Value::Bool(words[0] != 0);
                eval_value_leaf_ref(&b, pred)
            }
            Kind::Int { lo, .. } => {
                let val = (*lo as i128) + (words[0] as i128);
                let Ok(n) = i64::try_from(val) else {
                    return true;
                };
                match pred {
                    LeafPred::EqValue(target) => Value::Int(n) == *target,
                    LeafPred::Full(GuardLeafPredicate::InAtoms(atoms)) => atoms.iter().any(|a| *a == Value::Int(n)),
                    LeafPred::Full(GuardLeafPredicate::NeAtom(atom)) => Value::Int(n) != *atom,
                    LeafPred::Full(GuardLeafPredicate::IntCmp { op, bound }) => op.eval(n, *bound),
                    LeafPred::Full(GuardLeafPredicate::SetNonEmpty | GuardLeafPredicate::SetHasRecordTag { .. }) => true,
                }
            }
            Kind::Atom(u) => match u.get(words[0] as usize) {
                Some(v) => eval_value_leaf_ref(v, pred),
                None => true,
            },
            Kind::Set { elem, bitset, .. } => eval_set_guard_leaf(self, elem, *bitset, words, pred),
            Kind::Union { arms, .. } => {
                let arm = words[0] as usize;
                match arms.get(arm) {
                    Some(node) => node.eval_guard_leaf_ref(&words[1..], pred),
                    None => true,
                }
            }
            Kind::Ref(store) => {
                let pin = store.pin();
                eval_store_guard_leaf(&pin, words[0], pred)
            }
            Kind::Dyn => eval_value_leaf_ref(&dynval::lookup(words[0]), pred),
            Kind::Fcn { .. } | Kind::Map { .. } | Kind::Record { .. } | Kind::Tuple { .. } | Kind::Seq { .. } => match pred {
                LeafPred::EqValue(target) => !is_scalar_atom(target) && &self.decode(words) == target,
                LeafPred::Full(GuardLeafPredicate::InAtoms(atoms)) => atoms.iter().any(|a| !is_scalar_atom(a) && &self.decode(words) == a),
                LeafPred::Full(GuardLeafPredicate::NeAtom(atom)) => is_scalar_atom(atom) || &self.decode(words) != atom,
                LeafPred::Full(
                    GuardLeafPredicate::IntCmp { .. } | GuardLeafPredicate::SetNonEmpty | GuardLeafPredicate::SetHasRecordTag { .. },
                ) => true,
            },
            Kind::Never => true,
        }
    }
}

#[inline]
fn try_rank_scalar_no_alloc(key: &LayoutNode, v: &Value) -> Option<u64> {
    match (&key.kind, v) {
        (Kind::Bool, Value::Bool(b)) => Some(*b as u64),
        (Kind::Int { lo, hi }, Value::Int(n)) if lo <= n && n <= hi => Some(n.wrapping_sub(*lo) as u64),
        (Kind::Atom(u), Value::Str(_) | Value::ModelValue(_)) => u.binary_search(v).ok().map(|i| i as u64),
        _ => None,
    }
}

#[inline]
fn is_scalar_atom(v: &Value) -> bool {
    matches!(v, Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::ModelValue(_))
}

#[inline]
fn eval_value_leaf_ref(val: &Value, pred: LeafPred<'_>) -> bool {
    match pred {
        LeafPred::Full(p) => eval_value_guard_leaf(val, p),
        LeafPred::EqValue(target) => val == target,
    }
}

#[inline]
fn eval_at_loc(node: &LayoutNode, words: &[u64], loc: FieldLoc, rest: &[GuardStep], pred: LeafPred<'_>) -> bool {
    match loc {
        FieldLoc::Words(o) => node.eval_guard_ref(&words[o..], rest, pred),
        FieldLoc::Bits(pos) => {
            let tmp = [pos.extract(words)];
            node.eval_guard_ref(&tmp, rest, pred)
        }
    }
}

fn eval_value_guard_step_ref(val: &Value, first: &GuardStep, rest: &[GuardStep], pred: LeafPred<'_>) -> bool {
    let next = match first {
        GuardStep::Index(key) => tlx_value::ops::apply_ref(val, key),
        GuardStep::Field(sym) => tlx_value::ops::apply_ref(val, &Value::Str(*sym)),
    };
    match next {
        Ok(Some(v)) => match pred {
            LeafPred::Full(p) => eval_value_guard(v, rest, p),
            LeafPred::EqValue(target) => {
                let mut cur = v;
                for step in rest {
                    let nxt = match step {
                        GuardStep::Index(key) => tlx_value::ops::apply_ref(cur, key),
                        GuardStep::Field(sym) => tlx_value::ops::apply_ref(cur, &Value::Str(*sym)),
                    };
                    match nxt {
                        Ok(Some(nv)) => cur = nv,
                        Ok(None) | Err(_) => return true,
                    }
                }
                cur == target
            }
        },
        Ok(None) | Err(_) => true,
    }
}

fn eval_set_guard_leaf(node: &LayoutNode, elem: &LayoutNode, bitset: Option<u64>, words: &[u64], pred: LeafPred<'_>) -> bool {
    match pred {
        LeafPred::Full(GuardLeafPredicate::SetNonEmpty) => match bitset {
            Some(n) => {
                let nwords = (n as usize).div_ceil(64);
                words[..nwords].iter().any(|&w| w != 0)
            }
            None => words[0] > 0,
        },
        LeafPred::Full(GuardLeafPredicate::SetHasRecordTag { type_field, tag }) => match bitset {
            Some(n) => {
                let nwords = (n as usize).div_ceil(64);
                let field_key = Value::Str(*type_field);
                for (wi, &word) in words[..nwords].iter().enumerate() {
                    let mut m = word;
                    while m != 0 {
                        let r = wi as u64 * 64 + m.trailing_zeros() as u64;
                        m &= m - 1;
                        if r >= n {
                            break;
                        }
                        let Some(ev) = elem.universe_value_ref(r) else {
                            // Scalar bitset element is not a record; fail open.
                            return true;
                        };
                        match tlx_value::ops::apply_ref(ev, &field_key) {
                            Ok(Some(v)) if v == tag => return true,
                            Ok(Some(_)) => {}
                            Ok(None) | Err(_) => return true,
                        }
                    }
                }
                false
            }
            None => {
                let len = words[0] as usize;
                if len == 0 {
                    return false;
                }
                let ew = elem.words();
                let step = GuardStep::Field(*type_field);
                for i in 0..len {
                    let start = 1 + i * ew;
                    if elem.eval_guard_step_ref(&words[start..start + ew], &step, &[], LeafPred::EqValue(tag)) {
                        return true;
                    }
                }
                false
            }
        },
        LeafPred::EqValue(target) => !is_scalar_atom(target) && &node.decode(words) == target,
        LeafPred::Full(GuardLeafPredicate::InAtoms(atoms)) => atoms.iter().any(|a| !is_scalar_atom(a) && &node.decode(words) == a),
        LeafPred::Full(GuardLeafPredicate::NeAtom(atom)) => is_scalar_atom(atom) || &node.decode(words) != atom,
        LeafPred::Full(GuardLeafPredicate::IntCmp { .. }) => true,
    }
}

fn eval_store_guard_step(pin: &StorePin<'_>, h: u64, step: &GuardStep, rest: &[GuardStep], pred: LeafPred<'_>) -> bool {
    let next_h = match step {
        GuardStep::Field(sym) => match pin.field(h, *sym) {
            Ok(nh) => nh,
            Err(_) => return true,
        },
        GuardStep::Index(key) => {
            if let Some(kh) = immediate(key) {
                match pin.apply(h, kh) {
                    Ok(nh) => nh,
                    Err(_) => return true,
                }
            } else {
                return eval_value_guard_step_ref(&pin.thaw(h), step, rest, pred);
            }
        }
    };
    if let Some((next_step, tail)) = rest.split_first() {
        eval_store_guard_step(pin, next_h, next_step, tail, pred)
    } else {
        eval_store_guard_leaf(pin, next_h, pred)
    }
}

fn eval_store_guard_leaf(pin: &StorePin<'_>, h: u64, pred: LeafPred<'_>) -> bool {
    match pred {
        LeafPred::EqValue(target) => store_handle_eq_value(pin, h, target),
        LeafPred::Full(GuardLeafPredicate::InAtoms(atoms)) => atoms.iter().any(|a| store_handle_eq_value(pin, h, a)),
        LeafPred::Full(GuardLeafPredicate::NeAtom(atom)) => !store_handle_eq_value(pin, h, atom),
        LeafPred::Full(GuardLeafPredicate::IntCmp { op, bound }) => match store_handle_as_int(pin, h) {
            Some(n) => op.eval(n, *bound),
            None => true,
        },
        LeafPred::Full(GuardLeafPredicate::SetNonEmpty) => match pin.node(h).map(|n| &n.body) {
            Some(Body::Set(es)) => !es.is_empty(),
            Some(Body::Interval(lo, hi)) => hi >= lo,
            _ => true,
        },
        LeafPred::Full(GuardLeafPredicate::SetHasRecordTag { type_field, tag }) => match pin.node(h).map(|n| &n.body) {
            Some(Body::Set(es)) => {
                for &eh in es.iter() {
                    match pin.field(eh, *type_field) {
                        Ok(vh) if store_handle_eq_value(pin, vh, tag) => return true,
                        Ok(_) => {}
                        Err(_) => return true,
                    }
                }
                false
            }
            Some(Body::Interval(lo, hi)) => hi >= lo,
            _ => true,
        },
    }
}

#[inline]
fn store_handle_as_int(pin: &StorePin<'_>, h: u64) -> Option<i64> {
    if let Some(n) = as_int(h) {
        return Some(n);
    }
    match pin.node(h).map(|n| &n.body) {
        Some(Body::Int(n)) => Some(*n),
        _ => None,
    }
}

#[inline]
fn store_handle_eq_value(pin: &StorePin<'_>, h: u64, target: &Value) -> bool {
    if let Some(ih) = immediate(target) {
        return h == ih;
    }
    if let Value::Int(n) = target {
        return store_handle_as_int(pin, h) == Some(*n);
    }
    &pin.thaw(h) == target
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::Layout;
    use crate::shape::{FcnWitness, SetWitness, Shape};
    use crate::store::StoreRef;
    use std::sync::Arc;
    use tlx_value::{GuardCmpOp, Sym};

    #[test]
    fn encoded_guard_matches_value_guard_across_fcn_map_record_set_and_ref_shapes() {
        let p1 = Value::ModelValue(Sym::new("p1"));
        let p2 = Value::ModelValue(Sym::new("p2"));
        let d1 = Value::ModelValue(Sym::new("d1"));
        let tf = Sym::new("type");
        let src = Sym::new("src");

        let phase_shape = Shape::Atom(Arc::from([Value::Str(Sym::new("a")), Value::Str(Sym::new("b"))]));
        let fcn_2d = Shape::Fcn {
            dom: Arc::from([d1.clone()]),
            range: Box::new(Shape::Fcn {
                dom: Arc::from([p1.clone(), p2.clone()]),
                range: Box::new(phase_shape.clone()),
                witness: FcnWitness::Enumerated,
                key_variants: Arc::from([]),
            }),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        };
        let mut rec_fields = vec![
            (src, Shape::Atom(Arc::from([p1.clone(), p2.clone()]))),
            (tf, Shape::Atom(Arc::from([Value::Str(Sym::new("1a")), Value::Str(Sym::new("2a"))]))),
        ];
        rec_fields.sort_by_key(|(k, _)| *k);
        let rec_shape = Shape::Record(Arc::from(rec_fields));
        // Small record universe -> bitset Set; wide Int field -> enumerated Set.
        let bitset_set_shape = Shape::Set { elem: Box::new(rec_shape), max_card: 4, witness: SetWitness::Enumerated };
        let mut wide_fields = vec![
            (src, Shape::Int { lo: 0, hi: 100_000 }),
            (tf, Shape::Atom(Arc::from([Value::Str(Sym::new("1a")), Value::Str(Sym::new("2a"))]))),
        ];
        wide_fields.sort_by_key(|(k, _)| *k);
        let enum_set_shape =
            Shape::Set { elem: Box::new(Shape::Record(Arc::from(wide_fields))), max_card: 4, witness: SetWitness::Enumerated };
        // Dense map (small key universe) and Sorted map (large key universe).
        let dense_map_shape = Shape::Map {
            key: Box::new(Shape::Atom(Arc::from([p1.clone(), p2.clone()]))),
            range: Box::new(phase_shape.clone()),
            max_card: 2,
            witness: FcnWitness::Enumerated,
        };
        let sorted_map_shape = Shape::Map {
            key: Box::new(Shape::Int { lo: 0, hi: 100_000 }),
            range: Box::new(phase_shape),
            max_card: 2,
            witness: FcnWitness::Enumerated,
        };
        let ref_shape = Shape::Ref(StoreRef::new(1 << 20));

        let layout = Layout::new(vec![
            fcn_2d,
            Shape::Int { lo: 0, hi: 10 },
            bitset_set_shape,
            enum_set_shape,
            dense_map_shape,
            sorted_map_shape,
            ref_shape,
        ]);

        let m1a = Value::record(vec![(src, p1.clone()), (tf, Value::Str(Sym::new("1a")))]);
        let m2a = Value::record(vec![(src, p2.clone()), (tf, Value::Str(Sym::new("2a")))]);
        let w1a = Value::record(vec![(src, Value::Int(7)), (tf, Value::Str(Sym::new("1a")))]);
        let state_vals = vec![
            Value::fcn_from_pairs(vec![(
                d1.clone(),
                Value::fcn_from_pairs(vec![(p1.clone(), Value::Str(Sym::new("a"))), (p2.clone(), Value::Str(Sym::new("b")))]).unwrap(),
            )])
            .unwrap(),
            Value::Int(4),
            Value::set_from(vec![m1a.clone()]).unwrap(),
            Value::set_from(vec![w1a]).unwrap(),
            Value::fcn_from_pairs(vec![(p1.clone(), Value::Str(Sym::new("a")))]).unwrap(),
            Value::fcn_from_pairs(vec![(Value::Int(42), Value::Str(Sym::new("b")))]).unwrap(),
            Value::set_from(vec![m1a, m2a]).unwrap(),
        ];

        let mut words = vec![0u64; layout.words];
        layout.encode_state(&state_vals, &mut words).unwrap();

        let queries = vec![
            (
                0,
                vec![GuardStep::Index(d1.clone()), GuardStep::Index(p1.clone())],
                GuardLeafPredicate::InAtoms(vec![Value::Str(Sym::new("a"))]),
            ),
            (
                0,
                vec![GuardStep::Index(d1.clone()), GuardStep::Index(p2.clone())],
                GuardLeafPredicate::InAtoms(vec![Value::Str(Sym::new("a"))]),
            ),
            (0, vec![GuardStep::Index(d1), GuardStep::Index(p2.clone())], GuardLeafPredicate::NeAtom(Value::Str(Sym::new("a")))),
            (1, vec![], GuardLeafPredicate::IntCmp { op: GuardCmpOp::Lt, bound: 5 }),
            (1, vec![], GuardLeafPredicate::IntCmp { op: GuardCmpOp::Ge, bound: 5 }),
            (2, vec![], GuardLeafPredicate::SetNonEmpty),
            (2, vec![], GuardLeafPredicate::SetHasRecordTag { type_field: tf, tag: Value::Str(Sym::new("1a")) }),
            (2, vec![], GuardLeafPredicate::SetHasRecordTag { type_field: tf, tag: Value::Str(Sym::new("2a")) }),
            (3, vec![], GuardLeafPredicate::SetHasRecordTag { type_field: tf, tag: Value::Str(Sym::new("1a")) }),
            (3, vec![], GuardLeafPredicate::SetHasRecordTag { type_field: tf, tag: Value::Str(Sym::new("2a")) }),
            (4, vec![GuardStep::Index(p1.clone())], GuardLeafPredicate::InAtoms(vec![Value::Str(Sym::new("a"))])),
            (4, vec![GuardStep::Index(p1)], GuardLeafPredicate::InAtoms(vec![Value::Str(Sym::new("b"))])),
            (4, vec![GuardStep::Index(p2)], GuardLeafPredicate::InAtoms(vec![Value::Str(Sym::new("b"))])),
            (5, vec![GuardStep::Index(Value::Int(42))], GuardLeafPredicate::InAtoms(vec![Value::Str(Sym::new("b"))])),
            (5, vec![GuardStep::Index(Value::Int(42))], GuardLeafPredicate::InAtoms(vec![Value::Str(Sym::new("a"))])),
            (5, vec![GuardStep::Index(Value::Int(99))], GuardLeafPredicate::InAtoms(vec![Value::Str(Sym::new("a"))])),
            (6, vec![], GuardLeafPredicate::SetHasRecordTag { type_field: tf, tag: Value::Str(Sym::new("2a")) }),
            (6, vec![], GuardLeafPredicate::SetHasRecordTag { type_field: tf, tag: Value::Str(Sym::new("3a")) }),
        ];

        for (var, path, pred) in queries {
            let enc = layout.eval_var_guard(var, &words, &path, &pred);
            let val = eval_value_guard(&state_vals[var], &path, &pred);
            assert_eq!(enc, val, "mismatch on var={var} path={path:?} pred={pred:?}");
        }
    }
}
