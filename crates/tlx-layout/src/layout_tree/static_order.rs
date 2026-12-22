//! Static TLC-ordering rules shared by `LayoutNode::OrderFacts`,
//! `LayoutNode::cmp_tlc_words`, and `tlx-compile::encoded_order`.

use std::cmp::Ordering;

use tlx_value::{Sym, Value};

use crate::layout::FieldLoc;
use crate::shape::Shape;

use super::{Kind, LayoutNode};

#[derive(Clone, Copy)]
enum StaticRecord<'a> {
    Kind(&'a [(Sym, LayoutNode, FieldLoc)]),
    Shape(&'a [(Sym, Shape)]),
}

impl StaticRecord<'_> {
    #[inline]
    fn len(self) -> usize {
        match self {
            StaticRecord::Kind(fs) => fs.len(),
            StaticRecord::Shape(fs) => fs.len(),
        }
    }

    #[inline]
    fn field_at(self, i: usize) -> Sym {
        match self {
            StaticRecord::Kind(fs) => fs[i].0,
            StaticRecord::Shape(fs) => fs[i].0,
        }
    }
}

#[derive(Clone, Copy)]
enum StaticArm<'a> {
    UntypedModelAtom,
    Record(StaticRecord<'a>),
    Tuple(usize),
    Other,
    Open,
}

impl<'a> StaticArm<'a> {
    fn of_kind(k: &'a Kind) -> Self {
        match k {
            Kind::Atom(u) if all_untyped_model_values(u) => StaticArm::UntypedModelAtom,
            Kind::Atom(_) | Kind::Dyn | Kind::Ref(_) | Kind::Union { .. } | Kind::Never => StaticArm::Open,
            Kind::Record { fields, .. } => StaticArm::Record(StaticRecord::Kind(fields)),
            Kind::Tuple { elems, .. } => StaticArm::Tuple(elems.len()),
            _ => StaticArm::Other,
        }
    }

    fn of_shape(s: &'a Shape) -> Self {
        match s {
            Shape::Atom(u) if all_untyped_model_values(u) => StaticArm::UntypedModelAtom,
            Shape::Atom(_) | Shape::Dyn | Shape::Ref(_) | Shape::Union(_) | Shape::Never => StaticArm::Open,
            Shape::Record(fields) => StaticArm::Record(StaticRecord::Shape(fields)),
            Shape::Tuple(elems) => StaticArm::Tuple(elems.len()),
            _ => StaticArm::Other,
        }
    }
}

fn cmp_static_arm_desc(a: StaticArm<'_>, b: StaticArm<'_>) -> Option<Ordering> {
    match (a, b) {
        (StaticArm::UntypedModelAtom, StaticArm::Other | StaticArm::Record(_) | StaticArm::Tuple(_)) => Some(Ordering::Less),
        (StaticArm::Other | StaticArm::Record(_) | StaticArm::Tuple(_), StaticArm::UntypedModelAtom) => Some(Ordering::Greater),
        (StaticArm::Record(fa), StaticArm::Record(fb)) => {
            let mut c = fa.len().cmp(&fb.len());
            if c == Ordering::Equal {
                for i in 0..fa.len() {
                    c = fa.field_at(i).cmp(&fb.field_at(i));
                    if c != Ordering::Equal {
                        break;
                    }
                }
            }
            (c != Ordering::Equal).then_some(c)
        }
        (StaticArm::Tuple(la), StaticArm::Tuple(lb)) => (la != lb).then(|| la.cmp(&lb)),
        (StaticArm::Record(fa), StaticArm::Tuple(lb)) => cmp_record_vs_len(fa.len(), lb),
        (StaticArm::Tuple(la), StaticArm::Record(fb)) => cmp_record_vs_len(fb.len(), la).map(Ordering::reverse),
        _ => None,
    }
}

#[inline]
pub(super) fn cmp_record_vs_len(record_len: usize, tuple_len: usize) -> Option<Ordering> {
    if record_len != tuple_len {
        Some(record_len.cmp(&tuple_len))
    } else if record_len == 0 {
        Some(Ordering::Equal)
    } else {
        None
    }
}

#[inline]
pub(super) fn all_untyped_model_values(u: &[Value]) -> bool {
    !u.is_empty() && u.iter().all(|v| matches!(v, Value::ModelValue(s) if s.model_value_type().is_none()))
}

/// Static TLC order between two distinct union arms when the order depends
/// solely on the arm kinds (shared by union classification and runtime
/// cross-arm comparison).
pub(super) fn cmp_static_union_arms(a: &Kind, b: &Kind) -> Option<Ordering> {
    cmp_static_arm_desc(StaticArm::of_kind(a), StaticArm::of_kind(b))
}

/// Static TLC order between two distinct `Shape` union arms when the order
/// depends solely on the arm kinds (shared with `tlx-compile::encoded_order`).
pub fn cmp_static_union_arms_shape(a: &Shape, b: &Shape) -> Option<Ordering> {
    cmp_static_arm_desc(StaticArm::of_shape(a), StaticArm::of_shape(b))
}

/// TLC rank (`0..arms.len()`) for each arm of a `Shape::Union` when every
/// distinct pair of arms is strictly statically ordered by TLC's `cmp_tlc`
/// regardless of runtime payload. Returns `None` if any pair is incomparable
/// or payload-dependent.
pub fn union_arm_tlc_ranks(arms: &[Shape]) -> Option<Vec<u64>> {
    if arms.is_empty() {
        return None;
    }
    let mut ranks = vec![0u64; arms.len()];
    for i in 0..arms.len() {
        for j in i + 1..arms.len() {
            match cmp_static_union_arms_shape(&arms[i], &arms[j])? {
                Ordering::Less => ranks[j] += 1,
                Ordering::Greater => ranks[i] += 1,
                Ordering::Equal => return None,
            }
        }
    }
    Some(ranks)
}

/// Whether every pair of atoms in `u` (already sorted by `Value::cmp`) is
/// comparable under `tlx_value::order::cmp_tlc` (so index order agrees with
/// TLC order unconditionally).
pub fn atom_all_comparable(u: &[Value]) -> bool {
    let mut has_str = false;
    let mut mv_type: Option<char> = None;
    for v in u {
        match v {
            Value::Str(_) => {
                has_str = true;
                if mv_type.is_some() {
                    return false;
                }
            }
            Value::ModelValue(s) => {
                if let Some(t) = s.model_value_type() {
                    if has_str || mv_type.is_some_and(|prev| prev != t) {
                        return false;
                    }
                    mv_type = Some(t);
                }
            }
            _ => return false,
        }
    }
    true
}
