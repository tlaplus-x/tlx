//! Position-directed scalarset layout for sort-separated `Int` scalarsets.
//!
//! `ModelValue` and opaque `Str` scalarsets are globally distinct atoms, so
//! permuting them wherever they occur is sound. By contrast, a sort-separated
//! `Int` scalarset (e.g. `Key == {1, 2}`) shares the runtime `Value::Int`
//! representation with ordinary numeric quantities (`next_ts`, sequence indices,
//! cardinalities). [`ScalarsetLayout`] marks the exact structural positions
//! statically certified to hold an `Int` scalarset sort; every other `Value::Int`
//! position is left strictly untouched during permutation.

use std::ops::ControlFlow;

use crate::{Sym, SymAtom, Value};

/// The `Int`-scalarset atom is bounded by `i32` (see
/// [`SymAtom::from_any_value`] and [`ScalarsetLayout::visit_sym_atoms`]); its
/// compact-key payload is that `i32`'s two's-complement bit pattern
/// (`ARCH-07`). The widening below is lossless, so a permuted key maps back
/// to exactly the admitted integer.
const _: () = {
    assert!(i32::MIN as i64 as i32 == i32::MIN);
    assert!(i32::MAX as i64 as i32 == i32::MAX);
    assert!(i32::MIN as i64 <= i32::MAX as i64);
};

/// Verified structural layout directing which `Value::Int` positions belong to
/// an `Int` scalarset sort.
///
/// `ModelValue` and `Str` symmetry atoms are still permuted at every position
/// (including `Plain`). Only `IntKey` positions permute `Value::Int`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ScalarsetLayout {
    /// Contains no `Int` scalarset position anywhere inside this subtree.
    Plain,
    /// A scalar `Value::Int` position belonging to a certified `Int` scalarset.
    IntKey,
    /// A set whose elements follow the inner layout.
    Set(Box<ScalarsetLayout>),
    /// A sequence (`1..n` tuple) whose elements follow the inner layout
    /// (sequence indices are always plain integers).
    Seq(Box<ScalarsetLayout>),
    /// A fixed-length tuple whose components follow per-position layouts.
    Tuple(Box<[ScalarsetLayout]>),
    /// A fixed-field record sorted by `Sym` (matching `Value::Record`).
    Record(Box<[(Sym, ScalarsetLayout)]>),
    /// A finite function `[dom -> range]`.
    Func { dom: Box<ScalarsetLayout>, range: Box<ScalarsetLayout> },
    /// A finite union of distinct structural layouts.
    /// Invariant (enforced by `sym_totality`): at most one arm accepts `Value::Int`,
    /// and an `IntKey` arm never coexists with a plain `Int` arm.
    Union(Box<[ScalarsetLayout]>),
}

impl ScalarsetLayout {
    /// True iff this layout (or one of its union arms) marks a scalar `Int`
    /// position as an `Int` scalarset key.
    pub fn is_int_key(&self) -> bool {
        match self {
            Self::IntKey => true,
            Self::Union(arms) => arms.iter().any(Self::is_int_key),
            _ => false,
        }
    }

    /// True iff this layout contains at least one `IntKey` position.
    pub fn has_int_key(&self) -> bool {
        match self {
            Self::Plain => false,
            Self::IntKey => true,
            Self::Set(e) | Self::Seq(e) => e.has_int_key(),
            Self::Tuple(ts) | Self::Union(ts) => ts.iter().any(Self::has_int_key),
            Self::Record(fs) => fs.iter().any(|(_, v)| v.has_int_key()),
            Self::Func { dom, range } => dom.has_int_key() || range.has_int_key(),
        }
    }

    /// Collapse any `IntKey`-free subtree to [`ScalarsetLayout::Plain`] for
    /// zero-overhead fast paths on unaffected variables and subtrees.
    pub fn normalize(self) -> Self {
        if !self.has_int_key() {
            return Self::Plain;
        }
        match self {
            Self::Plain | Self::IntKey => self,
            Self::Set(e) => Self::Set(Box::new(e.normalize())),
            Self::Seq(e) => Self::Seq(Box::new(e.normalize())),
            Self::Tuple(ts) => Self::Tuple(ts.into_vec().into_iter().map(Self::normalize).collect()),
            Self::Record(fs) => {
                let mut v: Vec<(Sym, ScalarsetLayout)> = fs.into_vec().into_iter().map(|(k, l)| (k, l.normalize())).collect();
                v.sort_by_key(|(k, _)| *k);
                Self::Record(v.into_boxed_slice())
            }
            Self::Func { dom, range } => Self::Func { dom: Box::new(dom.normalize()), range: Box::new(range.normalize()) },
            Self::Union(arms) => Self::Union(arms.into_vec().into_iter().map(Self::normalize).collect()),
        }
    }

    /// Element layout for a set position.
    pub fn set_elem(&self) -> &ScalarsetLayout {
        match self {
            Self::Set(e) => e,
            Self::Union(arms) => arms
                .iter()
                .find_map(|a| match a {
                    Self::Set(e) => Some(&**e),
                    _ => None,
                })
                .unwrap_or(&Self::Plain),
            _ => &Self::Plain,
        }
    }

    /// Element layout for a sequence position.
    pub fn seq_elem(&self) -> &ScalarsetLayout {
        match self {
            Self::Seq(e) => e,
            Self::Func { range, .. } => range,
            Self::Union(arms) => arms
                .iter()
                .find_map(|a| match a {
                    Self::Seq(e) => Some(&**e),
                    _ => None,
                })
                .unwrap_or(&Self::Plain),
            _ => &Self::Plain,
        }
    }

    /// Component layout for index `i` of a tuple of length `len`.
    pub fn tuple_elem(&self, i: usize, len: usize) -> &ScalarsetLayout {
        match self {
            Self::Tuple(ts) if ts.len() == len => &ts[i],
            Self::Seq(e) => e,
            Self::Func { range, .. } => range,
            Self::Union(arms) => {
                for a in arms.iter() {
                    if let Self::Tuple(ts) = a {
                        if ts.len() == len {
                            return &ts[i];
                        }
                    }
                }
                for a in arms.iter() {
                    if let Self::Seq(e) = a {
                        return e;
                    }
                }
                for a in arms.iter() {
                    if let Self::Func { range, .. } = a {
                        return range;
                    }
                }
                &Self::Plain
            }
            _ => &Self::Plain,
        }
    }

    /// Field layout for field `field` of a record with fields `fields` (sorted by `Sym`).
    pub fn record_field(&self, field: Sym, record_fields: &[(Sym, Value)]) -> &ScalarsetLayout {
        match self {
            Self::Record(fs) => fs.iter().find(|(k, _)| *k == field).map_or(&Self::Plain, |(_, l)| l),
            Self::Func { range, .. } => range,
            Self::Union(arms) => {
                for a in arms.iter() {
                    if let Self::Record(fs) = a {
                        if fs.len() == record_fields.len() && fs.iter().zip(record_fields).all(|((k1, _), (k2, _))| k1 == k2) {
                            return fs.iter().find(|(k, _)| *k == field).map_or(&Self::Plain, |(_, l)| l);
                        }
                    }
                }
                for a in arms.iter() {
                    if let Self::Func { range, .. } = a {
                        return range;
                    }
                }
                &Self::Plain
            }
            _ => &Self::Plain,
        }
    }

    /// Field layout for a record shape whose fields are `field_syms` (sorted by `Sym`).
    pub fn record_field_by_syms(&self, field: Sym, field_syms: &[Sym]) -> &ScalarsetLayout {
        match self {
            Self::Record(fs) => fs.iter().find(|(k, _)| *k == field).map_or(&Self::Plain, |(_, l)| l),
            Self::Func { range, .. } => range,
            Self::Union(arms) => {
                for a in arms.iter() {
                    if let Self::Record(fs) = a {
                        if fs.len() == field_syms.len() && fs.iter().zip(field_syms).all(|((k1, _), k2)| k1 == k2) {
                            return fs.iter().find(|(k, _)| *k == field).map_or(&Self::Plain, |(_, l)| l);
                        }
                    }
                }
                for a in arms.iter() {
                    if let Self::Func { range, .. } = a {
                        return range;
                    }
                }
                &Self::Plain
            }
            _ => &Self::Plain,
        }
    }

    /// Domain and range layouts for a function position.
    pub fn fcn_parts(&self) -> (&ScalarsetLayout, &ScalarsetLayout) {
        match self {
            Self::Func { dom, range } => (dom, range),
            Self::Seq(e) => (&Self::Plain, e),
            Self::Union(arms) => {
                for a in arms.iter() {
                    if let Self::Func { dom, range } = a {
                        return (dom, range);
                    }
                }
                for a in arms.iter() {
                    if let Self::Seq(e) = a {
                        return (&Self::Plain, e);
                    }
                }
                (&Self::Plain, &Self::Plain)
            }
            _ => (&Self::Plain, &Self::Plain),
        }
    }

    /// If this layout represents a function whose domain is an `Int` scalarset
    /// (`1..n` canonicalized at runtime as `Value::Tuple` / `Shape::Tuple`),
    /// returns the range layout so callers permute/visit/compare 1-based
    /// indices as moved `IntKey` atoms rather than fixed tuple slots.
    pub fn tuple_int_key_range(&self) -> Option<&ScalarsetLayout> {
        match self {
            Self::Func { dom, range } if dom.is_int_key() => Some(range),
            Self::Union(arms) => {
                let mut found: Option<&ScalarsetLayout> = None;
                for arm in arms.iter() {
                    match arm {
                        Self::Plain | Self::Tuple(_) | Self::Seq(_) => return None,
                        Self::Func { dom, range } if dom.is_int_key() => {
                            if let Some(prev) = found {
                                if prev != range.as_ref() {
                                    return None;
                                }
                            } else {
                                found = Some(range.as_ref());
                            }
                        }
                        Self::Func { .. } => return None,
                        _ => {}
                    }
                }
                found
            }
            _ => None,
        }
    }

    /// Select the concrete layout arm matching `v` when `self` is a `Union`.
    pub fn select_for_value(&self, v: &Value) -> &ScalarsetLayout {
        let Self::Union(arms) = self else {
            return self;
        };
        match v {
            Value::Int(_) => arms.iter().find(|a| matches!(a, Self::IntKey)).unwrap_or(&Self::Plain),
            Value::Set(_) | Value::Interval(..) => arms.iter().find(|a| matches!(a, Self::Set(_))).unwrap_or(&Self::Plain),
            Value::Tuple(es) => arms
                .iter()
                .find(|a| matches!(a, Self::Tuple(ts) if ts.len() == es.len()))
                .or_else(|| arms.iter().find(|a| matches!(a, Self::Seq(_))))
                .or_else(|| arms.iter().find(|a| matches!(a, Self::Func { .. })))
                .unwrap_or(&Self::Plain),
            Value::Record(rs) => arms
                .iter()
                .find(|a| matches!(a, Self::Record(fs) if fs.len() == rs.len() && fs.iter().zip(rs.iter()).all(|((k1, _), (k2, _))| k1 == k2)))
                .or_else(|| arms.iter().find(|a| matches!(a, Self::Func { .. })))
                .unwrap_or(&Self::Plain),
            Value::Fcn(ps, _) => {
                // Match an Fcn arm first; if none, match Record (string-keyed) or Seq/Tuple (int-keyed).
                arms.iter()
                    .find(|a| matches!(a, Self::Func { .. }))
                    .or_else(|| {
                        if ps.iter().all(|(k, _)| matches!(k, Value::Str(_))) {
                            arms.iter().find(|a| {
                                matches!(a, Self::Record(fs) if fs.len() == ps.len()
                                    && fs.iter().zip(ps.iter()).all(|((k1, _), (k2, _))| matches!(k2, Value::Str(s) if s == k1)))
                            })
                        } else {
                            None
                        }
                    })
                    .or_else(|| arms.iter().find(|a| matches!(a, Self::Seq(_) | Self::Tuple(_))))
                    .unwrap_or(&Self::Plain)
            }
            _ => &Self::Plain,
        }
    }

    /// Visit every symmetry atom in `v` guided by `self`: calls `f(Some(atom))`
    /// for each concrete atom (`Model`, `Str`, or `i32`-bounded `Int` at an
    /// `IntKey` position), and `f(None)` when encountering an opaque lazy value
    /// (`LazySet` / `LazyFcn`).
    ///
    /// Returns early on `ControlFlow::Break(b)`.
    pub fn visit_sym_atoms<B>(&self, v: &Value, f: &mut impl FnMut(Option<SymAtom>) -> ControlFlow<B>) -> ControlFlow<B> {
        let layout = self.select_for_value(v);
        match v {
            Value::ModelValue(m) => f(Some(SymAtom::Model(*m))),
            Value::Str(s) => f(Some(SymAtom::Str(*s))),
            Value::Int(n) => {
                if layout.is_int_key() {
                    if let Ok(k) = i32::try_from(*n) {
                        return f(Some(SymAtom::Int(k)));
                    }
                }
                ControlFlow::Continue(())
            }
            Value::Bool(_) | Value::Interval(..) => ControlFlow::Continue(()),
            Value::Set(es) => {
                let elem_l = layout.set_elem();
                es.iter().try_for_each(|e| elem_l.visit_sym_atoms(e, f))
            }
            Value::Tuple(es) => {
                if let Some(rng_l) = layout.tuple_int_key_range() {
                    for (i, e) in es.iter().enumerate() {
                        if let Ok(k) = i32::try_from(i + 1) {
                            f(Some(SymAtom::Int(k)))?;
                        }
                        rng_l.visit_sym_atoms(e, f)?;
                    }
                    ControlFlow::Continue(())
                } else {
                    es.iter().enumerate().try_for_each(|(i, e)| layout.tuple_elem(i, es.len()).visit_sym_atoms(e, f))
                }
            }
            Value::Record(fs) => fs.iter().try_for_each(|(field, e)| layout.record_field(*field, fs).visit_sym_atoms(e, f)),
            Value::Fcn(ps, _) => {
                if let Self::Record(fs) = layout {
                    for (k, x) in ps.iter() {
                        Self::Plain.visit_sym_atoms(k, f)?;
                        let fl = match k {
                            Value::Str(s) => fs.iter().find(|(fk, _)| fk == s).map_or(&Self::Plain, |(_, l)| l),
                            _ => &Self::Plain,
                        };
                        fl.visit_sym_atoms(x, f)?;
                    }
                    return ControlFlow::Continue(());
                }
                let (dom_l, rng_l) = layout.fcn_parts();
                for (k, x) in ps.iter() {
                    dom_l.visit_sym_atoms(k, f)?;
                    rng_l.visit_sym_atoms(x, f)?;
                }
                ControlFlow::Continue(())
            }
            Value::LazySet(_) | Value::LazyFcn(_) => f(None),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ops::permute_with_layout, SymAtom};
    use std::collections::HashMap;

    #[test]
    fn permute_with_layout_only_moves_int_keys_at_marked_positions() {
        let mut perm = HashMap::new();
        perm.insert(SymAtom::Int(1), Value::Int(2));
        perm.insert(SymAtom::Int(2), Value::Int(1));
        perm.insert(SymAtom::Model(Sym::new("c1")), Value::ModelValue(Sym::new("c2")));
        perm.insert(SymAtom::Model(Sym::new("c2")), Value::ModelValue(Sym::new("c1")));
        let lookup = |a: SymAtom| perm.get(&a).cloned();

        let key_sym = Sym::new("primary");
        let ts_sym = Sym::new("ts");
        let rec_layout =
            ScalarsetLayout::Record(Box::new([(key_sym, ScalarsetLayout::IntKey), (ts_sym, ScalarsetLayout::Plain)])).normalize();
        // Record: `primary = 1` moves to `2`, while plain `ts = 1` stays `1`!
        let rec = Value::record(vec![(key_sym, Value::Int(1)), (ts_sym, Value::Int(1))]);
        let permuted = permute_with_layout(&rec, &rec_layout, &lookup).unwrap();
        assert_eq!(permuted, Value::record(vec![(key_sym, Value::Int(2)), (ts_sym, Value::Int(1))]));

        // Function `[Key -> Set([primary: Key, ts: Plain])]`
        let fn_layout = ScalarsetLayout::Func {
            dom: Box::new(ScalarsetLayout::IntKey),
            range: Box::new(ScalarsetLayout::Set(Box::new(rec_layout.clone()))),
        };
        let f = Value::Fcn(
            std::sync::Arc::from(vec![(Value::Int(1), Value::set_from(vec![rec.clone()]).unwrap()), (Value::Int(2), Value::empty_set())]),
            crate::FcnDom::Enumerated,
        );
        let pf = permute_with_layout(&f, &fn_layout, &lookup).unwrap();
        let expected_f = Value::Fcn(
            std::sync::Arc::from(vec![
                (Value::Int(1), Value::empty_set()),
                (Value::Int(2), Value::set_from(vec![permuted.clone()]).unwrap()),
            ]),
            crate::FcnDom::Enumerated,
        );
        assert_eq!(pf, expected_f);

        // Plain layout leaves Int(1) untouched, while still permuting ModelValue(c1) -> c2.
        let tup = Value::tuple(vec![Value::Int(1), Value::ModelValue(Sym::new("c1"))]);
        assert_eq!(
            permute_with_layout(&tup, &ScalarsetLayout::Plain, &lookup).unwrap(),
            Value::tuple(vec![Value::Int(1), Value::ModelValue(Sym::new("c2"))]),
        );

        // Union layout dispatches IntKey vs Record cleanly.
        let union_layout = ScalarsetLayout::Union(Box::new([ScalarsetLayout::IntKey, rec_layout.clone()]));
        assert_eq!(permute_with_layout(&Value::Int(1), &union_layout, &lookup).unwrap(), Value::Int(2));
        assert_eq!(permute_with_layout(&rec, &union_layout, &lookup).unwrap(), permuted);

        // `visit_sym_atoms` matches `permute_with_layout`, including string-keyed `Value::Fcn`
        // paired with `ScalarsetLayout::Record`, leaving plain `Int` untouched.
        let fcn_as_rec = Value::Fcn(
            std::sync::Arc::from(vec![(Value::Str(key_sym), Value::Int(1)), (Value::Str(ts_sym), Value::Int(99))]),
            crate::FcnDom::Enumerated,
        );
        let mut seen = Vec::new();
        let res = rec_layout.visit_sym_atoms(&fcn_as_rec, &mut |a| match a {
            Some(atom) => {
                seen.push(atom);
                ControlFlow::<()>::Continue(())
            }
            None => ControlFlow::Break(()),
        });
        assert!(res.is_continue());
        assert_eq!(seen, vec![SymAtom::Str(key_sym), SymAtom::Int(1), SymAtom::Str(ts_sym)]);

        // Unchanged values share without rebuilding (`None`), while record-layout `Fcn`
        // and `Union`-wrapped `LazySet` follow the unified layout policy cleanly.
        assert_eq!(crate::ops::permute_shared(&rec, &lookup).unwrap(), None);
        assert_eq!(
            crate::ops::permute_shared_with_layout(&fcn_as_rec, &rec_layout, &lookup).unwrap(),
            Some(Value::Fcn(
                std::sync::Arc::from(vec![(Value::Str(key_sym), Value::Int(2)), (Value::Str(ts_sym), Value::Int(99))]),
                crate::FcnDom::Enumerated,
            ))
        );
        let lazy_set = Value::LazySet(std::sync::Arc::new(crate::LazySet::Enum(vec![Value::Int(1)])));
        let union_set =
            ScalarsetLayout::Union(Box::new([ScalarsetLayout::Set(Box::new(ScalarsetLayout::IntKey)), ScalarsetLayout::IntKey]));
        assert_eq!(permute_with_layout(&lazy_set, &union_set, &lookup).unwrap(), Value::set_from(vec![Value::Int(2)]).unwrap(),);

        // `1..n` functions canonicalized as `Value::Tuple` under `Func { dom: IntKey, range }`
        // permute 1-based slots, visit 1-based domain atoms, and check cross-slot orbit safety.
        let tup_fn = Value::tuple(vec![Value::set_from(vec![rec.clone()]).unwrap(), Value::empty_set()]);
        let ptup_fn = permute_with_layout(&tup_fn, &fn_layout, &lookup).unwrap();
        assert_eq!(ptup_fn, Value::tuple(vec![Value::empty_set(), Value::set_from(vec![permuted.clone()]).unwrap()]));
        let mut visited_atoms = Vec::new();
        let _ = fn_layout.visit_sym_atoms(&tup_fn, &mut |a| {
            if let Some(atom) = a {
                visited_atoms.push(atom);
            }
            ControlFlow::<()>::Continue(())
        });
        assert!(visited_atoms.contains(&SymAtom::Int(1)));
        assert!(visited_atoms.contains(&SymAtom::Int(2)));
        assert!(crate::orbit_cmp::is_orbit_cmp_safe_value_with_layout(&tup_fn, &fn_layout, &|a| matches!(a, SymAtom::Int(1 | 2))));
        let bad_tup_fn = Value::tuple(vec![Value::Int(0), Value::Bool(true)]);
        let plain_range_fn = ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::Plain) };
        assert!(!crate::orbit_cmp::is_orbit_cmp_safe_value_with_layout(&bad_tup_fn, &plain_range_fn, &|a| matches!(
            a,
            SymAtom::Int(1 | 2)
        )));

        // Conflicting union arms must reject `tuple_int_key_range`.
        let non_int_fn = ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::Plain), range: Box::new(ScalarsetLayout::IntKey) };
        assert!(ScalarsetLayout::Union(Box::new([plain_range_fn.clone(), non_int_fn])).tuple_int_key_range().is_none());
        assert!(ScalarsetLayout::Union(Box::new([plain_range_fn.clone(), ScalarsetLayout::Plain])).tuple_int_key_range().is_none());
        assert!(ScalarsetLayout::Union(Box::new([plain_range_fn.clone(), fn_layout.clone()])).tuple_int_key_range().is_none());
        assert_eq!(
            ScalarsetLayout::Union(Box::new([plain_range_fn.clone(), ScalarsetLayout::IntKey])).tuple_int_key_range(),
            Some(&ScalarsetLayout::Plain)
        );
    }
}
