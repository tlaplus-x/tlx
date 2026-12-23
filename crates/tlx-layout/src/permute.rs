//! Applying a permutation of model values (a SYMMETRY element) directly to
//! encoded values, guided by their shape.
//!
//! A `PermPlan` is compiled once per (shape, permutation): atoms map through
//! a table, bitsets map their bit ranks, sorted-array sets permute their
//! elements and re-sort, functions over atom domains move their slots, maps
//! move their presence bits and slots, `Dyn` handles are permuted as values
//! and re-interned. The result is the canonical encoding of the permuted
//! value, so comparing or hashing it is equivalent to doing so on the
//! permuted value.
//!
//! Plans of fixed-position shapes (records, tuples, functions of atoms,
//! ints, atoms) are flattened into word-level copy / atom-map runs
//! (`PermPlan::Flat`), which is what most state variables become.

// Every plan type below is re-exported, so `tlx_layout::permute::*` remains the
// public entry point: explicit subgroup plans live in `explicit`, factorized
// symmetric-group product plans in `factor`.

mod explicit;
mod factor;
#[cfg(test)]
mod tests;
mod word_perm;

pub use explicit::*;
pub use factor::*;
pub use word_perm::{WordPerm, WordPermBuilder, WordPermPool};

use std::collections::{HashMap, HashSet};

use tlx_value::{ScalarsetLayout, SymAtom, Value};

use crate::shape::{join_all, map_shape, set_shape_with_witness};
use crate::Shape;

/// Disjoint orbits of moved `ModelValue`/`Str` atoms and position-typed `Int` scalarsets.
pub struct AtomOrbits {
    atoms: Vec<Shape>,
    ints: Vec<(i32, i32, Vec<i32>)>,
}

impl AtomOrbits {
    pub fn from_factors(factors: &[&[SymAtom]]) -> Self {
        let mut atoms = Vec::new();
        let mut ints = Vec::new();
        for &keys in factors {
            if keys.first().is_some_and(|k| matches!(k, SymAtom::Int(_))) {
                let mut vals: Vec<i32> = keys
                    .iter()
                    .filter_map(|k| match *k {
                        SymAtom::Int(n) => Some(n),
                        _ => None,
                    })
                    .collect();
                if !vals.is_empty() {
                    vals.sort_unstable();
                    vals.dedup();
                    let lo = *vals.first().unwrap();
                    let hi = *vals.last().unwrap();
                    ints.push((lo, hi, vals));
                }
            } else {
                atoms.push(Shape::Atom(keys.iter().copied().map(SymAtom::to_value).collect()));
            }
        }
        Self { atoms, ints }
    }

    /// The explicit group contains every non-identity permutation, so the
    /// images of one representative enumerate its entire orbit.
    pub fn from_group(maps: &[HashMap<SymAtom, Value>]) -> Self {
        let mut seen = HashSet::new();
        let mut atoms = Vec::new();
        let mut ints = Vec::new();
        for &key in maps.iter().flat_map(HashMap::keys) {
            if seen.insert(key) {
                match key {
                    SymAtom::Int(n) => {
                        let mut vals = vec![n];
                        for map in maps {
                            if let Some(SymAtom::Int(img)) = map.get(&key).and_then(SymAtom::from_any_value) {
                                if seen.insert(SymAtom::Int(img)) {
                                    vals.push(img);
                                }
                            }
                        }
                        vals.sort_unstable();
                        vals.dedup();
                        let lo = *vals.first().unwrap();
                        let hi = *vals.last().unwrap();
                        ints.push((lo, hi, vals));
                    }
                    SymAtom::Model(_) | SymAtom::Str(_) => {
                        let mut values = vec![key.to_value()];
                        for map in maps {
                            if let Some(image) = map.get(&key).and_then(SymAtom::from_value) {
                                if seen.insert(image) {
                                    values.push(image.to_value());
                                }
                            }
                        }
                        values.sort_unstable();
                        atoms.push(Shape::Atom(values.into()));
                    }
                }
            }
        }
        Self { atoms, ints }
    }

    /// Combine orbits from a support-disjoint semi-factorized direct product
    /// `H x prod_g Sym(K_g)` without materializing `|H| * prod_g |K_g|!` maps.
    pub fn from_semi_factorized(cosets: &[HashMap<SymAtom, Value>], factors: &[&[SymAtom]]) -> Self {
        let mut h = Self::from_group(cosets);
        let f = Self::from_factors(factors);
        h.atoms.extend(f.atoms);
        h.ints.extend(f.ints);
        h
    }

    /// Preserve fixed function domains and container bounds. Rebuild maps
    /// through their checked constructor as expanded keys may exceed its limits.
    pub fn close(&self, shape: &Shape) -> Shape {
        self.close_with_layout(shape, &ScalarsetLayout::Plain)
    }

    /// Close both `ModelValue`/`Str` atom orbits everywhere and `Int` scalarset
    /// integer ranges strictly at `ScalarsetLayout`-marked `IntKey` positions.
    pub fn close_with_layout(&self, shape: &Shape, layout: &ScalarsetLayout) -> Shape {
        if self.atoms.is_empty() && (self.ints.is_empty() || !layout.has_int_key()) {
            return shape.clone();
        }
        match shape {
            Shape::Atom(atoms) => {
                let mut result = shape.clone();
                for orbit in &self.atoms {
                    if atoms.iter().any(|a| orbit.contains(a)) {
                        result = result.join(orbit);
                    }
                }
                result
            }
            Shape::Int { lo, hi } if layout.is_int_key() => {
                let (mut nlo, mut nhi) = (*lo, *hi);
                for (olo, ohi, vals) in &self.ints {
                    if vals.iter().any(|&v| i64::from(v) >= *lo && i64::from(v) <= *hi) {
                        nlo = nlo.min(i64::from(*olo));
                        nhi = nhi.max(i64::from(*ohi));
                    }
                }
                Shape::Int { lo: nlo, hi: nhi }
            }
            Shape::Record(fields) => {
                let field_syms: Vec<_> = fields.iter().map(|(name, _)| *name).collect();
                Shape::Record(
                    fields
                        .iter()
                        .map(|(name, field)| {
                            let fl = layout.record_field_by_syms(*name, &field_syms);
                            (*name, self.close_with_layout(field, fl))
                        })
                        .collect(),
                )
            }
            Shape::Tuple(parts) => {
                if let Some(rng_l) = layout.tuple_int_key_range() {
                    if parts.is_empty() {
                        Shape::Tuple(parts.clone())
                    } else {
                        let joined = join_all(parts.iter().map(|p| self.close_with_layout(p, rng_l)));
                        Shape::Tuple(vec![joined; parts.len()].into())
                    }
                } else {
                    Shape::Tuple(
                        parts.iter().enumerate().map(|(i, p)| self.close_with_layout(p, layout.tuple_elem(i, parts.len()))).collect(),
                    )
                }
            }
            Shape::Union(arms) => join_all(arms.iter().map(|a| self.close_with_layout(a, layout))),
            Shape::Set { elem, max_card, witness } => {
                set_shape_with_witness(self.close_with_layout(elem, layout.set_elem()), *max_card, *witness)
            }
            Shape::Seq { elem, max_len } => {
                Shape::Seq { elem: Box::new(self.close_with_layout(elem, layout.seq_elem())), max_len: *max_len }
            }
            Shape::Fcn { dom, range, witness, key_variants } => {
                let (_, ran_layout) = layout.fcn_parts();
                Shape::Fcn {
                    dom: dom.clone(),
                    range: Box::new(self.close_with_layout(range, ran_layout)),
                    witness: *witness,
                    key_variants: key_variants.clone(),
                }
            }
            Shape::Map { key, range, max_card, witness } => {
                let (dom_layout, ran_layout) = layout.fcn_parts();
                map_shape(self.close_with_layout(key, dom_layout), self.close_with_layout(range, ran_layout), *max_card, *witness)
            }
            Shape::Never | Shape::Bool | Shape::Int { .. } | Shape::Dyn | Shape::Ref(_) => shape.clone(),
        }
    }
}
