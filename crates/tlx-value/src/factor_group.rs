//! Shared descriptor for disjoint symmetric-group products
//! `S_{n_1} x ... x S_{n_k}` over sorted `SymAtom` factors.
//!
//! Consumed by both the interpreter's factorized canonicalizer
//! (`tlx-eval`) and the compiled tier's word/handle symmetry engines
//! (`tlx-layout`, `tlx-compile`).

use std::collections::HashMap;

use tlx_base::partition::FactorLayout;

use crate::{SymAtom, Value};

/// One full symmetric-group factor `Sym(K_g)` over `keys` sorted strictly
/// ascending in TLC order (`SymAtom::cmp`).
#[derive(Clone, Debug)]
pub struct FactorDesc {
    pub keys: Box<[SymAtom]>,
    /// Pre-built `SymAtom::to_value(k)` matching `keys` for zero-alloc lookup.
    pub values: Box<[Value]>,
    /// Start offset of this factor in flat per-key target-index tables (`img`).
    pub offset: usize,
}

/// Read-only descriptor of a disjoint product `S_{n_1} x ... x S_{n_k}` used to
/// index moved atoms and apply flat target-index permutation tables without
/// materializing `|G|` explicit permutation maps.
#[derive(Clone, Debug)]
pub struct FactorGroupSpec {
    pub factors: Box<[FactorDesc]>,
    /// Sorted by `sym.compact_key()`: `(sym_id, factor_idx, key_idx)`.
    key_index: Box<[(u64, u16, u16)]>,
    min_id: u64,
    max_id: u64,
    pub total_keys: usize,
}

impl FactorGroupSpec {
    /// Build a factorized group descriptor from per-factor sorted `SymAtom` slices.
    pub fn new(raw_factors: &[&[SymAtom]]) -> Self {
        Self::from_factors(raw_factors)
    }

    /// Build a factorized group descriptor from any slice of factor key sequences
    /// (e.g. `&[&[SymAtom]]` or `&[Vec<SymAtom>]`).
    pub fn from_factors<S: AsRef<[SymAtom]>>(raw_factors: &[S]) -> Self {
        let mut factors = Vec::with_capacity(raw_factors.len());
        let mut key_index = Vec::new();
        let mut offset = 0usize;
        for (g, raw) in raw_factors.iter().enumerate() {
            let keys = raw.as_ref();
            debug_assert!(keys.len() >= 2);
            debug_assert!(keys.windows(2).all(|w| w[0] < w[1]));
            for (k, &s) in keys.iter().enumerate() {
                key_index.push((s.compact_key(), g as u16, k as u16));
            }
            let values: Box<[Value]> = keys.iter().copied().map(SymAtom::to_value).collect();
            factors.push(FactorDesc { keys: keys.into(), values, offset });
            offset += keys.len();
        }
        key_index.sort_unstable_by_key(|&(id, _, _)| id);
        let min_id = key_index.first().map_or(u64::MAX, |&(id, _, _)| id);
        let max_id = key_index.last().map_or(0, |&(id, _, _)| id);
        Self { factors: factors.into(), key_index: key_index.into(), min_id, max_id, total_keys: offset }
    }

    /// Exact group order `prod_g |K_g|!`, saturating at `u128::MAX`.
    pub fn order(&self) -> u128 {
        let mut order: u128 = 1;
        for f in self.factors.iter() {
            for k in 2..=(f.keys.len() as u128) {
                order = order.saturating_mul(k);
            }
        }
        order
    }

    #[inline]
    pub fn lookup(&self, m: SymAtom) -> Option<(usize, usize)> {
        let id = m.compact_key();
        if id < self.min_id || id > self.max_id {
            return None;
        }
        if self.key_index.len() <= 8 {
            for &(k, g, ki) in self.key_index.iter() {
                if k == id {
                    return Some((g as usize, ki as usize));
                }
                if k > id {
                    return None;
                }
            }
            return None;
        }
        let idx = self.key_index.binary_search_by_key(&id, |&(k, _, _)| k).ok()?;
        let (_, g, k) = self.key_index[idx];
        Some((g as usize, k as usize))
    }

    /// Fill `dst[..self.total_keys]` with the identity target-index table.
    #[inline]
    pub fn fill_identity_img(&self, dst: &mut [u16]) {
        for f in self.factors.iter() {
            let off = f.offset;
            for i in 0..f.keys.len() {
                dst[off + i] = i as u16;
            }
        }
    }

    pub fn identity_img(&self) -> Vec<u16> {
        let mut img = vec![0u16; self.total_keys];
        self.fill_identity_img(&mut img);
        img
    }

    /// Atom at `(factor_idx, key_idx)`.
    #[inline]
    pub fn atom_at(&self, g: usize, k: usize) -> SymAtom {
        self.factors[g].keys[k]
    }

    /// Flat index `offset + key_idx` of `atom`, or `None` if fixed by the group.
    #[inline]
    pub fn flat_of(&self, atom: SymAtom) -> Option<usize> {
        let (g, k) = self.lookup(atom)?;
        Some(self.factors[g].offset + k)
    }

    /// Convert a flat target-index table `img` into a sparse moved-atom map
    /// (omitting fixed points).
    pub fn img_to_perm(&self, img: &[u16]) -> HashMap<SymAtom, Value> {
        let mut perm = HashMap::new();
        for f in self.factors.iter() {
            let slice = &img[f.offset..f.offset + f.keys.len()];
            for (k, &t) in slice.iter().enumerate() {
                if t as usize != k {
                    perm.insert(f.keys[k], f.values[t as usize].clone());
                }
            }
        }
        perm
    }

    /// Encode a sparse moved-atom map `p` into this group's flat target-index
    /// table (identity on fixed points).
    pub fn perm_to_img(&self, p: &HashMap<SymAtom, Value>) -> Vec<u16> {
        let mut img = self.identity_img();
        for (&k, v) in p {
            if let (Some((g, ki)), Some(m)) = (self.lookup(k), SymAtom::from_any_value(v)) {
                if let Some((mg, mi)) = self.lookup(m) {
                    debug_assert_eq!(g, mg);
                    img[self.factors[g].offset + ki] = mi as u16;
                }
            }
        }
        img
    }

    /// Image of `m` as a `Value` under flat image table `img`, or `None` when
    /// fixed (for `ops::permute_shared`).
    #[inline]
    pub fn map_atom(&self, m: SymAtom, img: &[u16]) -> Option<&Value> {
        let (g, k) = self.lookup(m)?;
        let f = &self.factors[g];
        let t = img[f.offset + k] as usize;
        (t != k).then_some(&f.values[t])
    }

    /// Image of `m` as a `SymAtom` under flat image table `img`, or `None` when
    /// fixed.
    #[inline]
    pub fn map_sym(&self, m: SymAtom, img: &[u16]) -> Option<SymAtom> {
        let (g, k) = self.lookup(m)?;
        let f = &self.factors[g];
        let t = img[f.offset + k] as usize;
        (t != k).then_some(f.keys[t])
    }
}

impl FactorLayout for FactorGroupSpec {
    #[inline]
    fn total_keys(&self) -> usize {
        self.total_keys
    }

    #[inline]
    fn num_factors(&self) -> usize {
        self.factors.len()
    }

    #[inline]
    fn factor_range(&self, g: usize) -> (usize, usize) {
        let f = &self.factors[g];
        (f.offset, f.keys.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Sym;

    #[test]
    fn factor_group_spec_lookup_small_and_large() {
        // Small (<= 8 keys): exercises linear scan in `lookup`.
        let mut mvs = [Sym::new("fg_m1"), Sym::new("fg_m2"), Sym::new("fg_m3")];
        mvs.sort_unstable();
        let f0: Vec<SymAtom> = mvs.iter().copied().map(SymAtom::Model).collect();
        let f1 = vec![SymAtom::Int(1), SymAtom::Int(2)];
        let small = FactorGroupSpec::from_factors(&[f0.clone(), f1.clone()]);
        assert_eq!(small.num_factors(), 2);
        assert_eq!(small.total_keys(), 5);
        assert_eq!(small.factor_range(0), (0, 3));
        assert_eq!(small.factor_range(1), (3, 2));
        assert_eq!(small.order(), 6 * 2);
        assert_eq!(small.identity_img(), vec![0, 1, 2, 0, 1]);
        assert_eq!(small.lookup(f0[1]), Some((0, 1)));
        assert_eq!(small.lookup(f1[1]), Some((1, 1)));
        assert_eq!(small.lookup(SymAtom::Int(99)), None);
        assert_eq!(small.lookup(SymAtom::Model(Sym::new("fg_absent"))), None);

        let img = [2u16, 1, 0, 1, 0];
        assert_eq!(small.map_sym(f0[0], &img), Some(f0[2]));
        assert_eq!(small.map_atom(f0[0], &img), Some(&f0[2].to_value()));
        assert_eq!(small.map_sym(f0[1], &img), None);
        assert_eq!(small.map_atom(f0[1], &img), None);
        assert_eq!(small.map_sym(f1[0], &img), Some(f1[1]));
        assert_eq!(small.map_atom(f1[0], &img), Some(&Value::Int(2)));
        assert_eq!(small.atom_at(0, 2), f0[2]);
        assert_eq!(small.flat_of(f1[0]), Some(3));
        assert_eq!(small.flat_of(SymAtom::Int(99)), None);

        let perm = small.img_to_perm(&img);
        assert_eq!(perm.len(), 4);
        assert_eq!(perm.get(&f0[0]), Some(&f0[2].to_value()));
        assert_eq!(perm.get(&f0[2]), Some(&f0[0].to_value()));
        assert!(!perm.contains_key(&f0[1]));
        assert_eq!(small.perm_to_img(&perm), img);

        // Large (> 8 keys): exercises binary search in `lookup`.
        let mut strs: Vec<Sym> = (0..10).map(|i| Sym::new(&format!("fg_s{i:02}"))).collect();
        strs.sort_unstable();
        let f_str: Vec<SymAtom> = strs.iter().copied().map(SymAtom::Str).collect();
        let large = FactorGroupSpec::new(&[&f0, &f_str]);
        assert_eq!(large.total_keys(), 13);
        for (i, &a) in f_str.iter().enumerate() {
            assert_eq!(large.lookup(a), Some((1, i)));
        }
        assert_eq!(large.lookup(SymAtom::Str(Sym::new("fg_missing"))), None);
    }
}
