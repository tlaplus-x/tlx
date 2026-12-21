//! Pure permutation-group algebra over [`SymAtom`]/[`Value`] maps and
//! mixed-radix Lehmer ranking for [`FactorGroupSpec`].
//!
//! Shared between the interpreter's symmetry engine (`tlx-eval`) and the
//! compiled tier's encoded-word symmetry engine (`tlx-compile`) without
//! introducing evaluation or HIR dependencies into `tlx-value`.

use std::collections::{HashMap, HashSet};

use tlx_base::partition::Partition;

use crate::{FactorGroupSpec, SymAtom, Value};

/// A sparse permutation (or endomorphism) over symmetry atoms: maps each moved
/// atom to its image (fixed points are omitted).
pub type Perm = HashMap<SymAtom, Value>;

/// Validated metadata for an explicit (non-factorized) symmetry group stored
/// as its list of non-identity [`Perm`] maps.
#[derive(Clone, Debug)]
pub struct ExplicitGroupSpec {
    /// Non-identity permutation maps in group order.
    pub perms: Vec<Perm>,
    /// Sorted, deduplicated `SymAtom::compact_key()` values of all moved keys.
    pub moved_keys: Box<[u64]>,
    /// Whether every map sends every moved atom to a `SymAtom` of the same TLC
    /// comparison kind (`SymAtom::same_kind`).
    pub kind_preserving: bool,
    /// Whether every map is a bijection on its own moved-atom domain (closed
    /// under inverses).
    pub bijective: bool,
}

impl ExplicitGroupSpec {
    /// Build a validated descriptor from an already-closed list of non-identity
    /// [`Perm`] maps.
    pub fn from_perms(perms: Vec<Perm>) -> Self {
        let mut moved_keys: Vec<u64> = perms.iter().flat_map(|m| m.keys().map(|a| a.compact_key())).collect();
        moved_keys.sort_unstable();
        moved_keys.dedup();
        let kind_preserving = perms.iter().all(|m| m.iter().all(|(&k, v)| SymAtom::from_any_value(v).is_some_and(|img| k.same_kind(img))));
        let bijective = perms.iter().all(perm_is_bijective);
        Self { perms, moved_keys: moved_keys.into(), kind_preserving, bijective }
    }

    /// Close `gens` under composition and return the validated descriptor.
    pub fn from_generators(gens: Vec<Perm>) -> Self {
        Self::from_perms(closure(gens))
    }

    /// Whether the group is trivial (no non-identity elements).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.perms.is_empty()
    }

    /// Whether `key` (`SymAtom::compact_key()`) is moved by at least one
    /// element of this group.
    #[inline]
    pub fn is_moved_key(&self, key: u64) -> bool {
        self.moved_keys.binary_search(&key).is_ok()
    }

    /// Whether `atom` is moved by at least one element of this group.
    #[inline]
    pub fn is_moved(&self, atom: SymAtom) -> bool {
        self.is_moved_key(atom.compact_key())
    }
}

fn perm_is_bijective(m: &Perm) -> bool {
    let mut seen = HashSet::with_capacity(m.len());
    m.values().all(|v| SymAtom::from_any_value(v).is_some_and(|a| m.contains_key(&a) && seen.insert(a)))
}

/// Compose two sparse permutations `(p ∘ q)(k) = p(q(k))`, omitting fixed
/// points.
pub fn compose(p: &Perm, q: &Perm) -> Perm {
    let mut r = HashMap::new();
    let keys: HashSet<SymAtom> = p.keys().chain(q.keys()).copied().collect();
    for k in keys {
        let mid = q.get(&k).cloned().unwrap_or_else(|| k.to_value());
        let img = SymAtom::from_any_value(&mid).and_then(|atom| p.get(&atom)).cloned().unwrap_or(mid);
        if img != k.to_value() {
            r.insert(k, img);
        }
    }
    r
}

/// Close `gens` under left-composition in BFS order, returning all distinct
/// non-identity elements.
pub fn closure(gens: Vec<Perm>) -> Vec<Perm> {
    close_under_composition(gens, None).expect("unbounded closure completes")
}

/// Close `gens` under composition, aborting and returning `None` if the number
/// of non-identity elements would exceed `max_non_id`.
pub fn close_under_composition_bounded(gens: &[Perm], max_non_id: usize) -> Option<Vec<Perm>> {
    close_under_composition(gens.iter().cloned(), Some(max_non_id))
}

/// Close `gens` under left-composition in BFS order (preserving exact
/// first-discovery sequence), optionally bounded to at most `max_non_id`
/// non-identity elements.
pub fn close_under_composition(gens: impl IntoIterator<Item = Perm>, max_non_id: Option<usize>) -> Option<Vec<Perm>> {
    let mut perms: Vec<Perm> = Vec::new();
    for g in gens {
        if !g.is_empty() && !perms.contains(&g) {
            if max_non_id.is_some_and(|limit| perms.len() >= limit) {
                return None;
            }
            perms.push(g);
        }
    }
    let generators = perms.len();
    let mut start = 0;
    loop {
        let end = perms.len();
        for i in 0..generators {
            for j in start..end {
                let c = compose(&perms[i], &perms[j]);
                if !c.is_empty() && !perms.contains(&c) {
                    if max_non_id.is_some_and(|limit| perms.len() >= limit) {
                        return None;
                    }
                    perms.push(c);
                }
            }
        }
        if perms.len() == end {
            return Some(perms);
        }
        start = end;
    }
}

/// Lexicographical Lehmer rank (`0..n!`) of a permutation `img` of `0..n`.
pub fn lehmer_rank(img: &[u16]) -> usize {
    let n = img.len();
    let mut rank = 0usize;
    let mut fact = 1usize;
    for i in (0..n).rev() {
        let mut smaller = 0usize;
        for j in (i + 1)..n {
            if img[j] < img[i] {
                smaller += 1;
            }
        }
        rank += smaller * fact;
        fact *= n - i;
    }
    rank
}

/// Mixed-radix Lehmer rank of a flat target-index table `img` minus 1 (`None`
/// for the identity), matching `for_each_non_identity_factor_img` enumeration
/// order.
pub fn factor_img_rank(spec: &FactorGroupSpec, img: &[u16]) -> Option<usize> {
    let mut rank: usize = 0;
    for f in spec.factors.iter().rev() {
        let n = f.keys.len();
        let mut fact = 1usize;
        for x in 2..=n {
            fact *= x;
        }
        rank = rank * fact + lehmer_rank(&img[f.offset..f.offset + n]);
    }
    rank.checked_sub(1)
}

/// Mixed-radix Lehmer rank of a discrete [`Partition`]'s permutation minus 1
/// (`None` for the identity), computed one factor at a time so products with
/// `total_keys > INLINE_KEYS` (such as 9 disjoint pairs: order 512, 18 keys)
/// require zero heap allocation.
pub fn factor_partition_rank(spec: &FactorGroupSpec, part: &Partition) -> Option<usize> {
    // 20! < u64::MAX < 21!, so any factor whose factorial fits in `usize` has len <= 20.
    const MAX_RANKABLE_FACTOR: usize = 20;
    let mut rank: usize = 0;
    let dom = part.dom();
    let tgt = part.tgt();
    let mut img = [0u16; MAX_RANKABLE_FACTOR];
    for f in spec.factors.iter().rev() {
        let n = f.keys.len();
        debug_assert!(n <= img.len());
        for pos in 0..n {
            let k = dom[f.offset + pos] as usize;
            img[k] = tgt[f.offset + pos];
        }
        let mut fact = 1usize;
        for x in 2..=n {
            fact *= x;
        }
        rank = rank * fact + lehmer_rank(&img[..n]);
    }
    rank.checked_sub(1)
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use tlx_base::partition::{for_each_non_identity_factor_img, next_lex_perm, Partition};

    use super::*;
    use crate::Sym;

    fn mv_atom(s: &str) -> SymAtom {
        SymAtom::Model(Sym::new(s))
    }

    fn perm_from(pairs: &[(SymAtom, Value)]) -> Perm {
        pairs.iter().cloned().collect()
    }

    #[test]
    fn compose_and_closure_cyclic_and_s3() {
        let (a, b, c) = (mv_atom("sg_a"), mv_atom("sg_b"), mv_atom("sg_c"));
        let rot = perm_from(&[(a, b.to_value()), (b, c.to_value()), (c, a.to_value())]);
        let swap = perm_from(&[(a, b.to_value()), (b, a.to_value())]);

        // rot^2 != id, rot^3 == id (empty map).
        let rot2 = compose(&rot, &rot);
        assert_eq!(rot2, perm_from(&[(a, c.to_value()), (b, a.to_value()), (c, b.to_value())]));
        assert!(compose(&rot, &rot2).is_empty());

        // C_3 has 2 non-identity elements; bounded closure respects exact cap.
        assert_eq!(close_under_composition_bounded(std::slice::from_ref(&rot), 1), None);
        let c3 = close_under_composition_bounded(std::slice::from_ref(&rot), 2).unwrap();
        assert_eq!(c3.len(), 2);

        // <rot, swap> = S_3 (5 non-identity elements).
        assert_eq!(close_under_composition_bounded(&[rot.clone(), swap.clone()], 4), None);
        let s3 = closure(vec![rot, swap, HashMap::new()]);
        assert_eq!(s3.len(), 5);
    }

    #[test]
    fn explicit_group_spec_metadata_flags() {
        let (a, b, c) = (mv_atom("sg_m1"), mv_atom("sg_m2"), mv_atom("sg_m3"));
        let typed = mv_atom("T_sg1");
        let s = SymAtom::Str(Sym::new("sg_str"));

        // Clean kind-preserving bijection (C_3).
        let rot = perm_from(&[(a, b.to_value()), (b, c.to_value()), (c, a.to_value())]);
        let spec = ExplicitGroupSpec::from_generators(vec![rot]);
        assert!(!spec.is_empty());
        assert_eq!(spec.perms.len(), 2);
        assert!(spec.kind_preserving);
        assert!(spec.bijective);
        let mut expected_keys = vec![a.compact_key(), b.compact_key(), c.compact_key()];
        expected_keys.sort_unstable();
        assert_eq!(spec.moved_keys.as_ref(), expected_keys.as_slice());
        assert!(spec.is_moved(a));
        assert!(!spec.is_moved(s));

        // Mixed model-value type (untyped <-> typed `T_*`): bijective, NOT kind_preserving.
        let mixed = perm_from(&[(a, typed.to_value()), (typed, a.to_value())]);
        let spec_mixed = ExplicitGroupSpec::from_generators(vec![mixed]);
        assert!(spec_mixed.bijective);
        assert!(!spec_mixed.kind_preserving);

        // Cross-kind (ModelValue <-> Str): bijective, NOT kind_preserving.
        let cross_kind = perm_from(&[(a, s.to_value()), (s, a.to_value())]);
        let spec_cross = ExplicitGroupSpec::from_generators(vec![cross_kind]);
        assert!(spec_cross.bijective);
        assert!(!spec_cross.kind_preserving);

        // Non-bijective map (collapsing a -> b without mapping b -> a): NOT bijective.
        let collapse = perm_from(&[(a, b.to_value())]);
        let spec_nonbij = ExplicitGroupSpec::from_perms(vec![collapse]);
        assert!(spec_nonbij.kind_preserving);
        assert!(!spec_nonbij.bijective);

        // Non-atom target (a -> 42): neither kind_preserving nor bijective.
        let to_int = perm_from(&[(a, Value::Int(42))]);
        let spec_int = ExplicitGroupSpec::from_perms(vec![to_int]);
        assert!(!spec_int.kind_preserving);
        assert!(!spec_int.bijective);
    }

    #[test]
    fn lehmer_and_factor_ranking_match_lex_enumeration() {
        for n in 1usize..=4 {
            let mut p: Vec<u16> = (0..n as u16).collect();
            let mut expected = 0usize;
            loop {
                assert_eq!(lehmer_rank(&p), expected);
                expected += 1;
                if !next_lex_perm(&mut p) {
                    break;
                }
            }
        }

        // Product S_3 x S_2: order 12 -> 11 non-identity elements ranked 0..11.
        let mut f0 = [mv_atom("lr_a0"), mv_atom("lr_a1"), mv_atom("lr_a2")];
        let mut f1 = [mv_atom("lr_b0"), mv_atom("lr_b1")];
        f0.sort_unstable();
        f1.sort_unstable();
        let spec = FactorGroupSpec::new(&[&f0, &f1]);
        assert_eq!(factor_img_rank(&spec, &spec.identity_img()), None);

        let mut expected_rank = 0usize;
        for_each_non_identity_factor_img(&spec, |img| {
            assert_eq!(factor_img_rank(&spec, img), Some(expected_rank));
            let mut part = Partition::default();
            part.reset(&spec);
            for (g, f) in spec.factors.iter().enumerate() {
                for k in 0..f.keys.len() {
                    let t = img[f.offset + k];
                    let slot = (0..f.keys.len()).find(|&pos| part.tgt()[f.offset + pos] == t).unwrap();
                    part.pin_to_slot(&spec, g, k, slot);
                }
            }
            assert_eq!(factor_partition_rank(&spec, &part), Some(expected_rank));
            expected_rank += 1;
        });
        assert_eq!(expected_rank, 11);

        // Nine disjoint pairs (18 keys > INLINE_KEYS = 16, order 512): rank_of must not overflow stack scratch.
        let pairs: Vec<Vec<SymAtom>> = (0..9)
            .map(|g| {
                let mut ks = [mv_atom(&format!("p9_{g}_0")), mv_atom(&format!("p9_{g}_1"))];
                ks.sort_unstable();
                ks.to_vec()
            })
            .collect();
        let big = FactorGroupSpec::from_factors(&pairs);
        let mut part = Partition::default();
        part.reset(&big);
        for g in 0..9 {
            // Pinning key 0 -> target 1 in a 2-element factor automatically pins key 1 -> target 0.
            part.pin_to_slot(&big, g, 0, 1);
        }
        assert!(part.is_complete());
        assert_eq!(factor_partition_rank(&big, &part), Some(510));
    }
}
