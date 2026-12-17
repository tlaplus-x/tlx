//! Factorized representation of disjoint symmetric-group products
//! `prod_g Sym(K_g)`.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::{ControlFlow, Deref};
use std::sync::Arc;

use tlx_base::partition::{for_each_non_identity_factor_img, next_lex_perm, FactorLayout, Partition, INLINE_KEYS};
use tlx_sema::builtins::Builtin;
use tlx_sema::hir::{DefKind, Expr, ExprKind, OpRef};
use tlx_value::{ops, FactorGroupSpec, SymAtom, Value};

use crate::env::Env;
use crate::error::{EResult, EvalError};
use crate::eval::Ctx;
use crate::interp::Interp;

#[cfg(test)]
use super::FastPerm;
use super::{close_under_composition_bounded, perm_of, ChosenPerm, Group, Perm, MAX_MATERIALIZED_ORDER};

/// Maximum residual subgroup order `|H|` (including identity) for
/// `GroupKind::SemiFactorized`.
pub(super) const SEMI_MAX_H_ORDER: usize = 64;

/// Minimum full-factor product order `prod_g |K_g|!` required to form a
/// `GroupKind::SemiFactorized` direct product (`|K| >= 3` or `>= 3` pairs).
pub(super) const SEMI_MIN_FACTOR_ORDER: u128 = 6;

/// Original generator presentation retained when a `FactorizedGroup` was
/// constructed from overlapping `Permutations(...)` unions or raw generators,
/// so fallible (`!is_orbit_cmp_safe`) states walk permutations in exact
/// `close_under_composition` order without storing generators for normal
/// disjoint `Permutations` products.
#[derive(Clone)]
pub(super) enum FallbackOrder {
    /// Disjoint union of full `Permutations(K_g)` factors matching `factors`
    /// (already sorted by `(len, first_key)`): lazy weight-by-weight BFS visits
    /// the exact `close_under_composition` sequence with zero extra memory.
    DisjointFull,
    /// Overlapping `Permutations(S_1) \cup ... \cup Permutations(S_m)` where
    /// each `S_i` is sorted ascending in TLC order and deduplicated by `(len, S_i)`.
    OverlappingSets(Vec<Vec<SymAtom>>),
    /// Explicit flat-image generator list in normalized declaration order.
    ExplicitGens(Vec<Vec<u16>>),
}

/// Evaluate a SYMMETRY definition into a `Group`, recognizing disjoint
/// products of full symmetric groups (`Permutations(S1) \cup Permutations(S2)`)
/// without expanding `|S|!` or running `O(|G|^2)` group closure.
pub(in crate::model) fn symmetry_group(ip: &Arc<Interp>, e: &Expr) -> EResult<Group> {
    let mut raw_factors: Vec<Vec<SymAtom>> = Vec::new();
    if collect_perm_factors(ip, e, &mut raw_factors, 0)? {
        let mut normalized_sets: Vec<Vec<SymAtom>> = raw_factors
            .into_iter()
            .filter(|s| s.len() >= 2)
            .map(|mut s| {
                s.sort_unstable();
                s.dedup();
                s
            })
            .filter(|s| s.len() >= 2)
            .collect();
        normalized_sets.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
        normalized_sets.dedup();
        if let Some(factors) = merge_uniform_factors(&normalized_sets) {
            if factors.is_empty() {
                return Ok(Group::default());
            }
            let fallback =
                if normalized_sets == factors { FallbackOrder::DisjointFull } else { FallbackOrder::OverlappingSets(normalized_sets) };
            return Group::from_factors_with_fallback(factors, fallback);
        }
    }
    let set = ip.eval(e, &Env::default(), &Ctx::NONE)?;
    let mut gens = Vec::new();
    for f in ops::enumerate_normalized(&set)? {
        let m = perm_of(&f)?;
        if !m.is_empty() && !gens.contains(&m) {
            gens.push(m);
        }
    }
    Group::from_generators(gens)
}

/// Syntactically recognize `Permutations(S)`, unions (`\cup`), empty sets, and
/// 0-ary aliases without expanding `|S|!`. Returns `Ok(false)` when `e` is not
/// of this form so the caller falls back to full evaluation.
fn collect_perm_factors(ip: &Arc<Interp>, e: &Expr, out: &mut Vec<Vec<SymAtom>>, nesting: usize) -> EResult<bool> {
    if nesting > 100 {
        return Ok(false);
    }
    if let ExprKind::SetEnum(es) = &*e.kind {
        return Ok(es.is_empty());
    }
    let (op, args) = match &*e.kind {
        ExprKind::Builtin { op, args } => (*op, args),
        ExprKind::Apply { op: OpRef::Def(d), args } => {
            let d = ip.redirect_def(*d);
            if ip.def_value.contains_key(&d) {
                return Ok(false);
            }
            let def = &ip.prog.defs[d.idx()];
            if let Some(op) = def.builtin {
                (op, args)
            } else if args.is_empty() && def.params.is_empty() {
                match &def.kind {
                    DefKind::Op(body) => return collect_perm_factors(ip, body, out, nesting + 1),
                    _ => return Ok(false),
                }
            } else {
                return Ok(false);
            }
        }
        _ => return Ok(false),
    };
    if ip.is_builtin_overridden(op) {
        return Ok(false);
    }
    match (op, &args[..]) {
        (Builtin::Cup, [a, b]) => Ok(collect_perm_factors(ip, a, out, nesting + 1)? && collect_perm_factors(ip, b, out, nesting + 1)?),
        (Builtin::Permutations, [set]) => {
            let set = ip.eval(set, &Env::default(), &Ctx::NONE)?;
            let values = ops::enumerate_normalized(&set)?;
            let mut syms = Vec::with_capacity(values.len());
            for v in &values {
                let Value::ModelValue(m) = v else {
                    return Err(EvalError::new(format!("SYMMETRY permutations must map model values, found {v}")));
                };
                syms.push(SymAtom::Model(*m));
            }
            if syms.len() >= 2 {
                out.push(syms);
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// Merge overlapping `Sym(S_i)` sets into pairwise-disjoint connected
/// components sorted in TLC order (`SymAtom::cmp`). Returns `None` if any merged
/// component mixes model-value types (so the caller falls back to explicit
/// closure to preserve typed-vs-untyped `cmp_tlc` behavior).
fn merge_uniform_factors(raw: &[Vec<SymAtom>]) -> Option<Vec<Vec<SymAtom>>> {
    let mut all: Vec<SymAtom> = raw.iter().flat_map(|s| s.iter().copied()).collect();
    all.sort_unstable();
    all.dedup();
    if all.is_empty() {
        return Some(Vec::new());
    }
    let mut uf = UnionFind::new(all.len());
    for set in raw {
        let Some(&first) = set.first() else { continue };
        let i0 = all.binary_search(&first).unwrap();
        for &m in &set[1..] {
            let i = all.binary_search(&m).unwrap();
            uf.union(i0, i);
        }
    }
    let mut groups: HashMap<usize, Vec<SymAtom>> = HashMap::new();
    for (i, &m) in all.iter().enumerate() {
        groups.entry(uf.find(i)).or_default().push(m);
    }
    let mut factors = Vec::new();
    for mut g in groups.into_values() {
        if g.len() < 2 {
            continue;
        }
        g.sort_unstable();
        let ty = g[0];
        if g[1..].iter().any(|m| !m.same_kind(ty)) {
            return None;
        }
        factors.push(g);
    }
    factors.sort_by_key(|g| (g.len(), g[0]));
    Some(factors)
}

/// Recognize whether an arbitrary generator list generates a disjoint product
/// of full symmetric groups `prod_g Sym(K_g)` without closing the group.
pub(super) fn recognize_disjoint_factors(gens: &[Perm]) -> Option<Vec<Vec<SymAtom>>> {
    let mut moved: Vec<SymAtom> = Vec::new();
    let mut parsed: Vec<Vec<(SymAtom, SymAtom)>> = Vec::new();
    for p in gens {
        if p.is_empty() {
            continue;
        }
        let mut pairs = Vec::with_capacity(p.len());
        let mut imgs = HashSet::with_capacity(p.len());
        for (&k, v) in p {
            let img = SymAtom::from_any_value(v)?;
            if !imgs.insert(img) {
                return None;
            }
            pairs.push((k, img));
            moved.push(k);
            moved.push(img);
        }
        if pairs.iter().any(|(_, img)| !p.contains_key(img)) {
            return None;
        }
        parsed.push(pairs);
    }
    if parsed.is_empty() {
        return Some(Vec::new());
    }
    moved.sort_unstable();
    moved.dedup();
    let idx_of = |s: SymAtom| moved.binary_search(&s).unwrap();

    let mut orbit_uf = UnionFind::new(moved.len());
    for p in &parsed {
        for &(k, img) in p {
            orbit_uf.union(idx_of(k), idx_of(img));
        }
    }
    let mut orbits: HashMap<usize, Vec<usize>> = HashMap::new();
    for i in 0..moved.len() {
        orbits.entry(orbit_uf.find(i)).or_default().push(i);
    }

    let mut transp_uf = UnionFind::new(moved.len());
    let mut orbit_transps: HashMap<usize, Vec<(usize, usize)>> = HashMap::new();
    for p in &parsed {
        if p.len() == 2 && p[1].0 == p[0].1 && p[1].1 == p[0].0 {
            let (a, b) = (idx_of(p[0].0), idx_of(p[0].1));
            let root = orbit_uf.find(a);
            if orbit_uf.find(b) == root {
                transp_uf.union(a, b);
                orbit_transps.entry(root).or_default().push((a, b));
            }
        }
    }

    let mut factors = Vec::with_capacity(orbits.len());
    for (root, members) in orbits {
        if members.len() < 2 {
            continue;
        }
        let t0 = transp_uf.find(members[0]);
        let connected = members[1..].iter().all(|&i| transp_uf.find(i) == t0);
        if !connected {
            let ts = orbit_transps.get(&root)?;
            if !has_full_cycle_with_adj_transp(&parsed, &mut orbit_uf, &idx_of, root, &members, ts) {
                return None;
            }
        }
        let mut syms: Vec<SymAtom> = members.into_iter().map(|i| moved[i]).collect();
        syms.sort_unstable();
        let ty = syms[0];
        if syms[1..].iter().any(|m| !m.same_kind(ty)) {
            return None;
        }
        factors.push(syms);
    }
    factors.sort_by_key(|g| (g.len(), g[0]));
    Some(factors)
}

/// Decompose a generator list into a support-disjoint direct product
/// `H x prod_g Sym(K_g)` where:
/// - each connected generator co-movement component that generates a full
///   symmetric product `prod Sym(K_g)` contributes its full factors `K_g`,
/// - all remaining non-full components close under composition into a
///   kind-preserving bijective residual subgroup `H` with `2 <= |H| <= 64`
///   (`1 <= H.len() <= 63` non-identity elements), and
/// - `prod_g |K_g|! >= 6`.
///
/// Returns `(non_identity_H_perms, full_factors)` when both `H` and at least
/// one full factor are present, or `None` otherwise.
pub(super) fn decompose_semi_factorized(gens: &[Perm]) -> Option<(Vec<Perm>, Vec<Vec<SymAtom>>)> {
    let mut moved: Vec<SymAtom> = Vec::new();
    let mut parsed: Vec<(usize, Vec<(SymAtom, SymAtom)>)> = Vec::new();
    for (gi, p) in gens.iter().enumerate() {
        if p.is_empty() {
            continue;
        }
        let mut pairs = Vec::with_capacity(p.len());
        let mut imgs = HashSet::with_capacity(p.len());
        for (&k, v) in p {
            let img = SymAtom::from_any_value(v)?;
            if !k.same_kind(img) || !imgs.insert(img) {
                return None;
            }
            pairs.push((k, img));
            moved.push(k);
            moved.push(img);
        }
        if pairs.iter().any(|(_, img)| !p.contains_key(img)) {
            return None;
        }
        parsed.push((gi, pairs));
    }
    if parsed.is_empty() {
        return None;
    }
    moved.sort_unstable();
    moved.dedup();
    let idx_of = |s: SymAtom| moved.binary_search(&s).unwrap();

    // Atoms co-moved by the same generator belong to one connected support
    // component; distinct components have strictly disjoint supports and
    // therefore commute pointwise.
    let mut comp_uf = UnionFind::new(moved.len());
    for (_, pairs) in &parsed {
        let first = idx_of(pairs[0].0);
        for &(k, _) in &pairs[1..] {
            comp_uf.union(first, idx_of(k));
        }
    }
    let mut comp_gens: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &(gi, ref pairs) in &parsed {
        let root = comp_uf.find(idx_of(pairs[0].0));
        comp_gens.entry(root).or_default().push(gi);
    }

    let mut full_factors: Vec<Vec<SymAtom>> = Vec::new();
    let mut h_roots: HashSet<usize> = HashSet::new();
    for (root, gen_idxs) in comp_gens {
        let cg: Vec<Perm> = gen_idxs.iter().map(|&gi| gens[gi].clone()).collect();
        if let Some(fs) = recognize_disjoint_factors(&cg).filter(|fs| !fs.is_empty()) {
            full_factors.extend(fs);
        } else {
            h_roots.insert(root);
        }
    }
    if full_factors.is_empty() || h_roots.is_empty() {
        return None;
    }

    let factor_order = full_factors.iter().fold(1u128, |acc, f| (2..=f.len() as u128).fold(acc, |a, k| a.saturating_mul(k)));
    if factor_order < SEMI_MIN_FACTOR_ORDER {
        return None;
    }
    full_factors.sort_by_key(|g| (g.len(), g[0]));

    let h_gens: Vec<Perm> =
        parsed.iter().filter(|(_, pairs)| h_roots.contains(&comp_uf.find(idx_of(pairs[0].0)))).map(|&(gi, _)| gens[gi].clone()).collect();
    let h_perms = close_under_composition_bounded(&h_gens, SEMI_MAX_H_ORDER - 1)?;
    if h_perms.is_empty() {
        return None;
    }
    debug_assert!({
        let f_set: HashSet<SymAtom> = full_factors.iter().flatten().copied().collect();
        h_perms.iter().all(|p| p.keys().all(|k| !f_set.contains(k)))
    });
    Some((h_perms, full_factors))
}

fn has_full_cycle_with_adj_transp(
    parsed: &[Vec<(SymAtom, SymAtom)>],
    orbit_uf: &mut UnionFind,
    idx_of: &impl Fn(SymAtom) -> usize,
    root: usize,
    members: &[usize],
    transps: &[(usize, usize)],
) -> bool {
    let n = members.len();
    parsed.iter().any(|p| {
        if p.len() != n || orbit_uf.find(idx_of(p[0].0)) != root {
            return false;
        }
        let mut map: HashMap<usize, usize> = HashMap::with_capacity(n);
        for &(k, img) in p {
            let (ki, ii) = (idx_of(k), idx_of(img));
            if orbit_uf.find(ki) != root {
                return false;
            }
            map.insert(ki, ii);
        }
        let start = members[0];
        let mut cur = start;
        let mut steps = 0;
        while let Some(&next) = map.get(&cur) {
            cur = next;
            steps += 1;
            if cur == start || steps > n {
                break;
            }
        }
        cur == start && steps == n && transps.iter().any(|&(a, b)| map.get(&a) == Some(&b) || map.get(&b) == Some(&a))
    })
}

struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        Self { parent: (0..n).collect() }
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.parent[rb] = ra;
        }
    }
}

/// A disjoint product of full symmetric groups `prod_g Sym(K_g)`.
#[derive(Clone)]
pub(super) struct FactorizedGroup {
    pub(super) spec: Arc<FactorGroupSpec>,
    /// Exact group order `prod_g |K_g|!`, saturating at `u128::MAX`.
    pub(super) order: u128,
    /// Original presentation for exact TLC fallible-comparison walk order.
    fallback: FallbackOrder,
}

impl Deref for FactorizedGroup {
    type Target = FactorGroupSpec;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.spec
    }
}

impl FactorizedGroup {
    pub(super) fn new(raw_factors: Vec<Vec<SymAtom>>, fallback: FallbackOrder) -> EResult<FactorizedGroup> {
        // Factor ids are zero-based, but partition blocks also store the exclusive
        // end of each factor in a u16.
        if raw_factors.len() > usize::from(u16::MAX) + 1 {
            return Err(EvalError::new(format!("SYMMETRY has {} factors, exceeding the limit of 65536", raw_factors.len())));
        }
        if let Some(keys) = raw_factors.iter().find(|keys| keys.len() > usize::from(u16::MAX)) {
            return Err(EvalError::new(format!("SYMMETRY factor has {} model values, exceeding the limit of 65535", keys.len())));
        }
        let spec = Arc::new(FactorGroupSpec::from_factors(&raw_factors));
        let order = spec.order();
        Ok(FactorizedGroup { spec, order, fallback })
    }

    /// Encode a single `Perm` into this group's flat image table.
    pub(super) fn perm_to_img(&self, p: &Perm) -> Vec<u16> {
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

    pub(super) fn set_fallback(&mut self, fallback: FallbackOrder) {
        self.fallback = fallback;
    }

    /// Materialize all `order - 1` non-identity `Perm`s in exact mixed-radix
    /// lexicographical order matching `rank_of` (only called when `order <= 720`).
    pub(super) fn materialize_perms(&self) -> Vec<Perm> {
        debug_assert!(self.order <= MAX_MATERIALIZED_ORDER);
        let mut out = Vec::with_capacity(self.order.saturating_sub(1) as usize);
        for_each_non_identity_factor_img(self, |img| {
            let mut m = HashMap::new();
            for f in &self.factors {
                let slice = &img[f.offset..f.offset + f.keys.len()];
                for (k, &t) in slice.iter().enumerate() {
                    if t as usize != k {
                        m.insert(f.keys[k], f.values[t as usize].clone());
                    }
                }
            }
            out.push(m);
        });
        out
    }

    /// Mixed-radix Lehmer rank of a flat image table `img` minus 1 (`None` for
    /// identity), matching `materialize_perms()` index.
    pub(super) fn rank_of_img(&self, img: &[u16]) -> Option<usize> {
        debug_assert!(self.order <= MAX_MATERIALIZED_ORDER);
        let mut rank: usize = 0;
        for f in self.factors.iter().rev() {
            let n = f.keys.len();
            let mut fact = 1usize;
            for x in 2..=n {
                fact *= x;
            }
            rank = rank * fact + lehmer_rank(&img[f.offset..f.offset + n]);
        }
        rank.checked_sub(1)
    }

    /// Mixed-radix Lehmer rank of `part`'s canonical representative permutation
    /// minus 1 (`None` for the identity), matching `materialize_perms()` index.
    /// Computes one factor at a time so products with `total_keys > INLINE_KEYS`
    /// (e.g. nine disjoint pairs: order 512, 18 keys) never overflow fixed scratch.
    pub(super) fn rank_of(&self, part: &Partition) -> Option<usize> {
        debug_assert!(self.order <= MAX_MATERIALIZED_ORDER);
        let mut rank: usize = 0;
        let dom = part.dom();
        let tgt = part.tgt();
        // Order <= 720 implies every factor has length <= 6 (7! = 5040 > 720).
        let mut img = [0u16; 6];
        for f in self.factors.iter().rev() {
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

    /// Build a zero-allocation `ChosenPerm` for `self.total_keys <= INLINE_KEYS`,
    /// or heap-backed for larger groups.
    pub(super) fn to_chosen_perm(&self, part: &Partition) -> ChosenPerm<'_> {
        if self.total_keys <= INLINE_KEYS {
            let mut img = [0u16; INLINE_KEYS];
            part.fill_img_slice(self, &mut img);
            ChosenPerm::factor_inline(self, img)
        } else {
            let mut img = vec![0u16; self.total_keys];
            part.fill_img_slice(self, &mut img);
            ChosenPerm::factor_heap(self, img)
        }
    }

    /// Materialize a partition's winning representative permutation as a `FastPerm` (tests).
    #[cfg(test)]
    pub(super) fn to_fast_perm(&self, part: &Partition) -> FastPerm {
        let dom = part.dom();
        let tgt = part.tgt();
        let mut entries = Vec::new();
        for f in &self.factors {
            let off = f.offset;
            for pos in 0..f.keys.len() {
                let k = dom[off + pos] as usize;
                let t = tgt[off + pos] as usize;
                if k != t {
                    entries.push((f.keys[k].compact_key(), f.values[t].clone()));
                }
            }
        }
        FastPerm(entries)
    }

    /// Lazily visit every non-identity permutation in exact TLC normalized
    /// generator & `close_under_composition` order without capping at order 720.
    /// Stops early if `visit` returns `ControlFlow::Break(())` or once all
    /// `self.order - 1` non-identity permutations have been visited.
    pub(super) fn for_each_perm_tlc_order(&self, mut visit: impl FnMut(&[u16]) -> EResult<ControlFlow<()>>) -> EResult<()> {
        match &self.fallback {
            FallbackOrder::DisjointFull => {
                fn visit_round(
                    fg: &FactorizedGroup,
                    w: usize,
                    min_factor: usize,
                    img: &mut [u16],
                    visit: &mut impl FnMut(&[u16]) -> EResult<ControlFlow<()>>,
                ) -> EResult<ControlFlow<()>> {
                    if w == 0 {
                        return visit(img);
                    }
                    let k = fg.factors.len();
                    for g in min_factor..=(k - w) {
                        let f = &fg.factors[g];
                        let off = f.offset;
                        let n = f.keys.len();
                        for i in 0..n {
                            img[off + i] = i as u16;
                        }
                        while next_lex_perm(&mut img[off..off + n]) {
                            if visit_round(fg, w - 1, g + 1, img, visit)?.is_break() {
                                return Ok(ControlFlow::Break(()));
                            }
                        }
                        for i in 0..n {
                            img[off + i] = i as u16;
                        }
                    }
                    Ok(ControlFlow::Continue(()))
                }

                let mut img = self.identity_img();
                for w in 1..=self.factors.len() {
                    if visit_round(self, w, 0, &mut img, &mut visit)?.is_break() {
                        break;
                    }
                }
                Ok(())
            }
            FallbackOrder::OverlappingSets(sets) => {
                let id_img = self.identity_img();
                let target = self.order.saturating_sub(1);
                let mut perms: Vec<(u8, Vec<u16>)> = Vec::new();
                let mut left_set: Vec<Option<usize>> = Vec::new();
                let mut seen: HashSet<Vec<u16>> = HashSet::new();
                for (set_idx, s) in sets.iter().enumerate() {
                    let mapped: Vec<(usize, u16)> = s
                        .iter()
                        .map(|&m| {
                            let (g, ki) = self.lookup(m).expect("generator key in merged factor");
                            (self.factors[g].offset + ki, ki as u16)
                        })
                        .collect();
                    let mut p: Vec<u16> = (0..s.len() as u16).collect();
                    while next_lex_perm(&mut p) {
                        let mut img = id_img.clone();
                        for (idx, &t) in p.iter().enumerate() {
                            img[mapped[idx].0] = mapped[t as usize].1;
                        }
                        if img != id_img && seen.insert(img.clone()) {
                            if visit(&img)?.is_break() {
                                return Ok(());
                            }
                            perms.push((0, img));
                            left_set.push(Some(set_idx));
                            if perms.len() as u128 >= target {
                                return Ok(());
                            }
                        }
                    }
                }
                self.stream_bfs_closure_with_residual(self.order, id_img, perms, left_set, vec![seen], |_, _| 0, &mut |_, img| visit(img))
            }
            FallbackOrder::ExplicitGens(gens) => {
                self.stream_explicit_bfs_closure(self.order, 1, gens.iter().map(|g| (0u8, g.as_slice())), |_, _| 0, &mut |_, img| {
                    visit(img)
                })
            }
        }
    }

    /// Seed an explicit generator list `(h_idx, f_img)` and stream exact
    /// `close_under_composition` BFS rounds with residual multiplication `mul_h`.
    pub(super) fn stream_explicit_bfs_closure<'a>(
        &self,
        order: u128,
        h_order: usize,
        gens: impl IntoIterator<Item = (u8, &'a [u16])>,
        mul_h: impl FnMut(u8, u8) -> u8,
        visit: &mut impl FnMut(u8, &[u16]) -> EResult<ControlFlow<()>>,
    ) -> EResult<()> {
        let id_img = self.identity_img();
        let target = order.saturating_sub(1);
        let gens_iter = gens.into_iter();
        let (hint, _) = gens_iter.size_hint();
        let mut perms: Vec<(u8, Vec<u16>)> = Vec::with_capacity(hint);
        let mut seen_by_h: Vec<HashSet<Vec<u16>>> = (0..h_order.max(1)).map(|_| HashSet::new()).collect();
        for (h, img) in gens_iter {
            if (h != 0 || img != id_img.as_slice()) && seen_by_h[h as usize].insert(img.to_vec()) {
                if visit(h, img)?.is_break() {
                    return Ok(());
                }
                perms.push((h, img.to_vec()));
                if perms.len() as u128 >= target {
                    return Ok(());
                }
            }
        }
        self.stream_bfs_closure_with_residual(order, id_img, perms, Vec::new(), seen_by_h, mul_h, visit)
    }

    /// Stream the exact `close_under_composition` BFS rounds starting from
    /// already-visited generators `perms` (`(h_idx, f_img)` with `h_idx == 0`
    /// for pure factor groups), invoking `visit` as soon as each composed image
    /// is discovered and stopping immediately once all `order - 1` non-identity
    /// permutations are found or `visit` breaks.
    ///
    /// When generators come from closed `Sym(S_k)` subgroups (`left_set[idx] == Some(k)`),
    /// any composition `g_i * (g_k * tail)` with `left_set[i] == left_set[j] == Some(k)`
    /// collapses inside `Sym(S_k)` to an already-visited element of an earlier
    /// round and is skipped without changing the first-visit sequence.
    #[allow(clippy::too_many_arguments)]
    fn stream_bfs_closure_with_residual(
        &self,
        order: u128,
        id_img: Vec<u16>,
        mut perms: Vec<(u8, Vec<u16>)>,
        mut left_set: Vec<Option<usize>>,
        mut seen_by_h: Vec<HashSet<Vec<u16>>>,
        mut mul_h: impl FnMut(u8, u8) -> u8,
        visit: &mut impl FnMut(u8, &[u16]) -> EResult<ControlFlow<()>>,
    ) -> EResult<()> {
        let target = order.saturating_sub(1);
        if perms.len() as u128 >= target {
            return Ok(());
        }
        let generators = perms.len();
        let track_left_set = !left_set.is_empty();
        debug_assert!(!track_left_set || left_set.len() == perms.len());
        let mut start = 0usize;
        let mut composed = vec![0u16; self.total_keys];
        loop {
            let end = perms.len();
            for i in 0..generators {
                let si = if track_left_set { left_set[i] } else { None };
                for j in start..end {
                    if si.is_some() && si == left_set[j] {
                        continue;
                    }
                    #[cfg(test)]
                    BFS_COMPOSITIONS.with(|c| c.set(c.get() + 1));
                    let ch = mul_h(perms[i].0, perms[j].0);
                    let p = &perms[i].1;
                    let q = &perms[j].1;
                    for f in &self.factors {
                        let off = f.offset;
                        for k in 0..f.keys.len() {
                            composed[off + k] = p[off + q[off + k] as usize];
                        }
                    }
                    if (ch != 0 || composed != id_img) && !seen_by_h[ch as usize].contains(&composed) {
                        if visit(ch, &composed)?.is_break() {
                            return Ok(());
                        }
                        let next = composed.clone();
                        seen_by_h[ch as usize].insert(next.clone());
                        perms.push((ch, next));
                        if track_left_set {
                            left_set.push(si);
                        }
                        if perms.len() as u128 >= target {
                            return Ok(());
                        }
                    }
                }
            }
            if perms.len() == end {
                break;
            }
            start = end;
        }
        Ok(())
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static BFS_COMPOSITIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(super) fn lex_permutations(n: usize) -> Vec<Vec<u16>> {
    let mut cur: Vec<u16> = (0..n as u16).collect();
    let mut out = Vec::new();
    loop {
        out.push(cur.clone());
        if !next_lex_perm(&mut cur) {
            break;
        }
    }
    out
}

fn lehmer_rank(img: &[u16]) -> usize {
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

impl FactorLayout for FactorizedGroup {
    #[inline]
    fn total_keys(&self) -> usize {
        self.spec.total_keys()
    }

    #[inline]
    fn num_factors(&self) -> usize {
        self.spec.num_factors()
    }

    #[inline]
    fn factor_range(&self, g: usize) -> (usize, usize) {
        self.spec.factor_range(g)
    }
}
