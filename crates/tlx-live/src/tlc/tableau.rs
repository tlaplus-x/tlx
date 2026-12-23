use std::collections::VecDeque;

use tlx_base::disjoint_sets::DisjointSets;
use tlx_base::hash::{FxMap, FxSet, Interner};

use super::check_trie::{CheckBudget, LiveLimitError, TrieBuilder, MAX_CHECK_ROW_BYTES};
use super::formula::F;
use super::par_set::{par_bits_key_bytes, par_set_bytes, Id, ParBits, ParSet, NO_ID};
use crate::tableau::{AState, Automaton};

// ---------------------------------------------------------------------------
// TLC's particle tableau (Manna & Pnueli), `TBPar` and `TBGraph`.

/// An atom index that is never set: the literal of `FALSE` in `Automaton`.
const NEVER: u32 = u32::MAX;

/// Result of check-only particle closure: a base `ParSet`, zero or more
/// factored independent leaf `T::Even(b)` terms whose `2^m` combinations are
/// represented symbolically, and (when factored with successors enabled) the
/// single exact successor `imps` seed representing all `2^m` leaves.
struct FactoredPar {
    base: ParSet,
    indep_evens: Vec<Id>,
    factored_succ: Option<Vec<Id>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum T {
    Bool(bool),
    Lit { action: bool, atom: u32, pos: bool },
    And(Id, Id),
    Or(Id, Id),
    All(Id),
    Even(Id),
    Next(Id),
}

#[derive(Default)]
struct Arena {
    nodes: Interner<T, T>,
}

/// `(a, b, c)`: `a` holds iff `b` and `c` (alpha) / `b` or `c` (beta) do.
type Triple = (Id, Id, Id);

impl Arena {
    fn intern(&mut self, t: T) -> Id {
        self.nodes.intern(t)
    }

    fn collect_flat<'a>(conj: bool, xs: &'a [F], out: &mut Vec<&'a F>) {
        for x in xs {
            match x {
                F::And(ys) if conj => Self::collect_flat(true, ys, out),
                F::Or(ys) if !conj => Self::collect_flat(false, ys, out),
                _ => out.push(x),
            }
        }
    }

    fn binary_refs(&mut self, conj: bool, xs: &[&F]) -> Id {
        debug_assert!(!xs.is_empty(), "empty junction in tableau formula");
        if xs.len() == 1 {
            return self.binary(xs[0]);
        }
        let mid = xs.len() / 2;
        let l = self.binary_refs(conj, &xs[..mid]);
        let r = self.binary_refs(conj, &xs[mid..]);
        self.intern(if conj { T::And(l, r) } else { T::Or(l, r) })
    }

    /// TLC's `makeBinary`.
    fn binary(&mut self, f: &F) -> Id {
        match f {
            F::Bool(b) => self.intern(T::Bool(*b)),
            &F::Lit { action, atom, pos } => self.intern(T::Lit { action, atom, pos }),
            F::And(xs) | F::Or(xs) => {
                let conj = matches!(f, F::And(_));
                let mut flat = Vec::with_capacity(xs.len());
                Self::collect_flat(conj, xs, &mut flat);
                self.binary_refs(conj, &flat)
            }
            F::All(x) => {
                let b = self.binary(x);
                self.intern(T::All(b))
            }
            F::Even(x) => {
                let b = self.binary(x);
                self.intern(T::Even(b))
            }
        }
    }

    /// TLC's `makeBinary` over a pre-flattened conjunction row without cloning `F`.
    fn binary_conj_row(&mut self, row: &[&F]) -> Id {
        let mut flat = Vec::with_capacity(row.len());
        for &f in row {
            if let F::And(ys) = f {
                Self::collect_flat(true, ys, &mut flat);
            } else {
                flat.push(f);
            }
        }
        self.binary_refs(true, &flat)
    }

    /// Intern every `T::Next(ln)` reachable from `root` and freeze lookup
    /// tables so all subsequent particle closure operations run in `O(1)`
    /// without mutating the interner.
    fn prepare(mut self, root: Id) -> PreparedArena {
        let mut stack = vec![root];
        let mut visited = vec![false; self.nodes.len()];
        while let Some(ln) = stack.pop() {
            let idx = ln as usize;
            if idx < visited.len() && visited[idx] {
                continue;
            }
            if idx >= visited.len() {
                visited.resize(idx + 1, false);
            }
            visited[idx] = true;
            match self.nodes[idx] {
                T::Next(b) => stack.push(b),
                T::All(b) | T::Even(b) => {
                    let _ = self.intern(T::Next(ln));
                    stack.push(b);
                }
                T::And(a, b) | T::Or(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                T::Bool(_) | T::Lit { .. } => {}
            }
        }
        let nodes = self.nodes.into_values();
        let n = nodes.len();
        let mut next_of = vec![NO_ID; n];
        let mut opp_lit = vec![NO_ID; n];
        let mut lit_ids: FxMap<(bool, u32, bool), Id> = FxMap::default();
        for (i, t) in nodes.iter().enumerate() {
            let id = i as Id;
            match *t {
                T::Next(b) => next_of[b as usize] = id,
                T::Lit { action, atom, pos } => {
                    lit_ids.insert((action, atom, pos), id);
                    if let Some(&opp) = lit_ids.get(&(action, atom, !pos)) {
                        opp_lit[id as usize] = opp;
                        opp_lit[opp as usize] = id;
                    }
                }
                _ => {}
            }
        }
        PreparedArena { nodes, next_of, opp_lit }
    }
}

/// Immutable post-interning tableau arena with precomputed `O(1)` lookup
/// tables for `T::Next` and complementary literals.
struct PreparedArena {
    nodes: Vec<T>,
    next_of: Vec<Id>,
    opp_lit: Vec<Id>,
}

impl PreparedArena {
    #[inline]
    fn num_ids(&self) -> usize {
        self.nodes.len()
    }

    /// Compute alpha and beta triples over the positive closure of `terms`,
    /// preserving TLC's DFS traversal order with an `O(1)` bitset.
    fn closure_triples(&self, terms: &[Id]) -> (Vec<Triple>, Vec<Triple>) {
        let mut tps = terms.to_vec();
        let mut seen = ParBits::empty(self.num_ids());
        let mut alphas = Vec::new();
        let mut betas = Vec::new();
        while let Some(ln) = tps.pop() {
            if !seen.insert(ln) {
                continue;
            }
            match self.nodes[ln as usize] {
                T::Next(b) => tps.push(b),
                T::All(b) => {
                    alphas.push((ln, b, self.next_of[ln as usize]));
                    tps.push(b);
                }
                T::Even(b) => {
                    betas.push((ln, b, self.next_of[ln as usize]));
                    tps.push(b);
                }
                T::And(a, b) => {
                    alphas.push((ln, a, b));
                    tps.push(a);
                    tps.push(b);
                }
                T::Or(a, b) => {
                    betas.push((ln, a, b));
                    tps.push(a);
                    tps.push(b);
                }
                T::Bool(_) | T::Lit { .. } => {}
            }
        }
        (alphas, betas)
    }

    /// Close `par` under downward and upward alpha rules, invoking `on_fresh`
    /// before each fresh term push and returning `Ok(None)` immediately on
    /// local inconsistency.
    fn closure_alpha_with<E>(
        &self,
        mut par: ParSet,
        alphas: &[Triple],
        mut on_fresh: impl FnMut() -> Result<(), E>,
    ) -> Result<Option<ParSet>, E> {
        let mut i = 0;
        while i < par.ids.len() {
            let ln = par.ids[i];
            let kappa = match self.nodes[ln as usize] {
                T::All(b) => Some((b, self.next_of[ln as usize])),
                T::And(a, b) => Some((a, b)),
                _ => None,
            };
            if let Some((k1, k2)) = kappa {
                if !par.push_checked(k1, &self.opp_lit, &mut on_fresh)? || !par.push_checked(k2, &self.opp_lit, &mut on_fresh)? {
                    return Ok(None);
                }
            }
            i += 1;
        }
        loop {
            let mut done = true;
            for &(a, b, c) in alphas {
                if par.bits.contains(b) && par.bits.contains(c) && !par.bits.contains(a) {
                    if !par.push_checked(a, &self.opp_lit, &mut on_fresh)? {
                        return Ok(None);
                    }
                    done = false;
                }
            }
            if done {
                break;
            }
        }
        Ok(Some(par))
    }

    /// Close `par` under downward and upward alpha rules, returning `None`
    /// immediately on local inconsistency.
    fn closure_alpha(&self, par: ParSet, alphas: &[Triple]) -> Option<ParSet> {
        self.closure_alpha_with(par, alphas, || Ok::<(), std::convert::Infallible>(())).unwrap()
    }

    /// Allocate a seed [`ParSet`] after charging its byte footprint.
    fn budgeted_seed(&self, terms: &[Id], budget: &mut CheckBudget) -> Result<Option<ParSet>, LiveLimitError> {
        budget.charge_bytes(par_set_bytes(terms.len(), self.num_ids()))?;
        Ok(ParSet::from_ids(terms, self.num_ids(), &self.opp_lit))
    }

    /// Alpha-close `par`, charging each fresh term ID before pushing.
    fn closure_alpha_budgeted(&self, par: ParSet, alphas: &[Triple], budget: &mut CheckBudget) -> Result<Option<ParSet>, LiveLimitError> {
        self.closure_alpha_with(par, alphas, || budget.charge_bytes(std::mem::size_of::<Id>()))
    }

    /// Push `id` into `par`, charging its ID slot before mutating `par`.
    fn push_budgeted(&self, par: &mut ParSet, id: Id, budget: &mut CheckBudget) -> Result<bool, LiveLimitError> {
        par.push_checked(id, &self.opp_lit, || budget.charge_bytes(std::mem::size_of::<Id>()))
    }

    /// Clone `par` and push `id`, charging the cloned `ParSet` footprint before
    /// cloning. Returns `Ok(None)` without cloning on local inconsistency.
    fn clone_push_budgeted(&self, par: &ParSet, id: Id, budget: &mut CheckBudget) -> Result<Option<ParSet>, LiveLimitError> {
        let opp = self.opp_lit[id as usize];
        if opp != NO_ID && par.bits.contains(opp) {
            return Ok(None);
        }
        let extra = usize::from(!par.bits.contains(id));
        budget.charge_bytes(par_set_bytes(par.ids.len().saturating_add(extra), self.num_ids()))?;
        let mut cloned = par.clone();
        cloned.push(id, &self.opp_lit);
        Ok(Some(cloned))
    }

    fn first_unsplit_beta(&self, par: &ParSet) -> Option<(Id, Id)> {
        for &ln in &par.ids {
            let kappa = match self.nodes[ln as usize] {
                T::Even(b) => Some((b, self.next_of[ln as usize])),
                T::Or(a, b) => Some((a, b)),
                _ => None,
            };
            if let Some((k1, k2)) = kappa {
                if !par.bits.contains(k1) && !par.bits.contains(k2) {
                    return Some((k1, k2));
                }
            }
        }
        None
    }

    fn first_upward_beta(&self, par: &ParSet, betas: &[Triple]) -> Option<Id> {
        for &(a, b, c) in betas {
            if (par.bits.contains(b) || par.bits.contains(c)) && !par.bits.contains(a) {
                return Some(a);
            }
        }
        None
    }

    /// Full TLC `TBPar.particleClosure` for [`particle_tableau`].
    fn particle_closure(&self, terms: &[Id]) -> Vec<ParSet> {
        let Some(init) = ParSet::from_ids(terms, self.num_ids(), &self.opp_lit) else {
            return Vec::new();
        };
        let (alphas, betas) = self.closure_triples(terms);
        self.closure_exact(init, &alphas, &betas)
    }

    fn closure_exact(&self, par: ParSet, alphas: &[Triple], betas: &[Triple]) -> Vec<ParSet> {
        let Some(t1) = self.closure_alpha(par, alphas) else {
            return Vec::new();
        };
        if let Some((k1, k2)) = self.first_unsplit_beta(&t1) {
            let mut b1 = t1.clone();
            let ps1 = if b1.push(k1, &self.opp_lit) { self.closure_exact(b1, alphas, betas) } else { Vec::new() };
            let mut b2 = t1;
            let ps2 = if b2.push(k2, &self.opp_lit) { self.closure_exact(b2, alphas, betas) } else { Vec::new() };
            return merge_by_bits(ps1, ps2, |p| &p.bits);
        }
        if let Some(a) = self.first_upward_beta(&t1, betas) {
            let mut t = t1;
            if t.push(a, &self.opp_lit) {
                return self.closure_exact(t, alphas, betas);
            }
            return Vec::new();
        }
        vec![t1]
    }

    /// Build all reachable particles and successor lists of `TBGraph(root)`
    /// with `imps` seed memoization preserving exact TLC edge order.
    fn build_particles(&self, root: Id) -> (Vec<ParSet>, usize, Vec<Vec<u32>>) {
        let mut pars = self.particle_closure(&[root]);
        let init_cnt = pars.len();
        let mut index: FxMap<ParBits, usize> = FxMap::with_capacity_and_hasher(pars.len(), Default::default());
        for (idx, p) in pars.iter().enumerate() {
            index.entry(p.bits.clone()).or_insert(idx);
        }
        let mut imps_memo: FxMap<Vec<Id>, Vec<u32>> = FxMap::default();
        let mut nexts = Vec::with_capacity(pars.len());
        let mut i = 0;
        while i < pars.len() {
            let imps = self.next_imps(&pars[i].ids);
            let succ = if let Some(cached) = imps_memo.get(&imps) {
                cached.clone()
            } else {
                let mut succ = Vec::new();
                for par in self.particle_closure(&imps) {
                    let j = match index.get(&par.bits) {
                        Some(&j) => j,
                        None => {
                            let j = pars.len();
                            index.insert(par.bits.clone(), j);
                            pars.push(par);
                            j
                        }
                    };
                    succ.push(j as u32);
                }
                imps_memo.insert(imps, succ.clone());
                succ
            };
            nexts.push(succ);
            i += 1;
        }
        (pars, init_cnt, nexts)
    }

    fn next_imps(&self, ids: &[Id]) -> Vec<Id> {
        ids.iter()
            .filter_map(|&x| match self.nodes[x as usize] {
                T::Next(b) => Some(b),
                _ => None,
            })
            .collect()
    }

    /// Collect all unsplit `T::Even(leaf)` terms in `par` when every unsplit
    /// beta in `par` is a leaf `T::Even`, there is no pending upward beta, and
    /// neither their bodies nor `extra_evens`' bodies can trigger an absent
    /// alpha or beta triple. Returns `None` otherwise.
    fn indep_evens_only(&self, par: &ParSet, extra_evens: &[Id], alphas: &[Triple], betas: &[Triple]) -> Option<Vec<Id>> {
        let mut evens = Vec::new();
        let mut bodies = ParBits::empty(self.num_ids());
        for &e in extra_evens {
            let T::Even(b) = self.nodes[e as usize] else { unreachable!() };
            bodies.insert(b);
        }
        for &ln in &par.ids {
            match self.nodes[ln as usize] {
                T::Or(a, b) if !par.bits.contains(a) && !par.bits.contains(b) => return None,
                T::Even(b) if !par.bits.contains(b) && !par.bits.contains(self.next_of[ln as usize]) => {
                    if !matches!(self.nodes[b as usize], T::Lit { .. } | T::Bool(_)) {
                        return None;
                    }
                    evens.push(ln);
                    bodies.insert(b);
                }
                _ => {}
            }
        }
        for &(a, b, c) in alphas {
            if !par.bits.contains(a) && (bodies.contains(b) || bodies.contains(c)) {
                return None;
            }
        }
        for &(a, b, c) in betas {
            if par.bits.contains(a) {
                continue;
            }
            if par.bits.contains(b) || par.bits.contains(c) || bodies.contains(b) || bodies.contains(c) {
                return None;
            }
        }
        Some(evens)
    }

    /// Decide whether `>= 2` independent leaf `T::Even` terms at `t1` can be
    /// factored symbolically while preserving exact `TBGraph` first-discovered
    /// guards across successor `imps`.
    ///
    /// Returns `Some((evens, factored_succ))`:
    /// - When `!include_successors`, no successor `imps` are explored so
    ///   factoring always preserves exact initial-particle semantics.
    /// - When `include_successors`:
    ///   - If `base_imps` is locally inconsistent under alpha closure, every
    ///     `base_imps U S` is inconsistent too (`factored_succ = None`).
    ///   - If `alpha_par(base_imps)` + `evens` has no non-independent betas or
    ///     upward interactions (e.g. `wide_prop`, `bin_k`), every `base_imps U S`
    ///     shares the same prefix and collapses to one seed `base_imps U unentailed`.
    ///   - If `base_imps` has a non-independent beta (e.g. `All(A \/ []B)`),
    ///     factoring is exact iff every `b_j` is mutually consistent with `t1`
    ///     and all other `b_k` (so `t1`'s first particle yields `base_imps`
    ///     alone) AND every `e_j` is already entailed by `alpha_par(base_imps)`
    ///     (so every `base_imps U S` has the identical `ParBits` closure and
    ///     adds zero new `TBGraph` nodes -> single seed `base_imps`).
    ///   - Otherwise returns `None` so exact beta splitting runs.
    fn try_factor_leaf(
        &self,
        t1: &ParSet,
        alphas: &[Triple],
        betas: &[Triple],
        include_successors: bool,
    ) -> Option<(Vec<Id>, Option<Vec<Id>>)> {
        let evens = self.indep_evens_only(t1, &[], alphas, betas).filter(|e| e.len() >= 2)?;
        if !include_successors {
            return Some((evens, None));
        }
        let base_imps = self.next_imps(&t1.ids);
        let Some(init) = ParSet::from_ids(&base_imps, self.num_ids(), &self.opp_lit) else {
            return Some((evens, None));
        };
        let (next_alphas, next_betas) = self.closure_triples(&base_imps);
        let Some(alpha_par) = self.closure_alpha(init, &next_alphas) else {
            return Some((evens, None));
        };

        if self.indep_evens_only(&alpha_par, &evens, &next_alphas, &next_betas).is_some() {
            let mut combined = base_imps;
            for &e in &evens {
                if !alpha_par.bits.contains(e) {
                    combined.push(e);
                }
            }
            return Some((evens, Some(combined)));
        }

        // Non-independent successor beta: only factor when `base_imps` alone is
        // guaranteed to be emitted first (`all_consistent`) and already entails
        // every `e in evens`, so no `base_imps U S` can create a new particle.
        let mut bodies = ParBits::empty(self.num_ids());
        for &e in &evens {
            let T::Even(b) = self.nodes[e as usize] else { unreachable!() };
            let opp = self.opp_lit[b as usize];
            if opp != NO_ID && (t1.bits.contains(opp) || bodies.contains(opp)) {
                return None;
            }
            bodies.insert(b);
        }
        if evens.iter().all(|&e| alpha_par.bits.contains(e)) {
            return Some((evens, Some(base_imps)));
        }
        None
    }

    /// Whether factored particle `sup` covers `sub` (either identical `base.bits`,
    /// or `sub` is a concrete / partially-split expansion of `sup`'s `indep_evens`).
    fn factored_covers(&self, sup: &FactoredPar, sub: &FactoredPar) -> bool {
        if sup.base.bits == sub.base.bits {
            return true;
        }
        if sup.indep_evens.is_empty() || sub.indep_evens.len() >= sup.indep_evens.len() {
            return false;
        }
        if !sup.base.bits.is_subset_of(&sub.base.bits) {
            return false;
        }
        let expected_diff = sup.indep_evens.len() - sub.indep_evens.len();
        if sub.base.bits.diff_count(&sup.base.bits) != expected_diff {
            return false;
        }
        let mut matched = 0usize;
        for &e in &sup.indep_evens {
            let T::Even(b) = self.nodes[e as usize] else { unreachable!() };
            let has_b = sub.base.bits.contains(b);
            let has_n = sub.base.bits.contains(self.next_of[e as usize]);
            if has_b && has_n {
                return false;
            }
            if has_b || has_n {
                matched += 1;
            }
        }
        matched == expected_diff
    }

    fn merge_factored(
        &self,
        ps1: Vec<FactoredPar>,
        ps2: Vec<FactoredPar>,
        budget: &mut CheckBudget,
    ) -> Result<Vec<FactoredPar>, LiveLimitError> {
        if ps1.len().saturating_add(ps2.len()) > budget.max_closure_pars {
            return Err(LiveLimitError);
        }
        let has_factored_ps2 = ps2.iter().any(|q| !q.indep_evens.is_empty());
        if !has_factored_ps2 {
            if ps1.len().saturating_mul(ps2.len()) > 64 {
                budget.charge_bytes(ps2.len().saturating_mul(std::mem::size_of::<&ParBits>()))?;
            }
            return Ok(merge_by_bits(ps1, ps2, |p| &p.base.bits));
        }
        let ps2_exact: FxSet<&ParBits> = if ps1.len().saturating_mul(ps2.len()) > 64 {
            budget.charge_bytes(ps2.len().saturating_mul(std::mem::size_of::<&ParBits>()))?;
            ps2.iter().map(|q| &q.base.bits).collect()
        } else {
            FxSet::default()
        };
        let mut res: Vec<FactoredPar> = ps1
            .into_iter()
            .filter(|p| {
                if !ps2_exact.is_empty() && ps2_exact.contains(&p.base.bits) {
                    return false;
                }
                !ps2.iter().any(|q| self.factored_covers(q, p))
            })
            .collect();
        res.extend(ps2);
        Ok(res)
    }

    fn particle_closure_factored(
        &self,
        terms: &[Id],
        include_successors: bool,
        budget: &mut CheckBudget,
    ) -> Result<Vec<FactoredPar>, LiveLimitError> {
        let Some(init) = self.budgeted_seed(terms, budget)? else {
            return Ok(Vec::new());
        };
        let (alphas, betas) = self.closure_triples(terms);
        self.closure_factored(init, &alphas, &betas, include_successors, budget)
    }

    fn closure_factored(
        &self,
        par: ParSet,
        alphas: &[Triple],
        betas: &[Triple],
        include_successors: bool,
        budget: &mut CheckBudget,
    ) -> Result<Vec<FactoredPar>, LiveLimitError> {
        budget.step()?;
        let Some(t1) = self.closure_alpha_budgeted(par, alphas, budget)? else {
            return Ok(Vec::new());
        };
        if let Some((evens, factored_succ)) = self.try_factor_leaf(&t1, alphas, betas, include_successors) {
            return Ok(vec![FactoredPar { base: t1, indep_evens: evens, factored_succ }]);
        }
        if let Some((k1, k2)) = self.first_unsplit_beta(&t1) {
            let ps1 = if let Some(b1) = self.clone_push_budgeted(&t1, k1, budget)? {
                self.closure_factored(b1, alphas, betas, include_successors, budget)?
            } else {
                Vec::new()
            };
            let mut b2 = t1;
            let ps2 = if self.push_budgeted(&mut b2, k2, budget)? {
                self.closure_factored(b2, alphas, betas, include_successors, budget)?
            } else {
                Vec::new()
            };
            return self.merge_factored(ps1, ps2, budget);
        }
        if let Some(a) = self.first_upward_beta(&t1, betas) {
            let mut t = t1;
            if self.push_budgeted(&mut t, a, budget)? {
                return self.closure_factored(t, alphas, betas, include_successors, budget);
            }
            return Ok(Vec::new());
        }
        Ok(vec![FactoredPar { base: t1, indep_evens: Vec::new(), factored_succ: None }])
    }

    /// Collect exact ordered state-predicate checks (into `trie`, rooted under
    /// `parent_node`) and reachable action atoms (into `actions`) for `root`.
    fn collect_checks_under(
        &self,
        root: Id,
        mode: CheckMode,
        parent_node: u32,
        trie: &mut TrieBuilder,
        mut actions: Option<&mut FxSet<u32>>,
        budget: &mut CheckBudget,
    ) -> Result<(), LiveLimitError> {
        let arena_bytes = self.num_ids().saturating_mul(std::mem::size_of::<T>() + 2 * std::mem::size_of::<Id>());
        budget.charge_bytes(arena_bytes)?;

        let include_successors = mode != CheckMode::InitialOnly;
        let mut queue: VecDeque<Vec<Id>> = VecDeque::new();
        let mut seen_imps: FxSet<ParBits> = FxSet::default();
        let mut seen_pars: FxSet<ParBits> = FxSet::default();
        let mut seen_factored: Vec<FactoredPar> = Vec::new();
        let mut prefix_buf: Vec<(u32, bool)> = Vec::new();

        if mode == CheckMode::SuccessorsOnly {
            let init_pars = self.particle_closure_factored(&[root], true, budget)?;
            for fp in init_pars {
                let succ_seed = if fp.indep_evens.is_empty() { Some(self.next_imps(&fp.base.ids)) } else { fp.factored_succ };
                if let Some(succ_seed) = succ_seed {
                    let bits = ParBits::from_ids(&succ_seed, self.num_ids());
                    if seen_imps.insert(bits) {
                        if seen_imps.len() > budget.max_imps {
                            return Err(LiveLimitError);
                        }
                        budget.charge_bytes(par_set_bytes(succ_seed.len(), self.num_ids()))?;
                        queue.push_back(succ_seed);
                    }
                }
            }
        } else {
            let root_seed = vec![root];
            budget.charge_bytes(par_set_bytes(1, self.num_ids()))?;
            seen_imps.insert(ParBits::from_ids(&root_seed, self.num_ids()));
            queue.push_back(root_seed);
        }

        while let Some(seed) = queue.pop_front() {
            let pars = self.particle_closure_factored(&seed, include_successors, budget)?;
            for fp in pars {
                if seen_pars.contains(&fp.base.bits) || seen_factored.iter().any(|prev| self.factored_covers(prev, &fp)) {
                    continue;
                }
                budget.charge_bytes(par_bits_key_bytes(self.num_ids()))?;
                seen_pars.insert(fp.base.bits.clone());
                self.emit_factored_checks(&fp, parent_node, trie, actions.as_deref_mut(), &mut prefix_buf)?;

                let succ_seed = if include_successors {
                    if fp.indep_evens.is_empty() {
                        Some(self.next_imps(&fp.base.ids))
                    } else {
                        fp.factored_succ.clone()
                    }
                } else {
                    None
                };
                if !fp.indep_evens.is_empty() {
                    budget.charge_bytes(par_set_bytes(fp.base.ids.len(), self.num_ids()))?;
                    seen_factored.push(fp);
                }
                if let Some(succ_seed) = succ_seed {
                    let bits = ParBits::from_ids(&succ_seed, self.num_ids());
                    if seen_imps.insert(bits) {
                        if seen_imps.len() > budget.max_imps {
                            return Err(LiveLimitError);
                        }
                        budget.charge_bytes(par_set_bytes(succ_seed.len(), self.num_ids()))?;
                        queue.push_back(succ_seed);
                    }
                }
            }
            if mode == CheckMode::InitialOnly {
                break;
            }
        }
        Ok(())
    }

    /// Return whether `root` has an initial empty-literal, `FALSE`-free particle
    /// (`!need_cycle`) or an infinite path of such particles starting from an
    /// initial one (`need_cycle`), pruning any branch on its first literal or
    /// `FALSE`.
    fn has_empty_path(&self, root: Id, need_cycle: bool, budget: &mut CheckBudget) -> Result<bool, LiveLimitError> {
        let mut pars = self.empty_closure(&[root], budget)?;
        let init_cnt = pars.len();
        if init_cnt == 0 {
            return Ok(false);
        }
        if !need_cycle {
            return Ok(true);
        }
        let key_bytes = par_bits_key_bytes(self.num_ids()).saturating_add(std::mem::size_of::<usize>());
        budget.charge_bytes(init_cnt.saturating_mul(key_bytes))?;
        let mut index: FxMap<ParBits, usize> = FxMap::with_capacity_and_hasher(init_cnt, Default::default());
        for (idx, p) in pars.iter().enumerate() {
            index.entry(p.bits.clone()).or_insert(idx);
        }
        let mut nexts: Vec<Vec<usize>> = Vec::with_capacity(init_cnt);
        let mut i = 0;
        while i < pars.len() {
            let imps = self.next_imps(&pars[i].ids);
            let mut succ = Vec::new();
            for par in self.empty_closure(&imps, budget)? {
                let j = match index.get(&par.bits) {
                    Some(&j) => j,
                    None => {
                        if pars.len() >= budget.max_imps {
                            return Err(LiveLimitError);
                        }
                        let j = pars.len();
                        budget.charge_bytes(par_set_bytes(par.ids.len(), self.num_ids()).saturating_add(key_bytes))?;
                        index.insert(par.bits.clone(), j);
                        pars.push(par);
                        j
                    }
                };
                budget.charge_bytes(std::mem::size_of::<usize>())?;
                succ.push(j);
            }
            nexts.push(succ);
            i += 1;
        }
        // Standard iterative 3-color DFS from `0..init_cnt` for any cycle.
        let mut color = vec![0u8; pars.len()];
        for start in 0..init_cnt {
            if color[start] != 0 {
                continue;
            }
            let mut stack = vec![(start, 0usize)];
            color[start] = 1;
            while let Some((u, edge_i)) = stack.last_mut() {
                if *edge_i < nexts[*u].len() {
                    let v = nexts[*u][*edge_i];
                    *edge_i += 1;
                    if color[v] == 1 {
                        return Ok(true);
                    }
                    if color[v] == 0 {
                        color[v] = 1;
                        stack.push((v, 0));
                    }
                } else {
                    color[*u] = 2;
                    stack.pop();
                }
            }
        }
        Ok(false)
    }

    fn is_lit_or_false(&self, id: Id) -> bool {
        matches!(self.nodes[id as usize], T::Lit { .. } | T::Bool(false))
    }

    fn empty_closure(&self, terms: &[Id], budget: &mut CheckBudget) -> Result<Vec<ParSet>, LiveLimitError> {
        if terms.iter().any(|&id| self.is_lit_or_false(id)) {
            return Ok(Vec::new());
        }
        let Some(init) = self.budgeted_seed(terms, budget)? else {
            return Ok(Vec::new());
        };
        let (alphas, betas) = self.closure_triples(terms);
        self.empty_closure_rec(init, &alphas, &betas, budget)
    }

    fn empty_closure_rec(
        &self,
        par: ParSet,
        alphas: &[Triple],
        betas: &[Triple],
        budget: &mut CheckBudget,
    ) -> Result<Vec<ParSet>, LiveLimitError> {
        budget.step()?;
        let Some(t1) = self.closure_alpha_budgeted(par, alphas, budget)? else {
            return Ok(Vec::new());
        };
        if t1.ids.iter().any(|&id| self.is_lit_or_false(id)) {
            return Ok(Vec::new());
        }
        if let Some((k1, k2)) = self.first_unsplit_beta(&t1) {
            let ps1 = if !self.is_lit_or_false(k1) {
                if let Some(b1) = self.clone_push_budgeted(&t1, k1, budget)? {
                    self.empty_closure_rec(b1, alphas, betas, budget)?
                } else {
                    Vec::new()
                }
            } else {
                Vec::new()
            };
            let ps2 = if !self.is_lit_or_false(k2) {
                let mut b2 = t1;
                if self.push_budgeted(&mut b2, k2, budget)? {
                    self.empty_closure_rec(b2, alphas, betas, budget)?
                } else {
                    Vec::new()
                }
            } else {
                Vec::new()
            };
            if ps1.len().saturating_add(ps2.len()) > budget.max_closure_pars {
                return Err(LiveLimitError);
            }
            return Ok(merge_by_bits(ps1, ps2, |p| &p.bits));
        }
        if let Some(a) = self.first_upward_beta(&t1, betas) {
            if self.is_lit_or_false(a) {
                return Ok(Vec::new());
            }
            let mut t = t1;
            if self.push_budgeted(&mut t, a, budget)? {
                return self.empty_closure_rec(t, alphas, betas, budget);
            }
            return Ok(Vec::new());
        }
        Ok(vec![t1])
    }

    fn emit_factored_checks(
        &self,
        fp: &FactoredPar,
        parent_node: u32,
        trie: &mut TrieBuilder,
        mut actions: Option<&mut FxSet<u32>>,
        prefix_buf: &mut Vec<(u32, bool)>,
    ) -> Result<(), LiveLimitError> {
        prefix_buf.clear();
        let mut has_false = false;
        for &x in &fp.base.ids {
            match self.nodes[x as usize] {
                T::Bool(false) => {
                    has_false = true;
                    break;
                }
                T::Lit { action: false, atom, pos } => prefix_buf.push((atom, pos)),
                _ => {}
            }
        }
        let prefix_node = trie.insert_path_under(parent_node, prefix_buf)?;
        if has_false {
            return Ok(());
        }
        if let Some(acts) = actions.as_deref_mut() {
            for &x in &fp.base.ids {
                if let T::Lit { action: true, atom, .. } = self.nodes[x as usize] {
                    acts.insert(atom);
                }
            }
        }
        for &e in &fp.indep_evens {
            let T::Even(b) = self.nodes[e as usize] else { unreachable!() };
            let opp = self.opp_lit[b as usize];
            if opp != NO_ID && fp.base.bits.contains(opp) {
                continue;
            }
            match self.nodes[b as usize] {
                T::Lit { action: false, atom, pos } => {
                    trie.insert_edge(prefix_node, atom, pos)?;
                }
                T::Lit { action: true, atom, .. } => {
                    if let Some(acts) = actions.as_deref_mut() {
                        acts.insert(atom);
                    }
                }
                T::Bool(_) => {}
                _ => unreachable!("non-leaf body in factored Even"),
            }
        }
        Ok(())
    }

    /// The promises (`<>` subformulas) of `f`, in TLC's order.
    fn promises(&self, f: Id, out: &mut Vec<Id>) {
        match self.nodes[f as usize] {
            T::Even(b) => {
                if !out.contains(&f) {
                    out.push(f);
                }
                self.promises(b, out);
            }
            T::And(a, b) | T::Or(a, b) => {
                self.promises(a, out);
                self.promises(b, out);
            }
            T::All(b) | T::Next(b) => self.promises(b, out),
            T::Bool(_) | T::Lit { .. } => {}
        }
    }
}

fn merge_by_bits<T>(ps1: Vec<T>, ps2: Vec<T>, bits: impl Fn(&T) -> &ParBits) -> Vec<T> {
    let mut res: Vec<T> = if ps1.len().saturating_mul(ps2.len()) > 64 {
        let ps2_keys: FxSet<&ParBits> = ps2.iter().map(&bits).collect();
        ps1.into_iter().filter(|p| !ps2_keys.contains(bits(p))).collect()
    } else {
        ps1.into_iter().filter(|p| !ps2.iter().any(|q| bits(p) == bits(q))).collect()
    };
    res.extend(ps2);
    res
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CheckMode {
    InitialOnly,
    AllReachable,
    SuccessorsOnly,
}

/// Whether `f` is a shallow pure-alpha term whose step-0 and steady step-`>= 1`
/// literals are all emitted during the first FIFO scan of `closure_alpha`
/// (before any `beta_imps` term can emit a literal). Nested `All(And(..))` or
/// `All(All(..))` are intentionally excluded because their inner literals are
/// pushed after `beta_imps` literals in BFS alpha closure.
fn is_shallow_alpha(f: &F) -> bool {
    match f {
        F::Bool(_) | F::Lit { .. } => true,
        F::All(x) => matches!(&**x, F::Lit { .. } | F::Bool(_)),
        F::And(xs) => xs.iter().all(is_shallow_alpha),
        F::Or(_) | F::Even(_) => false,
    }
}

fn collect_symbols(f: &F, out: &mut FxSet<(u8, u32)>) {
    match f {
        F::Bool(b) => {
            out.insert((0, u32::from(*b)));
        }
        &F::Lit { action, atom, .. } => {
            out.insert((if action { 2 } else { 1 }, atom));
        }
        F::And(xs) | F::Or(xs) => xs.iter().for_each(|x| collect_symbols(x, out)),
        F::All(x) | F::Even(x) => collect_symbols(x, out),
    }
}

fn extract_alpha_state(ar: &PreparedArena, par: &ParSet) -> (Vec<(u32, bool)>, bool, Vec<u32>) {
    let mut prefix = Vec::new();
    let mut has_false = false;
    for &x in &par.ids {
        match ar.nodes[x as usize] {
            T::Bool(false) => {
                has_false = true;
                break;
            }
            T::Lit { action: false, atom, pos } => prefix.push((atom, pos)),
            _ => {}
        }
    }
    let mut acts = Vec::new();
    if !has_false {
        for &x in &par.ids {
            if let T::Lit { action: true, atom, .. } = ar.nodes[x as usize] {
                acts.push(atom);
            }
        }
    }
    (prefix, has_false, acts)
}

/// Factor a conjunction (directly at `row`, or directly under a single outer
/// `F::Even(...)`) into a pure-alpha prefix `B` plus `>= 2` pairwise
/// symbol-disjoint temporal components `C_0..C_{r-1}` each having an
/// empty-literal `FALSE`-free path (infinite cycle when `include_successors`).
///
/// Because `B` has a deterministic <= 2-state alpha chain `(b_0, b_1)` and every
/// `C_j` can stay on its empty-check path at every step `d >= 0` while `C_i`
/// visits any reachable particle `p_i`, the product tableau's `StateCheckTrie`
/// and reachable action atoms decompose cleanly into the *sum* of components
/// rooted under `b_0` (step 0) and `b_1` (steps `d >= 1`).
fn try_collect_factored_components(
    row: &[&F],
    include_successors: bool,
    trie: &mut TrieBuilder,
    mut actions: Option<&mut FxSet<u32>>,
    budget: &mut CheckBudget,
) -> Result<bool, LiveLimitError> {
    let mut flat = Vec::with_capacity(row.len());
    let source = if row.len() == 1 {
        if let F::Even(inner) = row[0] {
            std::slice::from_ref(&**inner)
        } else {
            &[]
        }
    } else {
        &[]
    };
    if !source.is_empty() {
        Arena::collect_flat(true, source, &mut flat);
    } else {
        for &f in row {
            if let F::And(ys) = f {
                Arena::collect_flat(true, ys, &mut flat);
            } else {
                flat.push(f);
            }
        }
    }
    let mut pure_alpha: Vec<&F> = Vec::new();
    let mut components: Vec<&F> = Vec::new();
    for &f in &flat {
        if is_shallow_alpha(f) {
            pure_alpha.push(f);
        } else {
            components.push(f);
        }
    }
    if components.len() < 2 {
        return Ok(false);
    }

    // Require strict symbol disjointness (atoms + Bool constants) between every
    // component and both `pure_alpha` and every sibling component.
    let mut seen_syms = FxSet::default();
    for &f in &pure_alpha {
        collect_symbols(f, &mut seen_syms);
    }
    let mut comp_syms = FxSet::default();
    for &c in &components {
        comp_syms.clear();
        collect_symbols(c, &mut comp_syms);
        if comp_syms.iter().any(|s| seen_syms.contains(s)) {
            return Ok(false);
        }
        seen_syms.extend(comp_syms.iter().copied());
    }

    // Verify every component has an empty-literal `FALSE`-free path before
    // mutating `trie` or `actions`.
    let mut prepared_comps = Vec::with_capacity(components.len());
    for &c in &components {
        let mut ar = Arena::default();
        let root = ar.binary(c);
        let prepared = ar.prepare(root);
        if !prepared.has_empty_path(root, include_successors, budget)? {
            return Ok(false);
        }
        prepared_comps.push((prepared, root));
    }

    // Evaluate `pure_alpha`'s step-0 (`b_0`) and steady step-`>= 1` (`b_1`)
    // prefixes on the original un-rebalanced binary conjunction tree `flat` so
    // BFS alpha expansion preserves exact `TBGraph` literal order. Because
    // every component passed `has_empty_path`, its alpha-closure chain emits
    // zero literals/`FALSE`, and because every `All` in `pure_alpha` has a
    // direct leaf body (`is_shallow_alpha`), every step-`>= 1` literal of
    // `pure_alpha` is emitted during the initial scan of `alpha_imps`, strictly
    // before any `beta_imps` term from any component.
    let (prefix_0, has_false_0, acts_0, prefix_1, has_false_1, acts_1) = if pure_alpha.is_empty() {
        (Vec::new(), false, Vec::new(), Vec::new(), false, Vec::new())
    } else {
        let mut full_ar = Arena::default();
        let full_root = full_ar.binary_refs(true, &flat);
        let prepared_full = full_ar.prepare(full_root);
        let Some(init_0) = ParSet::from_ids(&[full_root], prepared_full.num_ids(), &prepared_full.opp_lit) else {
            return Ok(true);
        };
        let (alphas_0, _) = prepared_full.closure_triples(&[full_root]);
        let Some(b_0) = prepared_full.closure_alpha(init_0, &alphas_0) else {
            return Ok(true);
        };
        let (p0, hf0, a0) = extract_alpha_state(&prepared_full, &b_0);
        let imps_0 = prepared_full.next_imps(&b_0.ids);
        let init_1 =
            ParSet::from_ids(&imps_0, prepared_full.num_ids(), &prepared_full.opp_lit).expect("subset of consistent alpha closure");
        let (alphas_1, _) = prepared_full.closure_triples(&imps_0);
        let b_1 = prepared_full.closure_alpha(init_1, &alphas_1).expect("subset of consistent alpha closure");
        let (p1, hf1, a1) = extract_alpha_state(&prepared_full, &b_1);
        (p0, hf0, a0, p1, hf1, a1)
    };

    let node_0 = trie.insert_path_under(NO_ID, &prefix_0)?;
    if !has_false_0 {
        if let Some(acts) = actions.as_deref_mut() {
            acts.extend(acts_0);
        }
        if include_successors && !has_false_1 && prefix_0 == prefix_1 {
            if let Some(acts) = actions.as_deref_mut() {
                acts.extend(acts_1);
            }
            for (comp, root) in &prepared_comps {
                comp.collect_checks_under(*root, CheckMode::AllReachable, node_0, trie, actions.as_deref_mut(), budget)?;
            }
            return Ok(true);
        }
        for (comp, root) in &prepared_comps {
            comp.collect_checks_under(*root, CheckMode::InitialOnly, node_0, trie, actions.as_deref_mut(), budget)?;
        }
    }
    if include_successors {
        let node_1 = trie.insert_path_under(NO_ID, &prefix_1)?;
        if !has_false_1 {
            if let Some(acts) = actions.as_deref_mut() {
                acts.extend(acts_1);
            }
            for (comp, root) in &prepared_comps {
                comp.collect_checks_under(*root, CheckMode::SuccessorsOnly, node_1, trie, actions.as_deref_mut(), budget)?;
            }
        }
    }
    Ok(true)
}

/// Collect ordered state-predicate checks for the initial tableau particles of
/// conjunction row `row` into `trie`.
pub(super) fn collect_initial_row_checks(row: &[&F], trie: &mut TrieBuilder, budget: &mut CheckBudget) -> Result<(), LiveLimitError> {
    budget.reset_row_bytes(MAX_CHECK_ROW_BYTES);
    if try_collect_factored_components(row, false, trie, None, budget)? {
        return Ok(());
    }
    let mut ar = Arena::default();
    let root = ar.binary_conj_row(row);
    let prepared = ar.prepare(root);
    prepared.collect_checks_under(root, CheckMode::InitialOnly, NO_ID, trie, None, budget)
}

/// Collect exact ordered state-predicate checks (into `trie`) and reachable
/// action atoms (into `actions`) across every reachable static `TBGraph`
/// particle of conjunction tableau row `row`.
pub(super) fn collect_row_checks(
    row: &[&F],
    trie: &mut TrieBuilder,
    actions: &mut FxSet<u32>,
    budget: &mut CheckBudget,
) -> Result<(), LiveLimitError> {
    budget.reset_row_bytes(MAX_CHECK_ROW_BYTES);
    if try_collect_factored_components(row, true, trie, Some(actions), budget)? {
        return Ok(());
    }
    let mut ar = Arena::default();
    let root = ar.binary_conj_row(row);
    let prepared = ar.prepare(root);
    prepared.collect_checks_under(root, CheckMode::AllReachable, NO_ID, trie, Some(actions), budget)
}

/// Whether `f` can structurally avoid carrying a sticky `T::All` obligation
/// into every reachable particle (`false` guarantees `particle_tableau` has no
/// accepting sink).
fn may_have_accepting_sink(f: &F) -> bool {
    match f {
        F::Bool(_) | F::Lit { .. } => true,
        F::All(_) => false,
        F::Even(x) => may_have_accepting_sink(x),
        F::And(xs) => xs.iter().all(may_have_accepting_sink),
        F::Or(xs) => xs.is_empty() || xs.iter().any(may_have_accepting_sink),
    }
}

/// Whether `particle_tableau(&row_to_formula(row))` contains an accepting sink
/// (a reachable empty particle `[] -> []`), decided without materializing the
/// full exponential particle graph on wide or sticky conjunctions.
pub(super) fn row_has_accepting_sink(row: &[&F]) -> bool {
    let mut flat = Vec::with_capacity(row.len());
    for &f in row {
        if let F::And(ys) = f {
            Arena::collect_flat(true, ys, &mut flat);
        } else {
            flat.push(f);
        }
    }
    // Unwrap a single outer `<>` repeatedly (`<>X` reaches `[]` iff `X` does).
    while flat.len() == 1 {
        if let F::Even(inner) = flat[0] {
            flat.clear();
            Arena::collect_flat(true, std::slice::from_ref(&**inner), &mut flat);
        } else {
            break;
        }
    }
    if !flat.iter().all(|f| may_have_accepting_sink(f)) {
        return false;
    }
    if flat.is_empty() {
        return true;
    }
    // Partition conjuncts into symbol-connected components: disjoint components
    // cannot conflict on literals, so the product reaches `[]` iff each does.
    let mut sets = DisjointSets::new(flat.len());
    let mut owner: FxMap<(u8, u32), usize> = FxMap::default();
    let mut syms = FxSet::default();
    for (i, &f) in flat.iter().enumerate() {
        syms.clear();
        collect_symbols(f, &mut syms);
        for &sym in &syms {
            if let Some(&prev) = owner.get(&sym) {
                sets.union(prev, i);
            } else {
                owner.insert(sym, i);
            }
        }
    }
    let mut groups: FxMap<usize, Vec<&F>> = FxMap::default();
    for (i, &f) in flat.iter().enumerate() {
        groups.entry(sets.find(i)).or_default().push(f);
    }
    groups.values().all(|comp| {
        let mut ar = Arena::default();
        let root = ar.binary_refs(true, comp);
        let prepared = ar.prepare(root);
        prepared.has_accepting_sink(root)
    })
}

impl PreparedArena {
    /// Bottom-up memoized check for whether node `id` forces a `T::All` (hence
    /// a non-empty `T::Next`) into every particle reachable from it.
    fn compute_sticky(&self) -> Vec<bool> {
        fn go(nodes: &[T], memo: &mut [Option<bool>], id: Id) -> bool {
            if let Some(v) = memo[id as usize] {
                return v;
            }
            let v = match nodes[id as usize] {
                T::Bool(_) | T::Lit { .. } => false,
                T::All(_) => true,
                T::Next(b) => match nodes[b as usize] {
                    T::All(_) => true,
                    T::Even(inner) => go(nodes, memo, inner),
                    _ => go(nodes, memo, b),
                },
                T::Even(b) => go(nodes, memo, b),
                T::And(a, b) => go(nodes, memo, a) || go(nodes, memo, b),
                T::Or(a, b) => go(nodes, memo, a) && go(nodes, memo, b),
            };
            memo[id as usize] = Some(v);
            v
        }
        let mut memo = vec![None; self.num_ids()];
        for id in 0..self.num_ids() as Id {
            go(&self.nodes, &mut memo, id);
        }
        memo.into_iter().map(|v| v.unwrap_or(false)).collect()
    }

    /// Exact search for any reachable particle with empty `next_imps` (whose
    /// sole successor in `particle_tableau` is the empty accepting sink `[]`).
    fn has_accepting_sink(&self, root: Id) -> bool {
        let sticky = self.compute_sticky();
        if sticky[root as usize] {
            return false;
        }
        let mut seen_imps: FxSet<Vec<Id>> = FxSet::default();
        let mut work = vec![vec![root]];
        seen_imps.insert(vec![root]);
        while let Some(seed) = work.pop() {
            if seed.is_empty() {
                return true;
            }
            if seed.iter().any(|&id| sticky[id as usize]) {
                continue;
            }
            let (alphas, betas) = self.closure_triples(&seed);
            let Some(init) = ParSet::from_ids(&seed, self.num_ids(), &self.opp_lit) else {
                continue;
            };
            let mut stack = vec![init];
            let mut seen_pars: FxSet<ParBits> = FxSet::default();
            while let Some(par) = stack.pop() {
                let Some(par) = self.closure_alpha(par, &alphas) else {
                    continue;
                };
                if par.ids.iter().any(|&id| sticky[id as usize]) {
                    continue;
                }
                if !seen_pars.insert(par.bits.clone()) {
                    continue;
                }
                if let Some((b, c)) = self.first_unsplit_beta(&par) {
                    // Explore non-deferred branch first when splitting `Even(b)`.
                    let (first, second) = if matches!(self.nodes[b as usize], T::Next(_)) && !matches!(self.nodes[c as usize], T::Next(_)) {
                        (c, b)
                    } else {
                        (b, c)
                    };
                    if !sticky[second as usize] {
                        let mut p2 = par.clone();
                        if p2.push(second, &self.opp_lit) {
                            stack.push(p2);
                        }
                    }
                    if !sticky[first as usize] {
                        let mut p1 = par;
                        if p1.push(first, &self.opp_lit) {
                            stack.push(p1);
                        }
                    }
                    continue;
                }
                if let Some(a) = self.first_upward_beta(&par, &betas) {
                    if !sticky[a as usize] {
                        let mut p1 = par;
                        if p1.push(a, &self.opp_lit) {
                            stack.push(p1);
                        }
                    }
                    continue;
                }
                let imps = self.next_imps(&par.ids);
                if imps.is_empty() {
                    return true;
                }
                if seen_imps.insert(imps.clone()) {
                    work.push(imps);
                }
            }
        }
        false
    }
}

/// TLC's tableau (`TBGraph`) for the tableau formula `tf`, as an automaton:
/// node literals are the particle's state predicates (and, beyond TLC, its
/// actions, checked on the step leaving the node); acceptance set i holds
/// the nodes fulfilling promise i. Also which nodes are accepting sinks
/// (`TBGraphNode.isAccepting`).
pub(super) fn particle_tableau(tf: &F) -> (Automaton, Vec<bool>) {
    let mut ar = Arena::default();
    let root = ar.binary(tf);
    let prepared = ar.prepare(root);
    let (pars, init_cnt, nexts) = prepared.build_particles(root);
    let mut promises = Vec::new();
    prepared.promises(root, &mut promises);
    let sinks = pars.iter().zip(&nexts).enumerate().map(|(i, (par, succ))| par.ids.is_empty() && succ[..] == [i as u32]).collect();
    let states = pars
        .iter()
        .zip(nexts)
        .map(|(par, succ)| {
            let mut st = AState { state_lits: Vec::new(), action_lits: Vec::new(), succ, acc: Vec::new() };
            for &x in &par.ids {
                match prepared.nodes[x as usize] {
                    T::Bool(false) => st.state_lits.push((NEVER, true)),
                    T::Lit { action: false, atom, pos } => st.state_lits.push((atom, pos)),
                    T::Lit { action: true, atom, pos } => st.action_lits.push((atom, pos)),
                    _ => {}
                }
            }
            st.acc = promises
                .iter()
                .map(|&p| {
                    let T::Even(b) = prepared.nodes[p as usize] else { unreachable!() };
                    !par.bits.contains(p) || par.bits.contains(b)
                })
                .collect();
            st
        })
        .collect();
    (Automaton { states, init: (0..init_cnt as u32).collect(), num_acc: promises.len() }, sinks)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn check_trie_preserves_order_and_rejects_limit_overflow_cleanly() {
        let guarded = F::Even(Box::new(F::And(vec![
            F::All(Box::new(F::Lit { action: false, atom: 0, pos: true })),
            F::All(Box::new(F::Lit { action: false, atom: 1, pos: false })),
        ])));
        let g_row: [&F; 1] = [&guarded];

        let mut trie_builder = TrieBuilder::new();
        let mut actions = FxSet::default();
        let mut budget = CheckBudget::default();
        collect_row_checks(&g_row, &mut trie_builder, &mut actions, &mut budget).unwrap();
        let trie = trie_builder.finish();
        assert_eq!(trie.len(), 2);
        assert!(actions.is_empty());

        // When atom 0 is false, atom 1 is short-circuited.
        let mut seen = Vec::new();
        trie.eval(|atom, pos| -> Result<bool, ()> {
            seen.push((atom, pos));
            Ok(false)
        })
        .unwrap();
        assert_eq!(seen, vec![(0, true)]);

        // When atom 0 is true, atom 1 is evaluated next.
        seen.clear();
        trie.eval(|atom, pos| -> Result<bool, ()> {
            seen.push((atom, pos));
            Ok(atom == 0)
        })
        .unwrap();
        assert_eq!(seen, vec![(0, true), (1, false)]);

        // Exceeding node, step, or byte-storage limits returns `Err(LiveLimitError)`
        // cleanly before cloning or retaining unbounded particles.
        let mut tiny_nodes = TrieBuilder::with_limit(1);
        let mut budget_ok = CheckBudget::default();
        assert_eq!(collect_row_checks(&g_row, &mut tiny_nodes, &mut FxSet::default(), &mut budget_ok), Err(LiveLimitError));

        let mut ok_nodes = TrieBuilder::new();
        let mut zero_steps = CheckBudget { steps_left: 0, ..CheckBudget::default() };
        assert_eq!(collect_row_checks(&g_row, &mut ok_nodes, &mut FxSet::default(), &mut zero_steps), Err(LiveLimitError));

        let mut ar = Arena::default();
        let root = ar.binary_conj_row(&g_row);
        let prepared = ar.prepare(root);
        let mut tiny_bytes = CheckBudget { row_bytes_left: 16, ..CheckBudget::default() };
        assert_eq!(
            prepared.collect_checks_under(
                root,
                CheckMode::AllReachable,
                NO_ID,
                &mut TrieBuilder::new(),
                Some(&mut FxSet::default()),
                &mut tiny_bytes
            ),
            Err(LiveLimitError)
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn wide_irreducible_or_hits_byte_budget_cleanly() {
        // Exhausts the 64 MiB row budget by design, so Miri's interpreter
        // would spend tens of minutes emulating the rejected exploration;
        // the budget-refusal path stays covered under Miri by the small
        // `empty_path_probe` and `check_trie` cases above.
        // 4,096 `[]S_i` + 18 `(P_j \/ Q_j)` under one outer `<>`: disjunctions
        // have no empty-check path so component factoring cannot apply, and 2^18
        // wide leaves would require >12 GiB without pre-allocation byte
        // accounting. Must fail fast with `LiveLimitError`.
        let mut conj = Vec::with_capacity(4096 + 18);
        for i in 0..4096u32 {
            conj.push(F::All(Box::new(F::Lit { action: false, atom: i, pos: true })));
        }
        for j in 0..18u32 {
            let p = F::Lit { action: false, atom: 10_000 + 2 * j, pos: true };
            let q = F::Lit { action: false, atom: 10_000 + 2 * j + 1, pos: true };
            conj.push(F::Or(vec![p, q]));
        }
        let f = F::Even(Box::new(F::And(conj)));
        let row: [&F; 1] = [&f];
        let mut trie = TrieBuilder::new();
        let mut actions = FxSet::default();
        let mut budget = CheckBudget::default();
        assert_eq!(collect_row_checks(&row, &mut trie, &mut actions, &mut budget), Err(LiveLimitError));
    }

    #[test]
    fn empty_path_probe_respects_byte_budget_during_expansion_and_indexing() {
        // Wide conjunction of `<>p_i` under `[]` has a non-trivial alpha
        // expansion and empty-path cycle (`Next(<>p_i)`).
        let conj: Vec<F> = (0..64u32).map(|i| F::Even(Box::new(F::Lit { action: false, atom: i, pos: true }))).collect();
        let f = F::All(Box::new(F::And(conj)));
        let mut ar = Arena::default();
        let root = ar.binary(&f);
        let prepared = ar.prepare(root);

        // 1. Admits the initial 1-term seed, but exhausts budget during alpha
        //    expansion / beta cloning before returning from `empty_closure`.
        let seed_only = par_set_bytes(1, prepared.num_ids());
        let mut exp_budget = CheckBudget { row_bytes_left: seed_only + 8, ..CheckBudget::default() };
        assert_eq!(prepared.has_empty_path(root, false, &mut exp_budget), Err(LiveLimitError));

        // 2. Measure the exact bytes consumed by `empty_closure(&[root])` so
        //    `need_cycle = false` succeeds while `need_cycle = true` fails
        //    cleanly when charging retained `index` keys before cloning.
        let mut measure = CheckBudget::default();
        let before = measure.row_bytes_left;
        assert_eq!(prepared.has_empty_path(root, false, &mut measure), Ok(true));
        let closure_bytes = before - measure.row_bytes_left;
        let mut idx_budget = CheckBudget { row_bytes_left: closure_bytes, ..CheckBudget::default() };
        assert_eq!(prepared.has_empty_path(root, false, &mut idx_budget), Ok(true));
        let mut idx_budget = CheckBudget { row_bytes_left: closure_bytes, ..CheckBudget::default() };
        assert_eq!(prepared.has_empty_path(root, true, &mut idx_budget), Err(LiveLimitError));
    }

    #[test]
    fn par_bits_covers_inline1_inline2_and_heap_widths() {
        for num_ids in [1usize, 64, 65, 128, 129, 300] {
            let mut bits = ParBits::empty(num_ids);
            assert!(bits.insert(0));
            assert!(!bits.insert(0));
            assert!(bits.contains(0));
            let last = (num_ids - 1) as Id;
            if last > 0 {
                assert!(!bits.contains(last));
                assert!(bits.insert(last));
                assert!(bits.contains(last));
            }
        }
    }
}
