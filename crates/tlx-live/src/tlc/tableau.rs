use std::collections::{HashMap, HashSet};

use super::formula::F;
use crate::tableau::{AState, Automaton};

// ---------------------------------------------------------------------------
// TLC's particle tableau (Manna & Pnueli), `TBPar` and `TBGraph`.

type Id = u32;

/// Maximum particles built per tableau row during startup atom-reachability
/// analysis before falling back to conservative syntactic literal retention.
const MAX_METADATA_PARTICLES: usize = 4096;

/// Maximum recursive `closure` calls across all tableau rows of one property
/// during startup atom-reachability analysis.
const MAX_METADATA_STEPS: usize = 65_536;

/// Maximum cumulative `Id` entries allocated or cloned (arena nodes, positive
/// closure, particle vectors, and recursive beta clones) across all tableau
/// rows of one property (~256 KiB of `u32` IDs), bounding both particle width
/// and stack-retained clones before any particle returns (`CODE-15`).
const MAX_METADATA_IDS: usize = 65_536;

/// Maximum cumulative inner-loop scan operations across all tableau rows of
/// one property during startup particle analysis, keeping fallback fast even
/// in unoptimized builds (`CODE-15`).
const MAX_METADATA_WORK: usize = 524_288;

/// Shared work and storage budget for startup tableau analysis across rows.
pub(super) struct ReachabilityBudget {
    max_particles: usize,
    steps_left: usize,
    ids_left: usize,
    work_left: usize,
}

impl Default for ReachabilityBudget {
    fn default() -> Self {
        Self {
            max_particles: MAX_METADATA_PARTICLES,
            steps_left: MAX_METADATA_STEPS,
            ids_left: MAX_METADATA_IDS,
            work_left: MAX_METADATA_WORK,
        }
    }
}

impl ReachabilityBudget {
    fn exhausted(&self) -> bool {
        self.steps_left == 0 || self.ids_left == 0 || self.work_left == 0
    }

    fn step(&mut self) -> bool {
        if self.steps_left == 0 {
            return false;
        }
        self.steps_left -= 1;
        true
    }

    fn charge_ids(&mut self, count: usize) -> bool {
        if count > self.ids_left {
            self.ids_left = 0;
            return false;
        }
        self.ids_left -= count;
        true
    }

    fn charge_work(&mut self, ops: usize) -> bool {
        if ops > self.work_left {
            self.work_left = 0;
            return false;
        }
        self.work_left -= ops;
        true
    }
}

#[derive(Default)]
struct BinaryTrack {
    has_false: bool,
    has_dup: bool,
    has_complementary: bool,
    lits: HashSet<(bool, u32, bool)>,
}

impl BinaryTrack {
    fn may_omit_lits(&self) -> bool {
        self.has_false || self.has_dup || self.has_complementary
    }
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
    nodes: tlx_base::hash::Interner<T, T, std::collections::hash_map::RandomState>,
}

/// `(a, b, c)`: `a` holds iff `b` and `c` (alpha) / `b` or `c` (beta) do.
type Triple = (Id, Id, Id);

impl Arena {
    fn intern(&mut self, t: T) -> Id {
        self.nodes.intern(t)
    }

    fn intern_tracked(&mut self, t: T, track: Option<&mut BinaryTrack>, budget: Option<&mut ReachabilityBudget>) -> Option<Id> {
        let prev = self.nodes.len();
        let id = self.nodes.intern(t);
        if self.nodes.len() > prev {
            if let Some(b) = budget {
                if !b.charge_ids(1) {
                    return None;
                }
            }
        }
        if let Some(tr) = track {
            if (id as usize) < prev {
                tr.has_dup = true;
            }
            match self.nodes[id as usize] {
                T::Bool(false) => tr.has_false = true,
                T::Lit { action, atom, pos } => {
                    tr.lits.insert((action, atom, pos));
                    if tr.lits.contains(&(action, atom, !pos)) {
                        tr.has_complementary = true;
                    }
                }
                _ => {}
            }
        }
        Some(id)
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

    fn binary_refs(
        &mut self,
        conj: bool,
        xs: &[&F],
        mut track: Option<&mut BinaryTrack>,
        mut budget: Option<&mut ReachabilityBudget>,
    ) -> Option<Id> {
        debug_assert!(!xs.is_empty(), "empty junction in tableau formula");
        if xs.len() == 1 {
            return self.binary_tracked(xs[0], track, budget);
        }
        let mid = xs.len() / 2;
        let l = self.binary_refs(conj, &xs[..mid], track.as_deref_mut(), budget.as_deref_mut())?;
        let r = self.binary_refs(conj, &xs[mid..], track.as_deref_mut(), budget.as_deref_mut())?;
        self.intern_tracked(if conj { T::And(l, r) } else { T::Or(l, r) }, track, budget)
    }

    /// TLC's `makeBinary`, tracking whether any literal can be omitted or
    /// short-circuited in `TBGraph` (`BinaryTrack`), optionally bounded by `budget`.
    fn binary_tracked(&mut self, f: &F, mut track: Option<&mut BinaryTrack>, mut budget: Option<&mut ReachabilityBudget>) -> Option<Id> {
        match f {
            F::Bool(b) => self.intern_tracked(T::Bool(*b), track, budget),
            &F::Lit { action, atom, pos } => self.intern_tracked(T::Lit { action, atom, pos }, track, budget),
            F::And(xs) | F::Or(xs) => {
                let conj = matches!(f, F::And(_));
                let mut flat = Vec::with_capacity(xs.len());
                Self::collect_flat(conj, xs, &mut flat);
                self.binary_refs(conj, &flat, track, budget)
            }
            F::All(x) => {
                let b = self.binary_tracked(x, track.as_deref_mut(), budget.as_deref_mut())?;
                self.intern_tracked(T::All(b), track, budget)
            }
            F::Even(x) => {
                let b = self.binary_tracked(x, track.as_deref_mut(), budget.as_deref_mut())?;
                self.intern_tracked(T::Even(b), track, budget)
            }
        }
    }

    /// TLC's `makeBinary`.
    fn binary(&mut self, f: &F) -> Id {
        self.binary_tracked(f, None, None).expect("unbounded makeBinary")
    }

    /// TLC's `makeBinary` over a pre-flattened conjunction row without cloning `F`.
    fn binary_conj_row(&mut self, row: &[&F], track: Option<&mut BinaryTrack>, budget: Option<&mut ReachabilityBudget>) -> Option<Id> {
        let mut flat = Vec::with_capacity(row.len());
        for &f in row {
            if let F::And(ys) = f {
                Self::collect_flat(true, ys, &mut flat);
            } else {
                flat.push(f);
            }
        }
        self.binary_refs(true, &flat, track, budget)
    }

    fn positive_closure(&mut self, terms: &[Id], mut budget: Option<&mut ReachabilityBudget>) -> Option<Vec<Id>> {
        let mut tps = terms.to_vec();
        let mut seen = HashSet::with_capacity(terms.len());
        let mut result = Vec::new();
        while let Some(ln) = tps.pop() {
            if !seen.insert(ln) {
                continue;
            }
            match self.nodes[ln as usize].clone() {
                T::Next(b) => {
                    if let Some(bud) = budget.as_deref_mut() {
                        if !bud.charge_ids(1) {
                            return None;
                        }
                    }
                    result.push(ln);
                    tps.push(b);
                }
                T::Even(b) | T::All(b) => {
                    if let Some(bud) = budget.as_deref_mut() {
                        if !bud.charge_ids(2) {
                            return None;
                        }
                    }
                    result.push(ln);
                    result.push(self.intern(T::Next(ln)));
                    tps.push(b);
                }
                T::And(a, b) | T::Or(a, b) => {
                    if let Some(bud) = budget.as_deref_mut() {
                        if !bud.charge_ids(1) {
                            return None;
                        }
                    }
                    tps.push(a);
                    tps.push(b);
                    result.push(ln);
                }
                T::Bool(_) | T::Lit { .. } => {
                    if let Some(bud) = budget.as_deref_mut() {
                        if !bud.charge_ids(1) {
                            return None;
                        }
                    }
                    result.push(ln);
                }
            }
        }
        Some(result)
    }

    fn triples(&mut self, pc: &[Id], alpha: bool) -> Vec<Triple> {
        let mut ts = Vec::new();
        for &ln in pc {
            match self.nodes[ln as usize].clone() {
                T::All(b) if alpha => ts.push((ln, b, self.intern(T::Next(ln)))),
                T::And(a, b) if alpha => ts.push((ln, a, b)),
                T::Even(b) if !alpha => ts.push((ln, b, self.intern(T::Next(ln)))),
                T::Or(a, b) if !alpha => ts.push((ln, a, b)),
                _ => {}
            }
        }
        ts
    }

    fn locally_consistent(&self, par: &[Id]) -> bool {
        let lits: Vec<(bool, u32, bool)> = par
            .iter()
            .filter_map(|&x| match self.nodes[x as usize] {
                T::Lit { action, atom, pos } => Some((action, atom, pos)),
                _ => None,
            })
            .collect();
        !lits.iter().any(|&(a, x, p)| p && lits.contains(&(a, x, false)))
    }

    /// TLC's `TBPar.particleClosure`, optionally bounded by `budget`.
    fn particle_closure(&mut self, terms: Vec<Id>, mut budget: Option<&mut ReachabilityBudget>) -> Option<Vec<Vec<Id>>> {
        let pc = self.positive_closure(&terms, budget.as_deref_mut())?;
        let alphas = self.triples(&pc, true);
        let betas = self.triples(&pc, false);
        if let Some(b) = budget.as_deref_mut() {
            if !b.charge_ids(alphas.len().saturating_add(betas.len())) {
                return None;
            }
        }
        self.closure(terms, &alphas, &betas, budget)
    }

    fn closure(
        &mut self,
        terms: Vec<Id>,
        alphas: &[Triple],
        betas: &[Triple],
        mut budget: Option<&mut ReachabilityBudget>,
    ) -> Option<Vec<Vec<Id>>> {
        if let Some(b) = budget.as_deref_mut() {
            if !b.step() || !b.charge_work(terms.len().saturating_mul(terms.len()).max(1)) || !b.charge_ids(terms.len()) {
                return None;
            }
        }
        if !self.locally_consistent(&terms) {
            return Some(Vec::new());
        }
        let mut t1 = terms.clone();
        let mut i = 0;
        while i < t1.len() {
            let ln = t1[i];
            let kappa = match self.nodes[ln as usize] {
                T::All(b) => Some((b, self.intern(T::Next(ln)))),
                T::And(a, b) => Some((a, b)),
                _ => None,
            };
            if let Some((k1, k2)) = kappa {
                if let Some(b) = budget.as_deref_mut() {
                    if !b.charge_work(t1.len().max(1)) {
                        return None;
                    }
                }
                let has1 = t1.contains(&k1);
                let has2 = t1.contains(&k2);
                let add = usize::from(!has1) + usize::from(!has2);
                if add > 0 {
                    if let Some(b) = budget.as_deref_mut() {
                        if !b.charge_ids(add) {
                            return None;
                        }
                    }
                    if !has1 {
                        t1.push(k1);
                    }
                    if !has2 {
                        t1.push(k2);
                    }
                }
            }
            i += 1;
        }
        loop {
            if let Some(b) = budget.as_deref_mut() {
                if !b.charge_work(alphas.len().saturating_mul(t1.len().max(1))) {
                    return None;
                }
            }
            let mut done = true;
            for &(a, b, c) in alphas {
                if t1.contains(&b) && t1.contains(&c) && !t1.contains(&a) {
                    if let Some(bud) = budget.as_deref_mut() {
                        if !bud.charge_ids(1) {
                            return None;
                        }
                    }
                    t1.push(a);
                    done = false;
                }
            }
            if done {
                break;
            }
        }
        if t1.len() > terms.len() {
            if let Some(b) = budget.as_deref_mut() {
                if !b.charge_work(t1.len().saturating_mul(t1.len())) {
                    return None;
                }
            }
            if !self.locally_consistent(&t1) {
                return Some(Vec::new());
            }
        }
        self.closure_beta(t1, alphas, betas, budget)
    }

    fn closure_beta(
        &mut self,
        terms: Vec<Id>,
        alphas: &[Triple],
        betas: &[Triple],
        mut budget: Option<&mut ReachabilityBudget>,
    ) -> Option<Vec<Vec<Id>>> {
        if let Some(b) = budget.as_deref_mut() {
            if !b.charge_work(terms.len().saturating_mul(terms.len().max(1))) {
                return None;
            }
        }
        for &ln in &terms {
            let kappa = match self.nodes[ln as usize] {
                T::Even(b) => Some((b, self.intern(T::Next(ln)))),
                T::Or(a, b) => Some((a, b)),
                _ => None,
            };
            if let Some((k1, k2)) = kappa {
                if !terms.contains(&k1) && !terms.contains(&k2) {
                    if let Some(b) = budget.as_deref_mut() {
                        if !b.charge_ids(terms.len().saturating_add(1)) {
                            return None;
                        }
                    }
                    let mut t1 = terms.clone();
                    t1.push(k1);
                    let ps1 = self.closure(t1, alphas, betas, budget.as_deref_mut())?;
                    if let Some(b) = budget.as_deref_mut() {
                        if !b.charge_ids(terms.len().saturating_add(1)) {
                            return None;
                        }
                    }
                    let mut t2 = terms;
                    t2.push(k2);
                    let ps2 = self.closure(t2, alphas, betas, budget.as_deref_mut())?;
                    if let Some(b) = budget.as_deref_mut() {
                        if !b.charge_work(ps1.len().saturating_add(ps2.len())) {
                            return None;
                        }
                    }
                    let mut res: Vec<Vec<Id>> = if ps1.len().saturating_mul(ps2.len()) > 64 {
                        let ps2_keys: HashSet<Vec<Id>> = ps2.iter().map(|q| par_key(q)).collect();
                        ps1.into_iter().filter(|p| !ps2_keys.contains(&par_key(p))).collect()
                    } else {
                        ps1.into_iter().filter(|p| !ps2.iter().any(|q| same_par(p, q))).collect()
                    };
                    res.extend(ps2);
                    if let Some(b) = budget.as_deref() {
                        if res.len() > b.max_particles {
                            return None;
                        }
                    }
                    return Some(res);
                }
            }
        }
        if let Some(b) = budget.as_deref_mut() {
            if !b.charge_work(betas.len().saturating_mul(terms.len().max(1))) {
                return None;
            }
        }
        for &(a, b, c) in betas {
            if (terms.contains(&b) || terms.contains(&c)) && !terms.contains(&a) {
                if let Some(bud) = budget.as_deref_mut() {
                    if !bud.charge_ids(terms.len().saturating_add(1)) {
                        return None;
                    }
                }
                let mut t = terms;
                t.push(a);
                return self.closure(t, alphas, betas, budget);
            }
        }
        Some(vec![terms])
    }

    /// Build all reachable particles of `TBGraph(root)` and their successor
    /// adjacency lists (if `collect_nexts`), stopping and returning `None` if
    /// `budget` is exceeded.
    fn build_particles(
        &mut self,
        root: Id,
        collect_nexts: bool,
        mut budget: Option<&mut ReachabilityBudget>,
    ) -> Option<(Vec<Vec<Id>>, usize, Vec<Vec<u32>>)> {
        let mut pars = self.particle_closure(vec![root], budget.as_deref_mut())?;
        if let Some(b) = budget.as_deref() {
            if pars.len() > b.max_particles {
                return None;
            }
        }
        let init_cnt = pars.len();
        let mut index: HashMap<Vec<Id>, usize> = HashMap::with_capacity(pars.len());
        for (idx, p) in pars.iter().enumerate() {
            index.entry(par_key(p)).or_insert(idx);
        }
        let mut nexts = Vec::new();
        let mut i = 0;
        while i < pars.len() {
            let imps: Vec<Id> = pars[i]
                .iter()
                .filter_map(|&x| match self.nodes[x as usize] {
                    T::Next(b) => Some(b),
                    _ => None,
                })
                .collect();
            let mut succ = Vec::new();
            for par in self.particle_closure(imps, budget.as_deref_mut())? {
                let key = par_key(&par);
                let j = match index.get(&key) {
                    Some(&j) => j,
                    None => {
                        if let Some(b) = budget.as_deref_mut() {
                            if pars.len() >= b.max_particles || !b.charge_ids(par.len()) {
                                return None;
                            }
                        }
                        let j = pars.len();
                        pars.push(par);
                        index.insert(key, j);
                        j
                    }
                };
                if collect_nexts {
                    succ.push(j as u32);
                }
            }
            if collect_nexts {
                nexts.push(succ);
            }
            i += 1;
        }
        Some((pars, init_cnt, nexts))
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

fn par_key(p: &[Id]) -> Vec<Id> {
    let mut k = p.to_vec();
    k.sort_unstable();
    k.dedup();
    k
}

fn same_par(p: &[Id], q: &[Id]) -> bool {
    p.iter().all(|x| q.contains(x)) && q.iter().all(|x| p.contains(x))
}

/// An atom index that is never set: the literal of `FALSE`.
const NEVER: u32 = u32::MAX;

/// Extract ordered `(atom, positive)` state-predicate checks from particle
/// `par`, stopping at the first `FALSE` literal (`TBGraphNode.isConsistent`
/// short-circuit order). When `keep_false` is true, appends `(NEVER, true)`
/// before stopping.
fn state_checks_of(ar: &Arena, par: &[Id], keep_false: bool) -> Vec<(u32, bool)> {
    let mut checks = Vec::new();
    for &x in par {
        match ar.nodes[x as usize] {
            T::Bool(false) => {
                if keep_false {
                    checks.push((NEVER, true));
                }
                break;
            }
            T::Lit { action: false, atom, pos } => checks.push((atom, pos)),
            _ => {}
        }
    }
    checks
}

/// Only the initial particles: checking initial consistency must not build
/// the entire reachable tableau before the state search has even started.
/// Stops each particle at its first `FALSE` literal (`NEVER`), matching
/// `TBGraphNode.isConsistent` short-circuiting and ensuring pruned trailing
/// atom indices are never emitted.
pub(super) fn initial_checks(tf: &F) -> Vec<Vec<(u32, bool)>> {
    let mut ar = Arena::default();
    let root = ar.binary(tf);
    ar.particle_closure(vec![root], None).expect("unbounded particle closure").iter().map(|par| state_checks_of(&ar, par, true)).collect()
}

/// Ordered `(atom, positive)` state-predicate checks for every reachable
/// `TBGraph` particle of conjunction tableau row `row`, stopping each particle
/// at its first `FALSE` literal and omitting empty particles.
///
/// Returns `None` if bounded particle construction exceeds `budget`.
pub(super) fn row_particle_checks(row: &[&F], budget: &mut ReachabilityBudget) -> Option<Vec<Vec<(u32, bool)>>> {
    if budget.exhausted() {
        return None;
    }
    let mut ar = Arena::default();
    let root = ar.binary_conj_row(row, None, Some(budget))?;
    let (pars, _, _) = ar.build_particles(root, false, Some(budget))?;
    let mut out = Vec::new();
    for par in &pars {
        let checks = state_checks_of(&ar, par, false);
        if !checks.is_empty() {
            out.push(checks);
        }
    }
    Some(out)
}

/// Literals `(action, atom)` of a conjunction tableau row `row` that TLC's
/// `TBGraph` can actually evaluate: state literals appearing before the first
/// `FALSE` in at least one reachable particle, and action literals in any
/// `FALSE`-free reachable particle.
///
/// Returns `None` when every syntactic literal of `row` is guaranteed
/// reachable (no `FALSE`, no complementary literals, and no shared interned
/// subformulas — O(|row|) fast path) or when bounded particle construction
/// exceeds `budget` (conservative fallback retaining all syntactic literals).
pub(super) fn reachable_lits_row(row: &[&F], budget: &mut ReachabilityBudget) -> Option<HashSet<(bool, u32)>> {
    if budget.exhausted() {
        return None;
    }
    let mut ar = Arena::default();
    let mut track = BinaryTrack::default();
    let root = ar.binary_conj_row(row, Some(&mut track), Some(budget))?;
    if !track.may_omit_lits() {
        return None;
    }
    let (pars, _, _) = ar.build_particles(root, false, Some(budget))?;
    let mut reachable = HashSet::new();
    for par in &pars {
        let mut saw_false = false;
        for &x in par {
            match ar.nodes[x as usize] {
                T::Bool(false) => {
                    saw_false = true;
                    break;
                }
                T::Lit { action: false, atom, .. } => {
                    reachable.insert((false, atom));
                }
                _ => {}
            }
        }
        if !saw_false {
            for &x in par {
                if let T::Lit { action: true, atom, .. } = ar.nodes[x as usize] {
                    reachable.insert((true, atom));
                }
            }
        }
    }
    Some(reachable)
}

/// TLC's tableau (`TBGraph`) for the tableau formula `tf`, as an automaton:
/// node literals are the particle's state predicates (and, beyond TLC, its
/// actions, checked on the step leaving the node); acceptance set i holds
/// the nodes fulfilling promise i. Also which nodes are accepting sinks
/// (`TBGraphNode.isAccepting`).
pub(super) fn particle_tableau(tf: &F) -> (Automaton, Vec<bool>) {
    let mut ar = Arena::default();
    let root = ar.binary(tf);
    let (pars, init_cnt, nexts) = ar.build_particles(root, true, None).expect("unbounded particle tableau");
    let mut promises = Vec::new();
    ar.promises(root, &mut promises);
    let sinks = pars.iter().zip(&nexts).enumerate().map(|(i, (par, succ))| par.is_empty() && succ[..] == [i as u32]).collect();
    let states = pars
        .iter()
        .zip(nexts)
        .map(|(par, succ)| {
            let mut st = AState { state_lits: Vec::new(), action_lits: Vec::new(), succ, acc: Vec::new() };
            for &x in par {
                match ar.nodes[x as usize] {
                    T::Bool(false) => st.state_lits.push((NEVER, true)),
                    T::Lit { action: false, atom, pos } => st.state_lits.push((atom, pos)),
                    T::Lit { action: true, atom, pos } => st.action_lits.push((atom, pos)),
                    _ => {}
                }
            }
            st.acc = promises
                .iter()
                .map(|&p| {
                    let T::Even(b) = ar.nodes[p as usize] else { unreachable!() };
                    !par.contains(&p) || par.contains(&b)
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
    fn reachable_lits_row_falls_back_conservatively_on_budget_exhaustion() {
        let box_true = F::All(Box::new(F::Bool(true)));
        let dead = F::All(Box::new(F::Or(vec![box_true.clone(), F::Even(Box::new(F::Lit { action: false, atom: 0, pos: true }))])));
        let row: [&F; 2] = [&box_true, &dead];
        let mut ok = ReachabilityBudget::default();
        assert_eq!(reachable_lits_row(&row, &mut ok), Some(HashSet::new()));

        let mut exhausted_steps = ReachabilityBudget { steps_left: 0, ..ReachabilityBudget::default() };
        assert_eq!(reachable_lits_row(&row, &mut exhausted_steps), None);

        let mut tiny_particles = ReachabilityBudget { max_particles: 0, steps_left: 64, ..ReachabilityBudget::default() };
        assert_eq!(reachable_lits_row(&row, &mut tiny_particles), None);

        // `row_particle_checks` preserves per-particle literal order and returns
        // `None` on step, particle, ID-storage, or work-budget exhaustion.
        let guarded = F::Even(Box::new(F::And(vec![
            F::All(Box::new(F::Lit { action: false, atom: 0, pos: true })),
            F::All(Box::new(F::Lit { action: false, atom: 1, pos: false })),
        ])));
        let g_row: [&F; 1] = [&guarded];
        let mut ok_p = ReachabilityBudget::default();
        assert_eq!(row_particle_checks(&g_row, &mut ok_p), Some(vec![vec![(0, true), (1, false)], vec![(0, true), (1, false)]]));
        let mut no_steps = ReachabilityBudget { steps_left: 0, ..ReachabilityBudget::default() };
        assert_eq!(row_particle_checks(&g_row, &mut no_steps), None);
        let mut no_pars = ReachabilityBudget { max_particles: 0, steps_left: 64, ..ReachabilityBudget::default() };
        assert_eq!(row_particle_checks(&g_row, &mut no_pars), None);
        let mut tiny_ids = ReachabilityBudget { ids_left: 4, ..ReachabilityBudget::default() };
        assert_eq!(row_particle_checks(&g_row, &mut tiny_ids), None);
        let mut tiny_work = ReachabilityBudget { work_left: 4, ..ReachabilityBudget::default() };
        assert_eq!(row_particle_checks(&g_row, &mut tiny_work), None);
    }
}
