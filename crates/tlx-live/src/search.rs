//! Product of the behavior graph with the tableau automaton, and the search
//! for a reachable fair accepting SCC (generalized Büchi acceptance plus
//! weak/strong fairness as Streett conditions).
//!
//! The search works on any product graph given through [`Prod`]: the
//! product built here from a [`crate::Graph`], or the TLC-style product of
//! `crate::tlc` (graphs with concrete states).
//!
//! The product itself is built in `product`; what it needs to know about
//! the automaton and the graph is prepared in `automaton`. The SCC search
//! over the product and the walk that builds the counterexample cycle live
//! in `accepting` and `walk`; this module keeps the search's schedule (the
//! parts of the products) and its memory budget.

mod accepting;
mod automaton;
mod direct;
mod product;
mod walk;

use std::ops::Range;

use self::accepting::Search;
use self::automaton::{AutInfo, GraphBfs};
use self::product::{Budget, Check, Product};
use crate::tableau::Automaton;
use crate::tlc::pem_search::PemSearchError;
use crate::{Bits, CheckStats, CsrView, Exhausted, Fairness, Lasso, Ltl};

pub(crate) use self::product::{lits_hold, Within};

pub(crate) const NONE: u32 = u32::MAX;
/// Region of nodes that can no longer be part of a fair accepting cycle.
const DEAD: u32 = u32::MAX;

/// A reachable product graph, as seen by the search (a materialized product
/// or, for a one-state part, the behavior graph itself).
pub(crate) trait Prod {
    fn len(&self) -> usize;
    /// The positions of the edges leaving `v`.
    fn out(&self, v: u32) -> Range<usize>;
    /// The target of the edge at position `e` of `v`'s out-edges.
    fn tgt(&self, v: u32, e: usize) -> u32;
    /// Whether `v` may be on an accepting cycle (others are left out of
    /// the search).
    #[inline]
    fn live(&self, _v: u32) -> bool {
        true
    }
    /// Membership of `v` in each acceptance set of the automaton.
    fn acc(&self, v: u32) -> &[bool];
    fn num_acc(&self) -> usize;
    /// State-atom bits at `v` (fairness: ENABLED).
    fn node_bits(&self, v: u32) -> &Bits;
    /// Action-atom bits of the edge at position `e` of `v`'s out-edges.
    fn edge_bits(&self, v: u32, e: usize) -> &Bits;
    /// Whether the edge at position `e` of `v`'s out-edges may be part of a
    /// cycle (`<>[]` conditions).
    #[inline]
    fn allowed(&self, _v: u32, _e: usize) -> bool {
        true
    }
    /// The numbers of extra `[]<>` acceptance conditions on nodes and on
    /// edges: for each, some node / edge of a cycle must satisfy it.
    #[inline]
    fn need(&self) -> (usize, usize) {
        (0, 0)
    }
    /// Whether node `v` satisfies node condition `i`.
    #[inline]
    fn node_cond(&self, _v: u32, _i: usize) -> bool {
        false
    }
    /// Whether the edge at position `e` of `v`'s out-edges satisfies edge
    /// condition `i`.
    #[inline]
    fn edge_cond(&self, _v: u32, _e: usize, _i: usize) -> bool {
        false
    }
}

/// Whether the product `p` contains any reachable accepting SCC satisfying
/// `fair`, without constructing a witness walk.
pub(crate) fn has_fair_cycle<P: Prod>(p: &P, fair: &[Fairness]) -> bool {
    Search::new(fair, p, p.len()).find().is_some()
}

/// Searches the product `p` for a reachable cycle that is accepting and
/// satisfies all fairness constraints, guarding witness walk and closing-BFS
/// growth against `within` (`Err(())` if declined).
pub(crate) fn fair_cycle_within<P: Prod>(
    p: &P,
    fair: &[Fairness],
    within: &mut dyn FnMut(usize) -> bool,
) -> Result<Option<(u32, Vec<(u32, usize)>)>, ()> {
    let mut s = Search::new(fair, p, p.len());
    let Some((scc, r)) = s.find() else {
        return Ok(None);
    };
    s.cycle_within(&scc, r, within).map(Some)
}

/// Searches the product of `g` and the automaton of `prop`'s negation for
/// a reachable cycle that is accepting and satisfies all fairness
/// constraints. `within`: see `Product::build`; Err(()) if it stopped the
/// search. `threads`: how many parts of the product (see `AutInfo`) may be
/// built and searched at once; the result is the same (the counterexample
/// of the first part with one). `stats`: what it did. `direct`: search
/// single-state non-waiting parts over `g` itself (see `direct`) instead of
/// materializing their product; the reference path for differential tests
/// passes `false`.
#[derive(Clone, Copy)]
struct SearchOpts {
    threads: usize,
    direct: bool,
    step_limit: Option<usize>,
}

pub(crate) fn find_fair_accepting(
    g: &CsrView<'_>,
    prop: &Ltl,
    fair: &[Fairness],
    threads: usize,
    within: &mut Within<'_>,
    stats: &mut CheckStats,
    direct: bool,
) -> Result<Option<Lasso>, Exhausted> {
    find_fair_accepting_with(g, prop, fair, within, stats, SearchOpts { threads, direct, step_limit: None })
}

fn run_disjunct_batch(
    g: &CsrView<'_>,
    disjuncts: &[crate::recurrence::Disjunct],
    fair: &[Fairness],
    bfs: &mut Option<GraphBfs>,
    within: &mut Within<'_>,
    stats: &mut CheckStats,
    opts: SearchOpts,
) -> Result<Option<Lasso>, Exhausted> {
    let t0 = std::time::Instant::now();
    let mut checks = Vec::new();
    let mut units = Vec::new();
    for d in disjuncts {
        let aut = match &d.rest {
            None => Automaton::universal(),
            Some(rest) => Automaton::for_negation_within(&Ltl::Not(Box::new(rest.clone())), within).map_err(|()| Exhausted::Memory)?,
        };
        if aut.init.is_empty() {
            continue;
        }
        let info = AutInfo::new(&aut);
        stats.tableau_states += aut.states.len();
        stats.waiting_states += info.wait.iter().filter(|&&w| w).count();
        units.extend((0..info.parts.len()).map(|i| (checks.len(), i)));
        checks.push(Check { aut, info, recur: &d.recur, persist: &d.persist, pem: d.pem.as_ref() });
    }
    stats.parts += units.len();
    if bfs.is_none() && checks.iter().any(|c| c.info.waiting()) {
        if !within(0, 0, GraphBfs::initial_bytes(g.num_states())) {
            return Err(Exhausted::Memory);
        }
        *bfs = Some(GraphBfs::new(g));
    }
    stats.build_secs += t0.elapsed().as_secs_f64();
    let cx = PartCx { g, checks: &checks, units: &units, bfs: bfs.as_ref(), fair, direct: opts.direct, step_limit: opts.step_limit };
    let threads = opts.threads.min(units.len());
    if threads > 1 {
        let (prev_nodes, prev_edges) = (stats.product_nodes, stats.product_edges);
        if let Some(res) = cx.parallel(threads, within, stats) {
            return res;
        }
        // (Over the memory budget with several parts at once: one at a
        // time.)
        (stats.product_nodes, stats.product_edges) = (prev_nodes, prev_edges);
    }
    // The parts in turn: the first with a fair accepting cycle.
    for i in 0..units.len() {
        let mut budget = &mut *within;
        let found = cx.part(i, &mut budget, stats)?;
        if found.is_some() {
            return Ok(found);
        }
    }
    Ok(None)
}

fn find_fair_accepting_with(
    g: &CsrView<'_>,
    prop: &Ltl,
    fair: &[Fairness],
    within: &mut Within<'_>,
    stats: &mut CheckStats,
    opts: SearchOpts,
) -> Result<Option<Lasso>, Exhausted> {
    if g.init().is_empty() {
        return Ok(None);
    }
    let mut bfs = None;
    match crate::recurrence::split_negation_plan(prop) {
        crate::recurrence::NegationPlan::List(disjuncts) => run_disjunct_batch(g, &disjuncts, fair, &mut bfs, within, stats, opts),
        crate::recurrence::NegationPlan::Stream(node) => {
            let pruned = node.prune_for_graph(g);
            if let Some(disjuncts) = pruned.try_materialize() {
                return run_disjunct_batch(g, &disjuncts, fair, &mut bfs, within, stats, opts);
            }
            let mut stream_budget = match opts.step_limit {
                Some(steps) => crate::tlc::CheckBudget::with_step_limit(steps),
                None => crate::tlc::CheckBudget::default(),
            };
            let mut iter = crate::recurrence::CollapsedRowIter::new(&pruned);
            loop {
                let batch_steps = stream_budget.steps_left().max(1);
                let (batch, hit_limit) = iter.next_batch(crate::recurrence::MAX_DISJUNCTS, &mut stream_budget);
                if !batch.is_empty() {
                    let batch_opts = SearchOpts { step_limit: Some(batch_steps), ..opts };
                    if let Some(lasso) = run_disjunct_batch(g, &batch, fair, &mut bfs, within, stats, batch_opts)? {
                        return Ok(Some(lasso));
                    }
                }
                if hit_limit {
                    return Err(Exhausted::Limit);
                }
                if batch.is_empty() {
                    return Ok(None);
                }
            }
        }
    }
}

/// What building and searching the parts of the products needs (see
/// `find_fair_accepting`): the parts are `units` (a check and one of the
/// parts of its automaton).
struct PartCx<'a> {
    g: &'a CsrView<'a>,
    checks: &'a [Check<'a>],
    units: &'a [(usize, usize)],
    bfs: Option<&'a GraphBfs>,
    fair: &'a [Fairness],
    /// Search single-state non-waiting parts directly over `g`.
    direct: bool,
    /// Optional override for `pem_search`'s static step limit (used by tests).
    step_limit: Option<usize>,
}

fn product_lasso_within<B: Budget + ?Sized>(
    p: &Product<'_>,
    v0: u32,
    cycle: Vec<(u32, usize)>,
    budget: &mut B,
) -> Result<Lasso, Exhausted> {
    let cycle_bytes = cycle.len().saturating_mul(std::mem::size_of::<(u32, u32)>());
    if cycle_bytes > 0 && !budget.check(p.st.len(), p.tgt.len(), cycle_bytes) {
        return Err(Exhausted::Memory);
    }
    let mut mapped = Vec::with_capacity(cycle.len());
    for (v, e) in cycle {
        mapped.push((p.st[v as usize], p.gedge.get(e)));
    }
    let prefix = p.prefix_within(v0, budget).ok_or(Exhausted::Memory)?;
    budget.clear_reserve();
    Ok(Lasso { prefix, cycle: mapped })
}

impl PartCx<'_> {
    /// Build and search part `i`: its counterexample, if any; `Err(Exhausted)`
    /// if `budget` stopped it or `pem_search` exhausted its step/formula limit.
    fn part<B: Budget + ?Sized>(&self, i: usize, budget: &mut B, stats: &mut CheckStats) -> Result<Option<Lasso>, Exhausted> {
        let (c, k) = self.units[i];
        let ck = &self.checks[c];
        let part = &ck.info.parts[k];
        if self.direct && ck.pem.is_none() && part.states.len() == 1 && part.entries.is_empty() {
            match direct::run_part(self.g, ck, part.states[0], self.fair, budget, stats) {
                direct::Run::Done(found) => return Ok(found),
                direct::Run::Exhausted => return Err(Exhausted::Memory),
                direct::Run::Fallback => {
                    // A direct allocation was declined: build the materialized
                    // product, whose arrays cover only the reachable states.
                }
            }
        }
        let t0 = std::time::Instant::now();
        let p = Product::build(self.g, ck, &ck.info.parts[k], self.bfs, budget).ok_or(Exhausted::Memory)?;
        stats.product_nodes += p.st.len();
        stats.product_edges += p.tgt.len();
        stats.build_secs += t0.elapsed().as_secs_f64();
        let t0 = std::time::Instant::now();
        if !p.st.is_empty() {
            budget.clear_reserve();
        }
        let found = if let Some(pem) = ck.pem {
            let mut check_budget = match self.step_limit {
                Some(steps) => crate::tlc::CheckBudget::with_step_limit(steps),
                None => crate::tlc::CheckBudget::default(),
            };
            let res = crate::tlc::pem_search::search_pem(&p, pem, self.fair, &mut check_budget, &mut |reserve| {
                budget.check(p.st.len(), p.tgt.len(), reserve)
            });
            budget.clear_reserve();
            match res {
                Ok(Some((v0, cycle))) => Some(product_lasso_within(&p, v0, cycle, budget)?),
                Ok(None) => None,
                Err(PemSearchError::Memory) => return Err(Exhausted::Memory),
                Err(PemSearchError::Limit(_)) => return Err(Exhausted::Limit),
            }
        } else {
            let mut s = Search::new(self.fair, &p, p.len());
            match s.find() {
                Some((scc, r)) => {
                    let (v0, cycle) =
                        s.cycle_within(&scc, r, &mut |reserve| budget.check(p.st.len(), p.tgt.len(), reserve)).map_err(|()| {
                            budget.clear_reserve();
                            Exhausted::Memory
                        })?;
                    drop(scc);
                    drop(s);
                    budget.clear_reserve();
                    Some(product_lasso_within(&p, v0, cycle, budget)?)
                }
                None => None,
            }
        };
        stats.search_secs += t0.elapsed().as_secs_f64();
        Ok(found)
    }

    /// The parts on `threads` threads, each taking the next part:
    /// - `Some(Ok(Some(lasso)))` for the first part with a counterexample when
    ///   no earlier part hit a memory or step limit;
    /// - `Some(Err(Exhausted::Limit))` when a part hit a static step/formula
    ///   limit with no earlier counterexample and no memory exhaustion;
    /// - `Some(Ok(None))` only when every part completed without witness or
    ///   exhaustion;
    /// - `None` if `within` declined a memory reservation (caller retries
    ///   sequentially one part at a time).
    fn parallel(&self, threads: usize, within: &mut Within<'_>, stats: &mut CheckStats) -> Option<Result<Option<Lasso>, Exhausted>> {
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        use std::sync::Mutex;

        struct ParallelBudget<'a, 'b> {
            guard: &'a Mutex<(&'a mut Within<'b>, Vec<usize>)>,
            stopped: &'a AtomicBool,
            slot: usize,
        }

        impl Budget for ParallelBudget<'_, '_> {
            fn check(&mut self, nodes: usize, edges: usize, reserve_bytes: usize) -> bool {
                let mut g = self.guard.lock().unwrap_or_else(|e| e.into_inner());
                g.1[self.slot] = reserve_bytes;
                let total = g.1.iter().copied().fold(0usize, usize::saturating_add);
                let ok = !self.stopped.load(Ordering::Relaxed) && (g.0)(nodes, edges, total);
                if !ok {
                    g.1[self.slot] = 0;
                    self.stopped.store(true, Ordering::Relaxed);
                }
                ok
            }

            fn try_reserve(&mut self, nodes: usize, edges: usize, reserve_bytes: usize) -> bool {
                let mut g = self.guard.lock().unwrap_or_else(|e| e.into_inner());
                if self.stopped.load(Ordering::Relaxed) {
                    return false;
                }
                g.1[self.slot] = reserve_bytes;
                let total = g.1.iter().copied().fold(0usize, usize::saturating_add);
                let ok = (g.0)(nodes, edges, total);
                if !ok {
                    g.1[self.slot] = 0;
                }
                ok
            }

            fn clear_reserve(&mut self) {
                let mut g = self.guard.lock().unwrap_or_else(|e| e.into_inner());
                g.1[self.slot] = 0;
            }
        }

        let n = self.units.len();
        let next = AtomicUsize::new(0);
        let first = AtomicUsize::new(usize::MAX);
        let failed_limit = AtomicUsize::new(usize::MAX);
        let stopped_mem = AtomicBool::new(false);
        let guard = Mutex::new((within, vec![0usize; threads]));
        let found: Vec<Mutex<Option<Lasso>>> = (0..n).map(|_| Mutex::new(None)).collect();
        let totals = Mutex::new(CheckStats::default());
        std::thread::scope(|scope| {
            for t in 0..threads {
                let (next, first, failed_limit, stopped_mem, guard, found, totals) =
                    (&next, &first, &failed_limit, &stopped_mem, &guard, &found, &totals);
                scope.spawn(move || {
                    let mut mine = CheckStats::default();
                    let mut budget = ParallelBudget { guard, stopped: stopped_mem, slot: t };
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= n || i > first.load(Ordering::Relaxed) || stopped_mem.load(Ordering::Relaxed) {
                            break;
                        }
                        match self.part(i, &mut budget, &mut mine) {
                            Err(Exhausted::Memory) => {
                                stopped_mem.store(true, Ordering::Relaxed);
                                break;
                            }
                            Err(Exhausted::Limit) => {
                                failed_limit.fetch_min(i, Ordering::Relaxed);
                                first.fetch_min(i, Ordering::Relaxed);
                                break;
                            }
                            Ok(Some(l)) => {
                                *found[i].lock().unwrap_or_else(|e| e.into_inner()) = Some(l);
                                first.fetch_min(i, Ordering::Relaxed);
                            }
                            Ok(None) => {}
                        }
                        guard.lock().unwrap_or_else(|e| e.into_inner()).1[t] = 0;
                    }
                    let mut tot = totals.lock().unwrap_or_else(|e| e.into_inner());
                    tot.product_nodes += mine.product_nodes;
                    tot.product_edges += mine.product_edges;
                    tot.build_secs += mine.build_secs;
                    tot.search_secs += mine.search_secs;
                });
            }
        });
        if stopped_mem.load(Ordering::Relaxed) {
            return None;
        }
        let tot = totals.into_inner().unwrap_or_else(|e| e.into_inner());
        stats.product_nodes += tot.product_nodes;
        stats.product_edges += tot.product_edges;
        stats.build_secs += tot.build_secs;
        stats.search_secs += tot.search_secs;
        let first = first.into_inner();
        let failed_limit = failed_limit.into_inner();
        if first < failed_limit {
            Some(Ok(found[first].lock().unwrap_or_else(|e| e.into_inner()).take()))
        } else if failed_limit < n {
            Some(Err(Exhausted::Limit))
        } else {
            Some(Ok(None))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{check_lasso, check_lasso_csr, check_lasso_csr_stats, eval_lasso, Csr, Graph};

    fn al(f: Ltl) -> Ltl {
        Ltl::Always(Box::new(f))
    }
    fn ev(f: Ltl) -> Ltl {
        Ltl::Eventually(Box::new(f))
    }
    fn st(i: u32) -> Ltl {
        Ltl::State(i)
    }

    #[test]
    fn exhausted_recorded_search_never_reports_success() {
        // 22 initial states x = 0..21 with only self-loops.
        // Atom 0: x = 0
        // Atoms 1..=20: P(i) == x # 0 /\ x # i
        // Atom 21: T == x \in 0..21 (always true)
        // Atom 22: x = 99 (always false)
        let mut state_bits = Vec::with_capacity(22);
        let mut edges = Vec::with_capacity(22);
        for x in 0..22u32 {
            let mut mask = 1u64 << 21; // T
            if x == 0 {
                mask |= 1u64 << 0;
            } else {
                for i in 1..=20u32 {
                    if x != i {
                        mask |= 1u64 << i;
                    }
                }
            }
            state_bits.push(Bits::from_u64(mask));
            edges.push(vec![(x, Bits::new())]);
        }
        let g = Graph { init: (0..22u32).collect(), state_bits, edges };
        let csr = Csr::from_graph(&g);

        // Bad == ((\A i \in 1..20 : (<>[]P(i) \/ <>[]T)) /\ []<>(x = 0)) \/ (x = 99)
        // Check prop == ~Bad (violated on state 0's self-loop!).
        let pairs: Vec<Ltl> = (1..=20u32).map(|i| Ltl::Or(vec![ev(al(st(i))), ev(al(st(21)))])).collect();
        let mut conjuncts = pairs;
        conjuncts.push(al(ev(st(0))));
        let bad = Ltl::Or(vec![Ltl::And(conjuncts), st(22)]);
        let prop = Ltl::Not(Box::new(bad));

        assert!(!eval_lasso(&prop, &[&g.state_bits[0]], &[&Bits::new()], 0), "self-loop at x = 0 violates ~Bad");

        let view = csr.as_view();
        if cfg!(miri) {
            // Under Miri, verify the exact same `~Bad` exhaustion path with a small
            // injected step budget instead of running 4 * 1,000,000 interpreter steps.
            for threads in [1, 2] {
                let r = find_fair_accepting_with(
                    &view,
                    &prop,
                    &[],
                    &mut |_, _, _| true,
                    &mut CheckStats::default(),
                    SearchOpts { threads, direct: true, step_limit: Some(64) },
                );
                assert_eq!(r, Err(Exhausted::Limit), "miri threads={threads}: exhausted ~Bad must report Limit");
            }
        } else {
            // 1-worker, 2-worker, and public wrappers must all report Err(Exhausted::Limit)
            // instead of certifying Ok(Ok(())) after exhausting the static PEM budget.
            let mut st1 = CheckStats::default();
            let r1 = check_lasso_csr_stats(&csr, &prop, &[], 1, &mut |_, _, _| true, &mut st1);
            assert_eq!(r1, Err(Exhausted::Limit), "1-worker exhausted search must report Limit");

            let mut st2 = CheckStats::default();
            let r2 = check_lasso_csr_stats(&csr, &prop, &[], 2, &mut |_, _, _| true, &mut st2);
            assert_eq!(r2, Err(Exhausted::Limit), "2-worker exhausted search must report Limit");

            assert_eq!(check_lasso_csr(&csr, &prop, &[]), Err(Exhausted::Limit));
            assert_eq!(check_lasso(&g, &prop, &[]), Err(Exhausted::Limit));
        }

        // Deterministic small-step-limit parallel aggregation tests:
        // Build a two-part negation where part A is a compact PEM (> 64 DNF rows)
        // and part B is a plain state disjunct.
        let big_pem = Ltl::And((1..=8u32).map(|i| Ltl::Or(vec![ev(al(st(i))), ev(al(st(21)))])).collect());

        // Case 1: part 0 hits step limit, part 1 clean (x = 99) -> Limit on both 1 and 2 workers.
        let prop_limit_then_clean = Ltl::Not(Box::new(Ltl::Or(vec![big_pem.clone(), st(22)])));
        for threads in [1, 2] {
            let r = find_fair_accepting_with(
                &view,
                &prop_limit_then_clean,
                &[],
                &mut |_, _, _| true,
                &mut CheckStats::default(),
                SearchOpts { threads, direct: true, step_limit: Some(4) },
            );
            assert_eq!(r, Err(Exhausted::Limit), "threads={threads}: part 0 Limit + part 1 clean");
        }

        // Case 2: part 0 clean (x = 99), part 1 hits step limit -> Limit on both 1 and 2 workers.
        let prop_clean_then_limit = Ltl::Not(Box::new(Ltl::Or(vec![st(22), big_pem.clone()])));
        for threads in [1, 2] {
            let r = find_fair_accepting_with(
                &view,
                &prop_clean_then_limit,
                &[],
                &mut |_, _, _| true,
                &mut CheckStats::default(),
                SearchOpts { threads, direct: true, step_limit: Some(4) },
            );
            assert_eq!(r, Err(Exhausted::Limit), "threads={threads}: part 0 clean + part 1 Limit");
        }

        // Case 3: part 0 has a witness (x = 0), part 1 hits step limit -> witness on both 1 and 2 workers.
        let prop_witness_then_limit = Ltl::Not(Box::new(Ltl::Or(vec![st(0), big_pem])));
        for threads in [1, 2] {
            let r = find_fair_accepting_with(
                &view,
                &prop_witness_then_limit,
                &[],
                &mut |_, _, _| true,
                &mut CheckStats::default(),
                SearchOpts { threads, direct: true, step_limit: Some(4) },
            );
            assert!(matches!(r, Ok(Some(_))), "threads={threads}: earlier part 0 witness must beat later part 1 Limit");
        }
    }

    #[test]
    fn wide_flat_conjunction_runs_iteratively_on_worker_stack() {
        // 1-state self-loop with P (atom 0) = true, Q (atom 1) = false, action A (atom 0) = true.
        let g = Graph { init: vec![0], state_bits: vec![Bits::from_u64(1 << 0)], edges: vec![vec![(0, Bits::from_u64(1 << 0))]] };
        let csr = Csr::from_graph(&g);

        // Negation of `((OR of 65 copies of <>[]P) AND (W copies of <>[]P)) OR Q`:
        // 2 parts, so `threads = 2` executes `search_pem` on an ordinary worker thread stack.
        let width = if cfg!(miri) { 512usize } else { 16_384 };
        let or65 = Ltl::Or(vec![ev(al(st(0))); 65]);
        let mut conj = Vec::with_capacity(1 + width);
        conj.push(or65);
        conj.extend(std::iter::repeat_with(|| ev(al(st(0)))).take(width));
        let prop = Ltl::Not(Box::new(Ltl::Or(vec![Ltl::And(conj), st(1)])));

        let mut stats = CheckStats::default();
        let res = check_lasso_csr_stats(&csr, &prop, &[], 2, &mut |_, _, _| true, &mut stats)
            .expect("wide flat Ea conjunction must not exhaust budget");
        assert!(res.is_err(), "wide flat Ea conjunction must find self-loop witness without stack overflow");

        // Also cover wide flat `[]<>P` (AeState) and `[]<>A` (AeAction) conjunctions on 2 workers.
        let half = width / 2;
        let mut ae_conj = Vec::with_capacity(1 + width);
        ae_conj.push(Ltl::Or(vec![ev(al(st(0))); 65]));
        ae_conj.extend(std::iter::repeat_with(|| al(ev(st(0)))).take(half));
        ae_conj.extend(std::iter::repeat_with(|| al(ev(Ltl::Action(0)))).take(half));
        let prop_ae = Ltl::Not(Box::new(Ltl::Or(vec![Ltl::And(ae_conj), st(1)])));
        let res_ae = check_lasso_csr_stats(&csr, &prop_ae, &[], 2, &mut |_, _, _| true, &mut CheckStats::default())
            .expect("wide flat Ae conjunction must not exhaust budget");
        assert!(res_ae.is_err(), "wide flat Ae conjunction must find self-loop witness without stack overflow");
    }

    #[test]
    fn guarded_wf_groups_stream_compact_across_64_row_threshold() {
        // Property shape with distinct atom IDs for every guard G(i) and every
        // action A(i, j), B(i, j):
        //   Prop == \E i \in 0..k :
        //             G(i) /\ (\E j \in 0..4 : [](WF_x(A(i, j)) /\ WF_x(B(i, j))))
        // At k = 7, collapsed DNF has 2^7 = 128 rows (> 64); pure PEMs must stay
        // separated from `rest` rather than expanding `(1 + 4^4)^7` tableau partials.
        let make_prop = |k: u32| -> (Ltl, u32) {
            // Atom layout per group i in 0..k:
            //   guard G(i): state atom `i`
            //   for j in 0..4:
            //     A(i, j): state+action atom `k + 8*i + 2*j`
            //     B(i, j): state+action atom `k + 8*i + 2*j + 1`
            //   Next (for separate fairness): state+action atom `k + 8*k`
            let wf = |atom: u32| Fairness { strong: false, enabled: atom, taken: atom }.to_ltl();
            let groups = (0..k)
                .map(|i| {
                    let base = k + 8 * i;
                    let wf_or = Ltl::Or((0..4u32).map(|j| al(Ltl::And(vec![wf(base + 2 * j), wf(base + 2 * j + 1)]))).collect());
                    Ltl::And(vec![st(i), wf_or])
                })
                .collect();
            (Ltl::Or(groups), k + 8 * k)
        };

        let check_lasso_valid = |g: &Graph, prop: &Ltl, l: &Lasso| {
            let states: Vec<&Bits> = l.prefix.iter().chain(&l.cycle).map(|&(s, _)| &g.state_bits[s as usize]).collect();
            let steps: Vec<&Bits> = l.prefix.iter().chain(&l.cycle).map(|&(s, e)| &g.edges[s as usize][e as usize].1).collect();
            assert!(!eval_lasso(prop, &states, &steps, l.prefix.len()), "counterexample must violate prop");
        };

        // 1. Two-state toggle graph with stutters where all G(i) hold in both states
        //    (A enabled/taken on 0->1, B on 1->0), for both k = 6 and k = 7 (Miri
        //    scales the below-threshold control to k = 3 and keeps k = 7 above threshold).
        let ks: &[u32] = if cfg!(miri) { &[3, 7] } else { &[6, 7] };
        for &k in ks {
            let (prop, next_atom) = make_prop(k);
            let mut s0 = Vec::new();
            let mut s1 = Vec::new();
            let mut e01 = Vec::new();
            let mut e10 = Vec::new();
            for i in 0..k {
                s0.push(i);
                s1.push(i);
                let base = k + 8 * i;
                for j in 0..4u32 {
                    s0.push(base + 2 * j);
                    e01.push(base + 2 * j);
                    s1.push(base + 2 * j + 1);
                    e10.push(base + 2 * j + 1);
                }
            }
            s0.push(next_atom);
            s1.push(next_atom);
            e01.push(next_atom);
            e10.push(next_atom);

            let g = Graph {
                init: vec![0],
                state_bits: vec![Bits::from_indices(s0.clone()), Bits::from_indices(s1.clone())],
                edges: vec![
                    vec![(1, Bits::from_indices(e01.clone())), (0, Bits::new())],
                    vec![(0, Bits::from_indices(e10.clone())), (1, Bits::new())],
                ],
            };
            let csr = Csr::from_graph(&g);

            // SpecViol (no fairness): bounded guard cap <= 1000, finds valid stuttering lasso.
            let mut calls = 0usize;
            let mut stats = CheckStats::default();
            let res = check_lasso_csr_stats(
                &csr,
                &prop,
                &[],
                1,
                &mut |_, _, _| {
                    calls += 1;
                    calls <= 1_000
                },
                &mut stats,
            )
            .expect("k={k} guarded WF groups must stay within 1,000 guard calls");
            let lasso = res.expect_err("initial stutter violates SpecViol");
            check_lasso_valid(&g, &prop, &lasso);
            assert_eq!(stats.product_edges, 4);

            // SpecHold (separate WF(Next)): holds within bounded guard cap.
            let fair = [Fairness { strong: false, enabled: next_atom, taken: next_atom }];
            let mut hold_calls = 0usize;
            let res_hold = check_lasso_csr_stats(
                &csr,
                &prop,
                &fair,
                1,
                &mut |_, _, _| {
                    hold_calls += 1;
                    hold_calls <= 1_000
                },
                &mut CheckStats::default(),
            )
            .expect("k={k} SpecHold with separate fairness must stay within 1,000 guard calls");
            assert_eq!(res_hold, Ok(()), "k={k} SpecHold must hold under separate WF(Next)");

            // 2. Unprunable streaming case at k = 7: add two initial self-loop states
            //    where state 2 has G(0)=true (with WF(0) disabled -> trivially holds)
            //    and G(1..7)=false, and state 3 has G(1)=true (WF(1) disabled -> holds)
            //    and G(0, 2..7)=false. Every `~G(i)` now holds at some initial state, so
            //    dead-leaf pruning cannot drop any `~G(i)` and all 128 collapsed rows
            //    stream lazily while keeping every PurePem out of the GPVW tableau.
            if k == 7 && !cfg!(miri) {
                let s2 = Bits::from_indices([0u32]); // G(0)=true, all WFs disabled -> Prop holds on 2->2
                let s3 = Bits::from_indices([1u32]); // G(1)=true, all WFs disabled -> Prop holds on 3->3
                let g_stream = Graph {
                    init: vec![0, 2, 3],
                    state_bits: vec![Bits::from_indices(s0), Bits::from_indices(s1), s2, s3],
                    edges: vec![
                        vec![(1, Bits::from_indices(e01)), (0, Bits::new())],
                        vec![(0, Bits::from_indices(e10)), (1, Bits::new())],
                        vec![(2, Bits::new())],
                        vec![(3, Bits::new())],
                    ],
                };
                let csr_stream = Csr::from_graph(&g_stream);

                let mut stream_calls = 0usize;
                let res_stream_viol = check_lasso_csr_stats(
                    &csr_stream,
                    &prop,
                    &[],
                    2,
                    &mut |_, _, _| {
                        stream_calls += 1;
                        stream_calls <= 1_000
                    },
                    &mut CheckStats::default(),
                )
                .expect("unprunable 128-row k=7 SpecViol must stream within 1,000 guard calls");
                let lasso = res_stream_viol.expect_err("row 128 must catch state 0 stutter");
                check_lasso_valid(&g_stream, &prop, &lasso);

                let mut stream_hold_calls = 0usize;
                let res_stream_hold = check_lasso_csr_stats(
                    &csr_stream,
                    &prop,
                    &fair,
                    2,
                    &mut |_, _, _| {
                        stream_hold_calls += 1;
                        stream_hold_calls <= 1_000
                    },
                    &mut CheckStats::default(),
                )
                .expect("unprunable 128-row k=7 SpecHold must stream within 1,000 guard calls");
                assert_eq!(res_stream_hold, Ok(()), "unprunable 128-row k=7 SpecHold must hold under separate fairness");
            }
        }

        // 3. Unprunable huge stream (k = 16 -> 2^16 = 65,536 collapsed rows; Miri uses
        //    k = 7 with an injected 600-step budget so CollapsedRowIter still streams rows
        //    and hits Exhausted::Limit quickly without 128 full Miri tableau builds).
        let stream_k = if cfg!(miri) { 7u32 } else { 16 };
        let (prop_stream, _) = make_prop(stream_k);
        let g_big = Graph {
            init: vec![0, 1],
            state_bits: vec![Bits::from_indices([0u32]), Bits::from_indices([1u32])],
            edges: vec![vec![(0, Bits::new())], vec![(1, Bits::new())]],
        };
        let csr_big = Csr::from_graph(&g_big);
        let view_big = csr_big.as_view();
        let step_limit = if cfg!(miri) { Some(600) } else { None };
        let thread_counts: &[usize] = if cfg!(miri) { &[1] } else { &[1, 2] };
        for &threads in thread_counts {
            let r = find_fair_accepting_with(
                &view_big,
                &prop_stream,
                &[],
                &mut |_, _, _| true,
                &mut CheckStats::default(),
                SearchOpts { threads, direct: true, step_limit },
            );
            assert_eq!(r, Err(Exhausted::Limit), "threads={threads}: unprunable stream must report Limit");
        }
    }
}
