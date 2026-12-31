//! tlx-live: liveness checking over a pre-computed behavior graph
//! (design.md §7.4).
//!
//! The caller supplies the reachable state graph with all atomic predicates
//! already evaluated (state atoms per state, action atoms per edge) plus a
//! temporal property and fairness constraints. [`check_lasso_csr`] decides
//! whether every fair behavior satisfies the property and otherwise returns a
//! lasso counterexample.
//!
//! - `tableau`: ¬property in negation normal form → generalized Büchi
//!   automaton (GPVW-style tableau);
//! - `search`: on-the-fly product with the graph, iterative Tarjan SCCs,
//!   Streett-style refinement for strong fairness and lasso extraction;
//! - `tlc`: TLC's own algorithm, for graphs whose nodes are classes of
//!   states (VIEW, SYMMETRY), where TLC's verdicts depend on it.

mod graph;
mod normal;
mod recurrence;
mod search;
mod tableau;
mod tlc;

pub(crate) use graph::CsrView;
pub use graph::{Bits, Csr, Ids, Offsets, SliceBuf, Stutter};
pub use normal::{branches, is_tautology, needs_cycle_conditions};
pub use tlc::{
    check_concrete, check_size, check_trace, referenced_atoms, reports_early, schedule_checks, schedule_solution_checks,
    tableau_initial_checks, AtomMemo, CLasso, CStep, CheckExpr, Conc, ConcreteChecker, ConcreteError, Event, Expand, Expansion, LiveChecks,
    LiveLimitError, SolutionChecks, SolutionSchedule, StateCheckTrie, Succ, TraceState,
};

/// Temporal formula over pre-evaluated atoms (no `Next` operator: TLA+
/// formulas are stuttering-invariant).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ltl {
    True,
    False,
    /// State atom `i`: holds at a position if bit i of the state's bits is set.
    State(u32),
    /// Action atom `i`: holds at a position if bit i of the bits of the step
    /// (edge) from this position to the next is set.
    Action(u32),
    Not(Box<Ltl>),
    And(Vec<Ltl>),
    Or(Vec<Ltl>),
    Always(Box<Ltl>),
    Eventually(Box<Ltl>),
}

/// Fairness constraint: WF (`strong = false`) or SF (`strong = true`) of an
/// action. `enabled`: state atom = ENABLED <<A>>_v; `taken`: action atom =
/// <<A>>_v.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fairness {
    pub strong: bool,
    pub enabled: u32,
    pub taken: u32,
}

impl Fairness {
    /// LTL expansion of this fairness constraint, matching TLC's
    /// `Liveness.astToLiveAppl`:
    /// - weak fairness (`WF_v(A)`): `[]<>(~ENABLED <<A>>_v \/ <<A>>_v)`;
    /// - strong fairness (`SF_v(A)`): `<>[]~ENABLED <<A>>_v \/ []<><<A>>_v`.
    pub fn to_ltl(self) -> Ltl {
        let not_enabled = Ltl::Not(Box::new(Ltl::State(self.enabled)));
        let taken = Ltl::Action(self.taken);
        if self.strong {
            Ltl::Or(vec![
                Ltl::Eventually(Box::new(Ltl::Always(Box::new(not_enabled)))),
                Ltl::Always(Box::new(Ltl::Eventually(Box::new(taken)))),
            ])
        } else {
            Ltl::Always(Box::new(Ltl::Eventually(Box::new(Ltl::Or(vec![not_enabled, taken])))))
        }
    }
}

/// The behavior graph. States are `0..n`. `edges[s]` lists the successors of
/// `s` with the action-atom bits of that step. Callers include a stuttering
/// self-loop `s -> s` in `edges[s]` for every state.
#[derive(Clone, Debug, Default)]
pub struct Graph {
    pub init: Vec<u32>,
    /// One per state.
    pub state_bits: Vec<Bits>,
    /// One list per state.
    pub edges: Vec<Vec<(u32, Bits)>>,
}

/// A counterexample that names the state and edge taken at each position:
/// each entry is `(state, i)` where `edges[state][i]` is the step leaving that
/// position (so parallel edges with different action bits are disambiguated).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lasso {
    pub prefix: Vec<(u32, u32)>,
    pub cycle: Vec<(u32, u32)>,
}

/// Like [`check_lasso`], on a graph in CSR form.
pub fn check_lasso_csr(g: &Csr, prop: &Ltl, fairness: &[Fairness]) -> Result<Result<(), Lasso>, Exhausted> {
    check_lasso_csr_within(g, prop, fairness, &mut |_, _, _| true)
}

/// What a check did (for statistics; see [`check_lasso_csr_stats`]).
#[derive(Clone, Copy, Debug, Default)]
pub struct CheckStats {
    /// The states of the tableau automaton (one for a conjunction of
    /// recurrence conditions), and how many of them are waiting states,
    /// whose product nodes are not built.
    pub tableau_states: usize,
    pub waiting_states: usize,
    /// The parts of the product built and searched in turn.
    pub parts: usize,
    /// The product built (all parts): nodes and edges.
    pub product_nodes: usize,
    pub product_edges: usize,
    /// Seconds building the tableau and the product, and searching the
    /// product for a fair accepting cycle (with the counterexample).
    pub build_secs: f64,
    pub search_secs: f64,
}

/// Why checking a behavior graph could not complete: either the caller's
/// memory check declined a required allocation, or a bounded compact
/// cycle-condition search exhausted its static work budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exhausted {
    /// The memory check given to [`check_lasso_csr_within`] or
    /// [`check_lasso_within`] stopped the search.
    Memory,
    /// A compact cycle-condition search exceeded the static work budget.
    Limit,
}

/// [`check_lasso_csr`] with a memory check: `within(nodes, edges, reserve_bytes)`
/// runs periodically during tableau construction (`nodes == 0, edges == 0,
/// reserve_bytes == 0`), before upfront contiguous allocations (`GraphBfs`,
/// `NodeMap`, one-state reachability and counterexample-prefix bitsets, the
/// direct search's prefix tree, and post-build SCC `Search` buffers) with
/// `reserve_bytes > 0`, and periodically as the reachable product grows
/// (`reserve_bytes == 0`). When the callback returns false, construction
/// stops, except on speculative reservations, which decline that allocation
/// instead: `NodeMap` stays sparse past a declined dense promotion, and a
/// one-state part whose graph-sized SCC arrays are declined falls back to the
/// materialized product (whose arrays cover only the reachable states) and is
/// stopped later only if that also does not fit.
pub fn check_lasso_csr_within(
    g: &Csr,
    prop: &Ltl,
    fairness: &[Fairness],
    within: &mut (dyn FnMut(usize, usize, usize) -> bool + Send),
) -> Result<Result<(), Lasso>, Exhausted> {
    check_lasso_csr_stats(g, prop, fairness, 1, within, &mut CheckStats::default())
}

/// [`check_lasso_csr_within`] on up to `threads` threads (independent parts
/// of the product at once; the result does not depend on `threads`; the
/// memory check is given their combined in-flight pre-allocation reservations),
/// also telling what the check did (`stats`).
pub fn check_lasso_csr_stats(
    g: &Csr,
    prop: &Ltl,
    fairness: &[Fairness],
    threads: usize,
    within: &mut (dyn FnMut(usize, usize, usize) -> bool + Send),
    stats: &mut CheckStats,
) -> Result<Result<(), Lasso>, Exhausted> {
    check_lasso_csr_stats_mode(g, prop, fairness, threads, within, stats, true)
}

/// For differential tests: like [`check_lasso_csr_stats`], but single-state
/// non-waiting tableau parts keep the reference `Product::build` path instead
/// of being searched directly over the graph.
#[doc(hidden)]
pub fn check_lasso_csr_stats_reference(
    g: &Csr,
    prop: &Ltl,
    fairness: &[Fairness],
    threads: usize,
    within: &mut (dyn FnMut(usize, usize, usize) -> bool + Send),
    stats: &mut CheckStats,
) -> Result<Result<(), Lasso>, Exhausted> {
    check_lasso_csr_stats_mode(g, prop, fairness, threads, within, stats, false)
}

/// [`check_lasso_csr_stats`] / [`check_lasso_csr_stats_reference`]: `direct`
/// selects the search of single-state non-waiting tableau parts.
fn check_lasso_csr_stats_mode(
    g: &Csr,
    prop: &Ltl,
    fairness: &[Fairness],
    threads: usize,
    within: &mut (dyn FnMut(usize, usize, usize) -> bool + Send),
    stats: &mut CheckStats,
    direct: bool,
) -> Result<Result<(), Lasso>, Exhausted> {
    assert_eq!(g.off.len(), g.state_pat.len() + 1, "one edge range and one bitset per state");
    if let Stutter::Implicit { nodes, pat } = g.stutter {
        assert!(nodes as usize <= g.len(), "implicit stuttering node count exceeds graph size");
        if nodes > 0 {
            assert!((pat as usize) < g.action_pats.len(), "implicit stuttering pattern out of bounds");
        }
    }
    let view = g.as_view();
    match search::find_fair_accepting(&view, prop, fairness, threads, within, stats, direct) {
        Ok(Some(l)) => Ok(Err(l)),
        Ok(None) => Ok(Ok(())),
        Err(e) => Err(e),
    }
}

/// `Ok(Ok(()))` if every behavior of the graph (infinite path from an initial
/// state) that satisfies all fairness constraints satisfies `prop`;
/// `Ok(Err(lasso))` for a [`Lasso`] counterexample naming the edge taken at
/// every step; or `Err(Exhausted)` if a bounded compact cycle-condition search
/// exhausted its static work budget without completing.
pub fn check_lasso(g: &Graph, prop: &Ltl, fairness: &[Fairness]) -> Result<Result<(), Lasso>, Exhausted> {
    check_lasso_within(g, prop, fairness, &mut |_, _, _| true)
}

/// [`check_lasso`] with a memory check, as [`check_lasso_csr_within`].
pub fn check_lasso_within(
    g: &Graph,
    prop: &Ltl,
    fairness: &[Fairness],
    within: &mut (dyn FnMut(usize, usize, usize) -> bool + Send),
) -> Result<Result<(), Lasso>, Exhausted> {
    assert_eq!(g.state_bits.len(), g.edges.len(), "one bitset and one edge list per state");
    check_lasso_csr_within(&Csr::from_graph(g), prop, fairness, within)
}

/// Whether `prop` holds on the lasso whose position `i` has the state-atom
/// bits `states[i]` and whose step leaving position `i` has the action-atom
/// bits `steps[i]`: positions `0..cycle` are the prefix, `cycle..` the cycle
/// (the step leaving the last position goes back to position `cycle`).
///
/// This is TLC's `LiveExprNode.evalOnLasso`, which TLC uses to tell which
/// properties a counterexample violates (`Liveness.findViolatedProperties`).
pub fn eval_lasso<B1: std::borrow::Borrow<Bits>, B2: std::borrow::Borrow<Bits>>(
    prop: &Ltl,
    states: &[B1],
    steps: &[B2],
    cycle: usize,
) -> bool {
    assert!(cycle < states.len() && states.len() == steps.len(), "a lasso with a cycle");
    try_eval_lasso(
        prop,
        states.len(),
        cycle,
        &mut |pos, a| Ok::<_, std::convert::Infallible>(states[pos].borrow().get(a)),
        &mut |pos, a| Ok(steps[pos].borrow().get(a)),
    )
    .unwrap()
}

/// Fallible, short-circuiting [`eval_lasso`] evaluating state and action atoms
/// on demand at `(pos, atom)` via `eval_state` and `eval_action`.
pub fn try_eval_lasso<E>(
    prop: &Ltl,
    len: usize,
    cycle: usize,
    eval_state: &mut impl FnMut(usize, u32) -> Result<bool, E>,
    eval_action: &mut impl FnMut(usize, u32) -> Result<bool, E>,
) -> Result<bool, E> {
    assert!(cycle < len, "a lasso with a cycle");
    eval_at(prop, len, cycle, 0, eval_state, eval_action)
}

/// Whether every fairness constraint in `fairness` holds on the lasso whose
/// position `i` has state-atom bits `states[i]` and whose outgoing step has
/// action-atom bits `steps[i]`, with `cycle..` forming the cycle.
///
/// Weak fairness (`strong = false`) holds iff the action is taken on some
/// cycle step or is not enabled on every cycle state. Strong fairness
/// (`strong = true`) holds iff the action is taken on some cycle step or is
/// never enabled on the cycle.
pub fn eval_fairness<B1: std::borrow::Borrow<Bits>, B2: std::borrow::Borrow<Bits>>(
    fairness: &[Fairness],
    states: &[B1],
    steps: &[B2],
    cycle: usize,
) -> bool {
    assert!(cycle < states.len() && states.len() == steps.len(), "a lasso with a cycle");
    let cyc_states = &states[cycle..];
    let cyc_steps = &steps[cycle..];
    fairness.iter().all(|f| {
        let taken = cyc_steps.iter().any(|b| b.borrow().get(f.taken));
        let enabled = if f.strong {
            cyc_states.iter().any(|b| b.borrow().get(f.enabled))
        } else {
            cyc_states.iter().all(|b| b.borrow().get(f.enabled))
        };
        taken || !enabled
    })
}

fn eval_at<E>(
    f: &Ltl,
    len: usize,
    cycle: usize,
    pos: usize,
    eval_state: &mut impl FnMut(usize, u32) -> Result<bool, E>,
    eval_action: &mut impl FnMut(usize, u32) -> Result<bool, E>,
) -> Result<bool, E> {
    // From a position in the prefix, `[]` and `<>` range over the rest of
    // the prefix and the whole cycle; from one in the cycle, over the cycle.
    let from = if pos < cycle { pos } else { cycle };
    match f {
        Ltl::True => Ok(true),
        Ltl::False => Ok(false),
        Ltl::State(i) => eval_state(pos, *i),
        Ltl::Action(i) => eval_action(pos, *i),
        Ltl::Not(x) => Ok(!eval_at(x, len, cycle, pos, eval_state, eval_action)?),
        Ltl::And(xs) => {
            for x in xs {
                if !eval_at(x, len, cycle, pos, eval_state, eval_action)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Ltl::Or(xs) => {
            for x in xs {
                if eval_at(x, len, cycle, pos, eval_state, eval_action)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Ltl::Always(x) => {
            for i in from..len {
                if !eval_at(x, len, cycle, i, eval_state, eval_action)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Ltl::Eventually(x) => {
            for i in from..len {
                if eval_at(x, len, cycle, i, eval_state, eval_action)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{eval_fairness, eval_lasso, Bits, Fairness, Ltl, Offsets};

    #[test]
    fn lasso_evaluation() {
        // x = 0, 1, 2, then back to 1: state atom 0 is "x = 0", 1 is
        // "x = 2"; action atom 0 is "x' > x".
        let states = [Bits::from_indices([0]), Bits::new(), Bits::from_indices([1])];
        let steps = [Bits::from_indices([0]), Bits::from_indices([0]), Bits::new()];
        let ev = |f: &Ltl| eval_lasso(f, &states, &steps, 1);
        let s = |i| Box::new(Ltl::State(i));
        assert!(ev(&Ltl::Eventually(s(0))));
        assert!(!ev(&Ltl::Always(Box::new(Ltl::Eventually(s(0))))));
        assert!(ev(&Ltl::Always(Box::new(Ltl::Eventually(s(1))))));
        assert!(!ev(&Ltl::Eventually(Box::new(Ltl::Always(Box::new(Ltl::Action(0)))))));
        assert!(ev(&Ltl::Always(Box::new(Ltl::Eventually(Box::new(Ltl::Not(Box::new(Ltl::Action(0)))))))));
        // A stuttering lasso: the cycle is the last state alone.
        assert!(eval_lasso(&Ltl::Eventually(Box::new(Ltl::Always(s(1)))), &states, &[Bits::new(), Bits::new(), Bits::new()], 2));
    }

    #[test]
    fn fairness_evaluation_wf_and_sf() {
        let wf = [Fairness { strong: false, enabled: 0, taken: 0 }];
        let sf = [Fairness { strong: true, enabled: 0, taken: 0 }];

        // Prefix enabled & taken does not affect cycle fairness.
        // Cycle: enabled at pos 1, disabled at pos 2, never taken on cycle.
        let states = [Bits::from_indices([0]), Bits::from_indices([0]), Bits::new()];
        let steps = [Bits::from_indices([0]), Bits::new(), Bits::new()];
        assert!(eval_fairness(&wf, &states, &steps, 1), "WF holds when disabled on part of cycle");
        assert!(!eval_fairness(&sf, &states, &steps, 1), "SF fails when enabled on part of cycle and never taken");

        // Cycle: enabled at every cycle state, never taken -> both WF and SF fail.
        let always_en = [Bits::new(), Bits::from_indices([0]), Bits::from_indices([0])];
        assert!(!eval_fairness(&wf, &always_en, &steps, 1));
        assert!(!eval_fairness(&sf, &always_en, &steps, 1));

        // Cycle: enabled at every cycle state, taken on closing edge -> both hold.
        let taken_close = [Bits::new(), Bits::new(), Bits::from_indices([0])];
        assert!(eval_fairness(&wf, &always_en, &taken_close, 1));
        assert!(eval_fairness(&sf, &always_en, &taken_close, 1));

        // Cycle: never enabled on cycle, never taken -> both hold.
        let never_en = [Bits::from_indices([0]), Bits::new(), Bits::new()];
        assert!(eval_fairness(&wf, &never_en, &steps, 1));
        assert!(eval_fairness(&sf, &never_en, &steps, 1));

        for (st, sp) in [(&states, &steps), (&always_en, &steps), (&always_en, &taken_close), (&never_en, &steps)] {
            assert_eq!(eval_lasso(&wf[0].to_ltl(), st, sp, 1), eval_fairness(&wf, st, sp, 1));
            assert_eq!(eval_lasso(&sf[0].to_ltl(), st, sp, 1), eval_fairness(&sf, st, sp, 1));
        }

        // Multiple fairness constraints: conjunction must hold.
        let both = [Fairness { strong: false, enabled: 0, taken: 0 }, Fairness { strong: true, enabled: 1, taken: 1 }];
        let states_multi = [Bits::new(), Bits::from_indices([0, 1]), Bits::from_indices([0])];
        let steps_only_first = [Bits::new(), Bits::from_indices([0]), Bits::new()];
        assert!(!eval_fairness(&both, &states_multi, &steps_only_first, 1));
        let steps_both = [Bits::new(), Bits::from_indices([0]), Bits::from_indices([1])];
        assert!(eval_fairness(&both, &states_multi, &steps_both, 1));
    }

    #[test]
    fn bits_inline_and_heap() {
        let mut b = Bits::from_indices([0, 5, 63]);
        assert!(b.get(0) && b.get(5) && b.get(63) && !b.get(1) && !b.get(64) && !b.get(1000));
        b.set(130, true);
        assert!(b.get(0) && b.get(63) && b.get(130) && !b.get(129));
        b.set(5, false);
        b.set(500, false);
        assert!(!b.get(5) && !b.get(500));
        assert!(Bits::from_u64(0b100).get(2));
    }

    #[test]
    fn offsets_narrow_widen_and_account() {
        let mut o = Offsets::with_capacity(4, 3);
        assert!(matches!(o, Offsets::U32(_)), "small offsets are u32");
        for x in [0, 1, 3] {
            o.push(x);
        }
        assert!(matches!(o, Offsets::U32(_)));
        assert_eq!((o.get(0), o.get(2)), (0, 3));
        assert_eq!(o.range(1), 1..3);
        assert_eq!(o.len(), 3);
        assert!(!o.is_empty());
        // The push that first exceeds u32::MAX widens the whole table.
        let wide = u32::MAX as usize + 1;
        o.push(wide);
        assert!(matches!(o, Offsets::U64(_)), "offsets past u32::MAX widen");
        assert_eq!((o.get(0), o.get(3)), (0, wide));
        assert_eq!(o.range(0), 0..1);

        // Pre-sized above u32::MAX: u64 from the start.
        let mut big = Offsets::with_capacity(2, wide);
        assert!(matches!(big, Offsets::U64(_)));
        big.push(0);
        big.push(wide);
        big.push(wide + 1);
        assert_eq!((big.get(1), big.get(2)), (wide, wide + 1));

        // From an iterator, and bytes accounting: capacity times width.
        let from_vec = Offsets::from(vec![0, 1, 3]);
        assert_eq!(from_vec, [0, 1, 3].into_iter().collect::<Offsets>());
        let wide_from_vec = Offsets::from(vec![0, wide]);
        assert!(matches!(wide_from_vec, Offsets::U64(_)));
        for o in [from_vec, wide_from_vec] {
            let bytes = match &o {
                Offsets::U32(v) => v.capacity() * 4,
                Offsets::U64(v) => v.capacity() * 8,
            };
            assert_eq!(o.bytes(), bytes);
        }
        assert!(Offsets::default().is_empty());
        assert_eq!(Offsets::default().bytes(), 0);
    }

    #[test]
    fn slice_buf_and_mapped_csr_accounting_and_parity() {
        use super::{check_lasso_csr, Csr, Fairness, Ids, SliceBuf, Stutter};
        use std::sync::Arc;

        // Ring 0 -> 1 -> 2 -> 0; state 0 has bit 0, non-stutter edges have action bit 0.
        let prop = Ltl::Always(Box::new(Ltl::Eventually(Box::new(Ltl::State(0)))));
        let fair = [Fairness { strong: false, enabled: 1, taken: 0 }];
        let state_pats = vec![Bits::from_indices([0, 1]), Bits::from_indices([1])];
        let action_pats = vec![Bits::new(), Bits::from_indices([0])];

        for stutter in [Stutter::Explicit, Stutter::Implicit { nodes: 3, pat: 0 }] {
            let (off_v, tgt_v, ep_v): (Vec<usize>, Vec<u32>, Vec<u32>) = match stutter {
                Stutter::Explicit => (vec![0, 2, 4, 6], vec![1, 0, 2, 1, 0, 2], vec![1, 0, 1, 0, 1, 0]),
                Stutter::Implicit { .. } => (vec![0, 1, 2, 3], vec![1, 2, 0], vec![1, 1, 1]),
            };
            let sp_v = vec![0u8, 1, 1];
            let heap = Csr {
                init: vec![0],
                off: Offsets::from(off_v.clone()),
                tgt: SliceBuf::Heap(tgt_v.clone()),
                edge_pat: Ids::U8(SliceBuf::Heap(ep_v.iter().map(|&x| x as u8).collect())),
                state_pat: Ids::U8(SliceBuf::Heap(sp_v.clone())),
                state_pats: state_pats.clone(),
                action_pats: action_pats.clone(),
                stutter,
            };
            for width in [8u8, 16, 32] {
                let mapped_ep = match width {
                    8 => Ids::U8(SliceBuf::mapped(Arc::new(ep_v.iter().map(|&x| x as u8).collect::<Vec<_>>()))),
                    16 => Ids::U16(SliceBuf::mapped(Arc::new(ep_v.iter().map(|&x| x as u16).collect::<Vec<_>>()))),
                    _ => Ids::U32(SliceBuf::mapped(Arc::new(ep_v.clone()))),
                };
                assert!(mapped_ep.is_mapped());
                assert_eq!(mapped_ep.anon_bytes(), 0);
                assert_eq!(mapped_ep.mapped_bytes(), ep_v.len() * (width as usize / 8));
                let mapped = Csr {
                    init: vec![0],
                    off: Offsets::from(off_v.clone()),
                    tgt: SliceBuf::mapped(Arc::new(tgt_v.clone())),
                    edge_pat: mapped_ep,
                    state_pat: Ids::U8(SliceBuf::Heap(sp_v.clone())),
                    state_pats: state_pats.clone(),
                    action_pats: action_pats.clone(),
                    stutter,
                };
                assert!(mapped.tgt.is_mapped());
                assert_eq!(mapped.tgt.anon_bytes(), 0);
                assert_eq!(mapped.tgt.mapped_bytes(), tgt_v.len() * 4);
                assert!(mapped.anon_bytes() < heap.anon_bytes(), "mapped CSR must not charge tgt/edge_pat as anonymous heap");
                assert!(mapped.bytes() > mapped.anon_bytes());
                // Identical verdicts and lassos both without fairness (violated) and with fairness (holds).
                assert_eq!(check_lasso_csr(&mapped, &prop, &[]), check_lasso_csr(&heap, &prop, &[]));
                assert!(check_lasso_csr(&mapped, &prop, &[]).expect("not exhausted").is_err());
                assert_eq!(check_lasso_csr(&mapped, &prop, &fair), check_lasso_csr(&heap, &prop, &fair));
                assert!(check_lasso_csr(&mapped, &prop, &fair).expect("not exhausted").is_ok());
            }
        }

        // Copy-on-write mutation on a mapped Ids / SliceBuf preserves values.
        let mut ids = Ids::U8(SliceBuf::mapped(Arc::new(vec![1u8, 2, 3])));
        ids.set(1, 300);
        assert!(!ids.is_mapped());
        assert_eq!((ids.get(0), ids.get(1), ids.get(2)), (1, 300, 3));
        ids.push(70_000);
        assert_eq!(ids.get(3), 70_000);

        // Empty-edge graph with implicit stuttering self-loop.
        let empty_edges = Csr {
            init: vec![0],
            off: Offsets::from(vec![0, 0]),
            tgt: SliceBuf::mapped(Arc::new(Vec::<u32>::new())),
            edge_pat: Ids::U8(SliceBuf::mapped(Arc::new(Vec::<u8>::new()))),
            state_pat: Ids::U8(SliceBuf::Heap(vec![0])),
            state_pats: vec![Bits::from_indices([0])],
            action_pats: vec![Bits::new()],
            stutter: Stutter::Implicit { nodes: 1, pat: 0 },
        };
        assert_eq!(empty_edges.edge_count(), 1);
        assert!(check_lasso_csr(&empty_edges, &prop, &[]).expect("not exhausted").is_ok());
    }
}
